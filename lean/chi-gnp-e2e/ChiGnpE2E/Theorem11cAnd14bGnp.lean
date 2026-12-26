module

public import ChiGnpE2E.Theorem11bAnd14bGnm
import Mathlib.Tactic

/-!
# Paper 13 — Theorem 1.1(c) & Theorem 1.4(b) in `G(n, p)` (`Theorem11cAnd14bGnp`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves almost-everywhere one-point concentration along density sequences `p(n) = n^{-β}`
(`0 < β < 2/3`) and `p(n) = c / (log n)^α` (`α > 1, c > 0` or `α = 1, 0 < c < 2`) in `G(n, p(n))`
directly on native Mathlib `SimpleGraph (Fin n)`, `SimpleGraph.chromaticNumber`, and
`equitableChromaticNumber`:
1. **`main_thm_1_1c_gnp_ae_one_point_poly`** & **`main_thm_1_1c_gnp_ae_one_point_log`** (Theorem 1.1(c)):
   Natural density-1 set `S ⊆ ℕ` with `|{n ≤ N₀ : n ∉ S}| / N₀ = O(1 / log N₀)` along which
   `P(χ(G(n, p(n))) = K(n, p(n))) → 1`.
2. **`main_thm_1_4b_equitable_gnp_ae_one_point_poly`** & **`main_thm_1_4b_equitable_gnp_ae_one_point_log`**
   (Theorem 1.4(b) in `G(n, p)`):
   Natural density-1 set `S_eq ⊆ ℕ` along which `P(χ_eq(G(n, p(n))) = K_eq(n, p(n))) → 1`, with
   exceptional proportion `O_β(1 / log N₀)` for `p(n) = n^{-β}` (via Regimes A and B resolving
   equitable remainder oscillations) and `O(1 / log s₀(N₀))` for `p(n) = c / (log n)^α` (Regime C).
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Elementary Inequalities, Exact Hypergeometric `N → N + n` Ratio, & `n → n + 1` Equitable Counting -/

/-- Zero-calculus sum-of-squares bound `exp(-x) ≤ 1 - x + 4 * x^2` for every `x ≥ -2`. -/
lemma exp_neg_le_one_sub_add_four_sq {x : ℝ} (hx : -2 ≤ x) :
    Real.exp (-x) ≤ 1 - x + 4 * x ^ 2 := by
  by_cases h0 : 0 ≤ x
  · -- For `x ≥ 0`: `1 + x + x^2 / 2 ≤ exp x` and `(1 + x + x^2 / 2) * (1 - x + x^2) ≥ 1`.
    have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have h := Real.sum_le_exp_of_nonneg h0 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, div_one, zero_add] at h
      push_cast at h; linarith
    have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2) := by
      have hrew : (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2) - 1
          = (x ^ 2 / 2) * ((x + 1 / 2) ^ 2 + 3 / 4) := by ring
      have hnn : 0 ≤ (x ^ 2 / 2) * ((x + 1 / 2) ^ 2 + 3 / 4) := by positivity
      linarith only [hrew, hnn]
    have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
    have h1 : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
      rw [Real.exp_neg, ← one_div]
      exact le_trans (one_div_le_one_div_of_le hpos hexp_ge) ((div_le_iff₀ hpos).mpr (by linarith only [hprod]))
    nlinarith only [h1, sq_nonneg x]
  · -- For `-2 ≤ x < 0`, set `y := -x ∈ (0, 2]`: `exp y ≤ (1 - y/4)^{-4} ≤ 1 + y + 4 y^2`.
    push Not at h0
    set y := -x
    have hy0 : 0 < y := by dsimp only [y]; linarith
    have hy2 : y ≤ 2 := by dsimp only [y]; linarith
    have hq_pos : 0 < 1 - y / 4 := by linarith
    have hstep : Real.exp (y / 4) ≤ 1 / (1 - y / 4) := by
      have h1 : 1 - y / 4 ≤ Real.exp (-(y / 4)) := by linarith [Real.add_one_le_exp (-(y / 4))]
      rw [Real.exp_neg, ← one_div] at h1
      have h2 := one_div_le_one_div_of_le hq_pos h1
      rwa [one_div_one_div] at h2
    have hpow : Real.exp y ≤ 1 / (1 - y / 4) ^ 4 := by
      have h1 : Real.exp y = (Real.exp (y / 4)) ^ (4 : ℕ) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [h1]
      have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
      rwa [div_pow, one_pow] at h2
    have hpoly : 1 ≤ (1 + y + 4 * y ^ 2) * (1 - y / 4) ^ 4 := by
      have hrew : (1 + y + 4 * y ^ 2) * (1 - y / 4) ^ 4 - 1
          = (y ^ 2 / 256) * (12 + 96 * (2 - y) + 87 * (2 - y) ^ 2 + 31 * (2 - y) ^ 3 + 4 * (2 - y) ^ 4) := by ring
      have h2y : 0 ≤ 2 - y := by linarith only [hy2]
      have hnn : 0 ≤ (y ^ 2 / 256) * (12 + 96 * (2 - y) + 87 * (2 - y) ^ 2 + 31 * (2 - y) ^ 3 + 4 * (2 - y) ^ 4) := by positivity
      linarith only [hrew, hnn]
    have h2 : 1 / (1 - y / 4) ^ 4 ≤ 1 + y + 4 * y ^ 2 := by
      rw [div_le_iff₀ (pow_pos hq_pos 4)]; linarith only [hpoly]
    have hfin := le_trans hpow h2
    have hrew : 1 - x + 4 * x ^ 2 = 1 + y + 4 * y ^ 2 := by dsimp only [y]; ring
    rw [hrew]; exact hfin

/-- Exact identity `(a + 1) * a.choose m = (a + 1 - m) * (a + 1).choose m` for `m ≤ a`. -/
lemma succ_mul_choose_eq_sub_mul_choose {a m : ℕ} (hm : m ≤ a) :
    (a + 1) * a.choose m = (a + 1 - m) * (a + 1).choose m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hm
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ a + 1 by omega)
  have hfac1 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
  have hfac2 : (a + 1 - m).factorial = (a + 1 - m) * (a - m).factorial := by
    have heq : a + 1 - m = (a - m) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have hmul : ((a + 1) * a.choose m) * (m.factorial * (a - m).factorial)
      = ((a + 1 - m) * (a + 1).choose m) * (m.factorial * (a - m).factorial) := by
    calc ((a + 1) * a.choose m) * (m.factorial * (a - m).factorial)
        = (a + 1) * (a.choose m * m.factorial * (a - m).factorial) := by ring
      _ = (a + 1) * a.factorial := by rw [h1]
      _ = (a + 1).factorial := hfac1.symm
      _ = (a + 1).choose m * m.factorial * (a + 1 - m).factorial := h2.symm
      _ = (a + 1).choose m * m.factorial * ((a + 1 - m) * (a - m).factorial) := by rw [hfac2]
      _ = ((a + 1 - m) * (a + 1).choose m) * (m.factorial * (a - m).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul

/-- Exact one-step pool-increase ratio (`N → N + 1` at fixed `F, m`):
for `F + m < N + 1` (with `F + m ≤ N`),
`C(N + 1 - F, m) / C(N + 1, m) = (1 + m * F / ((N + 1) * (N + 1 - F - m))) * (C(N - F, m) / C(N, m))`. -/
lemma choose_succ_N_div_eq {N F m : ℕ} (hFm : F + m ≤ N) :
    (((N + 1 - F).choose m : ℕ) : ℝ) / (((N + 1).choose m : ℕ) : ℝ)
      = (1 + (m : ℝ) * (F : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 1 - F - m : ℕ) : ℝ)))
        * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
  have h1 : (N + 1 - F) * (N - F).choose m = (N + 1 - F - m) * (N + 1 - F).choose m := by
    have hsub : N - F + 1 = N + 1 - F := by omega
    have h2 := succ_mul_choose_eq_sub_mul_choose (a := N - F) (m := m) (by omega)
    rw [hsub] at h2; exact h2
  have h2 : (N + 1) * N.choose m = (N + 1 - m) * (N + 1).choose m :=
    succ_mul_choose_eq_sub_mul_choose (a := N) (m := m) (by omega)
  have h1R : ((N + 1 - F : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ)
      = ((N + 1 - F - m : ℕ) : ℝ) * (((N + 1 - F).choose m : ℕ) : ℝ) := by exact_mod_cast h1
  have h2R : ((N + 1 : ℕ) : ℝ) * ((N.choose m : ℕ) : ℝ)
      = ((N + 1 - m : ℕ) : ℝ) * (((N + 1).choose m : ℕ) : ℝ) := by exact_mod_cast h2
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hNFm_pos : (0 : ℝ) < ((N + 1 - F - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchN_pos : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchN1_pos : (0 : ℝ) < (((N + 1).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hid : ((N + 1 - F : ℕ) : ℝ) * ((N + 1 - m : ℕ) : ℝ)
      = ((N + 1 : ℕ) : ℝ) * ((N + 1 - F - m : ℕ) : ℝ) + (m : ℝ) * (F : ℝ) := by
    rw [Nat.cast_sub (by omega : F ≤ N + 1), Nat.cast_sub (by omega : m ≤ N + 1),
      Nat.cast_sub (by omega : m ≤ N + 1 - F), Nat.cast_sub (by omega : F ≤ N + 1)]
    ring
  have hfrac : 1 + (m : ℝ) * (F : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 1 - F - m : ℕ) : ℝ))
      = ((N + 1 - F : ℕ) : ℝ) * ((N + 1 - m : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 1 - F - m : ℕ) : ℝ)) := by
    rw [hid]; field_simp [hN1_pos.ne', hNFm_pos.ne']
  rw [hfrac]
  field_simp [hchN1_pos.ne', hN1_pos.ne', hNFm_pos.ne', hchN_pos.ne']
  have ha := congrArg (· * (((N + 1).choose m : ℕ) : ℝ)) h1R
  have hb := congrArg (· * (((N + 1 - F).choose m : ℕ) : ℝ)) h2R
  nlinarith only [ha, hb, h1R, h2R]

/-- Multi-step pool-increase upper bound (`N → N + r` at fixed `F, m`):
for `F + m < N`:
`C(N + r - F, m) / C(N + r, m) ≤ exp(r * m * F / (N * (N - F - m))) * (C(N - F, m) / C(N, m))`. -/
lemma choose_add_N_div_le_exp {N F m r : ℕ} (hFm : F + m < N) :
    (((N + r - F).choose m : ℕ) : ℝ) / (((N + r).choose m : ℕ) : ℝ)
      ≤ Real.exp ((r : ℝ) * ((m : ℝ) * (F : ℝ) / ((N : ℝ) * ((N - F - m : ℕ) : ℝ))))
        * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
  set C : ℝ := (m : ℝ) * (F : ℝ) / ((N : ℝ) * ((N - F - m : ℕ) : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNFm_pos : (0 : ℝ) < ((N - F - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := choose_succ_N_div_eq (N := N + r) (F := F) (m := m) (by omega)
    rw [show N + (r + 1) = (N + r) + 1 by omega, hstep]
    have hfrac_le : (m : ℝ) * (F : ℝ) / (((N + r + 1 : ℕ) : ℝ) * ((N + r + 1 - F - m : ℕ) : ℝ)) ≤ C := by
      dsimp only [C]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul (by exact_mod_cast (show N ≤ N + r + 1 by omega))
        (by exact_mod_cast (show N - F - m ≤ N + r + 1 - F - m by omega))
        hNFm_pos.le (by positivity)
    have hexp_le : 1 + (m : ℝ) * (F : ℝ) / (((N + r + 1 : ℕ) : ℝ) * ((N + r + 1 - F - m : ℕ) : ℝ)) ≤ Real.exp C :=
      le_trans (by linarith only [hfrac_le]) (Real.add_one_le_exp C)
    calc (1 + (m : ℝ) * (F : ℝ) / (((N + r + 1 : ℕ) : ℝ) * ((N + r + 1 - F - m : ℕ) : ℝ)))
          * ((((N + r - F).choose m : ℕ) : ℝ) / (((N + r).choose m : ℕ) : ℝ))
        ≤ Real.exp C * (Real.exp ((r : ℝ) * C) * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))) :=
          mul_le_mul hexp_le ih (by positivity) (Real.exp_pos C).le
      _ = Real.exp (((r + 1 : ℕ) : ℝ) * C) * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Exact combinatorial identity for `equitableMonoPairs (n + 1) k`:
`equitableMonoPairs (n + 1) k = equitableMonoPairs n k + n / k` for all `k ≥ 1`! -/
lemma equitableMonoPairs_succ_n {n k : ℕ} (hk1 : 1 ≤ k) :
    equitableMonoPairs (n + 1) k = equitableMonoPairs n k + n / k := by
  have h1 := equitableMonoPairs_sq_identity (n := n) hk1
  have h2 := equitableMonoPairs_sq_identity (n := n + 1) hk1
  set s0 := n / k
  set r := n % k
  have hdiv : k * s0 + r = n := by have := Nat.div_add_mod n k; omega
  have hr_lt : r < k := Nat.mod_lt n hk1
  by_cases hlast : r + 1 < k
  · have hmod : (n + 1) % k = r + 1 := by
      have : n + 1 = k * s0 + (r + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    rw [hmod] at h2
    have hmul : k * (2 * equitableMonoPairs (n + 1) k) = k * (2 * (equitableMonoPairs n k + s0)) := by
      have ha : (n + 1) ^ 2 = n ^ 2 + 2 * (k * s0 + r) + 1 := by nlinarith only [hdiv]
      have hb : (r + 1) * (k - (r + 1)) + 2 * r + 1 = r * (k - r) + k := by
        zify [show r ≤ k by omega, show r + 1 ≤ k by omega]; ring
      nlinarith only [h1, h2, ha, hb]
    have h2eq : 2 * equitableMonoPairs (n + 1) k = 2 * (equitableMonoPairs n k + s0) :=
      Nat.eq_of_mul_eq_mul_left hk1 hmul
    omega
  · have hr_eq : r + 1 = k := by omega
    have hmod : (n + 1) % k = 0 := by
      have : n + 1 = k * (s0 + 1) := by nlinarith only [hdiv, hr_eq]
      rw [this, Nat.mul_mod_right]
    rw [hmod] at h2
    have hmul : k * (2 * equitableMonoPairs (n + 1) k) = k * (2 * (equitableMonoPairs n k + s0)) := by
      have ha : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      have hn_eq : n + 1 = k * (s0 + 1) := by nlinarith only [hdiv, hr_eq]
      have hb : r * (k - r) = k - 1 := by rw [show r = k - 1 by omega, show k - (k - 1) = 1 by omega, mul_one]
      rw [hb] at h1
      zify [hk1] at h1 h2 hn_eq ⊢
      nlinarith only [h1, h2, ha, hn_eq]
    have h2eq : 2 * equitableMonoPairs (n + 1) k = 2 * (equitableMonoPairs n k + s0) :=
      Nat.eq_of_mul_eq_mul_left hk1 hmul
    omega

/-- Exact combinatorial identity for `(equitableColorings (n + 1) k).card` vs `(equitableColorings n k).card`:
with `s0 := n / k` and `r := n % k`:
- If `r + 1 < k`: `|(equitableColorings (n + 1) k)| * ((r + 1) * (s0 + 1)) = |(equitableColorings n k)| * ((n + 1) * (k - r))`.
- If `r + 1 = k`: `|(equitableColorings (n + 1) k)| = |(equitableColorings n k)|`. -/
lemma card_equitableColorings_succ_n {n k : ℕ} (hk1 : 1 ≤ k) :
    let s0 := n / k
    let r := n % k
    (r + 1 < k → (equitableColorings (n + 1) k).card * ((r + 1) * (s0 + 1))
        = (equitableColorings n k).card * ((n + 1) * (k - r))) ∧
    (r + 1 = k → (equitableColorings (n + 1) k).card = (equitableColorings n k).card) := by
  intro s0 r
  -- Use exact formula `|(equitableColorings m k)| * (m % k)! * (k - m % k)! * ((m/k)!)^(k - m%k) * ((m/k + 1)!)^(m%k) = k! * m!`!
  have hformula : ∀ m : ℕ,
      (equitableColorings m k).card * ((m % k).factorial * (k - m % k).factorial
          * ((m / k).factorial) ^ (k - m % k) * ((m / k + 1).factorial) ^ (m % k))
        = k.factorial * m.factorial := by
    intro m
    set b := m / k
    set rm := m % k
    have hrm_lt : rm < k := Nat.mod_lt m hk1
    have hdiv : k * b + rm = m := by have := Nat.div_add_mod m k; omega
    -- Partition `equitableColorings m k` by the subset `S ⊆ Fin k` of size `rm` of classes of size `b + 1`!
    set subsets := (Finset.univ : Finset (Fin k)).powersetCard rm
    have hpart : equitableColorings m k = subsets.biUnion (fun S =>
        mapsWithProfile (n := m) (fun c : Fin k => if c ∈ S then b + 1 else b)) := by
      ext σ; simp only [Finset.mem_biUnion, subsets, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, mapsWithProfile, equitableColorings, isEquitableProfile, Finset.mem_filter, Finset.mem_univ]
      constructor
      · intro hσ
        set S := (Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = b + 1)
        have hS_iff : ∀ c : Fin k, (colorClassFinset σ c).card = if c ∈ S then b + 1 else b := fun c => by
          by_cases hc : c ∈ S
          · simp only [hc, ↓reduceIte]; exact (Finset.mem_filter.mp hc).2
          · simp only [hc, ↓reduceIte]
            have h1 := hσ c
            have hne : (colorClassFinset σ c).card ≠ b + 1 := fun heq => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq⟩)
            omega
        have hS_card : S.card = rm := by
          have hsum := sum_card_colorClassFinset σ
          have hsum2 : ∑ c : Fin k, (colorClassFinset σ c).card = k * b + S.card := by
            calc ∑ c : Fin k, (colorClassFinset σ c).card
                = ∑ c : Fin k, (b + if c ∈ S then 1 else 0) :=
                  Finset.sum_congr rfl fun c _ => by rw [hS_iff c]; split_ifs <;> omega
              _ = (∑ _c : Fin k, b) + ∑ c : Fin k, (if c ∈ S then 1 else 0) := Finset.sum_add_distrib
              _ = k * b + S.card := by simp
          omega
        exact ⟨S, hS_card, hS_iff⟩
      · rintro ⟨S, _, hS⟩ c; rw [hS c]; split_ifs <;> omega
    have hdisj : Set.PairwiseDisjoint (↑subsets : Set (Finset (Fin k)))
        (fun S => mapsWithProfile (n := m) (fun c : Fin k => if c ∈ S then b + 1 else b)) := by
      intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun σ h1 h2 => hne ?_
      ext c
      have heq1 := (Finset.mem_filter.mp h1).2 c
      have heq2 := (Finset.mem_filter.mp h2).2 c
      dsimp only at heq1 heq2
      by_cases hc1 : c ∈ S₁ <;> by_cases hc2 : c ∈ S₂
      · simp [hc1, hc2]
      · simp only [hc1, ↓reduceIte] at heq1; simp only [hc2, ↓reduceIte] at heq2; omega
      · simp only [hc1, ↓reduceIte] at heq1; simp only [hc2, ↓reduceIte] at heq2; omega
      · simp [hc1, hc2]
    have hcard_eq : (equitableColorings m k).card
        = ∑ S ∈ subsets, (mapsWithProfile (n := m) (fun c : Fin k => if c ∈ S then b + 1 else b)).card := by
      rw [hpart, Finset.card_biUnion hdisj]
    have hterm : ∀ S ∈ subsets,
        (mapsWithProfile (n := m) (fun c : Fin k => if c ∈ S then b + 1 else b)).card
          * ((b.factorial) ^ (k - rm) * ((b + 1).factorial) ^ rm) = m.factorial := by
      intro S hS
      have hScard : S.card = rm := (Finset.mem_powersetCard.mp hS).2
      have hsum_α : ∑ c : Fin k, (if c ∈ S then b + 1 else b) = m := by
        have h1 : ∑ c : Fin k, (if c ∈ S then b + 1 else b)
            = (∑ _c : Fin k, b) + ∑ c : Fin k, (if c ∈ S then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by split_ifs <;> omega
        rw [h1]; simp [hScard]; omega
      have hprod_fac : ∏ c : Fin k, (if c ∈ S then b + 1 else b).factorial
          = (b.factorial) ^ (k - rm) * ((b + 1).factorial) ^ rm := by
        have hsplit : ∏ c : Fin k, (if c ∈ S then b + 1 else b).factorial
            = (∏ c ∈ (Finset.univ : Finset (Fin k)).filter (· ∈ S), (if c ∈ S then b + 1 else b).factorial)
              * (∏ c ∈ (Finset.univ : Finset (Fin k)).filter (· ∉ S), (if c ∈ S then b + 1 else b).factorial) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S) _).symm
        rw [hsplit, mul_comm]
        have h1 : ∏ c ∈ (Finset.univ : Finset (Fin k)).filter (· ∈ S), (if c ∈ S then b + 1 else b).factorial
            = ((b + 1).factorial) ^ rm := by
          trans ∏ _c ∈ S, (b + 1).factorial
          · refine Finset.prod_congr (by ext c; simp) fun c hc => ?_
            simp only [hc, ↓reduceIte]
          · rw [Finset.prod_const, hScard]
        have h2 : ∏ c ∈ (Finset.univ : Finset (Fin k)).filter (· ∉ S), (if c ∈ S then b + 1 else b).factorial
            = (b.factorial) ^ (k - rm) := by
          trans ∏ _c ∈ (Finset.univ : Finset (Fin k)) \ S, b.factorial
          · refine Finset.prod_congr (by ext c; simp) fun c hc => ?_
            have hnot : c ∉ S := (Finset.mem_sdiff.mp hc).2
            simp only [hnot, ↓reduceIte]
          · rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
        rw [h1, h2]
      have hmp := card_maps_with_profile_mul_prod_factorial (fun c : Fin k => if c ∈ S then b + 1 else b) hsum_α
      rwa [hprod_fac] at hmp
    have hmul_sum : (equitableColorings m k).card * ((b.factorial) ^ (k - rm) * ((b + 1).factorial) ^ rm)
        = (k.choose rm) * m.factorial := by
      rw [hcard_eq, Finset.sum_mul]
      calc ∑ S ∈ subsets, (mapsWithProfile (n := m) (fun c : Fin k => if c ∈ S then b + 1 else b)).card
              * ((b.factorial) ^ (k - rm) * ((b + 1).factorial) ^ rm)
          = ∑ _S ∈ subsets, m.factorial := Finset.sum_congr rfl hterm
        _ = subsets.card * m.factorial := by rw [Finset.sum_const, smul_eq_mul]
        _ = (k.choose rm) * m.factorial := by
            dsimp only [subsets]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hch := Nat.choose_mul_factorial_mul_factorial hrm_lt.le
    calc (equitableColorings m k).card * (rm.factorial * (k - rm).factorial
            * (b.factorial) ^ (k - rm) * ((b + 1).factorial) ^ rm)
        = (rm.factorial * (k - rm).factorial)
          * ((equitableColorings m k).card * ((b.factorial) ^ (k - rm) * ((b + 1).factorial) ^ rm)) := by ring
      _ = (rm.factorial * (k - rm).factorial) * ((k.choose rm) * m.factorial) := by rw [hmul_sum]
      _ = (k.choose rm * rm.factorial * (k - rm).factorial) * m.factorial := by ring
      _ = k.factorial * m.factorial := by rw [hch]
  have hf_n := hformula n
  have hf_n1 := hformula (n + 1)
  have hdiv : k * s0 + r = n := by have := Nat.div_add_mod n k; omega
  have hr_lt : r < k := Nat.mod_lt n hk1
  constructor
  · intro hlt
    have hdiv1 : (n + 1) / k = s0 := by
      have : n + 1 = k * s0 + (r + 1) := by omega
      rw [this, Nat.mul_add_div hk1, Nat.div_eq_of_lt hlt, add_zero]
    have hmod1 : (n + 1) % k = r + 1 := by
      have : n + 1 = k * s0 + (r + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv1, hmod1] at hf_n1
    -- Express both sides in terms of common denominator `r! * (k - r - 1)! * (s0!)^{k - r - 1} * ((s0 + 1)!)^r`:
    set D := r.factorial * (k - r - 1).factorial * (s0.factorial) ^ (k - r - 1) * ((s0 + 1).factorial) ^ r
    have hD_pos : 0 < D := by positivity
    have hfac_n : r.factorial * (k - r).factorial * (s0.factorial) ^ (k - r) * ((s0 + 1).factorial) ^ r
        = D * ((k - r) * s0.factorial) := by
      have hkr : k - r = (k - r - 1) + 1 := by omega
      rw [hkr, Nat.factorial_succ, pow_succ]
      dsimp only [D]; rw [← hkr]; ring
    have hfac_n1 : (r + 1).factorial * (k - (r + 1)).factorial * (s0.factorial) ^ (k - (r + 1)) * ((s0 + 1).factorial) ^ (r + 1)
        = D * ((r + 1) * (s0 + 1) * s0.factorial) := by
      rw [show k - (r + 1) = k - r - 1 by omega]
      dsimp only [D]
      rw [Nat.factorial_succ r, pow_succ ((s0 + 1).factorial) r, Nat.factorial_succ s0]
      ring
    rw [hfac_n] at hf_n
    rw [hfac_n1, Nat.factorial_succ n] at hf_n1
    have hmul : (D * s0.factorial) * ((equitableColorings (n + 1) k).card * ((r + 1) * (s0 + 1)))
        = (D * s0.factorial) * ((equitableColorings n k).card * ((n + 1) * (k - r))) := by
      calc (D * s0.factorial) * ((equitableColorings (n + 1) k).card * ((r + 1) * (s0 + 1)))
          = (equitableColorings (n + 1) k).card * (D * ((r + 1) * (s0 + 1) * s0.factorial)) := by ring
        _ = k.factorial * ((n + 1) * n.factorial) := hf_n1
        _ = (n + 1) * (k.factorial * n.factorial) := by ring
        _ = (n + 1) * ((equitableColorings n k).card * (D * ((k - r) * s0.factorial))) := by rw [← hf_n]
        _ = (D * s0.factorial) * ((equitableColorings n k).card * ((n + 1) * (k - r))) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hD_pos (Nat.factorial_pos s0)) hmul
  · intro heq
    have hn1_eq : n + 1 = k * (s0 + 1) := by nlinarith only [hdiv, heq]
    have hdiv1 : (n + 1) / k = s0 + 1 := by
      rw [hn1_eq, Nat.mul_div_cancel_left _ hk1]
    have hmod1 : (n + 1) % k = 0 := by
      rw [hn1_eq, Nat.mul_mod_right]
    rw [hdiv1, hmod1] at hf_n1
    have hkr1 : k - r = 1 := by omega
    have hfac_n : r.factorial * (k - r).factorial * (s0.factorial) ^ (k - r) * ((s0 + 1).factorial) ^ r
        = r.factorial * s0.factorial * ((s0 + 1).factorial) ^ r := by
      rw [hkr1, Nat.factorial_one, pow_one, mul_one]
    have hfac_n1 : (0 : ℕ).factorial * (k - 0).factorial * ((s0 + 1).factorial) ^ (k - 0) * ((s0 + 1 + 1).factorial) ^ 0
        = (k * (s0 + 1)) * (r.factorial * s0.factorial * ((s0 + 1).factorial) ^ r) := by
      rw [Nat.sub_zero, Nat.factorial_zero, pow_zero, one_mul, mul_one,
        show k = r + 1 by omega, Nat.factorial_succ r, pow_succ ((s0 + 1).factorial) r,
        Nat.factorial_succ s0]
      ring
    rw [hfac_n] at hf_n
    rw [hfac_n1] at hf_n1
    conv_rhs at hf_n1 => rw [Nat.factorial_succ n, hn1_eq]
    set D := r.factorial * s0.factorial * ((s0 + 1).factorial) ^ r
    have hD_pos : 0 < D := by positivity
    have hmul : (k * (s0 + 1) * D) * (equitableColorings (n + 1) k).card
        = (k * (s0 + 1) * D) * (equitableColorings n k).card := by
      calc (k * (s0 + 1) * D) * (equitableColorings (n + 1) k).card
          = (equitableColorings (n + 1) k).card * (k * (s0 + 1) * D) := by ring
        _ = k.factorial * (k * (s0 + 1) * n.factorial) := hf_n1
        _ = (k * (s0 + 1)) * (k.factorial * n.factorial) := by ring
        _ = (k * (s0 + 1)) * ((equitableColorings n k).card * D) := by rw [← hf_n]
        _ = (k * (s0 + 1) * D) * (equitableColorings n k).card := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hk1 (Nat.succ_pos s0)) hD_pos) hmul

/-! ### Part 2: Edge-Window Shift & `G(n, p)` One-Point Concentration Reduction -/

/-- Explicit density-1 set `S ⊆ ℕ` for one-point concentration of `χ(G(n, p(n)))` (Theorem 1.1(c)). -/
def goodSetGnpChi (p ω : ℕ → ℝ) : Set ℕ :=
  {n | 2 * ((n : ℝ) / (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ))
    ≤ Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)))}

/-- Explicit density-1 set `S_eq ⊆ ℕ` for one-point concentration of `χ_eq(G(n, p(n)))` (Theorem 1.4(b)). -/
def goodSetGnpEq (p ω : ℕ → ℝ) : Set ℕ :=
  {n | 2 * ((n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ))
    ≤ Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)))}

/-- Uniform window-shift bound for `Z_all_gnm` and `Z_eq_gnm`:
if `m₁ ≤ m₂` lie in the typical edge window around `p n * C(n, 2)` with `ω n * √(p n) ≤ 1 / 100`,
then incrementing edges from `m₁` to `m₂` drops `log Z_all_gnm n · k` and `log Z_eq_gnm n · k`
by at most `(1 / 4) * (n / k)`! -/
lemma log_Z_window_shift_le {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n m₁ m₂ k : ℕ} {p_val ω_val : ℝ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hm1_1 : 1 ≤ m₁) (hm12 : m₁ ≤ m₂) (hm2_lt : m₂ < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpm1_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m₁ : ℝ) / (n.choose 2 : ℝ))
    (hpm1_hi : (m₁ : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hpm2_hi : (m₂ : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hqs_close : |(-Real.log (1 - (m₁ : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hp_pos : 0 < p_val) (hω_nn : 0 ≤ ω_val) (hωp : ω_val * Real.sqrt p_val ≤ 1 / 100)
    (hdiff : ((m₂ - m₁ : ℕ) : ℝ) ≤ 4 * ω_val * Real.sqrt (p_val * (n.choose 2 : ℝ)) + 2)
    (hZall_pos : 0 < Z_all_gnm n m₁ k) (hZeq_pos : 0 < Z_eq_gnm n m₁ k) :
    Real.log (Z_all_gnm n m₁ k) - (1 / 4 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ Real.log (Z_all_gnm n m₂ k) ∧
    Real.log (Z_eq_gnm n m₁ k) - (1 / 4 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ Real.log (Z_eq_gnm n m₂ k) := by
  set N := n.choose 2
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set q₁ : ℝ := -Real.log (1 - (m₁ : ℝ) / (N : ℝ))
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hn_pos]
  have hp1_sm : (m₁ : ℝ) / (N : ℝ) ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpm1_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hq1_pos : 0 < q₁ := by
    dsimp only [q₁]
    have hp1 : (m₁ : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast (lt_of_le_of_lt hm12 hm2_lt))
    linarith only [log_one_sub_le hp1, div_pos (Nat.cast_pos.mpr hm1_1) hN_pos]
  have hq1_le_3log : q₁ ≤ 3 / Real.log (n : ℝ) := by
    have hp_nn : 0 ≤ (m₁ : ℝ) / (N : ℝ) := by positivity
    have hp_half : (m₁ : ℝ) / (N : ℝ) ≤ 1 / 2 :=
      le_trans hp1_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
    have hq := le_log_one_sub_quad hp_nn hp_half
    have hp2 : ((m₁ : ℝ) / (N : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
      have h1 : ((m₁ : ℝ) / (N : ℝ)) ^ 2 ≤ (2 / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hp_nn hp1_sm 2
      have h2 : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
      exact le_trans h1 h2
    dsimp only [q₁]; linarith only [hq, hp1_sm, hp2, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
  have hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
    have hqs_le : q₁ * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12]
    have hq1_ge_p : (m₁ : ℝ) / (N : ℝ) ≤ q₁ := by
      dsimp only [q₁]
      have hm1_lt' : (m₁ : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt hm12 hm2_lt)
      linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr hm1_lt')]
    have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hpm1_lo hq1_ge_p) hs_pos.le) hqs_le
    have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (k : ℝ)) * (k : ℝ)
        = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by field_simp [hk_pos.ne']
    rw [hrew, hsp] at h2
    have h3 : 6 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith only [h2, h3, hlogn_pos]
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at this
  have hs_lo : (1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q₁ * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hq1_le_3log hs_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * s) = 3 * s := by field_simp [hlogn_pos.ne']
    nlinarith only [h2, hrew]
  -- Bound `d := m₂ - m₁ ≤ (1 / 20) * n`:
  set d := m₂ - m₁
  have hm1_add : m₁ + d = m₂ := Nat.add_sub_cancel' hm12
  have hd_le : (d : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
    have hsqN : Real.sqrt (p_val * (N : ℝ)) ≤ Real.sqrt p_val * (n : ℝ) := by
      rw [Real.sqrt_mul hp_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_iff]; exact ⟨hn_pos.le, by linarith only [hN_le, sq_nonneg (n : ℝ)]⟩
    have h1 : 4 * ω_val * Real.sqrt (p_val * (N : ℝ)) ≤ (4 / 100 : ℝ) * (n : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hsqN (show 0 ≤ 4 * ω_val by linarith only [hω_nn])
      have hb := mul_le_mul_of_nonneg_right hωp hn_pos.le
      linarith only [ha, hb, show 4 * ω_val * (Real.sqrt p_val * (n : ℝ)) = 4 * (ω_val * Real.sqrt p_val * (n : ℝ)) by ring]
    have h2 : (2 : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hnR]
    linarith only [hdiff, h1, h2]
  -- Common upper bound `F_max := ⌈n * s / 2 + k / q₁⌉₊` works for BOTH `tameColorings` and `equitableColorings`!
  set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q₁)
  set L2_cap : ℝ := 2 * (k : ℝ) / q₁
  set T := tameColorings n k t_cap L2_cap
  set F_max : ℕ := Nat.ceil ((n : ℝ) * s / 2 + (k : ℝ) / q₁)
  have hkq_le : (k : ℝ) / q₁ ≤ (n : ℝ) * s / Real.log (n : ℝ) := by
    have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q₁ * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 : (k : ℝ) / q₁ = (n : ℝ) * s / (q₁ * s ^ 2) := by dsimp only [s]; field_simp [hq1_pos.ne', hk_pos.ne', hn_pos.ne']
    rw [h1]; refine div_le_div_of_nonneg_left (by positivity) hlogn_pos ?_
    have hsq : q₁ * s ^ 2 = (q₁ * s) * s := by ring
    rw [hsq]; nlinarith only [hqs_ge, hs_lo, hlogn12]
  have hFmax_le : (F_max : ℝ) ≤ (3 / 2 : ℝ) * ((n : ℝ) * s / 2) := by
    have h1 : (F_max : ℝ) < (n : ℝ) * s / 2 + (k : ℝ) / q₁ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (k : ℝ) / q₁ + 1 ≤ (1 / 2 : ℝ) * ((n : ℝ) * s / 2) := by
      have ha : (n : ℝ) * s / Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * ((n : ℝ) * s / 2) := by
        rw [div_le_iff₀ hlogn_pos]
        have hns : 0 < (n : ℝ) * s := mul_pos hn_pos hs_pos
        nlinarith only [hlogn12, hns]
      have hb : (1 : ℝ) ≤ (1 / 4 : ℝ) * ((n : ℝ) * s / 2) := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR, hs_lo, hlogn12]
      linarith only [hkq_le, ha, hb]
    linarith only [h1, h2]
  have hFmax_N8 : (F_max : ℝ) ≤ (N : ℝ) / 8 := by
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) :=
      le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))) hk_lo
    have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
    nlinarith only [hFmax_le, hs_n, hN_ge, hn_pos]
  have hm2_N8 : (m₂ : ℝ) ≤ (N : ℝ) / 8 := by
    have hp8 : (m₂ : ℝ) / (N : ℝ) ≤ 1 / 8 :=
      le_trans hpm2_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
    linarith only [(div_le_iff₀ hN_pos).mp hp8]
  have hFm2 : F_max + (m₁ + d) ≤ N := by
    rw [hm1_add]; exact_mod_cast (show ((F_max + m₂ : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFmax_N8, hm2_N8, hN_pos])
  -- Bound `(1 - F_max / (N - m₂))^d ≥ exp (-3 * d / k) ≥ exp (-(3 / 20) * s)`:
  have hN_m2_ge : (3 / 8 : ℝ) * (n : ℝ) ^ 2 ≤ ((N - m₂ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm2_lt.le]
    have hN_lb : (7 / 16 : ℝ) * (n : ℝ) ^ 2 ≤ (N : ℝ) := by
      rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    linarith only [hN_lb, hm2_N8, hN_le]
  have hfrac_le : (F_max : ℝ) / ((N - m₂ : ℕ) : ℝ) ≤ 2 / (k : ℝ) := by
    have h1 : (F_max : ℝ) / ((N - m₂ : ℕ) : ℝ) ≤ ((3 / 4 : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ))) / ((3 / 8 : ℝ) * (n : ℝ) ^ 2) := by
      have hnum : (F_max : ℝ) ≤ (3 / 4 : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ)) := by
        have hrew : (3 / 2 : ℝ) * ((n : ℝ) * s / 2) = (3 / 4 : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ)) := by dsimp only [s]; ring
        linarith only [hFmax_le, hrew]
      exact div_le_div₀ (by positivity) hnum (by positivity) hN_m2_ge
    refine le_trans h1 (le_of_eq ?_)
    field_simp [hn_pos.ne', hk_pos.ne']; ring
  have hbase_ge : Real.exp (-3 / (k : ℝ)) ≤ 1 - (F_max : ℝ) / ((N - m₂ : ℕ) : ℝ) := by
    set u := 2 / (k : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) :=
      le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))) hk_lo
    have hu_le : u ≤ 1 / 2 := by dsimp only [u]; rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hk1000]
    have hquad := le_log_one_sub_quad hu_nn hu_le
    have hu2 : u ^ 2 ≤ 1 / (k : ℝ) := by
      dsimp only [u]; rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]; nlinarith only [hk1000, hk_pos]
    have hexp_le : Real.exp (-u - u ^ 2) ≤ 1 - u := by
      have := Real.exp_le_exp.mpr hquad; rwa [Real.exp_log (by linarith only [hu_le])] at this
    have harg : -3 / (k : ℝ) ≤ -u - u ^ 2 := by dsimp only [u]; linarith only [hu2, show -3 / (k : ℝ) = -(2 / (k : ℝ)) - 1 / (k : ℝ) by ring]
    exact le_trans (Real.exp_le_exp.mpr harg) (le_trans hexp_le (by linarith only [hfrac_le]))
  have hpow_ge : Real.exp (-(3 / 20 : ℝ) * s) ≤ (1 - (F_max : ℝ) / ((N - m₂ : ℕ) : ℝ)) ^ d := by
    have h1 : Real.exp (-(3 / 20 : ℝ) * s) ≤ Real.exp ((d : ℝ) * (-3 / (k : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hd_le (show 0 ≤ 3 / (k : ℝ) by positivity)
      have hrew1 : (d : ℝ) * (-3 / (k : ℝ)) = -(3 / (k : ℝ) * (d : ℝ)) := by ring
      have hrew2 : 3 / (k : ℝ) * ((1 / 20 : ℝ) * (n : ℝ)) = (3 / 20 : ℝ) * s := by dsimp only [s]; ring
      linarith only [hm, hrew1, hrew2]
    rw [Real.exp_natCast_mul] at h1
    exact le_trans h1 (pow_le_pow_left₀ (Real.exp_pos _).le hbase_ge d)
  have hlog2_le : Real.log 2 ≤ (1 / 10 : ℝ) * s := by
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith only [h1, hs_lo, hlogn12]
  constructor
  · -- Part 1: `Z_all_gnm` via `T := tameColorings n k t_cap L2_cap`!
    have htm := tame_mass_half_of_qs_close hε0 hε2 hn hk1 hkn hm1_1 (lt_of_le_of_lt hm12 hm2_lt)
      hlogn hn001 hpm1_lo hpm1_hi hqs_close
    dsimp only at htm
    have hF_le_T : ∀ σ ∈ T, ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 ≤ F_max := by
      intro σ hσ
      have hL2 := (Finset.mem_filter.mp hσ).2.2
      have h2F : 2 * ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
          = (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2) + (n : ℝ) * (s - 1) := by
        have h1 : 2 * ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
            = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) := by
          have hnat : 2 * (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + n
              = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := by
            have hsum : ∑ c : Fin k, (colorClassFinset σ c).card = n := sum_card_colorClassFinset σ
            calc 2 * (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + n
                = (∑ c : Fin k, 2 * (colorClassFinset σ c).card.choose 2) + ∑ c : Fin k, (colorClassFinset σ c).card := by rw [Finset.mul_sum, hsum]
              _ = ∑ c : Fin k, (2 * (colorClassFinset σ c).card.choose 2 + (colorClassFinset σ c).card) := by rw [← Finset.sum_add_distrib]
              _ = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := Finset.sum_congr rfl fun c _ => by
                    have hch : 2 * (colorClassFinset σ c).card.choose 2 = (colorClassFinset σ c).card * ((colorClassFinset σ c).card - 1) := by
                      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
                    rw [hch]; cases (colorClassFinset σ c).card with | zero => simp | succ m => simp; ring
          have hR : 2 * ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ) + (n : ℝ)
              = ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 := by
            have h' : ((2 * (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + n : ℕ) : ℝ)
                = ((∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at h'; simp_rw [← sq] at h'; simpa only [Nat.cast_sum] using h'
          linarith
        have h2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
            = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) * s := by
          have hsumR : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
          calc ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
              = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2)
                  - 2 * s * (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ)) + (k : ℝ) * s ^ 2 := by
                simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hm : ∑ c : Fin k, 2 * ((colorClassFinset σ c).card : ℝ) * s = 2 * s * ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hm]
            _ = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) * s := by
                rw [hsumR, show (k : ℝ) * s ^ 2 = (n : ℝ) * s by dsimp only [s]; field_simp [hk_pos.ne']]; ring
        linarith
      have hleR : ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * s / 2 + (k : ℝ) / q₁ := by
        have hL2' : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q₁ := hL2
        linarith only [h2F, hL2', hn_pos, show 2 * (k : ℝ) / q₁ = 2 * ((k : ℝ) / q₁) by ring]
      exact_mod_cast le_trans hleR (Nat.le_ceil _)
    have hrev := gnmExp_coloringSubsetCount_add_m_ge (n := n) (k := k) (m := m₁) (d := d) T hF_le_T hFm2
    rw [hm1_add] at hrev
    have hZ2_ge : (1 / 2 : ℝ) * Real.exp (-(3 / 20 : ℝ) * s) * Z_all_gnm n m₁ k ≤ Z_all_gnm n m₂ k := by
      have h1 : gnmExp n m₂ (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ) ≤ Z_all_gnm n m₂ k := by
        rw [Z_all_gnm_eq_div_factorial, gnmExp_coloringSubsetCount, gnmExp_card_coloring]
        exact div_le_div_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) (Nat.cast_nonneg _)
      have h2 : (1 - (F_max : ℝ) / ((N - m₂ : ℕ) : ℝ)) ^ d
            * (gnmExp n m₁ (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ))
          ≤ gnmExp n m₂ (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hrev (Nat.cast_nonneg _)
      have h3 : (1 / 2 : ℝ) * Real.exp (-(3 / 20 : ℝ) * s) * Z_all_gnm n m₁ k
          ≤ (1 - (F_max : ℝ) / ((N - m₂ : ℕ) : ℝ)) ^ d
            * (gnmExp n m₁ (fun G => (coloringSubsetCount T G : ℝ)) / (k.factorial : ℝ)) := by
        rw [show (1 / 2 : ℝ) * Real.exp (-(3 / 20 : ℝ) * s) * Z_all_gnm n m₁ k
            = Real.exp (-(3 / 20 : ℝ) * s) * ((1 / 2 : ℝ) * Z_all_gnm n m₁ k) by ring]
        exact mul_le_mul hpow_ge htm.2.2 (by positivity) (le_trans (Real.exp_pos _).le hpow_ge)
      exact le_trans h3 (le_trans h2 h1)
    have hlog := Real.log_le_log (by positivity) hZ2_ge
    rw [Real.log_mul (by positivity) hZall_pos.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, one_div, Real.log_inv] at hlog
    linarith only [hlog, hlog2_le]
  · -- Part 2: `Z_eq_gnm` via `equitableColorings n k` (even cleaner, no `1 / 2` factor)!
    have hFeq_le_Fmax : equitableMonoPairs n k ≤ F_max := by
      have hsq := equitableMonoPairs_sq_identity (n := n) hk1
      have hr_le : n % k ≤ k := (Nat.mod_lt n hk1).le
      have hrk : (n % k) * (k - n % k) ≤ k * n := by
        calc (n % k) * (k - n % k) ≤ k * k := Nat.mul_le_mul hr_le (Nat.sub_le k _)
          _ ≤ k * n := Nat.mul_le_mul_left k hkn
      have hnat : k * (2 * equitableMonoPairs n k) ≤ n ^ 2 := by linarith only [hsq, hrk]
      have hR : (k : ℝ) * (2 * (equitableMonoPairs n k : ℝ)) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      have hleR : (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * s / 2 + (k : ℝ) / q₁ := by
        have h1 : 2 * (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * s := by
          have h2 : (n : ℝ) ^ 2 = (k : ℝ) * ((n : ℝ) * s) := by dsimp only [s]; field_simp [hk_pos.ne']
          exact le_of_mul_le_mul_left (by linarith only [hR, h2]) hk_pos
        linarith only [h1, show (0 : ℝ) ≤ (k : ℝ) / q₁ by positivity]
      exact_mod_cast le_trans hleR (Nat.le_ceil ((n : ℝ) * s / 2 + (k : ℝ) / q₁))
    have hF_le_eq : ∀ σ ∈ equitableColorings n k, ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 ≤ F_max := by
      intro σ hσ
      have heq := card_monoEdges_of_equitable hk1 hσ
      rw [card_monoEdges σ] at heq; omega
    have hrev := gnmExp_coloringSubsetCount_add_m_ge (n := n) (k := k) (m := m₁) (d := d) (equitableColorings n k) hF_le_eq hFm2
    rw [hm1_add] at hrev
    have hZ2_ge : Real.exp (-(3 / 20 : ℝ) * s) * Z_eq_gnm n m₁ k ≤ Z_eq_gnm n m₂ k := by
      rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial]
      have h1 : (1 - (F_max : ℝ) / ((N - m₂ : ℕ) : ℝ)) ^ d
            * (gnmExp n m₁ (fun G => (equitableColoringCount G k : ℝ)) / (k.factorial : ℝ))
          ≤ gnmExp n m₂ (fun G => (equitableColoringCount G k : ℝ)) / (k.factorial : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hrev (Nat.cast_nonneg _)
      exact le_trans (mul_le_mul_of_nonneg_right hpow_ge (by rw [← Z_eq_gnm_eq_div_factorial]; exact hZeq_pos.le)) h1
    have hlog := Real.log_le_log (by positivity) hZ2_ge
    rw [Real.log_mul (Real.exp_pos _).ne' hZeq_pos.ne', Real.log_exp] at hlog
    linarith only [hlog, hs_pos]

set_option maxHeartbeats 800000 in
/-- **MASTER `G(n, p)` ONE-POINT REDUCTION FOR BOTH `χ` AND `χ_eq`:**
For any `p(n) ∈ [n^{-2/3} (log n)^2, (2 - ε) / log n]` and `ω(n) → ∞` with `ω(n) ≤ log n` and
`ω(n) * √(p(n)) → 0`:
1. Along `n ∈ goodSetGnpChi p ω`, `P_{G(n, p(n))}(χ(G) = K(n, p(n))) → 1`;
2. Every sufficiently large `n ∉ goodSetGnpChi p ω` has `k := K(n, p(n))` satisfying
   `-(n / k) ≤ log Z_all_gnm n m0(n) k < 2 * (n / k)`;
3. Along `n ∈ goodSetGnpEq p ω`, `P_{G(n, p(n))}(χ_eq(G) = K_eq(n, p(n))) → 1`;
4. Every sufficiently large `n ∉ goodSetGnpEq p ω` has `k := K_eq(n, p(n))` satisfying
   `-(n / k) ≤ log Z_eq_gnm n m0(n) k < 2 * (n / k)`! -/
theorem gnp_one_point_reduction {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (p n)) atTop (nhds 0)) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ goodSetGnpChi p ω →
      1 - δ ≤ gnpProb n (p n) (fun G => G.chromaticNumber = (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
    (∀ᶠ n : ℕ in atTop, n ∉ goodSetGnpChi p ω →
      let k := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      (-(n : ℝ) / (k : ℝ) ≤ Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) ∧
      Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ)))) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ goodSetGnpEq p ω →
      1 - δ ≤ gnpProb n (p n) (fun G => equitableChromaticNumber G = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
    (∀ᶠ n : ℕ in atTop, n ∉ goodSetGnpEq p ω →
      let k := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      (-(n : ℝ) / (k : ℝ) ≤ Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) ∧
      Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ)))) := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog12]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 12 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog12]))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog12)
    linarith only [hhi, h1]
  -- Common per-`n` window geometry + shift lemma:
  have hcore : ∀ᶠ n : ℕ in atTop,
      let N := n.choose 2
      let m0 := Nat.floor (p n * (N : ℝ))
      let M_lo := M_ceil n (p n) (ω n)
      let K := K_gnm n M_lo (1 / ω n)
      let K_eq := K_eq_gnm n M_lo (1 / ω n)
      M_lo ≤ m0 ∧ m0 < N ∧
      (-(n : ℝ) / (K : ℝ) ≤ Real.log (Z_all_gnm n m0 K)) ∧
      (-(n : ℝ) / (K_eq : ℝ) ≤ Real.log (Z_eq_gnm n m0 K_eq)) ∧
      (n ∈ goodSetGnpChi p ω → ∀ M : ℕ, M ≤ N →
        |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) →
        gnmProb n M (fun G => G.chromaticNumber ≠ (K : ℕ∞)) ≤ 1 / ω n + 3 / Real.log (n : ℝ)) ∧
      (n ∈ goodSetGnpEq p ω → ∀ M : ℕ, M ≤ N →
        |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) →
        gnmProb n M (fun G => equitableChromaticNumber G ≠ (K_eq : ℕ∞)) ≤ 2 / ω n + 3 / Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 10000, hp_lo, hp_hi, hp0, hp1, hlog_big, hn001_ev, hlog2_ev,
      hω_top.eventually_ge_atTop (4 : ℝ), hω_ub,
      hωp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with
      n hn hplo hphi hp_pos hp_lt1 hlog hn001 hlog2r hω4 hωhi hωp
    dsimp only
    set N := n.choose 2
    set m0 := Nat.floor (p n * (N : ℝ))
    set M_lo := M_ceil n (p n) (ω n)
    set K := K_gnm n M_lo (1 / ω n)
    set K_eq := K_eq_gnm n M_lo (1 / ω n)
    have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hn_pos]
    -- Window radius `r := ω n * √(p n (1 - p n) N) ≤ (1 / 1000) * (p n * N)`:
    set r : ℝ := ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))
    have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
    have hr_sm : r + 2 ≤ (1 / 500 : ℝ) * (p n * (N : ℝ)) := by
      have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
        rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
            = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at hm
        exact hm
      have hsqrt_big : 2000 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have hn43 : (10 : ℝ) ^ 12 ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
          have h1 := pow_le_pow_left₀ (by positivity) hn001 2
          conv_rhs at h1 => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num at h1
          exact le_trans (by linarith only [h1] : (10 : ℝ) ^ 12 ≤ (n : ℝ) ^ (1 / 500 : ℝ))
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        nlinarith only [hpN_ge, hn43, sq_pos_of_pos hlogn_pos]
      have hr_le : r ≤ ω n * Real.sqrt (p n * (N : ℝ)) := by
        dsimp only [r]; refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith only [hω4])
        have h1p : 1 - p n ≤ 1 := by linarith only [hp_pos]
        have hpN_pos : 0 < p n * (N : ℝ) := mul_pos hp_pos hN_pos
        nlinarith only [h1p, hpN_pos]
      have h1 : ω n * Real.sqrt (p n * (N : ℝ)) ≤ (1 / 2000 : ℝ) * (p n * (N : ℝ)) := by
        have ha : ω n ≤ (1 / 2000 : ℝ) * Real.sqrt (p n * (N : ℝ)) := by linarith only [hωhi, hsqrt_big]
        have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (p n * (N : ℝ)))
        rwa [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb
      have h2 : (2 : ℝ) ≤ (1 / 2000 : ℝ) * (p n * (N : ℝ)) := by
        have : (2000 : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by linarith only [hsqrt_big, hlogn12]
        nlinarith [Real.sq_sqrt (show 0 ≤ p n * (N : ℝ) by positivity)]
      linarith only [hr_le, h1, h2]
    have hwin_bounds : ∀ M' : ℕ, M' ≤ N → |(M' : ℝ) - p n * (N : ℝ)| ≤ r + 2 →
        1 ≤ M' ∧ M' < N ∧
        (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M' : ℝ) / (N : ℝ) ∧
        (M' : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
      intro M' hM'le hM'w
      have hloM : (499 / 500 : ℝ) * (p n * (N : ℝ)) ≤ (M' : ℝ) := by linarith only [(abs_le.mp hM'w).1, hr_sm]
      have hM'1 : 1 ≤ M' := by
        have : (1 : ℝ) ≤ (M' : ℝ) := by linarith only [hloM, hr_sm, hr_nn]
        exact_mod_cast this
      have hp_lo' : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M' : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]; nlinarith only [hloM, hplo, hN_pos]
      have hp_hi' : (M' : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
        have hdev : (r + 2) / (N : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ hN_pos hlogn_pos]
          have hr2_le : r + 2 ≤ 2 * Real.log (n : ℝ) * (n : ℝ) := by
            have ha : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (n : ℝ) := by
              rw [Real.sqrt_le_iff]; refine ⟨hn_pos.le, ?_⟩
              have hp1p : p n * (1 - p n) ≤ 1 := by nlinarith only [hp_pos, hp_lt1]
              nlinarith only [hp1p, hN_le, hN_pos]
            have hb := mul_le_mul hωhi ha (Real.sqrt_nonneg _) hlogn_pos.le
            have hc : (2 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) := by nlinarith only [hlogn12, hn_ge1]
            dsimp only [r]; linarith only [hb, hc]
          have hε_lo : (10 : ℝ) ^ 6 / Real.log (n : ℝ) ≤ ε := by
            have hsq : ((10 : ℝ) ^ 6 / Real.log (n : ℝ)) ^ 2 ≤ ε ^ 2 := by
              rw [div_pow, div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
              have ha := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hlogn_ε
              nlinarith only [ha, hlogn12]
            nlinarith only [hsq, hε0, hlogn_pos]
          have hlog3 : 16 * (Real.log (n : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 6 * (n : ℝ) := by
            have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
            have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
              have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_rpow 3
              conv_rhs at h1 => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
              norm_num at h1; exact h1
            have hn3 : (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) := by
              calc (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
                _ = (n : ℝ) := Real.rpow_one _
            nlinarith only [hl3, hn3, hn_pos]
          have hmul := mul_le_mul_of_nonneg_right hε_lo (show 0 ≤ (n : ℝ) ^ 2 / 8 by positivity)
          have h4 : 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ≤ (10 : ℝ) ^ 6 / Real.log (n : ℝ) * ((n : ℝ) ^ 2 / 8) := by
            rw [show (10 : ℝ) ^ 6 / Real.log (n : ℝ) * ((n : ℝ) ^ 2 / 8) = ((10 : ℝ) ^ 6 * (n : ℝ)) * (n : ℝ) / (8 * Real.log (n : ℝ)) by ring,
              le_div_iff₀ (by positivity)]
            nlinarith only [hlog3, hn_pos]
          nlinarith only [hr2_le, h4, hmul, hN_ge, hlogn_pos, hε0]
        have hdiff : (M' : ℝ) / (N : ℝ) - p n ≤ (r + 2) / (N : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']
          linarith only [(abs_le.mp hM'w).2]
        linarith only [hdiff, hdev, hphi, show (2 - ε) / Real.log (n : ℝ) + (ε / 2) / Real.log (n : ℝ) = (2 - ε / 2) / Real.log (n : ℝ) by ring]
      have hM'lt : M' < N := by
        have h1 : (M' : ℝ) / (N : ℝ) < 1 := by
          have h2 : (2 - ε / 2) / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 12 :=
            le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn12)
          linarith only [hp_hi', h2]
        exact_mod_cast (div_lt_one hN_pos).mp h1
      exact ⟨hM'1, hM'lt, hp_lo', hp_hi'⟩
    have hMlo_le_m0 : M_lo ≤ m0 := by
      have hge0 : 0 ≤ p n * (N : ℝ) - r := by linarith only [hr_sm, hr_nn]
      have h1 : (M_lo : ℝ) < p n * (N : ℝ) - r + 1 := by
        dsimp only [M_lo, M_ceil]; rw [max_eq_right hge0]; exact Nat.ceil_lt_add_one hge0
      have h2 : p n * (N : ℝ) - 1 < (m0 : ℝ) := Nat.sub_one_lt_floor _
      have hr2 : 2 ≤ r := by
        have hpN1 : 4 ≤ p n * (1 - p n) * (N : ℝ) := by
          have h1p : (1 / 2 : ℝ) ≤ 1 - p n := by
            have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
            have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            linarith only [hphi, h1, h2]
          nlinarith only [hr_sm, hr_nn, h1p]
        have hsq2 : 2 ≤ Real.sqrt (p n * (1 - p n) * (N : ℝ)) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact hpN1
        dsimp only [r]; nlinarith only [hω4, hsq2]
      exact_mod_cast (show (M_lo : ℝ) ≤ (m0 : ℝ) by linarith only [h1, h2, hr2])
    have hm0_le_N : m0 ≤ N := by
      have : (m0 : ℝ) ≤ (N : ℝ) := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_lt1, hN_pos])
      exact_mod_cast this
    have hm0_win : |(m0 : ℝ) - p n * (N : ℝ)| ≤ r + 2 := by
      rw [abs_le]; constructor
      · linarith only [Nat.sub_one_lt_floor (p n * (N : ℝ)), hr_nn]
      · linarith only [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity), hr_nn]
    have hMlo_win : |(M_lo : ℝ) - p n * (N : ℝ)| ≤ r + 2 := by
      have hge0 : 0 ≤ p n * (N : ℝ) - r := by linarith only [hr_sm, hr_nn]
      dsimp only [M_lo, M_ceil]; rw [max_eq_right hge0]
      rw [abs_le]; constructor
      · linarith only [Nat.le_ceil (p n * (N : ℝ) - r)]
      · linarith only [Nat.ceil_lt_add_one hge0, hr_nn]
    obtain ⟨hMlo1, hMlo_lt, hpMlo_lo, hpMlo_hi⟩ := hwin_bounds M_lo (le_trans hMlo_le_m0 hm0_le_N) hMlo_win
    obtain ⟨hm01, hm0_lt, hpm0_lo, hpm0_hi⟩ := hwin_bounds m0 hm0_le_N hm0_win
    have hη_lo : 1 / Real.log (n : ℝ) ≤ 1 / ω n := one_div_le_one_div_of_le (by linarith only [hω4]) hωhi
    have hη_hi : 1 / ω n ≤ 1 := (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4])
    have hloc_lo := threshold_qs_sharp_location hn hMlo1 hMlo_lt hlogn12 hn001 hpMlo_lo
      (le_trans hpMlo_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)) hη_lo hη_hi
    dsimp only at hloc_lo
    obtain ⟨hK_lo, hK94, hK_le_Keq, hKeqn, hs_eq_lo, hK_qs, hKeq_qs⟩ := hloc_lo
    have hK1 : 1 ≤ K := by omega
    have hKn : K ≤ n := le_trans hK_le_Keq hKeqn
    have hKeq1 : 1 ≤ K_eq := by omega
    have hs_lo : (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (K : ℝ) :=
      le_trans hs_eq_lo (div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_le_Keq))
    have hZall_lo_pos : 0 < Z_all_gnm n M_lo K := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ω n)
      (K_gnm_spec (by omega) hMlo_lt.le hη_hi).2.2.1
    have hZeq_lo_pos : 0 < Z_eq_gnm n M_lo K_eq := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ω n)
      (K_eq_gnm_spec (by omega) hMlo_lt.le hη_hi).2.2.1
    have hZeq_K_pos : 0 < Z_eq_gnm n M_lo K := by
      rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hK1]
      have hcard_pos : 0 < (equitableColorings n K).card := by
        let α : Fin K → ℕ := fun c => if (c : ℕ) < n % K then n / K + 1 else n / K
        have hsum : ∑ c : Fin K, α c = n := by
          have h1 : ∑ c : Fin K, α c = (∑ c : Fin K, if (c : ℕ) < n % K then 1 else 0) + ∑ _c : Fin K, (n / K) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by dsimp only [α]; split_ifs <;> omega
          have h2 : ∑ c : Fin K, (if (c : ℕ) < n % K then 1 else 0) = n % K := by
            rw [Finset.sum_boole]
            have h3 : ((Finset.univ : Finset (Fin K)).filter (fun c : Fin K => (c : ℕ) < n % K)).card = n % K := by
              trans (Finset.range (n % K)).card
              · refine Finset.card_bij (fun c _ => (c : ℕ)) (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
                  (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, lt_trans (Finset.mem_range.mp hi) (Nat.mod_lt n hK1)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
              · exact Finset.card_range _
            simpa using h3
          rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; have := Nat.div_add_mod n K; omega
        have hmp := card_maps_with_profile_mul_prod_factorial α hsum
        have hsub : mapsWithProfile (n := n) α ⊆ equitableColorings n K := fun σ hσ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => by rw [(Finset.mem_filter.mp hσ).2 c]; dsimp only [α]; split_ifs <;> omega⟩
        have hmpos : 0 < (mapsWithProfile (n := n) α).card := by
          by_contra h0; push Not at h0
          change (mapsWithProfile (n := n) α).card * ∏ c : Fin K, (α c).factorial = n.factorial at hmp
          rw [Nat.le_zero.mp h0, zero_mul] at hmp; exact (Nat.factorial_pos n).ne' hmp.symm
        exact lt_of_lt_of_le hmpos (Finset.card_le_card hsub)
      have hFM : equitableMonoPairs n K + M_lo ≤ N := by
        have h1 := equitableMonoPairs_le_ns_half (n := n) hK1
        have hk1000 : (1000 : ℝ) ≤ (K : ℝ) :=
          le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))) hK_lo
        have hs_n : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hF8 : (equitableMonoPairs n K : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [h1, hs_n, hnR, hN_ge, hn_pos]
        have hM8 : (M_lo : ℝ) ≤ (N : ℝ) / 8 := by
          have hp8 : (M_lo : ℝ) / (N : ℝ) ≤ 1 / 8 := le_trans hpMlo_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
          linarith only [(div_le_iff₀ hN_pos).mp hp8]
        exact_mod_cast (show ((equitableMonoPairs n K + M_lo : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF8, hM8, hN_pos])
      have h1 : (0 : ℝ) < ((equitableColorings n K).card : ℝ) := Nat.cast_pos.mpr hcard_pos
      have h2 : (0 : ℝ) < (((N - equitableMonoPairs n K).choose M_lo : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h3 : (0 : ℝ) < (N.choose M_lo : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMlo_lt.le)
      have h4 : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
      positivity
    have hZall_Keq_pos : 0 < Z_all_gnm n M_lo K_eq := lt_of_lt_of_le hZeq_lo_pos (Z_eq_gnm_le_Z_all_gnm n M_lo K_eq)
    have hdiff_m0 : ((m0 - M_lo : ℕ) : ℝ) ≤ 4 * ω n * Real.sqrt (p n * (N : ℝ)) + 2 := by
      rw [Nat.cast_sub hMlo_le_m0]
      have hr_le : r ≤ ω n * Real.sqrt (p n * (N : ℝ)) := by
        dsimp only [r]; refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith only [hω4])
        have h1p : 1 - p n ≤ 1 := by linarith only [hp_pos]
        have hpN_pos : 0 < p n * (N : ℝ) := mul_pos hp_pos hN_pos
        nlinarith only [h1p, hpN_pos]
      have hm0_le_pN : (m0 : ℝ) ≤ p n * (N : ℝ) := Nat.floor_le (by positivity)
      have hMlo_ge : p n * (N : ℝ) - r ≤ (M_lo : ℝ) := by
        dsimp only [M_lo, M_ceil]; exact le_trans (le_max_right _ _) (Nat.le_ceil _)
      linarith only [hm0_le_pN, hMlo_ge, hr_le, hr_nn]
    have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 100 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    have hshift_K := log_Z_window_shift_le hε0 hε2 hn hK1 hKn hMlo1 hMlo_le_m0 hm0_lt hlog hn001
      hpMlo_lo hpMlo_hi hpm0_hi (le_trans hK_qs h200) hp_pos (by linarith only [hω4]) hωp hdiff_m0 hZall_lo_pos hZeq_K_pos
    have hshift_Keq := log_Z_window_shift_le hε0 hε2 hn hKeq1 hKeqn hMlo1 hMlo_le_m0 hm0_lt hlog hn001
      hpMlo_lo hpMlo_hi hpm0_hi (le_trans hKeq_qs h200) hp_pos (by linarith only [hω4]) hωp hdiff_m0 hZall_Keq_pos hZeq_lo_pos
    have hlogω_le : Real.log (ω n) ≤ (1 / 4 : ℝ) * ((n : ℝ) / (K_eq : ℝ)) := by
      have h1 : Real.log (ω n) ≤ Real.log (n : ℝ) := le_trans (Real.log_le_self (by linarith only [hω4])) hωhi
      nlinarith only [h1, hs_eq_lo, hlogn12]
    have hlogω_le_K : Real.log (ω n) ≤ (1 / 4 : ℝ) * ((n : ℝ) / (K : ℝ)) :=
      le_trans hlogω_le (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_le_Keq)) (by norm_num))
    have hlog_Zall_lo : -Real.log (ω n) ≤ Real.log (Z_all_gnm n M_lo K) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / ω n) (K_gnm_spec (by omega) hMlo_lt.le hη_hi).2.2.1
      conv_lhs at h1 => rw [one_div, Real.log_inv]
      exact h1
    have hlog_Zeq_lo : -Real.log (ω n) ≤ Real.log (Z_eq_gnm n M_lo K_eq) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / ω n) (K_eq_gnm_spec (by omega) hMlo_lt.le hη_hi).2.2.1
      conv_lhs at h1 => rw [one_div, Real.log_inv]
      exact h1
    have hlb_K : -(n : ℝ) / (K : ℝ) ≤ Real.log (Z_all_gnm n m0 K) := by
      have hpos : 0 < (n : ℝ) / (K : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr hK1)
      linarith only [hshift_K.1, hlog_Zall_lo, hlogω_le_K, hpos, show -(n : ℝ) / (K : ℝ) = -((n : ℝ) / (K : ℝ)) by ring]
    have hlb_Keq : -(n : ℝ) / (K_eq : ℝ) ≤ Real.log (Z_eq_gnm n m0 K_eq) := by
      have hpos : 0 < (n : ℝ) / (K_eq : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr hKeq1)
      linarith only [hshift_Keq.2, hlog_Zeq_lo, hlogω_le, hpos, show -(n : ℝ) / (K_eq : ℝ) = -((n : ℝ) / (K_eq : ℝ)) by ring]
    have hsqrt_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by positivity) hlogn_pos.le]; norm_num; linarith only [hlogn12]
    have h2sqrt : 2 / Real.sqrt (Real.log (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith only [hsqrt_ge]) (by norm_num)]; linarith only [hsqrt_ge]
    refine ⟨hMlo_le_m0, hm0_lt, hlb_K, hlb_Keq, ?_, ?_⟩
    · -- Good `n` for `χ`: every `M` in the window satisfies `K_gnm n M (1 / ω n) = K` and `log Z_all ≥ (1 + 2/√log n) s`!
      intro hgood M hM_le hM_win
      have hgood' : 2 * ((n : ℝ) / (K : ℝ)) ≤ Real.log (Z_all_gnm n m0 K) := hgood
      have hMlo_M : M_lo ≤ M := by
        dsimp only [M_lo, M_ceil]; exact Nat.ceil_le.mpr (max_le (Nat.cast_nonneg M) (by linarith only [(abs_le.mp hM_win).1]))
      obtain ⟨hM1, hM_lt, hpM_lo, hpM_hi⟩ := hwin_bounds M hM_le (by linarith only [hM_win])
      have hlog_M_ge : (7 / 4 : ℝ) * ((n : ℝ) / (K : ℝ)) ≤ Real.log (Z_all_gnm n M K) := by
        by_cases hle : M ≤ m0
        · have hanti := Z_all_gnm_antitone_m (n := n) (k := K) hle hm0_lt.le
          have hZm0_pos : 0 < Z_all_gnm n m0 K := by
            by_contra hnp; push Not at hnp
            have h0 : Z_all_gnm n m0 K = 0 := le_antisymm hnp (by rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]; exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
            rw [h0, Real.log_zero] at hgood'
            have : 0 < 2 * ((n : ℝ) / (K : ℝ)) := by positivity
            linarith only [hgood', this]
          have hlog_mono := Real.log_le_log hZm0_pos hanti
          have hs_pos : 0 < (n : ℝ) / (K : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr hK1)
          linarith only [hgood', hlog_mono, hs_pos]
        · push Not at hle
          have hdiff_M : ((M - m0 : ℕ) : ℝ) ≤ 4 * ω n * Real.sqrt (p n * (N : ℝ)) + 2 := by
            rw [Nat.cast_sub hle.le]
            have hr_le : r ≤ ω n * Real.sqrt (p n * (N : ℝ)) := by
              dsimp only [r]; refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith only [hω4])
              have h1p : 1 - p n ≤ 1 := by linarith only [hp_pos]
              have hpN_pos : 0 < p n * (N : ℝ) := mul_pos hp_pos hN_pos
              nlinarith only [h1p, hpN_pos]
            have hm0_ge : p n * (N : ℝ) - 1 < (m0 : ℝ) := Nat.sub_one_lt_floor _
            linarith only [(abs_le.mp hM_win).2, hm0_ge, hr_le, hr_nn]
          have hZm0_pos : 0 < Z_all_gnm n m0 K := by
            by_contra hnp; push Not at hnp
            have h0 : Z_all_gnm n m0 K = 0 := le_antisymm hnp (by rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]; exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
            rw [h0, Real.log_zero] at hgood'
            have : 0 < 2 * ((n : ℝ) / (K : ℝ)) := by positivity
            linarith only [hgood', this]
          have hZeq_m0_pos : 0 < Z_eq_gnm n m0 K := by
            have := hshift_K.2
            by_contra hnp; push Not at hnp
            have h0 : Z_eq_gnm n m0 K = 0 := le_antisymm hnp (Z_eq_gnm_nonneg n m0 K)
            -- Better: `Z_eq_gnm n m0 K > 0` directly because `equitableMonoPairs n K + m0 ≤ N`!
            have hFM : equitableMonoPairs n K + m0 ≤ N := by
              have h1 := equitableMonoPairs_le_ns_half (n := n) hK1
              have hk1000 : (1000 : ℝ) ≤ (K : ℝ) :=
                le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))) hK_lo
              have hs_n : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              have hF8 : (equitableMonoPairs n K : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [h1, hs_n, hnR, hN_ge, hn_pos]
              have hm8 : (m0 : ℝ) ≤ (N : ℝ) / 8 := by
                have hp8 : (m0 : ℝ) / (N : ℝ) ≤ 1 / 8 := le_trans hpm0_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
                linarith only [(div_le_iff₀ hN_pos).mp hp8]
              exact_mod_cast (show ((equitableMonoPairs n K + m0 : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF8, hm8, hN_pos])
            rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hK1] at h0
            have hcard_pos : 0 < (equitableColorings n K).card := by
              rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hK1] at hZeq_K_pos
              by_contra hc0; push Not at hc0; rw [Nat.le_zero.mp hc0] at hZeq_K_pos; simp at hZeq_K_pos
            have hpos_rhs : 0 < ((equitableColorings n K).card : ℝ) * (((N - equitableMonoPairs n K).choose m0 : ℕ) : ℝ) / (N.choose m0 : ℝ) / (K.factorial : ℝ) := by
              have h1 : (0 : ℝ) < ((equitableColorings n K).card : ℝ) := Nat.cast_pos.mpr hcard_pos
              have h2 : (0 : ℝ) < (((N - equitableMonoPairs n K).choose m0 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              have h3 : (0 : ℝ) < (N.choose m0 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm0_lt.le)
              have h4 : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
              positivity
            linarith only [h0, hpos_rhs]
          -- Also `|q_{m0} * (n / K) - 2 * log K| ≤ 1 / 100` because `|q_{m0} - q_{M_lo}| * (n / K) ≤ 1 / 200`:
          have hqs_m0 : |(-Real.log (1 - (m0 : ℝ) / (N : ℝ))) * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ 1 / 100 := by
            have hq_diff : (-Real.log (1 - (m0 : ℝ) / (N : ℝ))) - (-Real.log (1 - (M_lo : ℝ) / (N : ℝ)))
                ≤ 2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ)) := by
              have hpm0_sm : (m0 : ℝ) / (N : ℝ) ≤ 1 / 2 :=
                le_trans hpm0_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
              have h1 : 1 / 2 ≤ 1 - (m0 : ℝ) / (N : ℝ) := by linarith only [hpm0_sm]
              have hlog_eq : -Real.log (1 - (m0 : ℝ) / (N : ℝ)) - (-Real.log (1 - (M_lo : ℝ) / (N : ℝ)))
                  = Real.log ((1 - (M_lo : ℝ) / (N : ℝ)) / (1 - (m0 : ℝ) / (N : ℝ))) := by
                have hle_p : (M_lo : ℝ) / (N : ℝ) ≤ (m0 : ℝ) / (N : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hMlo_le_m0) hN_pos.le
                rw [Real.log_div (by linarith only [h1, hle_p]) (by linarith only [h1])]; ring
              rw [hlog_eq]
              have hnum : 1 - (M_lo : ℝ) / (N : ℝ) = (1 - (m0 : ℝ) / (N : ℝ)) + ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) := by
                rw [Nat.cast_sub hMlo_le_m0]; ring
              rw [hnum, add_div, div_self (by linarith only [h1])]
              have hle_l := Real.log_le_sub_one_of_pos (show 0 < 1 + ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) / (1 - (m0 : ℝ) / (N : ℝ)) by positivity)
              have hfr : ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) / (1 - (m0 : ℝ) / (N : ℝ)) ≤ 2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ)) := by
                rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1, show (0 : ℝ) ≤ ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) by positivity]
              linarith only [hle_l, hfr]
            have hq_ge : (-Real.log (1 - (M_lo : ℝ) / (N : ℝ))) ≤ (-Real.log (1 - (m0 : ℝ) / (N : ℝ))) := by
              have hpm0_1 : (m0 : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hm0_lt)
              have hle_p : (M_lo : ℝ) / (N : ℝ) ≤ (m0 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hMlo_le_m0) hN_pos.le
              linarith [Real.log_le_log (by linarith only [hpm0_1]) (by linarith only [hle_p] : 1 - (m0 : ℝ) / (N : ℝ) ≤ 1 - (M_lo : ℝ) / (N : ℝ))]
            have hdiff_s : (2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ))) * ((n : ℝ) / (K : ℝ)) ≤ 1 / 200 := by
              have h1 : ((m0 - M_lo : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
                have hsqN : Real.sqrt (p n * (N : ℝ)) ≤ Real.sqrt (p n) * (n : ℝ) := by
                  rw [Real.sqrt_mul hp_pos.le]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                  rw [Real.sqrt_le_iff]; exact ⟨hn_pos.le, by linarith only [hN_le, sq_nonneg (n : ℝ)]⟩
                have ha := mul_le_mul_of_nonneg_left hsqN (show 0 ≤ 4 * ω n by linarith only [hω4])
                have hb := mul_le_mul_of_nonneg_right hωp hn_pos.le
                have h2 : (2 : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
                  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                  linarith only [hnR]
                linarith only [hdiff_m0, ha, hb, h2, show 4 * ω n * (Real.sqrt (p n) * (n : ℝ)) = 4 * (ω n * Real.sqrt (p n) * (n : ℝ)) by ring]
              have hk1000 : (1000 : ℝ) ≤ (K : ℝ) :=
                le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))) hK_lo
              have h2 : 2 * (((1 / 20 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4)) * ((n : ℝ) / 1000) ≤ 1 / 200 := by
                have heq : 2 * (((1 / 20 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4)) * ((n : ℝ) / 1000) = 1 / 2500 := by
                  field_simp [hn_pos.ne']; ring
                linarith only [heq]
              have h3 : ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) ≤ ((1 / 20 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4) :=
                div_le_div₀ (by positivity) h1 (by positivity) hN_ge
              have h4 : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
              have hm := mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)) h4 (by positivity) (by positivity)
              exact le_trans hm h2
            have hK_qs_abs := abs_le.mp hK_qs
            have h200' : 200 / Real.log (n : ℝ) ≤ 1 / 200 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            have hprod_ge := mul_le_mul_of_nonneg_right hq_ge (show 0 ≤ (n : ℝ) / (K : ℝ) by positivity)
            have hprod_le := mul_le_mul_of_nonneg_right hq_diff (show 0 ≤ (n : ℝ) / (K : ℝ) by positivity)
            rw [abs_le]; constructor <;> linarith only [hK_qs_abs.1, hK_qs_abs.2, h200', hprod_ge, hprod_le, hdiff_s]
          have hsh := (log_Z_window_shift_le hε0 hε2 hn hK1 hKn hm01 hle.le hM_lt hlog hn001
            hpm0_lo hpm0_hi hpM_hi hqs_m0 hp_pos (by linarith only [hω4]) hωp hdiff_M hZm0_pos hZeq_m0_pos).1
          linarith only [hgood', hsh]
      -- Deduce `K_gnm n M (1 / ω n) = K`!
      have hKM_eq : K_gnm n M (1 / ω n) = K := by
        have h1 : K ≤ K_gnm n M (1 / ω n) := K_gnm_monotone_m (by omega) hMlo_M hM_lt.le hη_hi
        have h2 : K_gnm n M (1 / ω n) ≤ K := by
          by_contra hgt; push Not at hgt
          have hlt := (K_gnm_spec (by omega) hM_lt.le hη_hi).2.2.2 K hK1 hgt
          have hZM_pos : 0 < Z_all_gnm n M K := by
            by_contra hnp; push Not at hnp
            have h0 : Z_all_gnm n M K = 0 := le_antisymm hnp (by rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]; exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
            rw [h0, Real.log_zero] at hlog_M_ge
            have : 0 < (7 / 4 : ℝ) * ((n : ℝ) / (K : ℝ)) := by positivity
            linarith only [hlog_M_ge, this]
          have hlog_lt := Real.log_lt_log hZM_pos hlt
          rw [one_div, Real.log_inv] at hlog_lt
          have hlogω_pos : 0 < Real.log (ω n) := Real.log_pos (by linarith only [hω4])
          have : 0 < (7 / 4 : ℝ) * ((n : ℝ) / (K : ℝ)) := by positivity
          linarith only [hlog_M_ge, hlog_lt, hlogω_pos, this]
        omega
      rw [← hKM_eq]
      refine gnm_one_point_chi_of_log_ge hε0 hε2 hn hM1 hM_lt hlog hn001 hlog2 hpM_lo hpM_hi hω4 hωhi ?_
      rw [hKM_eq]
      have hs_pos : 0 < (n : ℝ) / (K : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr hK1)
      nlinarith only [hlog_M_ge, h2sqrt, hs_pos]
    · -- Good `n` for `χ_eq`: identical proof!
      intro hgood M hM_le hM_win
      have hgood' : 2 * ((n : ℝ) / (K_eq : ℝ)) ≤ Real.log (Z_eq_gnm n m0 K_eq) := hgood
      have hMlo_M : M_lo ≤ M := by
        dsimp only [M_lo, M_ceil]; exact Nat.ceil_le.mpr (max_le (Nat.cast_nonneg M) (by linarith only [(abs_le.mp hM_win).1]))
      obtain ⟨hM1, hM_lt, hpM_lo, hpM_hi⟩ := hwin_bounds M hM_le (by linarith only [hM_win])
      have hlog_M_ge : (7 / 4 : ℝ) * ((n : ℝ) / (K_eq : ℝ)) ≤ Real.log (Z_eq_gnm n M K_eq) := by
        by_cases hle : M ≤ m0
        · have hanti := Z_eq_gnm_antitone_m hKeq1 hle hm0_lt.le
          have hZm0_pos : 0 < Z_eq_gnm n m0 K_eq := by
            by_contra hnp; push Not at hnp
            have h0 : Z_eq_gnm n m0 K_eq = 0 := le_antisymm hnp (Z_eq_gnm_nonneg n m0 K_eq)
            rw [h0, Real.log_zero] at hgood'
            have : 0 < 2 * ((n : ℝ) / (K_eq : ℝ)) := by positivity
            linarith only [hgood', this]
          have hlog_mono := Real.log_le_log hZm0_pos hanti
          have hs_pos : 0 < (n : ℝ) / (K_eq : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr hKeq1)
          linarith only [hgood', hlog_mono, hs_pos]
        · push Not at hle
          have hdiff_M : ((M - m0 : ℕ) : ℝ) ≤ 4 * ω n * Real.sqrt (p n * (N : ℝ)) + 2 := by
            rw [Nat.cast_sub hle.le]
            have hr_le : r ≤ ω n * Real.sqrt (p n * (N : ℝ)) := by
              dsimp only [r]; refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith only [hω4])
              have h1p : 1 - p n ≤ 1 := by linarith only [hp_pos]
              have hpN_pos : 0 < p n * (N : ℝ) := mul_pos hp_pos hN_pos
              nlinarith only [h1p, hpN_pos]
            have hm0_ge : p n * (N : ℝ) - 1 < (m0 : ℝ) := Nat.sub_one_lt_floor _
            linarith only [(abs_le.mp hM_win).2, hm0_ge, hr_le, hr_nn]
          have hZeq_m0_pos : 0 < Z_eq_gnm n m0 K_eq := by
            by_contra hnp; push Not at hnp
            have h0 : Z_eq_gnm n m0 K_eq = 0 := le_antisymm hnp (Z_eq_gnm_nonneg n m0 K_eq)
            rw [h0, Real.log_zero] at hgood'
            have : 0 < 2 * ((n : ℝ) / (K_eq : ℝ)) := by positivity
            linarith only [hgood', this]
          have hZall_m0_pos : 0 < Z_all_gnm n m0 K_eq := lt_of_lt_of_le hZeq_m0_pos (Z_eq_gnm_le_Z_all_gnm n m0 K_eq)
          have hqs_m0 : |(-Real.log (1 - (m0 : ℝ) / (N : ℝ))) * ((n : ℝ) / (K_eq : ℝ)) - 2 * Real.log (K_eq : ℝ)| ≤ 1 / 100 := by
            have hq_diff : (-Real.log (1 - (m0 : ℝ) / (N : ℝ))) - (-Real.log (1 - (M_lo : ℝ) / (N : ℝ)))
                ≤ 2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ)) := by
              have hpm0_sm : (m0 : ℝ) / (N : ℝ) ≤ 1 / 2 :=
                le_trans hpm0_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
              have h1 : 1 / 2 ≤ 1 - (m0 : ℝ) / (N : ℝ) := by linarith only [hpm0_sm]
              have hlog_eq : -Real.log (1 - (m0 : ℝ) / (N : ℝ)) - (-Real.log (1 - (M_lo : ℝ) / (N : ℝ)))
                  = Real.log ((1 - (M_lo : ℝ) / (N : ℝ)) / (1 - (m0 : ℝ) / (N : ℝ))) := by
                have hle_p : (M_lo : ℝ) / (N : ℝ) ≤ (m0 : ℝ) / (N : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hMlo_le_m0) hN_pos.le
                rw [Real.log_div (by linarith only [h1, hle_p]) (by linarith only [h1])]; ring
              rw [hlog_eq]
              have hnum : 1 - (M_lo : ℝ) / (N : ℝ) = (1 - (m0 : ℝ) / (N : ℝ)) + ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) := by
                rw [Nat.cast_sub hMlo_le_m0]; ring
              rw [hnum, add_div, div_self (by linarith only [h1])]
              have hle_l := Real.log_le_sub_one_of_pos (show 0 < 1 + ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) / (1 - (m0 : ℝ) / (N : ℝ)) by positivity)
              have hfr : ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) / (1 - (m0 : ℝ) / (N : ℝ)) ≤ 2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ)) := by
                rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1, show (0 : ℝ) ≤ ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) by positivity]
              linarith only [hle_l, hfr]
            have hq_ge : (-Real.log (1 - (M_lo : ℝ) / (N : ℝ))) ≤ (-Real.log (1 - (m0 : ℝ) / (N : ℝ))) := by
              have hpm0_1 : (m0 : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hm0_lt)
              have hle_p : (M_lo : ℝ) / (N : ℝ) ≤ (m0 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hMlo_le_m0) hN_pos.le
              linarith [Real.log_le_log (by linarith only [hpm0_1]) (by linarith only [hle_p] : 1 - (m0 : ℝ) / (N : ℝ) ≤ 1 - (M_lo : ℝ) / (N : ℝ))]
            have hdiff_s : (2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ))) * ((n : ℝ) / (K_eq : ℝ)) ≤ 1 / 200 := by
              have h1 : ((m0 - M_lo : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
                have hsqN : Real.sqrt (p n * (N : ℝ)) ≤ Real.sqrt (p n) * (n : ℝ) := by
                  rw [Real.sqrt_mul hp_pos.le]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                  rw [Real.sqrt_le_iff]; exact ⟨hn_pos.le, by linarith only [hN_le, sq_nonneg (n : ℝ)]⟩
                have ha := mul_le_mul_of_nonneg_left hsqN (show 0 ≤ 4 * ω n by linarith only [hω4])
                have hb := mul_le_mul_of_nonneg_right hωp hn_pos.le
                have h2 : (2 : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
                  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                  linarith only [hnR]
                linarith only [hdiff_m0, ha, hb, h2, show 4 * ω n * (Real.sqrt (p n) * (n : ℝ)) = 4 * (ω n * Real.sqrt (p n) * (n : ℝ)) by ring]
              have hk1000 : (1000 : ℝ) ≤ (K_eq : ℝ) := by
                have hKeq_R : (K : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast hK_le_Keq
                exact le_trans (le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))) hK_lo) hKeq_R
              have h2 : 2 * (((1 / 20 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4)) * ((n : ℝ) / 1000) ≤ 1 / 200 := by
                have heq : 2 * (((1 / 20 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4)) * ((n : ℝ) / 1000) = 1 / 2500 := by
                  field_simp [hn_pos.ne']; ring
                linarith only [heq]
              have h3 : ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) ≤ ((1 / 20 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4) :=
                div_le_div₀ (by positivity) h1 (by positivity) hN_ge
              have h4 : (n : ℝ) / (K_eq : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
              have hm := mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)) h4 (by positivity) (by positivity)
              exact le_trans hm h2
            have hKeq_qs_abs := abs_le.mp hKeq_qs
            have h200' : 200 / Real.log (n : ℝ) ≤ 1 / 200 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            have hprod_ge := mul_le_mul_of_nonneg_right hq_ge (show 0 ≤ (n : ℝ) / (K_eq : ℝ) by positivity)
            have hprod_le := mul_le_mul_of_nonneg_right hq_diff (show 0 ≤ (n : ℝ) / (K_eq : ℝ) by positivity)
            rw [abs_le]; constructor <;> linarith only [hKeq_qs_abs.1, hKeq_qs_abs.2, h200', hprod_ge, hprod_le, hdiff_s]
          have hsh := (log_Z_window_shift_le hε0 hε2 hn hKeq1 hKeqn hm01 hle.le hM_lt hlog hn001
            hpm0_lo hpm0_hi hpM_hi hqs_m0 hp_pos (by linarith only [hω4]) hωp hdiff_M hZall_m0_pos hZeq_m0_pos).2
          linarith only [hgood', hsh]
      have hKM_eq : K_eq_gnm n M (1 / ω n) = K_eq := by
        have h1 : K_eq ≤ K_eq_gnm n M (1 / ω n) := K_eq_gnm_monotone_m (by omega) hMlo_M hM_lt.le hη_hi
        have h2 : K_eq_gnm n M (1 / ω n) ≤ K_eq := by
          by_contra hgt; push Not at hgt
          have hlt := (K_eq_gnm_spec (by omega) hM_lt.le hη_hi).2.2.2 K_eq hKeq1 hgt
          have hZM_pos : 0 < Z_eq_gnm n M K_eq := by
            by_contra hnp; push Not at hnp
            have h0 : Z_eq_gnm n M K_eq = 0 := le_antisymm hnp (Z_eq_gnm_nonneg n M K_eq)
            rw [h0, Real.log_zero] at hlog_M_ge
            have : 0 < (7 / 4 : ℝ) * ((n : ℝ) / (K_eq : ℝ)) := by positivity
            linarith only [hlog_M_ge, this]
          have hlog_lt := Real.log_lt_log hZM_pos hlt
          rw [one_div, Real.log_inv] at hlog_lt
          have hlogω_pos : 0 < Real.log (ω n) := Real.log_pos (by linarith only [hω4])
          have : 0 < (7 / 4 : ℝ) * ((n : ℝ) / (K_eq : ℝ)) := by positivity
          linarith only [hlog_M_ge, hlog_lt, hlogω_pos, this]
        omega
      rw [← hKM_eq]
      refine gnm_one_point_eq_of_log_ge hε0 hε2 hn hM1 hM_lt hlog hn001 hlog2 hpM_lo hpM_hi hω4 hωhi ?_
      rw [hKM_eq]
      have hs_pos : 0 < (n : ℝ) / (K_eq : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr hKeq1)
      nlinarith only [hlog_M_ge, h2sqrt, hs_pos]
  -- Now integrate over the edge window for Parts 1 & 3, and read off Parts 2 & 4 directly from `hcore`!
  have hwin := tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω_top
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ hδ
    have herr_lim : Tendsto (fun n : ℕ =>
        (1 - (1 / ω n + 3 / Real.log (n : ℝ))) * gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
      have h2 : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
      have h3 : Tendsto (fun n : ℕ => 1 - (1 / ω n + 3 / Real.log (n : ℝ))) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (h1.add h2)
      simpa using h3.mul hwin
    filter_upwards [hp0, hp1, hcore, herr_lim.eventually (Ici_mem_nhds (by linarith only [hδ] : 1 - δ < 1))] with
      n hp_pos hp_lt1 hc hlim hgood
    refine le_trans hlim ?_
    set K := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
    set W : SimpleGraph (Fin n) → Prop := fun G =>
      |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    rw [gnpProb_eq_sum_gnmProb n (p n) (fun G => G.chromaticNumber = (K : ℕ∞)),
      gnpProb_eq_sum_gnmProb n (p n) W, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
    have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) := gnpProb_nonneg hp_pos.le hp_lt1.le _
    by_cases hMW : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    · have hind : gnmProb n M W = 1 := by
        rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
        refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
        ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
      rw [hind, mul_one]
      have hprob_ge : 1 - (1 / ω n + 3 / Real.log (n : ℝ)) ≤ gnmProb n M (fun G => G.chromaticNumber = (K : ℕ∞)) := by
        have hcM := hc.2.2.2.2.1 hgood M hM_le hMW
        have hcomp := gnmProb_compl hM_le (fun G => G.chromaticNumber = (K : ℕ∞))
        linarith only [hcM, hcomp]
      exact mul_le_mul_of_nonneg_right hprob_ge hwt_nn |> fun h => by linarith only [h]
    · have hind : gnmProb n M W = 0 := by
        unfold gnmProb
        have hempty : ((graphsWithEdges n M).filter W) = ∅ := by
          ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hcard, hW⟩; exact hMW (by dsimp only [W] at hW; rwa [hcard] at hW)
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [hind, mul_zero, mul_zero]; exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
  · filter_upwards [hcore] with n hc hbad
    refine ⟨hc.2.2.1, ?_⟩
    by_contra hge; push Not at hge; exact hbad hge
  · intro δ hδ
    have herr_lim : Tendsto (fun n : ℕ =>
        (1 - (2 / ω n + 3 / Real.log (n : ℝ))) * gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => 2 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
      have h2 : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
      have h3 : Tendsto (fun n : ℕ => 1 - (2 / ω n + 3 / Real.log (n : ℝ))) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (h1.add h2)
      simpa using h3.mul hwin
    filter_upwards [hp0, hp1, hcore, herr_lim.eventually (Ici_mem_nhds (by linarith only [hδ] : 1 - δ < 1))] with
      n hp_pos hp_lt1 hc hlim hgood
    refine le_trans hlim ?_
    set K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
    set W : SimpleGraph (Fin n) → Prop := fun G =>
      |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    rw [gnpProb_eq_sum_gnmProb n (p n) (fun G => equitableChromaticNumber G = (K_eq : ℕ∞)),
      gnpProb_eq_sum_gnmProb n (p n) W, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
    have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) := gnpProb_nonneg hp_pos.le hp_lt1.le _
    by_cases hMW : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    · have hind : gnmProb n M W = 1 := by
        rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
        refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
        ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
      rw [hind, mul_one]
      have hprob_ge : 1 - (2 / ω n + 3 / Real.log (n : ℝ)) ≤ gnmProb n M (fun G => equitableChromaticNumber G = (K_eq : ℕ∞)) := by
        have hcM := hc.2.2.2.2.2 hgood M hM_le hMW
        have hcomp := gnmProb_compl hM_le (fun G => equitableChromaticNumber G = (K_eq : ℕ∞))
        linarith only [hcM, hcomp]
      exact mul_le_mul_of_nonneg_right hprob_ge hwt_nn |> fun h => by linarith only [h]
    · have hind : gnmProb n M W = 0 := by
        unfold gnmProb
        have hempty : ((graphsWithEdges n M).filter W) = ∅ := by
          ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hcard, hW⟩; exact hMW (by dsimp only [W] at hW; rwa [hcard] at hW)
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [hind, mul_zero, mul_zero]; exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
  · filter_upwards [hcore] with n hc hbad
    refine ⟨hc.2.2.2.1, ?_⟩
    by_contra hge; push Not at hge; exact hbad hge

/-! ### Part 3: Exact `n → n + 1` Drop for `Z_all_gnm` & `Z_eq_gnm`, and Dyadic Counting -/

/-- Exact monochromatic-pair identity when restricting `σ' : Fin (n + 1) → Fin k` to `Fin n`:
`F(σ') = F(σ) + |(colorClassFinset σ (σ' (Fin.last n)))|`. -/
lemma sum_choose_two_succ_n {n k : ℕ} (σ' : Fin (n + 1) → Fin k) :
    let σ : Fin n → Fin k := fun i => σ' (Fin.castSucc i)
    let c₀ : Fin k := σ' (Fin.last n)
    ∑ c : Fin k, (colorClassFinset σ' c).card.choose 2
      = (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + (colorClassFinset σ c₀).card := by
  intro σ c₀
  have hcard : ∀ c : Fin k, (colorClassFinset σ' c).card
      = (colorClassFinset σ c).card + if c = c₀ then 1 else 0 := by
    intro c
    have hsplit : (colorClassFinset σ' c).card
        = ((colorClassFinset σ' c).filter (fun i => i ≠ Fin.last n)).card
          + ((colorClassFinset σ' c).filter (fun i => i = Fin.last n)).card :=
      (Finset.card_filter_add_card_filter_not (s := colorClassFinset σ' c) (p := fun i => i ≠ Fin.last n)).symm
      |> fun h => by simpa only [ne_eq, not_not] using h
    rw [hsplit]
    have h1 : ((colorClassFinset σ' c).filter (fun i => i ≠ Fin.last n)).card = (colorClassFinset σ c).card := by
      refine Finset.card_bij (fun i hi => Fin.castPred i (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).1
        have hne := (Finset.mem_filter.mp hi).2
        rw [colorClassFinset, Finset.mem_filter] at hmem ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [σ]; rw [Fin.castSucc_castPred i hne]; exact hmem.2
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have := congrArg Fin.castSucc h
        rwa [Fin.castSucc_castPred a ha', Fin.castSucc_castPred b hb'] at this
      · intro j hj
        rw [colorClassFinset, Finset.mem_filter] at hj
        refine ⟨Fin.castSucc j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, Fin.castSucc_ne_last j⟩,
          Fin.castPred_castSucc⟩
    have h2 : ((colorClassFinset σ' c).filter (fun i => i = Fin.last n)).card = if c = c₀ then 1 else 0 := by
      by_cases hcc : c = c₀
      · conv_rhs => simp only [hcc, ↓reduceIte]
        have heq : (colorClassFinset σ' c).filter (fun i => i = Fin.last n) = {Fin.last n} := by
          ext i; simp only [Finset.mem_filter, colorClassFinset, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h, hcc], h⟩⟩
        rw [heq, Finset.card_singleton]
      · conv_rhs => simp only [hcc, ↓reduceIte]
        have heq : (colorClassFinset σ' c).filter (fun i => i = Fin.last n) = ∅ := by
          ext i; simp only [Finset.mem_filter, colorClassFinset, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro h1 h2; rw [h2] at h1; exact hcc h1.symm
        rw [heq, Finset.card_empty]
    rw [h1, h2]
  have hterm : ∀ c : Fin k, (colorClassFinset σ' c).card.choose 2
      = (colorClassFinset σ c).card.choose 2 + if c = c₀ then (colorClassFinset σ c).card else 0 := by
    intro c; rw [hcard c]
    by_cases hcc : c = c₀
    · simp only [hcc, ↓reduceIte]; rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    · simp only [hcc, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact pool-shrinking bound `C(M - a, m) / C(M, m) ≤ (1 - m / M) ^ a` for `a + m ≤ M`. -/
lemma choose_sub_div_choose_le_pow_base {M m a : ℕ} (h : a + m ≤ M) :
    (((M - a).choose m : ℕ) : ℝ) / ((M.choose m : ℕ) : ℝ)
      ≤ (1 - (m : ℝ) / (M : ℝ)) ^ a := by
  by_cases hM : M = 0
  · have ha : a = 0 := by omega
    have hm : m = 0 := by omega
    rw [ha, hm, hM]; simp
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_nn : 0 ≤ 1 - (m : ℝ) / (M : ℝ) := by rw [sub_nonneg, div_le_one hM_pos]; exact_mod_cast (show m ≤ M by omega)
    induction a with
    | zero =>
      simp only [Nat.sub_zero, pow_zero]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') |> le_of_eq
    | succ a ih =>
      have hprev := ih (by omega)
      have hstep : (((M - (a + 1)).choose m : ℕ) : ℝ) ≤ (1 - (m : ℝ) / (M : ℝ)) * (((M - a).choose m : ℕ) : ℝ) := by
        have hnat : (M - a) * (M - (a + 1)).choose m = (M - a - m) * (M - a).choose m := by
          have ha : M - (a + 1) + 1 = M - a := by omega
          have h2 := succ_mul_choose_eq_sub_mul_choose (a := M - (a + 1)) (m := m) (by omega)
          rwa [ha] at h2
        have hR : ((M - a : ℕ) : ℝ) * (((M - (a + 1)).choose m : ℕ) : ℝ)
            = ((M - a - m : ℕ) : ℝ) * (((M - a).choose m : ℕ) : ℝ) := by exact_mod_cast hnat
        have hMa_pos : (0 : ℝ) < ((M - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hfrac : ((M - a - m : ℕ) : ℝ) / ((M - a : ℕ) : ℝ) ≤ 1 - (m : ℝ) / (M : ℝ) := by
          rw [Nat.cast_sub (by omega : m ≤ M - a), sub_div, div_self hMa_pos.ne']
          have hle : (m : ℝ) / (M : ℝ) ≤ (m : ℝ) / ((M - a : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) hMa_pos (by exact_mod_cast Nat.sub_le M a)
          linarith only [hle]
        have hdiv : (((M - (a + 1)).choose m : ℕ) : ℝ)
            = (((M - a - m : ℕ) : ℝ) / ((M - a : ℕ) : ℝ)) * (((M - a).choose m : ℕ) : ℝ) := by
          field_simp [hMa_pos.ne']; linarith only [hR]
        rw [hdiv]; exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
      have hchM_pos : (0 : ℝ) < ((M.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [pow_succ']
      calc (((M - (a + 1)).choose m : ℕ) : ℝ) / ((M.choose m : ℕ) : ℝ)
          ≤ ((1 - (m : ℝ) / (M : ℝ)) * (((M - a).choose m : ℕ) : ℝ)) / ((M.choose m : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hstep hchM_pos.le
        _ = (1 - (m : ℝ) / (M : ℝ)) * ((((M - a).choose m : ℕ) : ℝ) / ((M.choose m : ℕ) : ℝ)) := mul_div_assoc _ _ _
        _ ≤ (1 - (m : ℝ) / (M : ℝ)) * (1 - (m : ℝ) / (M : ℝ)) ^ a := mul_le_mul_of_nonneg_left hprev hbase_nn

set_option maxHeartbeats 800000 in
/-- **MASTER `n → n + 1` UPPER BOUND FOR `Z_all_gnm` (ZERO NEW LOCAL CLT!):**
For any `n ≥ 10000`, `1 ≤ k ≤ n`, `1 ≤ m ≤ m₁ < (n + 1).choose 2` with `q_{n+1} * ((n+1)/k) ≈ 2 * log k`:
`Z_all_gnm (n + 1) m₁ k ≤ exp(log k - q_n * (n / k) + p_n * (n / k) - (m₁ - m) * ((n / k - 1) / (n + 1)) + 40) * Z_all_gnm n m k`! -/
theorem Z_all_gnm_succ_n_le {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n m m₁ k : ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hm1 : 1 ≤ m) (hmm1 : m ≤ m₁) (hm1_lt : m₁ < (n + 1).choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpm1_lo : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (m₁ : ℝ) / ((n + 1).choose 2 : ℝ))
    (hpm1_hi : (m₁ : ℝ) / ((n + 1).choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log ((n + 1 : ℕ) : ℝ))
    (hpm_hi : (m : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hqs1_close : |(-Real.log (1 - (m₁ : ℝ) / ((n + 1).choose 2 : ℝ))) * (((n + 1 : ℕ) : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (_hm_close : (m₁ : ℝ) ≤ 2 * (m : ℝ)) :
    let p_n : ℝ := (m : ℝ) / (n.choose 2 : ℝ)
    let q_n : ℝ := -Real.log (1 - p_n)
    let s : ℝ := (n : ℝ) / (k : ℝ)
    Z_all_gnm (n + 1) m₁ k
      ≤ Real.exp (Real.log (k : ℝ) - q_n * s + p_n * s
          - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
        * Z_all_gnm n m k := by
  intro p_n q_n s
  set N := n.choose 2
  set N₁ := (n + 1).choose 2
  set p₁ : ℝ := (m₁ : ℝ) / (N₁ : ℝ)
  set q₁ : ℝ := -Real.log (1 - p₁)
  set s₁ : ℝ := ((n + 1 : ℕ) : ℝ) / (k : ℝ)
  have hN1_eq : N₁ = N + n := by
    dsimp only [N₁, N]; rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hs1_pos : 0 < s₁ := div_pos hn1_pos hk_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hlogn1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
  have hlogn1 : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log ((n + 1 : ℕ) : ℝ) := le_trans hlogn hlogn1_ge
  have hn1_001 : (10 : ℝ) ^ 6 ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / 1000 : ℝ) :=
    le_trans hn001 (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num))
  -- Step 0: Restrict `Z_all_gnm (n + 1) m₁ k` to `T' := tameColorings (n + 1) k t_cap' L2_cap'` via `tame_mass_half_of_qs_close`!
  have htm := tame_mass_half_of_qs_close hε0 hε2 (n := n + 1) (M := m₁) (k := k)
    (by omega) hk1 (by omega) (by omega) hm1_lt hlogn1 hn1_001 hpm1_lo hpm1_hi hqs1_close
  dsimp only at htm
  set t_cap' : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q₁)
  set L2_cap' : ℝ := 2 * (k : ℝ) / q₁
  set T' := tameColorings (n + 1) k t_cap' L2_cap'
  have hZall_le_2T : Z_all_gnm (n + 1) m₁ k ≤ 2 * (gnmExp (n + 1) m₁ (fun G => (coloringSubsetCount T' G : ℝ)) / (k.factorial : ℝ)) := by
    have h : (1 / 2 : ℝ) * Z_all_gnm (n + 1) m₁ k ≤ gnmExp (n + 1) m₁ (fun G => (coloringSubsetCount T' G : ℝ)) / (k.factorial : ℝ) := htm.2.2
    linarith only [h]
  -- Useful parameter bounds:
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hn_pos]
  have hp1_sm : p₁ ≤ 2 / Real.log ((n + 1 : ℕ) : ℝ) :=
    le_trans hpm1_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn1_ge, hlogn12]))
  have hpn_sm : p_n ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpm_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hp1_pos : 0 < p₁ := div_pos (Nat.cast_pos.mpr (by omega)) hN1_pos
  have hpn_pos : 0 < p_n := div_pos (Nat.cast_pos.mpr hm1) hN_pos
  have hq1_ge_p1 : p₁ ≤ q₁ := by
    dsimp only [q₁]
    have hm1_lt' : (m₁ : ℝ) < (N₁ : ℝ) := by exact_mod_cast hm1_lt
    linarith only [log_one_sub_le ((div_lt_one hN1_pos).mpr hm1_lt')]
  have hq1_pos : 0 < q₁ := lt_of_lt_of_le hp1_pos hq1_ge_p1
  have hqn_ge_pn : p_n ≤ q_n := by
    have hpn_lt1 : p_n < 1 := lt_of_le_of_lt hpn_sm (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12])
    dsimp only [q_n]; linarith only [log_one_sub_le hpn_lt1]
  have hqn_pos : 0 < q_n := lt_of_lt_of_le hpn_pos hqn_ge_pn
  have hq1_le_3log : q₁ ≤ 3 / Real.log ((n + 1 : ℕ) : ℝ) := by
    have hp1_half : p₁ ≤ 1 / 2 := le_trans hp1_sm (by rw [div_le_div_iff₀ (by linarith only [hlogn1_ge, hlogn12]) (by norm_num)]; linarith only [hlogn1_ge, hlogn12])
    have hq := le_log_one_sub_quad hp1_pos.le hp1_half
    have hp2 : p₁ ^ 2 ≤ 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      have h1 := pow_le_pow_left₀ hp1_pos.le hp1_sm 2
      have h2 : (2 / Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hlogn1_ge, hlogn12])) (by linarith only [hlogn1_ge, hlogn12])]
        nlinarith only [hlogn1_ge, hlogn12]
      exact le_trans h1 h2
    dsimp only [q₁]; linarith only [hq, hp1_sm, hp2, show 2 / Real.log ((n + 1 : ℕ) : ℝ) + 1 / Real.log ((n + 1 : ℕ) : ℝ) = 3 / Real.log ((n + 1 : ℕ) : ℝ) by ring]
  have hk_lo : ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (show k ≤ n + 1 by omega))
    have hqs_le : q₁ * s₁ ≤ 3 * Real.log ((n + 1 : ℕ) : ℝ) := by linarith only [(abs_le.mp hqs1_close).2, hlogk_le, hlogn1_ge, hlogn12]
    have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hpm1_lo hq1_ge_p1) hs1_pos.le) hqs_le
    have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
    have hsp : ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add hn1_pos]; norm_num
    have hrew : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (((n + 1 : ℕ) : ℝ) / (k : ℝ)) * (k : ℝ)
        = (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * ((n + 1 : ℕ) : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by field_simp [hk_pos.ne']
    rw [hrew, hsp] at h2
    have h3 : 6 * ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlogn1_ge, hlogn12]) (Real.rpow_pos_of_pos hn1_pos _).le
    nlinarith only [h2, h3, hlogn1_ge, hlogn12]
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
      le_trans (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num)) hk_lo
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) h1; rwa [Real.log_rpow hn_pos] at this
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
  have hs1_lo : (1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s₁ := by
    have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q₁ * s₁ := by linarith only [(abs_le.mp hqs1_close).1, hlogk_ge3, hlogn12]
    have hq3 : q₁ ≤ 3 / Real.log (n : ℝ) := le_trans hq1_le_3log (div_le_div_of_nonneg_left (by norm_num) hlogn_pos hlogn1_ge)
    have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hq3 hs1_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * s₁) = 3 * s₁ := by field_simp [hlogn_pos.ne']
    nlinarith only [h2, hrew]
  have hs_lo : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have hdiff : s₁ - s = 1 / (k : ℝ) := by dsimp only [s₁, s]; push_cast; ring
    have h1k : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast hk1
    nlinarith only [hs1_lo, hdiff, h1k, hlogn12]
  -- Define `q_base := -log (1 - m / N₁)` (with `q_base ≤ q_n` and `q_base ≤ q₁`):
  set p_base : ℝ := (m : ℝ) / (N₁ : ℝ)
  set q_base : ℝ := -Real.log (1 - p_base)
  have hpbase_pos : 0 < p_base := div_pos (Nat.cast_pos.mpr hm1) hN1_pos
  have hpbase_le_p1 : p_base ≤ p₁ := div_le_div_of_nonneg_right (by exact_mod_cast hmm1) hN1_pos.le
  have hpbase_le_pn : p_base ≤ p_n := div_le_div_of_nonneg_left (Nat.cast_nonneg m) hN_pos (by exact_mod_cast (show N ≤ N₁ by omega))
  have hqbase_le_q1 : q_base ≤ q₁ := by
    have h1 : p₁ < 1 := (div_lt_one hN1_pos).mpr (by exact_mod_cast hm1_lt)
    dsimp only [q_base, q₁]; linarith [Real.log_le_log (by linarith only [h1]) (by linarith only [hpbase_le_p1] : 1 - p₁ ≤ 1 - p_base)]
  have hqbase_ge_p : p_base ≤ q_base := by
    have h1 : p_base < 1 := lt_of_le_of_lt hpbase_le_p1 ((div_lt_one hN1_pos).mpr (by exact_mod_cast hm1_lt))
    dsimp only [q_base]; linarith only [log_one_sub_le h1]
  have hqbase_pos : 0 < q_base := lt_of_lt_of_le hpbase_pos hqbase_ge_p
  -- Check `q_base * (t_cap' + 2) ≤ 2` so `exp_neg_le_one_sub_add_four_sq` applies!
  have hqt_le2 : q_base * (t_cap' + 2) ≤ 2 := by
    have h1 : q₁ * t_cap' ≤ 2 - ε / 64 := by
      have hq1_ub : q₁ ≤ (2 - ε / 3) / Real.log ((n + 1 : ℕ) : ℝ) := by
        have hp1_half : p₁ ≤ 1 / 2 := le_trans hp1_sm (by rw [div_le_div_iff₀ (by linarith only [hlogn1_ge, hlogn12]) (by norm_num)]; linarith only [hlogn1_ge, hlogn12])
        have hq := le_log_one_sub_quad hp1_pos.le hp1_half
        have hp2 : p₁ ^ 2 ≤ (ε / 6) / Real.log ((n + 1 : ℕ) : ℝ) := by
          have h1' := pow_le_pow_left₀ hp1_pos.le hp1_sm 2
          have h2' : (2 / Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (ε / 6) / Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hlogn1_ge, hlogn12])) (by linarith only [hlogn1_ge, hlogn12])]
            have hε_log := (div_le_iff₀ (sq_pos_of_pos hε0)).mp (le_trans (le_max_right _ _) hlogn1)
            have hlog_pos1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by linarith only [hlogn1_ge, hlogn12]
            have h1 : 24 ≤ ε * Real.log ((n + 1 : ℕ) : ℝ) := by nlinarith only [hε_log, hε0, hε2]
            nlinarith only [h1, hlog_pos1]
          exact le_trans h1' h2'
        dsimp only [q₁]
        linarith only [hq, hpm1_hi, hp2,
          show (2 - ε / 2) / Real.log ((n + 1 : ℕ) : ℝ) + (ε / 6) / Real.log ((n + 1 : ℕ) : ℝ) = (2 - ε / 3) / Real.log ((n + 1 : ℕ) : ℝ) by ring]
      have hsq : (q₁ * t_cap') ^ 2 ≤ (2 - ε / 64) ^ 2 := by
        have ht2 : t_cap' ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q₁ :=
          Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hq1_pos.le)
        rw [mul_pow, ht2, show q₁ ^ 2 * ((2 + ε / 4) * Real.log (k : ℝ) / q₁) = (2 + ε / 4) * (q₁ * Real.log (k : ℝ)) by field_simp [hq1_pos.ne']]
        have hlk : Real.log (k : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (show k ≤ n + 1 by omega))
        have hqlk : q₁ * Real.log (k : ℝ) ≤ 2 - ε / 3 := by
          have hm := mul_le_mul hq1_ub hlk hlogk_pos.le (div_nonneg (by linarith only [hε2]) (by linarith only [hlogn1_ge, hlogn12]))
          rwa [div_mul_cancel₀ _ (by linarith only [hlogn1_ge, hlogn12] : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0)] at hm
        have hm2 := mul_le_mul_of_nonneg_left hqlk (show 0 ≤ 2 + ε / 4 by linarith only [hε0])
        nlinarith only [hm2, hε0, hε2]
      nlinarith only [hsq, hq1_pos, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q₁), hε0, hε2]
    have h2q1 : 2 * q₁ ≤ ε / 64 := by
      have h1' : 6 / Real.log (n : ℝ) ≤ ε / 64 := by
        rw [div_le_iff₀ hlogn_pos]
        have hε_log := (div_le_iff₀ (sq_pos_of_pos hε0)).mp (le_trans (le_max_right _ _) hlogn)
        nlinarith only [hε_log, hε0, hε2]
      have hq3 : q₁ ≤ 3 / Real.log (n : ℝ) := le_trans hq1_le_3log (div_le_div_of_nonneg_left (by norm_num) hlogn_pos hlogn1_ge)
      linarith only [hq3, h1', show 2 * (3 / Real.log (n : ℝ)) = 6 / Real.log (n : ℝ) by ring]
    have hmul : q_base * (t_cap' + 2) ≤ q₁ * (t_cap' + 2) :=
      mul_le_mul_of_nonneg_right hqbase_le_q1 (by positivity)
    linarith only [hmul, h1, h2q1]
  -- Check `q_n - q_base ≤ 4 * p_n / n`, hence `(q_n - q_base) * s ≤ 1`:
  have hqn_sub_qbase : (q_n - q_base) * s ≤ 1 := by
    have hdiff : q_n - q_base ≤ 2 * (p_n - p_base) := by
      have hpn_half : p_n ≤ 1 / 2 := le_trans hpn_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      have h1 : 1 / 2 ≤ 1 - p_n := by linarith only [hpn_half]
      have hlog_eq : q_n - q_base = Real.log ((1 - p_base) / (1 - p_n)) := by
        dsimp only [q_n, q_base]; rw [Real.log_div (by linarith only [h1, hpbase_le_pn]) (by linarith only [h1])]; ring
      rw [hlog_eq]
      have hnum : 1 - p_base = (1 - p_n) + (p_n - p_base) := by ring
      rw [hnum, add_div, div_self (by linarith only [h1])]
      have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + (p_n - p_base) / (1 - p_n) by
        have hnn : 0 ≤ p_n - p_base := by linarith only [hpbase_le_pn]
        positivity)
      have hfr : (p_n - p_base) / (1 - p_n) ≤ 2 * (p_n - p_base) := by
        rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1, show 0 ≤ p_n - p_base by linarith only [hpbase_le_pn]]
      linarith only [hle, hfr]
    have hpdiff : p_n - p_base ≤ 4 * p_n / (n : ℝ) := by
      have heq : p_n - p_base = p_n * ((n : ℝ) / (N₁ : ℝ)) := by
        dsimp only [p_n, p_base]
        have hN1R : (N₁ : ℝ) = (n.choose 2 : ℝ) + (n : ℝ) := by exact_mod_cast hN1_eq
        rw [hN1R]
        have hN_ne : (n.choose 2 : ℝ) ≠ 0 := hN_pos.ne'
        have hne : (n.choose 2 : ℝ) + (n : ℝ) ≠ 0 := by positivity
        field_simp [hN_ne, hne]; ring
      rw [heq]
      have h1 : (n : ℝ) / (N₁ : ℝ) ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ hN1_pos hn_pos]
        have hN1_ge : (n : ℝ) ^ 2 / 4 ≤ (N₁ : ℝ) := le_trans hN_ge (by exact_mod_cast (show N ≤ N₁ by omega))
        nlinarith only [hN1_ge]
      have hm := mul_le_mul_of_nonneg_left h1 hpn_pos.le
      linarith only [hm, show p_n * (4 / (n : ℝ)) = 4 * p_n / (n : ℝ) by ring]
    have hps_le : p_n * s ≤ 7 * Real.log (n : ℝ) := by
      have h1 : p_n * s ≤ 2 * p₁ * s₁ := by
        have hpn_le : p_n ≤ 2 * p₁ := by
          dsimp only [p_n, p₁]
          have hN1_le2N : (N₁ : ℝ) ≤ 2 * (N : ℝ) := by
            rw [hN1_eq]; push_cast
            have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith only [hN_ge, hnR]
          have h1' : (m : ℝ) / (N : ℝ) ≤ (m₁ : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hmm1) hN_pos.le
          have h2' : (m₁ : ℝ) / (N : ℝ) ≤ 2 * ((m₁ : ℝ) / (N₁ : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hN_pos hN1_pos]
            nlinarith only [hN1_le2N, Nat.cast_nonneg (α := ℝ) m₁]
          exact le_trans h1' h2'
        have hs_le : s ≤ s₁ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk_pos.le
        exact mul_le_mul hpn_le hs_le hs_pos.le (by positivity)
      have hq1s : q₁ * s₁ ≤ 3 * Real.log ((n + 1 : ℕ) : ℝ) := by
        have hlk : Real.log (k : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (show k ≤ n + 1 by omega))
        linarith only [(abs_le.mp hqs1_close).2, hlk, hlogn1_ge, hlogn12]
      have hlog1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
        rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
        have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]; push_cast; linarith only [hn_pos, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega)]
        linarith only [h, h2]
      have ha : p₁ * s₁ ≤ q₁ * s₁ := mul_le_mul_of_nonneg_right hq1_ge_p1 hs1_pos.le
      linarith only [h1, ha, hq1s, hlog1, hlogn12]
    have hmul : (q_n - q_base) * s ≤ 8 * (p_n * s) / (n : ℝ) := by
      have hdiff2 : q_n - q_base ≤ 8 * p_n / (n : ℝ) := by
        linarith only [hdiff, hpdiff, show 2 * (4 * p_n / (n : ℝ)) = 8 * p_n / (n : ℝ) by ring]
      have h1 := mul_le_mul_of_nonneg_right hdiff2 hs_pos.le
      linarith only [h1, show 8 * p_n / (n : ℝ) * s = 8 * (p_n * s) / (n : ℝ) by ring]
    have h8log : 8 * (7 * Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
        rw [Real.log_sqrt hn_pos.le] at h; linarith
      have hsq_n : 112 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hge : (112 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]
          have hn15 : (10 : ℝ) ^ 12 ≤ (n : ℝ) := le_trans hlogn12 (Real.log_le_self hn_pos.le)
          linarith only [hn15, show (112 : ℝ) ^ 2 = 12544 by norm_num, show (10 : ℝ) ^ 12 = 1000000000000 by norm_num]
        nlinarith only [hsq, hge]
      linarith only [hlog_sq, hsq_n]
    have h2 : 8 * (p_n * s) / (n : ℝ) ≤ 8 * (7 * Real.log (n : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hps_le]) hn_pos.le
    exact le_trans hmul (le_trans h2 h8log)
  -- Check `q_base * (k / q₁) ≤ k` and `n * m * F(σ) / (N * (N - F(σ) - m)) ≤ p_n * s + 15` for every restricted `σ`:
  have hps_le7 : p_n * s ≤ 7 * Real.log (n : ℝ) := by
    have h1 : p_n * s ≤ 2 * p₁ * s₁ := by
      have hpn_le : p_n ≤ 2 * p₁ := by
        dsimp only [p_n, p₁]
        have hN1_le2N : (N₁ : ℝ) ≤ 2 * (N : ℝ) := by
          rw [hN1_eq]; push_cast
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hN_ge, hnR]
        have h1' : (m : ℝ) / (N : ℝ) ≤ (m₁ : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hmm1) hN_pos.le
        have h2' : (m₁ : ℝ) / (N : ℝ) ≤ 2 * ((m₁ : ℝ) / (N₁ : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hN_pos hN1_pos]; nlinarith only [hN1_le2N, Nat.cast_nonneg (α := ℝ) m₁]
        exact le_trans h1' h2'
      exact mul_le_mul hpn_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk_pos.le) hs_pos.le (by positivity)
    have hq1s : q₁ * s₁ ≤ 3 * Real.log ((n + 1 : ℕ) : ℝ) := by
      have hlk : Real.log (k : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (show k ≤ n + 1 by omega))
      linarith only [(abs_le.mp hqs1_close).2, hlk, hlogn1_ge, hlogn12]
    have hlog1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]; push_cast; linarith only [hn_pos, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega)]
      linarith only [h, h2]
    have ha : p₁ * s₁ ≤ q₁ * s₁ := mul_le_mul_of_nonneg_right hq1_ge_p1 hs1_pos.le
    linarith only [h1, ha, hq1s, hlog1, hlogn12]
  -- Define `T_base := tameColorings n k (t_cap' + 2) (3 * k / q₁)` and prove every `σ' ∈ T'` restricts to `T_base`:
  set T_base := tameColorings n k (t_cap' + 2) (3 * (k : ℝ) / q₁)
  have htcap_le_k : 4 * t_cap' + 4 ≤ (k : ℝ) / q₁ := by
    have h1 : t_cap' ≤ 3 / q₁ := by
      have hq1t : q₁ * t_cap' ≤ 3 := by
        have hq1_le : q₁ ≤ 3 / Real.log ((n + 1 : ℕ) : ℝ) := hq1_le_3log
        have hsq : (q₁ * t_cap') ^ 2 ≤ 9 := by
          have ht2 : t_cap' ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q₁ :=
            Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hq1_pos.le)
          rw [mul_pow, ht2, show q₁ ^ 2 * ((2 + ε / 4) * Real.log (k : ℝ) / q₁) = (2 + ε / 4) * (q₁ * Real.log (k : ℝ)) by field_simp [hq1_pos.ne']]
          have hlk : Real.log (k : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (show k ≤ n + 1 by omega))
          have hqlk : q₁ * Real.log (k : ℝ) ≤ 3 := by
            have hm := mul_le_mul hq1_le hlk hlogk_pos.le (by positivity)
            rwa [div_mul_cancel₀ _ (by linarith only [hlogn1_ge, hlogn12] : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0)] at hm
          nlinarith only [hqlk, hε0, hε2]
        nlinarith only [hsq, hq1_pos, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q₁)]
      exact (le_div_iff₀ hq1_pos).mpr (by linarith only [hq1t])
    have hk100 : (100 : ℝ) ≤ (k : ℝ) := by
      have h1' : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
      exact le_trans h1' (le_trans (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num)) hk_lo)
    have hq1_le1 : q₁ ≤ 1 := le_trans hq1_le_3log (by rw [div_le_one (by linarith only [hlogn1_ge, hlogn12])]; linarith only [hlogn12, hlogn1_ge])
    have h4_le : (4 : ℝ) ≤ 4 / q₁ := by rw [le_div_iff₀ hq1_pos]; linarith only [hq1_le1]
    have h16_le : 16 / q₁ ≤ (k : ℝ) / q₁ := div_le_div_of_nonneg_right (by linarith only [hk100]) hq1_pos.le
    linarith only [h1, h4_le, h16_le, show 4 * (3 / q₁) + 4 / q₁ = 16 / q₁ by ring]
  have hrestrict_mem : ∀ σ' ∈ T', (fun i : Fin n => σ' (Fin.castSucc i)) ∈ T_base := by
    intro σ' hσ'
    set σ : Fin n → Fin k := fun i => σ' (Fin.castSucc i)
    set c₀ : Fin k := σ' (Fin.last n)
    obtain ⟨_, hcap', hl2'⟩ := Finset.mem_filter.mp hσ'
    have hcard_diff : ∀ c : Fin k, ((colorClassFinset σ' c).card : ℝ)
        = ((colorClassFinset σ c).card : ℝ) + if c = c₀ then 1 else 0 := by
      intro c
      have hnat : (colorClassFinset σ' c).card = (colorClassFinset σ c).card + if c = c₀ then 1 else 0 := by
        have hsplit : (colorClassFinset σ' c).card
            = ((colorClassFinset σ' c).filter (fun i => i ≠ Fin.last n)).card
              + ((colorClassFinset σ' c).filter (fun i => i = Fin.last n)).card :=
          (Finset.card_filter_add_card_filter_not (s := colorClassFinset σ' c) (p := fun i => i ≠ Fin.last n)).symm
          |> fun h => by simpa only [ne_eq, not_not] using h
        rw [hsplit]
        have h1 : ((colorClassFinset σ' c).filter (fun i => i ≠ Fin.last n)).card = (colorClassFinset σ c).card := by
          refine Finset.card_bij (fun i hi => Fin.castPred i (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
          · intro i hi; rw [colorClassFinset, Finset.mem_filter] at hi ⊢
            refine ⟨Finset.mem_univ _, ?_⟩; dsimp only [σ]
            have hmem := (Finset.mem_filter.mp hi.1).2; rwa [Fin.castSucc_castPred i hi.2]
          · intro a ha b hb h; have := congrArg Fin.castSucc h
            rwa [Fin.castSucc_castPred a (Finset.mem_filter.mp ha).2, Fin.castSucc_castPred b (Finset.mem_filter.mp hb).2] at this
          · intro j hj; rw [colorClassFinset, Finset.mem_filter] at hj
            exact ⟨Fin.castSucc j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, Fin.castSucc_ne_last j⟩, Fin.castPred_castSucc⟩
        have h2 : ((colorClassFinset σ' c).filter (fun i => i = Fin.last n)).card = if c = c₀ then 1 else 0 := by
          by_cases hcc : c = c₀
          · conv_rhs => simp only [hcc, ↓reduceIte]
            have heq : (colorClassFinset σ' c).filter (fun i => i = Fin.last n) = {Fin.last n} := by
              ext i; simp only [Finset.mem_filter, colorClassFinset, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨by rw [h, hcc], h⟩⟩
            rw [heq, Finset.card_singleton]
          · conv_rhs => simp only [hcc, ↓reduceIte]
            have heq : (colorClassFinset σ' c).filter (fun i => i = Fin.last n) = ∅ := by
              ext i; simp only [Finset.mem_filter, colorClassFinset, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
              intro h1 h2; rw [h2] at h1; exact hcc h1.symm
            rw [heq, Finset.card_empty]
        rw [h1, h2]
      exact_mod_cast hnat
    have hs_diff : s₁ - s = 1 / (k : ℝ) := by dsimp only [s₁, s]; push_cast; ring
    have h1k_le1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast hk1
    dsimp only [T_base, tameColorings]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro c
      have hc' := abs_le.mp (hcap' c)
      have hcd := hcard_diff c
      rw [abs_le]; split_ifs at hcd <;> constructor <;> linarith only [hc'.1, hc'.2, hcd, hs_diff, h1k_le1, show (0 : ℝ) < 1 / (k : ℝ) by positivity]
    · -- `∑ (a_c - s)^2 = ∑ (a'_c - s₁)^2 - 2 * (a'_{c₀} - s₁) + 1 - 1 / k ≤ L2_cap' + 2 * t_cap' + 1 ≤ 3 * k / q₁`!
      have hsum_eq : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
          = (∑ c : Fin k, (((colorClassFinset σ' c).card : ℝ) - s₁) ^ 2)
            - 2 * (((colorClassFinset σ' c₀).card : ℝ) - s₁) + 1 - 1 / (k : ℝ) := by
        have hsum_a' : ∑ c : Fin k, (((colorClassFinset σ' c).card : ℝ) - s₁) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have htot : ∑ c : Fin k, ((colorClassFinset σ' c).card : ℝ) = ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast sum_card_colorClassFinset σ'
          rw [htot]; dsimp only [s₁]; field_simp [hk_pos.ne']; ring
        have hterm : ∀ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
            = (((colorClassFinset σ' c).card : ℝ) - s₁) ^ 2
              + 2 * (((colorClassFinset σ' c).card : ℝ) - s₁) * ((1 / (k : ℝ)) - if c = c₀ then 1 else 0)
              + ((1 / (k : ℝ)) - if c = c₀ then 1 else 0) ^ 2 := fun c => by
          have h1 : ((colorClassFinset σ c).card : ℝ) - s
              = (((colorClassFinset σ' c).card : ℝ) - s₁) + ((1 / (k : ℝ)) - if c = c₀ then 1 else 0) := by
            linarith only [hcard_diff c, hs_diff]
          rw [h1]; ring
        rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hmid : ∑ c : Fin k, 2 * (((colorClassFinset σ' c).card : ℝ) - s₁) * ((1 / (k : ℝ)) - if c = c₀ then 1 else 0)
            = -2 * (((colorClassFinset σ' c₀).card : ℝ) - s₁) := by
          have h1 : ∑ c : Fin k, 2 * (((colorClassFinset σ' c).card : ℝ) - s₁) * ((1 / (k : ℝ)) - if c = c₀ then 1 else 0)
              = (2 / (k : ℝ)) * (∑ c : Fin k, (((colorClassFinset σ' c).card : ℝ) - s₁))
                - ∑ c : Fin k, (if c = c₀ then 2 * (((colorClassFinset σ' c).card : ℝ) - s₁) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> ring
          rw [h1, hsum_a', mul_zero, zero_sub, Finset.sum_ite_eq']; simp
        have hsq : ∑ c : Fin k, ((1 / (k : ℝ)) - if c = c₀ then 1 else 0) ^ 2 = 1 - 1 / (k : ℝ) := by
          have h1 : ∑ c : Fin k, ((1 / (k : ℝ)) - if c = c₀ then 1 else 0) ^ 2
              = (∑ _c : Fin k, (1 / (k : ℝ)) ^ 2) + (∑ c : Fin k, if c = c₀ then (1 : ℝ) - 2 / (k : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> ring
          rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true]
          field_simp [hk_pos.ne']; ring
        rw [hmid, hsq]; ring
      have hc0_le : -(((colorClassFinset σ' c₀).card : ℝ) - s₁) ≤ t_cap' := by linarith only [(abs_le.mp (hcap' c₀)).1]
      have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith only [hsum_eq, hl2', hc0_le, h1k_nn, htcap_le_k,
        show 2 * (k : ℝ) / q₁ + (k : ℝ) / q₁ = 3 * (k : ℝ) / q₁ by ring,
        show (0 : ℝ) ≤ t_cap' by positivity]
  -- Now bound `gnmExp (n + 1) m₁ (coloringSubsetCount T')` pointwise via injection `σ' ↦ (σ, c₀) ∈ T_base × Fin k`:
  have hsum_T' : gnmExp (n + 1) m₁ (fun G => (coloringSubsetCount T' G : ℝ))
      ≤ Real.exp (Real.log (k : ℝ) - q_n * s + p_n * s
          - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 75)
        * gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    rw [gnmExp_coloringSubsetCount, gnmExp_card_coloring]
    -- Map `T'` injectively into `T_base ×ˢ Finset.univ`:
    have hinj : ∑ σ' ∈ T', (((N₁ - ∑ c : Fin k, (colorClassFinset σ' c).card.choose 2).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
        ≤ ∑ σ ∈ T_base, ∑ c₀ : Fin k,
            (((N₁ - ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2) + (colorClassFinset σ c₀).card)).choose m₁ : ℕ) : ℝ)
              / ((N₁.choose m₁ : ℕ) : ℝ) := by
      rw [← Finset.sum_product']
      let f : (Fin (n + 1) → Fin k) → (Fin n → Fin k) × Fin k := fun σ' => (fun i => σ' (Fin.castSucc i), σ' (Fin.last n))
      have hf_inj : Function.Injective f := by
        intro a b hab; funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact congrArg Prod.snd hab
        · exact congrFun (congrArg Prod.fst hab) j
      have hf_mem : T'.image f ⊆ T_base ×ˢ (Finset.univ : Finset (Fin k)) := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨σ', hσ', rfl⟩
        exact Finset.mem_product.mpr ⟨hrestrict_mem σ' hσ', Finset.mem_univ _⟩
      have heq_img : ∑ σ' ∈ T', (((N₁ - ∑ c : Fin k, (colorClassFinset σ' c).card.choose 2).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
          = ∑ p ∈ T'.image f, (((N₁ - ((∑ c : Fin k, (colorClassFinset p.1 c).card.choose 2) + (colorClassFinset p.1 p.2).card)).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
        exact Finset.sum_congr rfl fun σ' _ => by dsimp only [f]; rw [sum_choose_two_succ_n σ']
      rw [heq_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hf_mem fun _ _ _ => by positivity
    refine le_trans hinj ?_
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun σ hσ => ?_) (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
    -- For each `σ ∈ T_base`, bound `∑ c₀, C(N₁ - F(σ) - a_{c₀}, m₁) / C(N₁, m₁)`!
    set Fσ := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
    have hFσ_ub : (Fσ : ℝ) ≤ (n : ℝ) * s / 2 + (3 / 2 : ℝ) * ((k : ℝ) / q₁) := by
      have hL2 := (Finset.mem_filter.mp hσ).2.2
      have h2F : 2 * (Fσ : ℝ) = (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2) + (n : ℝ) * (s - 1) := by
        have h1 : 2 * (Fσ : ℝ) = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) := by
          have hnat : 2 * Fσ + n = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := by
            have hsum : ∑ c : Fin k, (colorClassFinset σ c).card = n := sum_card_colorClassFinset σ
            calc 2 * Fσ + n = (∑ c : Fin k, 2 * (colorClassFinset σ c).card.choose 2) + ∑ c : Fin k, (colorClassFinset σ c).card := by rw [Finset.mul_sum, hsum]
              _ = ∑ c : Fin k, (2 * (colorClassFinset σ c).card.choose 2 + (colorClassFinset σ c).card) := by rw [← Finset.sum_add_distrib]
              _ = ∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card := Finset.sum_congr rfl fun c _ => by
                    have hch : 2 * (colorClassFinset σ c).card.choose 2 = (colorClassFinset σ c).card * ((colorClassFinset σ c).card - 1) := by
                      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
                    rw [hch]; cases (colorClassFinset σ c).card with | zero => simp | succ m => simp; ring
          have hR : 2 * (Fσ : ℝ) + (n : ℝ) = ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 := by
            have h' : ((2 * Fσ + n : ℕ) : ℝ) = ((∑ c : Fin k, (colorClassFinset σ c).card * (colorClassFinset σ c).card : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at h'; simp_rw [← sq] at h'; exact h'
          linarith
        have h2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
            = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) * s := by
          have hsumR : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
          calc ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
              = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2)
                  - 2 * s * (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ)) + (k : ℝ) * s ^ 2 := by
                simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hm : ∑ c : Fin k, 2 * ((colorClassFinset σ c).card : ℝ) * s = 2 * s * ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hm]
            _ = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) * s := by
                rw [hsumR, show (k : ℝ) * s ^ 2 = (n : ℝ) * s by dsimp only [s]; field_simp [hk_pos.ne']]; ring
        linarith
      have hL2' : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2 ≤ 3 * (k : ℝ) / q₁ := hL2
      linarith only [h2F, hL2', hn_pos, show 3 * (k : ℝ) / q₁ = 2 * ((3 / 2 : ℝ) * ((k : ℝ) / q₁)) by ring]
    have hFσ_N8 : (Fσ : ℝ) ≤ (N : ℝ) / 8 := by
      have hkq : (k : ℝ) / q₁ ≤ (n : ℝ) * s / Real.log (n : ℝ) := by
        have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q₁ * s₁ := by linarith only [(abs_le.mp hqs1_close).1, hlogk_ge3, hlogn12]
        have hs1_le2s : s₁ ≤ 2 * s := by
          have hdiff : s₁ - s = 1 / (k : ℝ) := by dsimp only [s₁, s]; push_cast; ring
          have h1k : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast hk1
          nlinarith only [hdiff, h1k, hs_lo, hlogn12]
        have hq_s : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ q₁ * s := by nlinarith only [hqs_ge, hs1_le2s, hq1_pos]
        have h1 : (k : ℝ) / q₁ = (n : ℝ) * s / (q₁ * s ^ 2) := by dsimp only [s]; field_simp [hq1_pos.ne', hk_pos.ne', hn_pos.ne']
        rw [h1]; refine div_le_div_of_nonneg_left (by positivity) hlogn_pos ?_
        have hsq : q₁ * s ^ 2 = (q₁ * s) * s := by ring
        rw [hsq]; nlinarith only [hq_s, hs_lo, hlogn12]
      have hk1000 : (1000 : ℝ) ≤ (k : ℝ) :=
        le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))))
          (le_trans (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num)) hk_lo)
      have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      have h1 : (Fσ : ℝ) ≤ (n : ℝ) * s := by
        have h2 : (3 / 2 : ℝ) * ((n : ℝ) * s / Real.log (n : ℝ)) ≤ (n : ℝ) * s / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hlogn_pos]
          have hns : 0 < (n : ℝ) * s := mul_pos hn_pos hs_pos
          nlinarith only [hlogn12, hns]
        linarith only [hFσ_ub, hkq, h2]
      nlinarith only [h1, hs_n, hN_ge, hn_pos]
    have hm_N8 : (m : ℝ) ≤ (N : ℝ) / 8 := by
      have hp8 : p_n ≤ 1 / 8 := le_trans hpn_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      linarith only [(div_le_iff₀ hN_pos).mp hp8]
    have hFm_lt : Fσ + m < N := by
      exact_mod_cast (show ((Fσ + m : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hFσ_N8, hm_N8, hN_pos])
    -- Step 1 (`m → m₁`) + Step 2 (`Fσ → Fσ + a_{c₀}`) for each `c₀ : Fin k`:
    have hstep12 : ∀ c₀ : Fin k,
        (((N₁ - (Fσ + (colorClassFinset σ c₀).card)).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
          ≤ Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
            * Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ))
            * ((((N₁ - Fσ).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by
      intro c₀
      set F' := Fσ + (colorClassFinset σ c₀).card
      have hF'_ge : equitableMonoPairs (n + 1) k ≤ F' := by
        let σ' : Fin (n + 1) → Fin k := Fin.snoc σ c₀
        have h1 := equitableMonoPairs_le_card_monoEdges hk1 σ'
        rw [card_monoEdges σ'] at h1
        have h2 : ∑ c : Fin k, (colorClassFinset σ' c).card.choose 2 = F' := by
          have hs := sum_choose_two_succ_n σ'
          have hσ_eq : (fun i : Fin n => σ' (Fin.castSucc i)) = σ := by funext i; simp [σ', Fin.snoc_castSucc]
          have hc_eq : σ' (Fin.last n) = c₀ := by simp [σ', Fin.snoc_last]
          dsimp only at hs; rw [hσ_eq, hc_eq] at hs; exact hs
        rwa [h2] at h1
      have hfrac_ge : (s - 1) / ((n + 1 : ℕ) : ℝ) ≤ (equitableMonoPairs (n + 1) k : ℝ) / (N₁ : ℝ) := by
        have h1 := equitableMonoPairs_div_choose_ge (n := n + 1) (k := k) (by omega) hk1
        have h2 : s ≤ ((n + 1 : ℕ) : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk_pos.le
        exact le_trans (div_le_div_of_nonneg_right (by linarith only [h2]) hn1_pos.le) h1
      -- Iterate `choose_sub_succ_div_le_exp` `Δm := m₁ - m` times on `n + 1` vertices:
      have hstep1 : (((N₁ - F').choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
          ≤ Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
            * ((((N₁ - F').choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by
        set Δm := m₁ - m
        have hadd : m + Δm = m₁ := Nat.add_sub_cancel' hmm1
        rw [← hadd]
        have hexp1 : Real.exp (-((equitableMonoPairs (n + 1) k : ℝ) / (N₁ : ℝ))) ≤ Real.exp (-((s - 1) / ((n + 1 : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith only [hfrac_ge])
        induction Δm with
        | zero => simp
        | succ j ih =>
          rw [show m + (j + 1) = (m + j) + 1 by omega]
          have hs := choose_sub_succ_div_le_exp (n := n + 1) (k := k) (m := m + j) (F := F') hF'_ge
          have hre : Real.exp (-((s - 1) / ((n + 1 : ℕ) : ℝ))) * Real.exp (-(j : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
              = Real.exp (-((j + 1 : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc (((N₁ - F').choose (m + j + 1) : ℕ) : ℝ) / ((N₁.choose (m + j + 1) : ℕ) : ℝ)
              ≤ Real.exp (-((equitableMonoPairs (n + 1) k : ℝ) / (N₁ : ℝ))) * ((((N₁ - F').choose (m + j) : ℕ) : ℝ) / ((N₁.choose (m + j) : ℕ) : ℝ)) := hs
            _ ≤ Real.exp (-((s - 1) / ((n + 1 : ℕ) : ℝ))) * (Real.exp (-(j : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) * ((((N₁ - F').choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ))) :=
                mul_le_mul hexp1 ih (by positivity) (Real.exp_pos _).le
            _ = Real.exp (-((j + 1 : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) * ((((N₁ - F').choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by rw [← mul_assoc, hre]
      -- Step 2 (`Fσ → Fσ + a_{c₀}` at fixed `N₁, m`):
      have hstep2 : (((N₁ - F').choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)
          ≤ Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ))
            * ((((N₁ - Fσ).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by
        have hac_le : (colorClassFinset σ c₀).card ≤ n := by
          have := Finset.card_le_univ (colorClassFinset σ c₀); simpa using this
        have hF'_lt : (colorClassFinset σ c₀).card + m ≤ N₁ - Fσ := by omega
        have hpow := choose_sub_div_choose_le_pow_base (M := N₁ - Fσ) (m := m) (a := (colorClassFinset σ c₀).card) hF'_lt
        rw [show N₁ - Fσ - (colorClassFinset σ c₀).card = N₁ - F' by omega] at hpow
        have hbase_le : 1 - (m : ℝ) / ((N₁ - Fσ : ℕ) : ℝ) ≤ 1 - p_base := by
          dsimp only [p_base]
          have h1 : (m : ℝ) / (N₁ : ℝ) ≤ (m : ℝ) / ((N₁ - Fσ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le N₁ Fσ)
          linarith only [h1]
        have hbase_nn : 0 ≤ 1 - (m : ℝ) / ((N₁ - Fσ : ℕ) : ℝ) := by
          rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show m ≤ N₁ - Fσ by omega)
        have hpow2 : (1 - (m : ℝ) / ((N₁ - Fσ : ℕ) : ℝ)) ^ (colorClassFinset σ c₀).card
            ≤ Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ)) := by
          have hp_lt1 : p_base < 1 := lt_of_le_of_lt hpbase_le_p1 ((div_lt_one hN1_pos).mpr (by exact_mod_cast hm1_lt))
          calc (1 - (m : ℝ) / ((N₁ - Fσ : ℕ) : ℝ)) ^ (colorClassFinset σ c₀).card
              ≤ (1 - p_base) ^ (colorClassFinset σ c₀).card := pow_le_pow_left₀ hbase_nn hbase_le _
            _ = (Real.exp (-q_base)) ^ (colorClassFinset σ c₀).card := by
                dsimp only [q_base]; rw [neg_neg, Real.exp_log (by linarith only [hp_lt1])]
            _ = Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ)) := by
                rw [← Real.exp_natCast_mul, mul_comm]
        have hchF_pos : (0 : ℝ) < (((N₁ - Fσ).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hchN1_pos : (0 : ℝ) < ((N₁.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hmul := mul_le_mul_of_nonneg_right (le_trans hpow hpow2) (div_nonneg hchF_pos.le hchN1_pos.le)
        rwa [div_mul_div_comm, mul_comm (((N₁ - F').choose m : ℕ) : ℝ), ← div_mul_div_comm, div_self hchF_pos.ne', one_mul] at hmul
      calc (((N₁ - F').choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
          ≤ Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) * ((((N₁ - F').choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := hstep1
        _ ≤ Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
            * (Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ)) * ((((N₁ - Fσ).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
        _ = _ := by ring
    -- Step 3 (`N → N + n = N₁` at fixed `Fσ, m`) via `choose_add_N_div_le_exp`!
    have hstep3 : (((N₁ - Fσ).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)
        ≤ Real.exp (p_n * s + 70) * ((((N - Fσ).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
      rw [hN1_eq]
      have hadd := choose_add_N_div_le_exp (N := N) (F := Fσ) (m := m) (r := n) hFm_lt
      refine le_trans hadd (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
      have hkq : (k : ℝ) / q₁ ≤ (n : ℝ) * s / Real.log (n : ℝ) := by
        have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q₁ * s₁ := by linarith only [(abs_le.mp hqs1_close).1, hlogk_ge3, hlogn12]
        have hs1_le2s : s₁ ≤ 2 * s := by
          have hdiff : s₁ - s = 1 / (k : ℝ) := by dsimp only [s₁, s]; push_cast; ring
          have h1k : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast hk1
          nlinarith only [hdiff, h1k, hs_lo, hlogn12]
        have hq_s : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ q₁ * s := by nlinarith only [hqs_ge, hs1_le2s, hq1_pos]
        have h1 : (k : ℝ) / q₁ = (n : ℝ) * s / (q₁ * s ^ 2) := by dsimp only [s]; field_simp [hq1_pos.ne', hk_pos.ne', hn_pos.ne']
        rw [h1]; refine div_le_div_of_nonneg_left (by positivity) hlogn_pos ?_
        have hsq : q₁ * s ^ 2 = (q₁ * s) * s := by ring
        rw [hsq]; nlinarith only [hq_s, hs_lo, hlogn12]
      have hNFm_ge' : (1 - 3 / Real.log (n : ℝ)) * (N : ℝ) ≤ ((N - Fσ - m : ℕ) : ℝ) := by
        have hFσ_log : (Fσ : ℝ) ≤ (1 / Real.log (n : ℝ)) * (N : ℝ) := by
          have hk_ge_log : 4 * Real.log (n : ℝ) ≤ (k : ℝ) := by
            have hb : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
              rw [Real.log_rpow hn_pos] at h; linarith
            have hc : (24 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
              le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
            have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
            have h1 : 4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith only [hb, hc, hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
            exact le_trans h1 (le_trans (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num)) hk_lo)
          have hF_ns : (Fσ : ℝ) ≤ (n : ℝ) * s := by
            have h2 : (3 / 2 : ℝ) * ((n : ℝ) * s / Real.log (n : ℝ)) ≤ (n : ℝ) * s / 2 := by
              rw [← mul_div_assoc, div_le_iff₀ hlogn_pos]
              have hns : 0 < (n : ℝ) * s := mul_pos hn_pos hs_pos
              nlinarith only [hlogn12, hns]
            linarith only [hFσ_ub, hkq, h2]
          have h1 : (n : ℝ) * s ≤ ((n : ℝ) ^ 2 / 4) / Real.log (n : ℝ) := by
            rw [le_div_iff₀ hlogn_pos]
            have hrw : (n : ℝ) * s * Real.log (n : ℝ) = (n : ℝ) ^ 2 * (Real.log (n : ℝ) / (k : ℝ)) := by dsimp only [s]; ring
            rw [hrw]; have hlk4 : Real.log (n : ℝ) / (k : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hk_ge_log]
            nlinarith only [hlk4, sq_nonneg (n : ℝ)]
          have h2 : ((n : ℝ) ^ 2 / 4) / Real.log (n : ℝ) ≤ (N : ℝ) / Real.log (n : ℝ) := div_le_div_of_nonneg_right hN_ge hlogn_pos.le
          linarith only [hF_ns, h1, h2, show (N : ℝ) / Real.log (n : ℝ) = (1 / Real.log (n : ℝ)) * (N : ℝ) by ring]
        have hm_log : (m : ℝ) ≤ (2 / Real.log (n : ℝ)) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hpn_sm
        rw [Nat.cast_sub (by omega : m ≤ N - Fσ), Nat.cast_sub (by omega : Fσ ≤ N)]
        have hrw : (1 - 3 / Real.log (n : ℝ)) * (N : ℝ) = (N : ℝ) - (1 / Real.log (n : ℝ)) * (N : ℝ) - (2 / Real.log (n : ℝ)) * (N : ℝ) := by ring
        linarith only [hFσ_log, hm_log, hrw]
      have hFσ_le_close : (Fσ : ℝ) ≤ (1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) := by
        linarith only [hFσ_ub, hkq, show (1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) = (n : ℝ) * s / 2 + (3 / 2 : ℝ) * ((n : ℝ) * s / Real.log (n : ℝ)) by ring]
      have hN_lb : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (N : ℝ) := by
        rw [choose_two_cast]
        have h1n : 1 / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos (Real.log_le_self hn_pos.le)
        have hrew : (n : ℝ) * ((n : ℝ) - 1) / 2 = (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by field_simp [hn_pos.ne']
        rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith only [h1n]) (by positivity)
      have h1m3 : 0 < 1 - 3 / Real.log (n : ℝ) := by
        have : 3 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
        linarith only [this]
      have h1m1 : 0 < 1 - 1 / Real.log (n : ℝ) := by
        have hpos : (0 : ℝ) < 2 / Real.log (n : ℝ) := by positivity
        linarith only [h1m3, hpos, show 1 - 1 / Real.log (n : ℝ) = (1 - 3 / Real.log (n : ℝ)) + 2 / Real.log (n : ℝ) by ring]
      have hbound : (n : ℝ) * ((m : ℝ) * (Fσ : ℝ) / ((N : ℝ) * ((N - Fσ - m : ℕ) : ℝ)))
          ≤ ((1 + 3 / Real.log (n : ℝ)) / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)))) * (p_n * s) := by
        have h1 : (n : ℝ) * ((m : ℝ) * (Fσ : ℝ) / ((N : ℝ) * ((N - Fσ - m : ℕ) : ℝ)))
            = p_n * ((n : ℝ) * (Fσ : ℝ) / ((N - Fσ - m : ℕ) : ℝ)) := by dsimp only [p_n]; ring
        rw [h1]
        have hden : (1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ ((N - Fσ - m : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hN_lb h1m3.le; linarith only [this, hNFm_ge']
        have h2 : (n : ℝ) * (Fσ : ℝ) / ((N - Fσ - m : ℕ) : ℝ)
            ≤ ((n : ℝ) * ((1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2)))
              / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hFσ_le_close hn_pos.le) (by positivity) hden
        have hrew : ((n : ℝ) * ((1 + 3 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2)))
              / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
            = ((1 + 3 / Real.log (n : ℝ)) / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)))) * s := by
          field_simp [hn_pos.ne', h1m3.ne', h1m1.ne']
        rw [hrew] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hpn_pos.le
        linarith only [h3, show p_n * (((1 + 3 / Real.log (n : ℝ)) / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)))) * s)
          = ((1 + 3 / Real.log (n : ℝ)) / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)))) * (p_n * s) by ring]
      have hcoeff : (1 + 3 / Real.log (n : ℝ)) / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) ≤ 1 + 10 / Real.log (n : ℝ) := by
        rw [div_le_iff₀ (mul_pos h1m3 h1m1)]
        set u := 1 / Real.log (n : ℝ)
        have hinv : u ≤ 1 / 100 := by dsimp only [u]; rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
        have hinv_nn : 0 ≤ u := by dsimp only [u]; positivity
        have hrew : (1 + 10 * u) * ((1 - 3 * u) * (1 - u)) - (1 + 3 * u) = u * (3 - 37 * u + 30 * u ^ 2) := by ring
        have hpos : 0 ≤ u * (3 - 37 * u + 30 * u ^ 2) := mul_nonneg hinv_nn (by nlinarith only [hinv, hinv_nn, sq_nonneg u])
        have h3u : 3 / Real.log (n : ℝ) = 3 * u := by dsimp only [u]; ring
        have h10u : 10 / Real.log (n : ℝ) = 10 * u := by dsimp only [u]; ring
        rw [h3u, h10u]; linarith only [hrew, hpos]
      have h10ps : (10 / Real.log (n : ℝ)) * (p_n * s) ≤ 70 := by
        have h1 := mul_le_mul_of_nonneg_left hps_le7 (show 0 ≤ 10 / Real.log (n : ℝ) by positivity)
        have hrw : 10 / Real.log (n : ℝ) * (7 * Real.log (n : ℝ)) = 70 := by field_simp [hlogn_pos.ne']; ring
        linarith only [h1, hrw]
      have h70 : (1 + 10 / Real.log (n : ℝ)) * (p_n * s) ≤ p_n * s + 70 := by
        linarith only [h10ps, show (1 + 10 / Real.log (n : ℝ)) * (p_n * s) = p_n * s + (10 / Real.log (n : ℝ)) * (p_n * s) by ring]
      exact le_trans hbound (le_trans (mul_le_mul_of_nonneg_right hcoeff (by positivity)) h70)
    -- Sum `exp(-q_base * a_{c₀})` over `c₀ : Fin k` using `exp_neg_le_one_sub_add_four_sq`!
    have hsum_c : ∑ c₀ : Fin k, Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ))
        ≤ 2 * (k : ℝ) * Real.exp (-q_base * s) := by
      have hfac : ∑ c₀ : Fin k, Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ))
          = Real.exp (-q_base * s) * ∑ c₀ : Fin k, Real.exp (-(q_base * (((colorClassFinset σ c₀).card : ℝ) - s))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₀ _ => ?_; rw [← Real.exp_add]; congr 1; ring
      rw [hfac, mul_comm (2 * (k : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hpt : ∀ c₀ : Fin k, Real.exp (-(q_base * (((colorClassFinset σ c₀).card : ℝ) - s)))
          ≤ 1 - q_base * (((colorClassFinset σ c₀).card : ℝ) - s) + 4 * (q_base * (((colorClassFinset σ c₀).card : ℝ) - s)) ^ 2 := by
        intro c₀
        refine exp_neg_le_one_sub_add_four_sq ?_
        have hcap := (abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c₀)).1
        have hm := mul_le_mul_of_nonneg_left hcap hqbase_pos.le
        linarith only [hm, hqt_le2]
      have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun c₀ _ => hpt c₀
      have hsum_0 : ∑ c₀ : Fin k, (((colorClassFinset σ c₀).card : ℝ) - s) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have htot : ∑ c₀ : Fin k, ((colorClassFinset σ c₀).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
        rw [htot]; dsimp only [s]; field_simp [hk_pos.ne']; ring
      have hL2 := (Finset.mem_filter.mp hσ).2.2
      have hsum_rhs : ∑ c₀ : Fin k, (1 - q_base * (((colorClassFinset σ c₀).card : ℝ) - s) + 4 * (q_base * (((colorClassFinset σ c₀).card : ℝ) - s)) ^ 2)
          = (k : ℝ) + 4 * q_base ^ 2 * ∑ c₀ : Fin k, (((colorClassFinset σ c₀).card : ℝ) - s) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, hsum_0, mul_zero, sub_zero]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_rhs] at hsum_le
      have h4q : 4 * q_base ^ 2 * (3 * (k : ℝ) / q₁) ≤ (k : ℝ) := by
        have hq2 : q_base ^ 2 ≤ q_base * q₁ := by rw [sq]; exact mul_le_mul_of_nonneg_left hqbase_le_q1 hqbase_pos.le
        have h1 : 4 * q_base ^ 2 * (3 * (k : ℝ) / q₁) ≤ 12 * q_base * (k : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hq2 (show 0 ≤ 4 * (3 * (k : ℝ) / q₁) by positivity)
          have hrw1 : q_base ^ 2 * (4 * (3 * (k : ℝ) / q₁)) = 4 * q_base ^ 2 * (3 * (k : ℝ) / q₁) := by ring
          have hrw2 : q_base * q₁ * (4 * (3 * (k : ℝ) / q₁)) = 12 * q_base * (k : ℝ) := by field_simp [hq1_pos.ne']; ring
          linarith only [hm, hrw1, hrw2]
        have hq12 : 12 * q_base ≤ 1 := by
          have hq3 : q_base ≤ 3 / Real.log (n : ℝ) :=
            le_trans hqbase_le_q1 (le_trans hq1_le_3log (div_le_div_of_nonneg_left (by norm_num) hlogn_pos hlogn1_ge))
          have h36 : 36 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          linarith only [hq3, h36, show 12 * (3 / Real.log (n : ℝ)) = 36 / Real.log (n : ℝ) by ring]
        nlinarith only [h1, hq12, hk_pos]
      have hL2' : ∑ c₀ : Fin k, (((colorClassFinset σ c₀).card : ℝ) - s) ^ 2 ≤ 3 * (k : ℝ) / q₁ := hL2
      have hm := mul_le_mul_of_nonneg_left hL2' (show 0 ≤ 4 * q_base ^ 2 by positivity)
      linarith only [hsum_le, hm, h4q]
    -- Combine Steps 1, 2, 3 and `hsum_c`!
    have hcomb_σ : ∑ c₀ : Fin k, (((N₁ - (Fσ + (colorClassFinset σ c₀).card)).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
        ≤ Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
          * (2 * (k : ℝ) * Real.exp (-q_base * s))
          * Real.exp (p_n * s + 70)
          * ((((N - Fσ).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun (c₀ : Fin k) _ => hstep12 c₀
      have hfac : ∑ c₀ : Fin k, Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
            * Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ))
            * ((((N₁ - Fσ).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ))
          = Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
            * (∑ c₀ : Fin k, Real.exp (-q_base * ((colorClassFinset σ c₀).card : ℝ)))
            * ((((N₁ - Fσ).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac] at h1
      have h2 := mul_le_mul_of_nonneg_left hsum_c
        (Real.exp_pos (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))).le
      have h3 := mul_le_mul h2 hstep3 (by positivity) (by positivity)
      linarith only [h1, h3, show Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) * (2 * (k : ℝ) * Real.exp (-q_base * s))
        * (Real.exp (p_n * s + 70) * ((((N - Fσ).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)))
        = Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) * (2 * (k : ℝ) * Real.exp (-q_base * s))
          * Real.exp (p_n * s + 70) * ((((N - Fσ).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) by ring]
    refine le_trans hcomb_σ (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h2k : 2 * (k : ℝ) = Real.exp (Real.log 2 + Real.log (k : ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hk_pos]
    rw [h2k, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith only [hqn_sub_qbase, hlog2]
  -- Finish `Z_all_gnm (n + 1) m₁ k ≤ 2 * exp(... + 75) * Z_all_gnm n m k ≤ exp(... + 80) * Z_all_gnm n m k`!
  have h1 := div_le_div_of_nonneg_right hsum_T' (Nat.cast_nonneg k.factorial)
  rw [mul_div_assoc, ← Z_all_gnm_eq_div_factorial] at h1
  have h2 := le_trans hZall_le_2T (mul_le_mul_of_nonneg_left h1 (by norm_num))
  rw [← mul_assoc] at h2
  have hZnn : 0 ≤ Z_all_gnm n m k := by
    rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
  refine le_trans h2 (mul_le_mul_of_nonneg_right ?_ hZnn)
  have h2e : (2 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  calc 2 * Real.exp (Real.log (k : ℝ) - q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 75)
      ≤ Real.exp 5 * Real.exp (Real.log (k : ℝ) - q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 75) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = Real.exp (Real.log (k : ℝ) - q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ### Part 4: Exact `n → n + 1` Upper Bounds for `Z_eq_gnm` (Regimes A, B, C) -/

/-- Exact combinatorial ratio for `(equitableColorings n k).card / C(k, n % k)` under `n → n + 1`
(valid uniformly for BOTH `n % k + 1 < k` and wrap-around `n % k + 1 = k`!). -/
lemma card_equitableColorings_div_choose_succ_n {n k : ℕ} (hk1 : 1 ≤ k) :
    ((equitableColorings (n + 1) k).card : ℝ) / ((k.choose ((n + 1) % k) : ℕ) : ℝ)
      = (((n + 1 : ℕ) : ℝ) / ((n / k + 1 : ℕ) : ℝ))
        * (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ)) := by
  have hcc := card_equitableColorings_succ_n (n := n) hk1
  dsimp only at hcc
  set s0 := n / k
  set r := n % k
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv : k * s0 + r = n := by have := Nat.div_add_mod n k; omega
  have hs0_pos : (0 : ℝ) < ((s0 + 1 : ℕ) : ℝ) := by positivity
  by_cases hlast : r + 1 < k
  · have hmod : (n + 1) % k = r + 1 := by
      have : n + 1 = k * s0 + (r + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    rw [hmod]
    have hcard : ((equitableColorings (n + 1) k).card : ℝ) * (((r + 1 : ℕ) : ℝ) * ((s0 + 1 : ℕ) : ℝ))
        = ((equitableColorings n k).card : ℝ) * (((n + 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) := by
      exact_mod_cast hcc.1 hlast
    have hch : ((k.choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)
        = ((k.choose r : ℕ) : ℝ) * ((k - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq k r
    have hch1_pos : (0 : ℝ) < ((k.choose (r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch0_pos : (0 : ℝ) < ((k.choose r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_mul_div_comm, div_eq_div_iff hch1_pos.ne' (mul_ne_zero hs0_pos.ne' hch0_pos.ne')]
    have hmul : ((equitableColorings (n + 1) k).card : ℝ) * (((s0 + 1 : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ))
        = (((n + 1 : ℕ) : ℝ) * ((equitableColorings n k).card : ℝ)) * ((k.choose (r + 1) : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) := by
      calc ((equitableColorings (n + 1) k).card : ℝ) * (((s0 + 1 : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ))
          = (((equitableColorings (n + 1) k).card : ℝ) * (((r + 1 : ℕ) : ℝ) * ((s0 + 1 : ℕ) : ℝ))) * (((k.choose r : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) := by ring
        _ = (((equitableColorings n k).card : ℝ) * (((n + 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ))) * (((k.choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by rw [hcard, hch]
        _ = (((n + 1 : ℕ) : ℝ) * ((equitableColorings n k).card : ℝ)) * ((k.choose (r + 1) : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hr1_pos.ne' hkr_pos.ne') hmul
  · have hr_eq : r + 1 = k := by omega
    have hn1_nat : n + 1 = k * (s0 + 1) := by nlinarith only [hdiv, hr_eq]
    have hmod : (n + 1) % k = 0 := by
      rw [hn1_nat, Nat.mul_mod_right]
    rw [hmod, Nat.choose_zero_right, Nat.cast_one, div_one, hcc.2 hr_eq]
    have hchk : k.choose r = k := by
      have hrsub : r = k - 1 := by omega
      rw [hrsub, Nat.choose_symm (by omega : 1 ≤ k), Nat.choose_one_right]
    rw [hchk]
    have hn1_eq : ((n + 1 : ℕ) : ℝ) = (k : ℝ) * ((s0 + 1 : ℕ) : ℝ) := by exact_mod_cast hn1_nat
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [hn1_eq]; field_simp [hs0_pos.ne', hk_pos.ne']

/-- **Unified `n → n + 1` Hypergeometric Ratio Bound for Equitable Colorings:**
For `n ≥ 10000`, `1 ≤ k ≤ n`, `m ≤ m₁ < C(n+1, 2)`, `m / C(n, 2) ≤ 2 / log n`, `k ≥ n^{1/3}`,
and `q_n * s ≤ 7 * log n`:
`(C(N₁ - F_eq(n+1, k), m₁) / C(N₁, m₁)) ≤ exp(-q_n * s + p_n * s - (m₁ - m) * ((s - 1) / (n + 1)) + 80) * (C(N - F_eq(n, k), m) / C(N, m))`. -/
lemma eq_hypergeom_succ_n_le {n m m₁ k : ℕ}
    (hn : 10000 ≤ n) (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hm1 : 1 ≤ m) (hmm1 : m ≤ m₁) (hm1_lt : m₁ < (n + 1).choose 2)
    (hpn_sm : (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hqs_le7 : (-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 7 * Real.log (n : ℝ)) :
    let N := n.choose 2
    let N₁ := (n + 1).choose 2
    let p_n : ℝ := (m : ℝ) / (N : ℝ)
    let q_n : ℝ := -Real.log (1 - p_n)
    let s : ℝ := (n : ℝ) / (k : ℝ)
    (((N₁ - equitableMonoPairs (n + 1) k).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
      ≤ Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
        * ((((N - equitableMonoPairs n k).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
  intro N N₁ p_n q_n s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hs_pos : 0 < s := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN1_eq : N₁ = N + n := by
    dsimp only [N₁, N]; rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by rw [hN1_eq]; positivity
  set F := equitableMonoPairs n k
  set F₁ := equitableMonoPairs (n + 1) k
  set s0 := n / k
  have hF1_eq : F₁ = F + s0 := equitableMonoPairs_succ_n hk1
  have hF_ub2 : (F : ℝ) ≤ (n : ℝ) * s / 2 := by
    have hsq := equitableMonoPairs_sq_identity (n := n) hk1
    have hr_lt : n % k < k := Nat.mod_lt n hk1
    have hr : (n % k) * (k - n % k) ≤ k * k := Nat.mul_le_mul hr_lt.le (Nat.sub_le k _)
    have hr_kn : (n % k) * (k - n % k) ≤ k * n := le_trans hr (Nat.mul_le_mul_left k hkn)
    have hnat : k * (2 * F) ≤ n ^ 2 := by nlinarith only [hsq, hr_kn]
    have hR : (k : ℝ) * (2 * (F : ℝ)) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    have hd := div_le_div_of_nonneg_right hR hk_pos.le
    rw [mul_div_cancel_left₀ _ hk_pos.ne', sq (n : ℝ), mul_div_assoc] at hd
    dsimp only [s]; linarith only [hd]
  have hk_ge_log : 4 * Real.log (n : ℝ) ≤ (k : ℝ) := by
    have hb : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
      rw [Real.log_rpow hn_pos] at h; linarith
    have hc : (24 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
    have hsp : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    exact le_trans (by nlinarith only [hb, hc, hsp, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]) hk_lo
  have hF_log : (F : ℝ) ≤ (1 / Real.log (n : ℝ)) * (N : ℝ) := by
    have h1 : (n : ℝ) * s / 2 ≤ ((n : ℝ) ^ 2 / 4) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogn_pos]
      have hrw : (n : ℝ) * s / 2 * Real.log (n : ℝ) = (n : ℝ) ^ 2 * (Real.log (n : ℝ) / (2 * (k : ℝ))) := by dsimp only [s]; ring
      rw [hrw]
      have hlk : Real.log (n : ℝ) / (2 * (k : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk_ge_log]
      nlinarith only [hlk, sq_nonneg (n : ℝ)]
    have h2 : ((n : ℝ) ^ 2 / 4) / Real.log (n : ℝ) ≤ (N : ℝ) / Real.log (n : ℝ) := div_le_div_of_nonneg_right hN_ge hlogn_pos.le
    linarith only [hF_ub2, h1, h2, show (N : ℝ) / Real.log (n : ℝ) = (1 / Real.log (n : ℝ)) * (N : ℝ) by ring]
  have hm_log : (m : ℝ) ≤ (2 / Real.log (n : ℝ)) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hpn_sm
  have hFm_lt : F + m < N := by
    have h3 : (3 / Real.log (n : ℝ)) < 1 := by rw [div_lt_one hlogn_pos]; linarith only [hlogn12]
    have hsum : (F : ℝ) + (m : ℝ) < (N : ℝ) := by
      have hrew : (1 / Real.log (n : ℝ)) * (N : ℝ) + (2 / Real.log (n : ℝ)) * (N : ℝ) = (3 / Real.log (n : ℝ)) * (N : ℝ) := by ring
      nlinarith only [hF_log, hm_log, h3, hN_pos, hrew]
    exact_mod_cast (show ((F + m : ℕ) : ℝ) < (N : ℝ) by push_cast; exact hsum)
  have hpn_pos : 0 < p_n := div_pos (Nat.cast_pos.mpr hm1) hN_pos
  have hpn_lt1 : p_n < 1 := lt_of_le_of_lt hpn_sm (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12])
  have hqn_ge_pn : p_n ≤ q_n := by
    dsimp only [q_n]; linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - p_n by linarith only [hpn_lt1])]
  have hps_le7 : p_n * s ≤ 7 * Real.log (n : ℝ) := le_trans (mul_le_mul_of_nonneg_right hqn_ge_pn hs_pos.le) hqs_le7
  set p_base : ℝ := (m : ℝ) / (N₁ : ℝ)
  set q_base : ℝ := -Real.log (1 - p_base)
  have hpbase_lt1 : p_base < 1 := by
    dsimp only [p_base]; rw [div_lt_one hN1_pos]; exact_mod_cast (show m < N₁ by omega)
  have hqn_le3 : q_n ≤ 3 / Real.log (n : ℝ) := by
    have hpn_half : p_n ≤ 1 / 2 := le_trans hpn_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
    have h1 := le_log_one_sub_quad hpn_pos.le hpn_half
    have hpn2 : p_n ^ 2 ≤ p_n / 2 := by nlinarith only [hpn_pos, hpn_half]
    have h32 : (3 / 2 : ℝ) * (2 / Real.log (n : ℝ)) = 3 / Real.log (n : ℝ) := by ring
    dsimp only [q_n]; linarith only [h1, hpn2, hpn_sm, h32]
  -- Step 1 (`m → m₁` on `n + 1` vertices):
  have hstep1 : (((N₁ - F₁).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
      ≤ Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
        * ((((N₁ - F₁).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by
    have hfrac_ge : (s - 1) / ((n + 1 : ℕ) : ℝ) ≤ (F₁ : ℝ) / (N₁ : ℝ) := by
      have h1 := equitableMonoPairs_div_choose_ge (n := n + 1) (k := k) (by omega) hk1
      have h2 : s ≤ ((n + 1 : ℕ) : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk_pos.le
      exact le_trans (div_le_div_of_nonneg_right (by linarith only [h2]) hn1_pos.le) h1
    set Δm := m₁ - m
    have hadd : m + Δm = m₁ := Nat.add_sub_cancel' hmm1
    rw [← hadd]
    have hexp1 : Real.exp (-((F₁ : ℝ) / (N₁ : ℝ))) ≤ Real.exp (-((s - 1) / ((n + 1 : ℕ) : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hfrac_ge])
    induction Δm with
    | zero => simp
    | succ j ih =>
      rw [show m + (j + 1) = (m + j) + 1 by omega]
      have hs := choose_sub_succ_div_le_exp (n := n + 1) (k := k) (m := m + j) (F := F₁) le_rfl
      have hre : Real.exp (-((s - 1) / ((n + 1 : ℕ) : ℝ))) * Real.exp (-(j : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
          = Real.exp (-((j + 1 : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc (((N₁ - F₁).choose (m + j + 1) : ℕ) : ℝ) / ((N₁.choose (m + j + 1) : ℕ) : ℝ)
          ≤ Real.exp (-((F₁ : ℝ) / (N₁ : ℝ))) * ((((N₁ - F₁).choose (m + j) : ℕ) : ℝ) / ((N₁.choose (m + j) : ℕ) : ℝ)) := hs
        _ ≤ Real.exp (-((s - 1) / ((n + 1 : ℕ) : ℝ))) * (Real.exp (-(j : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) * ((((N₁ - F₁).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ))) :=
            mul_le_mul hexp1 ih (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-((j + 1 : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))) * ((((N₁ - F₁).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by rw [← mul_assoc, hre]
  -- Step 2 (`F → F + s0 = F₁` at fixed `N₁, m`):
  have hstep2 : (((N₁ - F₁).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)
      ≤ Real.exp (-q_n * s + 5) * ((((N₁ - F).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)) := by
    have hs0_le_n : s0 ≤ n := Nat.div_le_self n k
    have hF1_lt : s0 + m ≤ N₁ - F := by omega
    have hpow := choose_sub_div_choose_le_pow_base (M := N₁ - F) (m := m) (a := s0) hF1_lt
    rw [show N₁ - F - s0 = N₁ - F₁ by omega] at hpow
    have hbase_le : 1 - (m : ℝ) / ((N₁ - F : ℕ) : ℝ) ≤ 1 - p_base := by
      dsimp only [p_base]
      have h1 : (m : ℝ) / (N₁ : ℝ) ≤ (m : ℝ) / ((N₁ - F : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le N₁ F)
      linarith only [h1]
    have hbase_nn : 0 ≤ 1 - (m : ℝ) / ((N₁ - F : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show m ≤ N₁ - F by omega)
    have hpow2 : (1 - (m : ℝ) / ((N₁ - F : ℕ) : ℝ)) ^ s0 ≤ Real.exp (-q_base * (s0 : ℝ)) := by
      calc (1 - (m : ℝ) / ((N₁ - F : ℕ) : ℝ)) ^ s0
          ≤ (1 - p_base) ^ s0 := pow_le_pow_left₀ hbase_nn hbase_le _
        _ = (Real.exp (-q_base)) ^ s0 := by dsimp only [q_base]; rw [neg_neg, Real.exp_log (by linarith only [hpbase_lt1])]
        _ = Real.exp (-q_base * (s0 : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
    have hq_diff : -q_base * (s0 : ℝ) ≤ -q_n * s + 5 := by
      have hs0_ge : s - 1 ≤ (s0 : ℝ) := by
        have hdiv : k * s0 + n % k = n := by have := Nat.div_add_mod n k; omega
        have hr_lt : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.mod_lt n hk1
        have hR : (k : ℝ) * (s0 : ℝ) + ((n % k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
        dsimp only [s]; rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; nlinarith only [hR, hr_lt]
      have hqb_le_qn : q_base ≤ q_n := by
        dsimp only [q_base, q_n, p_base, p_n]
        have h1 : (m : ℝ) / (N₁ : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m) hN_pos (by rw [hN1_eq]; push_cast; linarith)
        have h2 : 1 - (m : ℝ) / (N : ℝ) ≤ 1 - (m : ℝ) / (N₁ : ℝ) := by linarith only [h1]
        have h3 := Real.log_le_log (by linarith only [hpn_lt1]) h2
        linarith only [h3]
      have hqn_sub_qb : (q_n - q_base) * s ≤ 1 := by
        have h1 : q_n - q_base ≤ (p_n - p_base) / (1 - p_n) := by
          dsimp only [q_n, q_base]
          have hlog := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 - p_base by linarith only [hpbase_lt1]) (show 0 < 1 - p_n by linarith only [hpn_lt1]))
          rw [Real.log_div (by linarith only [hpbase_lt1]) (by linarith only [hpn_lt1])] at hlog
          have hrw : (1 - p_base) / (1 - p_n) - 1 = (p_n - p_base) / (1 - p_n) := by field_simp [(show 1 - p_n ≠ 0 by linarith only [hpn_lt1])]; ring
          linarith only [hlog, hrw]
        have h2 : p_n - p_base ≤ 4 * p_n / (n : ℝ) := by
          dsimp only [p_n, p_base]
          have hrew : (m : ℝ) / (N : ℝ) - (m : ℝ) / (N₁ : ℝ) = ((m : ℝ) / (N : ℝ)) * ((n : ℝ) / (N₁ : ℝ)) := by
            rw [hN1_eq]; push_cast; field_simp [hN_pos.ne', (show (N : ℝ) + (n : ℝ) ≠ 0 by positivity)]; ring
          rw [hrew]
          have h3 : (n : ℝ) / (N₁ : ℝ) ≤ 4 / (n : ℝ) := by
            rw [div_le_div_iff₀ hN1_pos hn_pos]; rw [hN1_eq]; push_cast; nlinarith only [hN_ge, hn_pos]
          have hm := mul_le_mul_of_nonneg_left h3 hpn_pos.le
          linarith only [hm, show (m : ℝ) / (N : ℝ) * (4 / (n : ℝ)) = 4 * ((m : ℝ) / (N : ℝ)) / (n : ℝ) by ring]
        have h1p : (1 / 2 : ℝ) ≤ 1 - p_n := by
          have : p_n ≤ 1 / 2 := le_trans hpn_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
          linarith only [this]
        have h3 : (q_n - q_base) * s ≤ 8 * (p_n * s) / (n : ℝ) := by
          have ha : (p_n - p_base) / (1 - p_n) ≤ 8 * p_n / (n : ℝ) := by
            have hnn : 0 ≤ p_n - p_base := by
              dsimp only [p_n, p_base]; rw [sub_nonneg]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hN_pos (by rw [hN1_eq]; push_cast; linarith)
            have hb : (p_n - p_base) / (1 - p_n) ≤ (p_n - p_base) / (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left hnn (by norm_num) h1p
            linarith only [hb, h2, show (p_n - p_base) / (1 / 2 : ℝ) = 2 * (p_n - p_base) by ring,
              show 2 * (4 * p_n / (n : ℝ)) = 8 * p_n / (n : ℝ) by ring]
          have hm := mul_le_mul_of_nonneg_right (le_trans h1 ha) hs_pos.le
          linarith only [hm, show 8 * p_n / (n : ℝ) * s = 8 * (p_n * s) / (n : ℝ) by ring]
        have h4 : 8 * (p_n * s) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          have hln : 56 * Real.log (n : ℝ) ≤ (n : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 100 by positivity)
            have h1' : Real.log (n : ℝ) ≤ Real.log 100 + (n : ℝ) / 100 := by
              rw [Real.log_div hn_pos.ne' (by norm_num)] at h; linarith
            have hl100 : Real.log 100 ≤ 100 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)]
            have hnR : (100000 : ℝ) ≤ (n : ℝ) := le_trans (by norm_num) (le_trans hlogn12 (Real.log_le_self hn_pos.le))
            linarith only [h1', hl100, hnR]
          linarith only [hps_le7, hln]
        exact le_trans h3 h4
      have hqb_pos : 0 ≤ q_base := by
        dsimp only [q_base]; rw [neg_nonneg]
        exact Real.log_nonpos (by linarith only [hpbase_lt1]) (by linarith [show 0 ≤ p_base by dsimp only [p_base]; positivity])
      have hqb_le1 : q_base ≤ 1 := le_trans hqb_le_qn (le_trans hqn_le3 (by rw [div_le_one hlogn_pos]; linarith only [hlogn12]))
      have hm := mul_le_mul_of_nonneg_left hs0_ge hqb_pos
      nlinarith only [hm, hqb_le1, hqn_sub_qb]
    have hchF_pos : (0 : ℝ) < (((N₁ - F).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hchN1_pos : (0 : ℝ) < ((N₁.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmul := mul_le_mul_of_nonneg_right (le_trans (le_trans hpow hpow2) (Real.exp_le_exp.mpr hq_diff)) (div_nonneg hchF_pos.le hchN1_pos.le)
    rwa [div_mul_div_comm, mul_comm (((N₁ - F₁).choose m : ℕ) : ℝ), ← div_mul_div_comm, div_self hchF_pos.ne', one_mul] at hmul
  -- Step 3 (`N → N + n = N₁` at fixed `F, m`):
  have hstep3 : (((N₁ - F).choose m : ℕ) : ℝ) / ((N₁.choose m : ℕ) : ℝ)
      ≤ Real.exp (p_n * s + 75) * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
    rw [hN1_eq]
    have hadd := choose_add_N_div_le_exp (N := N) (F := F) (m := m) (r := n) hFm_lt
    refine le_trans hadd (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
    have hNFm_ge' : (1 - 3 / Real.log (n : ℝ)) * (N : ℝ) ≤ ((N - F - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ N - F), Nat.cast_sub (by omega : F ≤ N)]
      have hrw : (1 - 3 / Real.log (n : ℝ)) * (N : ℝ) = (N : ℝ) - (1 / Real.log (n : ℝ)) * (N : ℝ) - (2 / Real.log (n : ℝ)) * (N : ℝ) := by ring
      linarith only [hF_log, hm_log, hrw]
    have hN_lb : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have h1n : 1 / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos (Real.log_le_self hn_pos.le)
      have hrew : (n : ℝ) * ((n : ℝ) - 1) / 2 = (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by field_simp [hn_pos.ne']
      rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith only [h1n]) (by positivity)
    have h1m3 : 0 < 1 - 3 / Real.log (n : ℝ) := by
      have : 3 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      linarith only [this]
    have h1m1 : 0 < 1 - 1 / Real.log (n : ℝ) := by
      have hpos : (0 : ℝ) < 2 / Real.log (n : ℝ) := by positivity
      linarith only [h1m3, hpos, show 1 - 1 / Real.log (n : ℝ) = (1 - 3 / Real.log (n : ℝ)) + 2 / Real.log (n : ℝ) by ring]
    have hbound : (n : ℝ) * ((m : ℝ) * (F : ℝ) / ((N : ℝ) * ((N - F - m : ℕ) : ℝ)))
        ≤ (1 / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)))) * (p_n * s) := by
      have h1 : (n : ℝ) * ((m : ℝ) * (F : ℝ) / ((N : ℝ) * ((N - F - m : ℕ) : ℝ)))
          = p_n * ((n : ℝ) * (F : ℝ) / ((N - F - m : ℕ) : ℝ)) := by dsimp only [p_n]; field_simp [hN_pos.ne']
      rw [h1]
      have hden : (1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ ((N - F - m : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN_lb h1m3.le; linarith only [this, hNFm_ge']
      have h2 : (n : ℝ) * (F : ℝ) / ((N - F - m : ℕ) : ℝ)
          ≤ ((n : ℝ) * ((n : ℝ) * s / 2))
            / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hF_ub2 hn_pos.le) (by positivity) hden
      have hrew : ((n : ℝ) * ((n : ℝ) * s / 2))
            / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
          = (1 / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)))) * s := by
        field_simp [hn_pos.ne', h1m3.ne', h1m1.ne']
      rw [hrew] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hpn_pos.le
      linarith only [h3, show p_n * (1 / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) * s)
        = (1 / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)))) * (p_n * s) by ring]
    have hcoeff : 1 / ((1 - 3 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) ≤ 1 + 10 / Real.log (n : ℝ) := by
      rw [div_le_iff₀ (mul_pos h1m3 h1m1)]
      set u := 1 / Real.log (n : ℝ)
      have hinv : u ≤ 1 / 100 := by dsimp only [u]; rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      have hinv_nn : 0 ≤ u := by dsimp only [u]; positivity
      have hrew : (1 + 10 * u) * ((1 - 3 * u) * (1 - u)) - 1 = u * (6 - 37 * u + 30 * u ^ 2) := by ring
      have hpos : 0 ≤ u * (6 - 37 * u + 30 * u ^ 2) := mul_nonneg hinv_nn (by nlinarith only [hinv, hinv_nn, sq_nonneg u])
      have h3u : 3 / Real.log (n : ℝ) = 3 * u := by dsimp only [u]; ring
      have h10u : 10 / Real.log (n : ℝ) = 10 * u := by dsimp only [u]; ring
      rw [h3u, h10u]; linarith only [hrew, hpos]
    have h10ps : (10 / Real.log (n : ℝ)) * (p_n * s) ≤ 70 := by
      have h1 := mul_le_mul_of_nonneg_left hps_le7 (show 0 ≤ 10 / Real.log (n : ℝ) by positivity)
      have hrw : 10 / Real.log (n : ℝ) * (7 * Real.log (n : ℝ)) = 70 := by field_simp [hlogn_pos.ne']; ring
      linarith only [h1, hrw]
    have h75 : (1 + 10 / Real.log (n : ℝ)) * (p_n * s) ≤ p_n * s + 75 := by
      linarith only [h10ps, show (1 + 10 / Real.log (n : ℝ)) * (p_n * s) = p_n * s + (10 / Real.log (n : ℝ)) * (p_n * s) by ring]
    exact le_trans hbound (le_trans (mul_le_mul_of_nonneg_right hcoeff (by positivity)) h75)
  -- Combine Steps 1, 2, 3:
  have hcomb : (((N₁ - F₁).choose m₁ : ℕ) : ℝ) / ((N₁.choose m₁ : ℕ) : ℝ)
      ≤ Real.exp (-((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)))
        * (Real.exp (-q_n * s + 5) * (Real.exp (p_n * s + 75)
          * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)))) :=
    le_trans hstep1 (mul_le_mul_of_nonneg_left (le_trans hstep2 (mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos _).le)) (Real.exp_pos _).le)
  refine le_trans hcomb (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- **Regime A `n → n + 1` Bound on `Z_eq_gnm n m k / C(k, n % k)`:**
`Z_eq_gnm (n+1) m₁ k / C(k, (n+1) % k) ≤ exp(log k - q_n * s + p_n * s - (m₁ - m)*((s-1)/(n+1)) + 80) * (Z_eq_gnm n m k / C(k, n % k))`. -/
lemma Z_eq_gnm_div_choose_succ_n_le {n m m₁ k : ℕ}
    (hn : 10000 ≤ n) (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hm1 : 1 ≤ m) (hmm1 : m ≤ m₁) (hm1_lt : m₁ < (n + 1).choose 2)
    (hpn_sm : (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hqs_le7 : (-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 7 * Real.log (n : ℝ)) :
    let N := n.choose 2
    let p_n : ℝ := (m : ℝ) / (N : ℝ)
    let q_n : ℝ := -Real.log (1 - p_n)
    let s : ℝ := (n : ℝ) / (k : ℝ)
    Z_eq_gnm (n + 1) m₁ k / ((k.choose ((n + 1) % k) : ℕ) : ℝ)
      ≤ Real.exp (Real.log (k : ℝ) - q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
        * (Z_eq_gnm n m k / ((k.choose (n % k) : ℕ) : ℝ)) := by
  intro N p_n q_n s
  rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
    gnmExp_equitableColoringCount hk1, gnmExp_equitableColoringCount hk1]
  have hhyp := eq_hypergeom_succ_n_le hn hlogn12 hn001 hk1 hkn hm1 hmm1 hm1_lt hpn_sm hk_lo hqs_le7
  dsimp only at hhyp
  have hcard := card_equitableColorings_div_choose_succ_n (n := n) hk1
  have hratio_le : ((n + 1 : ℕ) : ℝ) / ((n / k + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hdiv : k * (n / k) + n % k = n := by have := Nat.div_add_mod n k; omega
    have hmod : n % k < k := Nat.mod_lt n hk1
    exact_mod_cast (show n + 1 ≤ k * (n / k + 1) by nlinarith only [hdiv, hmod])
  have hrew1 : ((equitableColorings (n + 1) k).card : ℝ) * ((((n + 1).choose 2 - equitableMonoPairs (n + 1) k).choose m₁ : ℕ) : ℝ) / (((n + 1).choose 2).choose m₁ : ℝ) / (k.factorial : ℝ) / ((k.choose ((n + 1) % k) : ℕ) : ℝ)
      = (((equitableColorings (n + 1) k).card : ℝ) / ((k.choose ((n + 1) % k) : ℕ) : ℝ))
        * (((((n + 1).choose 2 - equitableMonoPairs (n + 1) k).choose m₁ : ℕ) : ℝ) / (((n + 1).choose 2).choose m₁ : ℝ)) / (k.factorial : ℝ) := by ring
  have hrew2 : ((equitableColorings n k).card : ℝ) * (((N - equitableMonoPairs n k).choose m : ℕ) : ℝ) / (N.choose m : ℝ) / (k.factorial : ℝ) / ((k.choose (n % k) : ℕ) : ℝ)
      = (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ))
        * ((((N - equitableMonoPairs n k).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) / (k.factorial : ℝ) := by ring
  rw [hrew1, hrew2, hcard]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h1 : (((n + 1 : ℕ) : ℝ) / ((n / k + 1 : ℕ) : ℝ)) * (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ))
      ≤ (k : ℝ) * (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right hratio_le (by positivity)
  have h2 := mul_le_mul h1 hhyp (by positivity) (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg k.factorial)
  refine le_trans h3 (le_of_eq ?_)
  have hk_exp : (k : ℝ) * (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ))
      = Real.exp (Real.log (k : ℝ)) * (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ)) := by
    rw [Real.exp_log hk_pos]
  rw [hk_exp]
  have hexp : Real.exp (Real.log (k : ℝ)) * Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
      = Real.exp (Real.log (k : ℝ) - q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (Real.log (k : ℝ)) * (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ))
        * (Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
          * ((((N - equitableMonoPairs n k).choose m : ℕ) : ℝ) / (N.choose m : ℝ))) / (k.factorial : ℝ)
      = (Real.exp (Real.log (k : ℝ)) * Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80))
        * (((equitableColorings n k).card : ℝ) / ((k.choose (n % k) : ℕ) : ℝ) * ((((N - equitableMonoPairs n k).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) / (k.factorial : ℝ)) := by ring
    _ = _ := by rw [hexp]

/-- **Regimes B & C `n → n + 1` Bound on `Z_eq_gnm n m k`:**
- If `n % k + 1 < k`: `Z_eq_gnm (n+1) m₁ k ≤ exp(2*log k - log (n % k + 1) - q_n*s + p_n*s - (m₁ - m)*((s-1)/(n+1)) + 80) * Z_eq_gnm n m k`.
- If `n % k + 1 = k`: `Z_eq_gnm (n+1) m₁ k ≤ exp(-q_n*s + p_n*s - (m₁ - m)*((s-1)/(n+1)) + 80) * Z_eq_gnm n m k`. -/
lemma Z_eq_gnm_succ_n_le {n m m₁ k : ℕ}
    (hn : 10000 ≤ n) (hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hm1 : 1 ≤ m) (hmm1 : m ≤ m₁) (hm1_lt : m₁ < (n + 1).choose 2)
    (hpn_sm : (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hqs_le7 : (-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 7 * Real.log (n : ℝ)) :
    let N := n.choose 2
    let p_n : ℝ := (m : ℝ) / (N : ℝ)
    let q_n : ℝ := -Real.log (1 - p_n)
    let s : ℝ := (n : ℝ) / (k : ℝ)
    (n % k + 1 < k →
      Z_eq_gnm (n + 1) m₁ k
        ≤ Real.exp (2 * Real.log (k : ℝ) - Real.log ((n % k + 1 : ℕ) : ℝ) - q_n * s + p_n * s
            - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80) * Z_eq_gnm n m k) ∧
    (n % k + 1 = k →
      Z_eq_gnm (n + 1) m₁ k
        ≤ Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
          * Z_eq_gnm n m k) := by
  intro N p_n q_n s
  have hhyp := eq_hypergeom_succ_n_le hn hlogn12 hn001 hk1 hkn hm1 hmm1 hm1_lt hpn_sm hk_lo hqs_le7
  dsimp only at hhyp
  have hcc := card_equitableColorings_succ_n (n := n) hk1
  dsimp only at hcc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  constructor
  · intro hlast
    rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
      gnmExp_equitableColoringCount hk1, gnmExp_equitableColoringCount hk1]
    have hcard_le : ((equitableColorings (n + 1) k).card : ℝ)
        ≤ ((k : ℝ) ^ 2 / ((n % k + 1 : ℕ) : ℝ)) * ((equitableColorings n k).card : ℝ) := by
      have hcard_eq : ((equitableColorings (n + 1) k).card : ℝ) * (((n % k + 1 : ℕ) : ℝ) * ((n / k + 1 : ℕ) : ℝ))
          = ((equitableColorings n k).card : ℝ) * (((n + 1 : ℕ) : ℝ) * ((k - n % k : ℕ) : ℝ)) := by
        exact_mod_cast hcc.1 hlast
      have hr1_pos : (0 : ℝ) < ((n % k + 1 : ℕ) : ℝ) := by positivity
      have hs0_pos : (0 : ℝ) < ((n / k + 1 : ℕ) : ℝ) := by positivity
      have hdiv : k * (n / k) + n % k = n := by have := Nat.div_add_mod n k; omega
      have hmod : n % k < k := Nat.mod_lt n hk1
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((n / k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n + 1 ≤ k * (n / k + 1) by nlinarith only [hdiv, hmod])
      have hkr_le : ((k - n % k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k (n % k)
      have hprod_le : ((n + 1 : ℕ) : ℝ) * ((k - n % k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * ((n / k + 1 : ℕ) : ℝ) := by
        have hm := mul_le_mul hn1_le hkr_le (by positivity) (by positivity)
        linarith only [hm, show (k : ℝ) * ((n / k + 1 : ℕ) : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 * ((n / k + 1 : ℕ) : ℝ) by ring]
      have hmul : ((equitableColorings (n + 1) k).card : ℝ) * (((n % k + 1 : ℕ) : ℝ) * ((n / k + 1 : ℕ) : ℝ))
          ≤ ((k : ℝ) ^ 2 / ((n % k + 1 : ℕ) : ℝ)) * ((equitableColorings n k).card : ℝ) * (((n % k + 1 : ℕ) : ℝ) * ((n / k + 1 : ℕ) : ℝ)) := by
        rw [hcard_eq]
        have hrw : ((k : ℝ) ^ 2 / ((n % k + 1 : ℕ) : ℝ)) * ((equitableColorings n k).card : ℝ) * (((n % k + 1 : ℕ) : ℝ) * ((n / k + 1 : ℕ) : ℝ))
            = ((equitableColorings n k).card : ℝ) * ((k : ℝ) ^ 2 * ((n / k + 1 : ℕ) : ℝ)) := by
          field_simp [hr1_pos.ne']
        rw [hrw]; exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_right hmul (mul_pos hr1_pos hs0_pos)
    have h2 := mul_le_mul hcard_le hhyp (by positivity) (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg k.factorial)
    rw [mul_div_assoc ((equitableColorings (n + 1) k).card : ℝ), mul_div_assoc ((equitableColorings n k).card : ℝ)]
    refine le_trans h3 (le_of_eq ?_)
    have hr1_pos : (0 : ℝ) < ((n % k + 1 : ℕ) : ℝ) := by positivity
    have hcoeff : (k : ℝ) ^ 2 / ((n % k + 1 : ℕ) : ℝ) = Real.exp (2 * Real.log (k : ℝ) - Real.log ((n % k + 1 : ℕ) : ℝ)) := by
      rw [Real.exp_sub, show 2 * Real.log (k : ℝ) = ((2 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hk_pos, Real.exp_log hr1_pos]
    rw [hcoeff]
    have hexp : Real.exp (2 * Real.log (k : ℝ) - Real.log ((n % k + 1 : ℕ) : ℝ))
          * Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
        = Real.exp (2 * Real.log (k : ℝ) - Real.log ((n % k + 1 : ℕ) : ℝ) - q_n * s + p_n * s
            - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * Real.log (k : ℝ) - Real.log ((n % k + 1 : ℕ) : ℝ)) * ((equitableColorings n k).card : ℝ)
          * (Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80)
            * ((((N - equitableMonoPairs n k).choose m : ℕ) : ℝ) / (N.choose m : ℝ))) / (k.factorial : ℝ)
        = (Real.exp (2 * Real.log (k : ℝ) - Real.log ((n % k + 1 : ℕ) : ℝ))
            * Real.exp (-q_n * s + p_n * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80))
          * (((equitableColorings n k).card : ℝ) * ((((N - equitableMonoPairs n k).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) / (k.factorial : ℝ)) := by ring
      _ = _ := by rw [hexp]
  · intro hlast
    rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
      gnmExp_equitableColoringCount hk1, gnmExp_equitableColoringCount hk1, hcc.2 hlast]
    have h2 := mul_le_mul_of_nonneg_left hhyp (Nat.cast_nonneg (equitableColorings n k).card)
    have h3 := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg k.factorial)
    conv_lhs => rw [mul_div_assoc]
    conv_rhs => rw [mul_div_assoc ((equitableColorings n k).card : ℝ)]
    refine le_trans h3 (le_of_eq ?_)
    ring

/-! ### Part 5: Universal Periodic-Drift Counting Lemma & Dyadic Density Transfer -/

/-- Exact residue count in a full period `Ico x (x + k)`: for `r₁ ≤ k`,
`((Ico x (x + k)).filter (fun n => n % k < r₁)).card = r₁`. -/
lemma card_filter_mod_lt_period {x k r₁ : ℕ} (hk : 0 < k) (hr₁ : r₁ ≤ k) :
    ((Finset.Ico x (x + k)).filter (fun n => n % k < r₁)).card = r₁ := by
  trans (Finset.range r₁).card
  · refine Finset.card_bij (fun n _ => n % k)
      (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) ?_ ?_
    · intro a ha b hb hmod
      have ha' := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
      have h1 := Nat.div_add_mod a k
      have h2 := Nat.div_add_mod b k
      have hq : a / k = b / k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : a / k + 1 ≤ b / k := hlt
          have : k * (a / k + 1) ≤ k * (b / k) := Nat.mul_le_mul_left k this
          nlinarith only [h1, h2, hmod, ha'.1, ha'.2, hb'.1, hb'.2, this]
        · have : b / k + 1 ≤ a / k := hgt
          have : k * (b / k + 1) ≤ k * (a / k) := Nat.mul_le_mul_left k this
          nlinarith only [h1, h2, hmod, ha'.1, ha'.2, hb'.1, hb'.2, this]
      nlinarith only [h1, h2, hq, hmod]
    · intro r hr
      have hr_lt : r < r₁ := Finset.mem_range.mp hr
      have hr_k : r < k := lt_of_lt_of_le hr_lt hr₁
      have hxk_lt : x % k < k := Nat.mod_lt x hk
      let a := if x % k ≤ r then x + (r - x % k) else x + k + r - x % k
      have ha_mem : a ∈ Finset.Ico x (x + k) := by
        dsimp only [a]; rw [Finset.mem_Ico]; split_ifs <;> omega
      have ha_mod : a % k = r := by
        have hxk := Nat.div_add_mod x k
        dsimp only [a]; split_ifs with hle
        · have heq : x + (r - x % k) = k * (x / k) + r := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_k]
        · have heq : x + k + r - x % k = k * (x / k + 1) + r := by
            have hmul : k * (x / k + 1) = k * (x / k) + k := by ring
            omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_k]
      exact ⟨a, Finset.mem_filter.mpr ⟨ha_mem, by rw [ha_mod]; exact hr_lt⟩, ha_mod⟩
  · exact Finset.card_range r₁

/-- **Universal Periodic-Drift Window Counting Lemma:**
Handles ALL 5 regimes of Theorem 1.1(c) and Theorem 1.4(b) in `G(n, p)` simultaneously!
If `f : ℕ → ℝ` drops by at least `D > 0` whenever `n % k ≥ r₁` and rises by at most `R_step ≥ 0`
whenever `n % k < r₁` on `n ∈ [a, b)`, with `2 * r₁ ≤ k` and `2 * (r₁ * R_step) ≤ (k - r₁) * D`,
then `|{n ∈ [a, b] : lo ≤ f n ≤ hi}| ≤ 4 * (hi - lo + r₁ * R_step) / D + r₁ + 1`! -/
lemma count_window_of_periodic_drift {f : ℕ → ℝ} {a b k r₁ : ℕ} {lo hi D R_step : ℝ}
    (hk : 0 < k) (h2r : 2 * r₁ ≤ k) (hD : 0 < D) (hR : 0 ≤ R_step) (hlohi : lo ≤ hi)
    (hdrift_dom : 2 * ((r₁ : ℝ) * R_step) ≤ ((k - r₁ : ℕ) : ℝ) * D)
    (hstep_rise : ∀ n, a ≤ n → n < b → n % k < r₁ → f (n + 1) ≤ f n + R_step)
    (hstep_drop : ∀ n, a ≤ n → n < b → r₁ ≤ n % k → f (n + 1) ≤ f n - D) :
    (((Finset.Icc a b).filter (fun n => lo ≤ f n ∧ f n ≤ hi)).card : ℝ)
      ≤ 4 * (hi - lo + (r₁ : ℝ) * R_step) / D + (r₁ : ℝ) + 1 := by
  set S := (Finset.Icc a b).filter (fun n => lo ≤ f n ∧ f n ≤ hi)
  by_cases hne : S.Nonempty
  · set n₁ := S.min' hne
    set n₂ := S.max' hne
    have hn1_mem : n₁ ∈ S := Finset.min'_mem S hne
    have hn2_mem : n₂ ∈ S := Finset.max'_mem S hne
    have hn1_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1_mem).1
    have hn2_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hn2_mem).1
    have hn12 : n₁ ≤ n₂ := Finset.min'_le S n₂ hn2_mem
    have hS_sub : S ⊆ Finset.Icc n₁ n₂ := fun n hn =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    have hS_card : S.card ≤ (n₂ - n₁) + 1 := by
      have h1 := Finset.card_le_card hS_sub
      rw [Nat.card_Icc] at h1; omega
    set A := (Finset.Ico n₁ n₂).filter (fun n => n % k < r₁)
    set B := (Finset.Ico n₁ n₂).filter (fun n => ¬ (n % k < r₁))
    have hAB_sum : A.card + B.card = n₂ - n₁ := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.Ico n₁ n₂) (p := fun n => n % k < r₁)
      rw [Nat.card_Ico] at h; exact h
    -- Telescoping bound `f n₂ - f n₁ ≤ A.card * R_step - B.card * D`:
    have htele : f n₂ - f n₁ ≤ (A.card : ℝ) * R_step - (B.card : ℝ) * D := by
      have hsum_eq : f n₂ - f n₁ = ∑ n ∈ Finset.Ico n₁ n₂, (f (n + 1) - f n) := by
        have haux : ∀ L : ℕ, f (n₁ + L) - f n₁ = ∑ n ∈ Finset.Ico n₁ (n₁ + L), (f (n + 1) - f n) := by
          intro L
          induction L with
          | zero => simp
          | succ L ih =>
            have hIco : Finset.Ico n₁ (n₁ + (L + 1)) = insert (n₁ + L) (Finset.Ico n₁ (n₁ + L)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp), ← ih]
            have hadd : n₁ + (L + 1) = (n₁ + L) + 1 := by omega
            rw [hadd]; ring
        have hlen : n₁ + (n₂ - n₁) = n₂ := by omega
        have h := haux (n₂ - n₁)
        rwa [hlen] at h
      rw [hsum_eq]
      have hsplit : ∑ n ∈ Finset.Ico n₁ n₂, (f (n + 1) - f n)
          = (∑ n ∈ A, (f (n + 1) - f n)) + ∑ n ∈ B, (f (n + 1) - f n) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Ico n₁ n₂) (fun n => n % k < r₁) _).symm
      rw [hsplit]
      have hA_le : ∑ n ∈ A, (f (n + 1) - f n) ≤ (A.card : ℝ) * R_step := by
        calc ∑ n ∈ A, (f (n + 1) - f n)
            ≤ ∑ _n ∈ A, R_step := Finset.sum_le_sum fun n hn => by
              have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
              linarith only [hstep_rise n (by omega) (by omega) (Finset.mem_filter.mp hn).2]
          _ = (A.card : ℝ) * R_step := by rw [Finset.sum_const, nsmul_eq_mul]
      have hB_le : ∑ n ∈ B, (f (n + 1) - f n) ≤ -((B.card : ℝ) * D) := by
        calc ∑ n ∈ B, (f (n + 1) - f n)
            ≤ ∑ _n ∈ B, (-D) := Finset.sum_le_sum fun n hn => by
              have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
              have hge : r₁ ≤ n % k := Nat.le_of_not_lt (Finset.mem_filter.mp hn).2
              linarith only [hstep_drop n (by omega) (by omega) hge]
          _ = -((B.card : ℝ) * D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      linarith only [hA_le, hB_le]
    -- Period count: `q := (n₂ - n₁) / k` satisfies `A.card ≤ (q + 1) * r₁` and `q * (k - r₁) ≤ B.card`:
    set q := (n₂ - n₁) / k
    have hq_le : n₁ + q * k ≤ n₂ := by
      have := Nat.div_mul_le_self (n₂ - n₁) k
      dsimp only [q]; omega
    have hrem_lt : n₂ ≤ n₁ + (q + 1) * k := by
      have hdm := Nat.div_add_mod (n₂ - n₁) k
      have hlt := Nat.mod_lt (n₂ - n₁) hk
      have hmul : k * q + (n₂ - n₁) % k = n₂ - n₁ := hdm
      have hmul2 : (q + 1) * k = k * q + k := by ring
      omega
    have hfull_A : ∀ j : ℕ, ((Finset.Ico n₁ (n₁ + j * k)).filter (fun n => n % k < r₁)).card = j * r₁ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hdisj : Disjoint (Finset.Ico n₁ (n₁ + j * k)) (Finset.Ico (n₁ + j * k) (n₁ + (j + 1) * k)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            rw [Finset.mem_Ico] at h1 h2; omega
        have hunion : Finset.Ico n₁ (n₁ + (j + 1) * k)
            = Finset.Ico n₁ (n₁ + j * k) ∪ Finset.Ico (n₁ + j * k) (n₁ + (j + 1) * k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_union]
          have : (j + 1) * k = j * k + k := by ring
          omega
        rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
          ih, show n₁ + (j + 1) * k = (n₁ + j * k) + k by ring,
          card_filter_mod_lt_period hk (by omega : r₁ ≤ k)]
        ring
    have hA_ub : A.card ≤ (q + 1) * r₁ := by
      have hsub : A ⊆ (Finset.Ico n₁ (n₁ + (q + 1) * k)).filter (fun n => n % k < r₁) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hrem_lt)
      exact le_trans (Finset.card_le_card hsub) (le_of_eq (hfull_A (q + 1)))
    have hB_lb : q * (k - r₁) ≤ B.card := by
      have hsub : (Finset.Ico n₁ (n₁ + q * k)).filter (fun n => ¬ (n % k < r₁)) ⊆ B :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hq_le)
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Ico n₁ (n₁ + q * k)) (p := fun n => n % k < r₁)
      rw [hfull_A q, Nat.card_Ico, Nat.add_sub_cancel_left] at hsum
      have heq : ((Finset.Ico n₁ (n₁ + q * k)).filter (fun n => ¬ (n % k < r₁))).card = q * (k - r₁) := by
        have hmul : q * r₁ + q * (k - r₁) = q * k := by rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega : r₁ ≤ k)]
        omega
      rw [← heq]; exact Finset.card_le_card hsub
    -- Combine telescoping + period bounds:
    have hfn1 : f n₁ ≤ hi := (Finset.mem_filter.mp hn1_mem).2.2
    have hfn2 : lo ≤ f n₂ := (Finset.mem_filter.mp hn2_mem).2.1
    have hA_R : (A.card : ℝ) * R_step ≤ (1 / 2 : ℝ) * ((B.card : ℝ) * D) + (r₁ : ℝ) * R_step := by
      have h1 : (A.card : ℝ) * R_step ≤ (q : ℝ) * ((r₁ : ℝ) * R_step) + (r₁ : ℝ) * R_step := by
        have hA' : (A.card : ℝ) ≤ (q : ℝ) * (r₁ : ℝ) + (r₁ : ℝ) := by exact_mod_cast (show A.card ≤ q * r₁ + r₁ by nlinarith only [hA_ub])
        have hm := mul_le_mul_of_nonneg_right hA' hR
        linarith only [hm, show ((q : ℝ) * (r₁ : ℝ) + (r₁ : ℝ)) * R_step = (q : ℝ) * ((r₁ : ℝ) * R_step) + (r₁ : ℝ) * R_step by ring]
      have h2 : (q : ℝ) * ((r₁ : ℝ) * R_step) ≤ (1 / 2 : ℝ) * ((q : ℝ) * (((k - r₁ : ℕ) : ℝ) * D)) := by
        have hm := mul_le_mul_of_nonneg_left hdrift_dom (Nat.cast_nonneg q)
        linarith only [hm]
      have h3 : (q : ℝ) * (((k - r₁ : ℕ) : ℝ) * D) ≤ (B.card : ℝ) * D := by
        have hB' : (q : ℝ) * ((k - r₁ : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_lb
        have hm := mul_le_mul_of_nonneg_right hB' hD.le
        linarith only [hm]
      linarith only [h1, h2, h3]
    have hB_ub : (B.card : ℝ) ≤ 2 * (hi - lo + (r₁ : ℝ) * R_step) / D := by
      rw [le_div_iff₀ hD]; linarith only [htele, hfn1, hfn2, hA_R]
    have hA_le_B : (A.card : ℝ) ≤ (B.card : ℝ) + (r₁ : ℝ) := by
      have h1 : A.card ≤ q * (k - r₁) + r₁ := by
        have : r₁ ≤ k - r₁ := by omega
        have : q * r₁ ≤ q * (k - r₁) := Nat.mul_le_mul_left q this
        nlinarith only [hA_ub, this]
      have h2 : A.card ≤ B.card + r₁ := le_trans h1 (Nat.add_le_add_right hB_lb r₁)
      exact_mod_cast h2
    have hS_R : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + 1 := by
      exact_mod_cast (show S.card ≤ A.card + B.card + 1 by omega)
    have h4 : 2 * (2 * (hi - lo + (r₁ : ℝ) * R_step) / D) = 4 * (hi - lo + (r₁ : ℝ) * R_step) / D := by ring
    linarith only [hS_R, hA_le_B, hB_ub, h4]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have h1 : 0 ≤ 4 * (hi - lo + (r₁ : ℝ) * R_step) / D :=
      div_nonneg (by nlinarith only [hlohi, hR, Nat.cast_nonneg (α := ℝ) r₁]) hD.le
    linarith only [h1, Nat.cast_nonneg (α := ℝ) r₁]

/-- **Dyadic Block Summation Lemma:**
If a bad predicate `B : ℕ → Prop` satisfies `|Icc a b ∩ B| ≤ C * b / G` on every dyadic block
`[a, b] ⊆ [m_lo, N₀]` with `b ≤ 2 * a`, then `|Icc 1 N₀ ∩ B| ≤ m_lo + 2 * C * N₀ / G`! -/
lemma dyadic_bad_count_le {B : ℕ → Prop} [DecidablePred B] {N₀ m_lo : ℕ} {C G : ℝ}
    (hC : 0 ≤ C) (hG : 0 < G)
    (hblock : ∀ a b : ℕ, m_lo < a → a ≤ b → b ≤ N₀ → b ≤ 2 * a →
      (((Finset.Icc a b).filter B).card : ℝ) ≤ C * (b : ℝ) / G) :
    (((Finset.Icc 1 N₀).filter B).card : ℝ) ≤ (m_lo : ℝ) + 2 * C * (N₀ : ℝ) / G := by
  have hmain : ∀ M : ℕ, M ≤ N₀ →
      (((Finset.Icc 1 M).filter B).card : ℝ) ≤ (m_lo : ℝ) + 2 * C * (M : ℝ) / G := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro hM_le
      by_cases hle : M ≤ m_lo
      · have h1 : ((Finset.Icc 1 M).filter B).card ≤ M := by
          have := Finset.card_filter_le (Finset.Icc 1 M) B
          rw [Nat.card_Icc] at this; omega
        have h2 : (((Finset.Icc 1 M).filter B).card : ℝ) ≤ (m_lo : ℝ) := by
          exact_mod_cast le_trans h1 hle
        have h3 : 0 ≤ 2 * C * (M : ℝ) / G := by positivity
        linarith only [h2, h3]
      · push Not at hle
        set M' := max m_lo (M / 2)
        have hM'_lt : M' < M := by dsimp only [M']; omega
        have hsplit : Finset.Icc 1 M = Finset.Icc 1 M' ∪ Finset.Icc (M' + 1) M := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hcard_le : ((Finset.Icc 1 M).filter B).card
            ≤ ((Finset.Icc 1 M').filter B).card + ((Finset.Icc (M' + 1) M).filter B).card := by
          rw [hsplit, Finset.filter_union]; exact Finset.card_union_le _ _
        have hrec := ih M' hM'_lt (by omega)
        have hblk := hblock (M' + 1) M (by dsimp only [M']; omega) (by omega) hM_le (by dsimp only [M']; omega)
        have hcardR : (((Finset.Icc 1 M).filter B).card : ℝ)
            ≤ (((Finset.Icc 1 M').filter B).card : ℝ) + (((Finset.Icc (M' + 1) M).filter B).card : ℝ) := by
          exact_mod_cast hcard_le
        -- Note: if `M' = m_lo`, then `((Icc 1 m_lo).filter B).card ≤ m_lo`, so we get `m_lo + C * M / G ≤ m_lo + 2 * C * M / G`!
        -- If `M' = M / 2`, then `2 * M' ≤ M`, so `2 * C * M' / G + C * M / G ≤ 2 * C * M / G`!
        by_cases hm : m_lo ≤ M / 2
        · have hM'eq : M' = M / 2 := max_eq_right hm
          have h2M' : 2 * (M' : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * M' ≤ M by omega)
          have hmul : 2 * C * (M' : ℝ) / G ≤ C * (M : ℝ) / G := by
            rw [div_le_div_iff_of_pos_right hG]; nlinarith only [h2M', hC]
          linarith only [hcardR, hrec, hblk, hmul, show C * (M : ℝ) / G + C * (M : ℝ) / G = 2 * C * (M : ℝ) / G by ring]
        · have hM'eq : M' = m_lo := max_eq_left (by omega)
          have h1 : ((Finset.Icc 1 M').filter B).card ≤ m_lo := by
            rw [hM'eq]; have := Finset.card_filter_le (Finset.Icc 1 m_lo) B
            rw [Nat.card_Icc] at this; omega
          have h1R : (((Finset.Icc 1 M').filter B).card : ℝ) ≤ (m_lo : ℝ) := by exact_mod_cast h1
          have hnn : 0 ≤ C * (M : ℝ) / G := by positivity
          linarith only [hcardR, h1R, hblk, hnn, show 2 * C * (M : ℝ) / G = C * (M : ℝ) / G + C * (M : ℝ) / G by ring]
  exact hmain N₀ le_rfl

/-! ### Part 6: Calculus-Free Edge-Increment & `q * n` Monotonicity Bounds for Smooth Density Sequences -/

/-- For `x ≥ 0` and `α ≥ 0`: `1 - α * x ≤ (1 + x) ^ (-α)` (zero-calculus via `log(1 + x) ≤ x` and `1 - t ≤ exp(-t)`). -/
lemma one_sub_mul_le_rpow_neg {x α : ℝ} (hx : 0 ≤ x) (hα : 0 ≤ α) :
    1 - α * x ≤ (1 + x) ^ (-α) := by
  have h1x : 0 < 1 + x := by linarith
  rw [Real.rpow_def_of_pos h1x]
  have hlog : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x]
  have hmul : -α * x ≤ Real.log (1 + x) * (-α) := by nlinarith only [hlog, hα]
  exact le_trans (by linarith [Real.add_one_le_exp (-α * x)]) (Real.exp_le_exp.mpr hmul)

/-- For `p(n) = n^{-β}` (`0 < β < 2/3`) and `n ≥ 100`:
`(1 - β / n) * p(n) ≤ p(n + 1)`, `(1 - β / 2) * n * p(n) - 2 ≤ m0(n + 1) - m0(n)`,
`m0(n) ≤ m0(n + 1)`, and `n * q(p(n)) ≤ (n + 1) * q(p(n + 1))`. -/
lemma poly_seq_step_bounds {β : ℝ} (hβ0 : 0 < β) (hβhi : β < 2 / 3) {n : ℕ}
    (hn : 10000 ≤ n) (hpn4 : (n : ℝ) ^ (-β) ≤ 1 / 4) :
    let p : ℕ → ℝ := fun j => (j : ℝ) ^ (-β)
    let m0 : ℕ → ℕ := fun j => Nat.floor (p j * (j.choose 2 : ℝ))
    (1 - β / (n : ℝ)) * p n ≤ p (n + 1) ∧
    (1 - β / 2) * (n : ℝ) * p n - 2 ≤ ((m0 (n + 1) : ℝ) - (m0 n : ℝ)) ∧
    m0 n ≤ m0 (n + 1) ∧
    (n : ℝ) * (-Real.log (1 - p n)) ≤ ((n + 1 : ℕ) : ℝ) * (-Real.log (1 - p (n + 1))) := by
  intro p m0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpn_pos : 0 < p n := Real.rpow_pos_of_pos hn_pos (-β)
  have hratio : (1 - β / (n : ℝ)) * p n ≤ p (n + 1) := by
    have heq : p (n + 1) = (1 + 1 / (n : ℝ)) ^ (-β) * p n := by
      dsimp only [p]
      rw [← Real.mul_rpow (by positivity) hn_pos.le]
      congr 1; push_cast; field_simp [hn_pos.ne']
    rw [heq]
    have h1 := one_sub_mul_le_rpow_neg (x := 1 / (n : ℝ)) (α := β) (by positivity) hβ0.le
    have h2 : 1 - β / (n : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ (-β) := by
      linarith only [h1, show β * (1 / (n : ℝ)) = β / (n : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right h2 hpn_pos.le
  have hN1 : ((n + 1).choose 2 : ℝ) = (n.choose 2 : ℝ) + (n : ℝ) := by
    exact_mod_cast (show (n + 1).choose 2 = n.choose 2 + n by rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]; ring)
  have hN_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := choose_two_cast n
  have hdiff_real : (1 - β / 2) * (n : ℝ) * p n - 1 ≤ p (n + 1) * ((n + 1).choose 2 : ℝ) - p n * (n.choose 2 : ℝ) := by
    rw [hN1]
    have h1 : (1 - β / (n : ℝ)) * p n * ((n.choose 2 : ℝ) + (n : ℝ)) ≤ p (n + 1) * ((n.choose 2 : ℝ) + (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    have h2 : (1 - β / (n : ℝ)) * p n * ((n.choose 2 : ℝ) + (n : ℝ)) - p n * (n.choose 2 : ℝ)
        = (1 - β / 2) * (n : ℝ) * p n - (β / 2) * p n := by
      rw [hN_eq]; field_simp [hn_pos.ne']; ring
    have hbp : (β / 2) * p n ≤ 1 := by nlinarith only [hβ0, hβhi, hpn_pos, hpn4]
    linarith only [h1, h2, hbp]
  have hm0_diff : (1 - β / 2) * (n : ℝ) * p n - 2 ≤ (m0 (n + 1) : ℝ) - (m0 n : ℝ) := by
    have h1 : p (n + 1) * ((n + 1).choose 2 : ℝ) - 1 < (m0 (n + 1) : ℝ) := by
      have := Nat.lt_floor_add_one (p (n + 1) * ((n + 1).choose 2 : ℝ)); linarith
    have h2 : (m0 n : ℝ) ≤ p n * (n.choose 2 : ℝ) := Nat.floor_le (by positivity)
    linarith only [hdiff_real, h1, h2]
  have hm0_le : m0 n ≤ m0 (n + 1) := by
    have hpos : (1 : ℝ) ≤ (1 - β / 2) * (n : ℝ) * p n := by
      have hnp : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) * p n := by
        dsimp only [p]
        have heq : (n : ℝ) * (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 - β) := by
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
        rw [heq]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith only [hβhi])
      have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h1 : (10 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by norm_num; exact_mod_cast (show 1000 ≤ n by omega)
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
      nlinarith only [hnp, h10, hβhi]
    have hge : p n * (n.choose 2 : ℝ) ≤ p (n + 1) * ((n + 1).choose 2 : ℝ) := by linarith only [hdiff_real, hpos]
    exact Nat.floor_mono hge
  have hqn_mono : (n : ℝ) * (-Real.log (1 - p n)) ≤ ((n + 1 : ℕ) : ℝ) * (-Real.log (1 - p (n + 1))) := by
    have hp1_le : p (n + 1) ≤ p n := by
      dsimp only [p]
      have h1 : (n : ℝ) ^ β ≤ ((n + 1 : ℕ) : ℝ) ^ β := Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) hβ0.le
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos β) h1
    have hp1_pos : 0 < p (n + 1) := Real.rpow_pos_of_pos hn1_pos (-β)
    have h1u : 0 < 1 - p n := by linarith only [hpn4]
    have h1v : 0 < 1 - p (n + 1) := by linarith only [hp1_le, hpn4]
    have hq_diff : (-Real.log (1 - p n)) - (-Real.log (1 - p (n + 1))) ≤ (p n - p (n + 1)) / (1 - p n) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1v h1u)
      rw [Real.log_div h1v.ne' h1u.ne'] at hlog
      have hrew : (1 - p (n + 1)) / (1 - p n) - 1 = (p n - p (n + 1)) / (1 - p n) := by field_simp [h1u.ne']; ring
      linarith only [hlog, hrew]
    have hqv_ge : p (n + 1) ≤ -Real.log (1 - p (n + 1)) := by
      linarith [Real.log_le_sub_one_of_pos h1v]
    have h1u_ge : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hpn4]
    have hsub_le : p n - p (n + 1) ≤ β / (n : ℝ) * p n := by linarith only [hratio]
    have hndiff : (n : ℝ) * ((p n - p (n + 1)) / (1 - p n)) ≤ (4 / 3 : ℝ) * β * p n := by
      have h1 : (p n - p (n + 1)) / (1 - p n) ≤ (β / (n : ℝ) * p n) / (3 / 4 : ℝ) :=
        div_le_div₀ (by positivity) hsub_le (by norm_num) h1u_ge
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have hrw : (n : ℝ) * (β / (n : ℝ) * p n / (3 / 4 : ℝ)) = (4 / 3 : ℝ) * β * p n := by field_simp [hn_pos.ne']
      linarith only [h2, hrw]
    have hv_ge : (9 / 10 : ℝ) * p n ≤ p (n + 1) := by
      have hbn : β / (n : ℝ) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hβhi, hnR]
      have hm := mul_le_mul_of_nonneg_right (show (9 / 10 : ℝ) ≤ 1 - β / (n : ℝ) by linarith only [hbn]) hpn_pos.le
      exact le_trans hm hratio
    have h43 : (4 / 3 : ℝ) * β * p n ≤ (9 / 10 : ℝ) * p n := by nlinarith only [hβhi, hpn_pos]
    have hstep : (n : ℝ) * ((-Real.log (1 - p n)) - (-Real.log (1 - p (n + 1)))) ≤ -Real.log (1 - p (n + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hq_diff hn_pos.le
      linarith only [h1, hndiff, h43, hv_ge, hqv_ge]
    push_cast; linarith only [hstep]
  exact ⟨hratio, hm0_diff, hm0_le, hqn_mono⟩

/-- For `p(n) = c / (log n)^α` (`α ≥ 1, c > 0`) and `n ≥ 10000` with `log n ≥ max 100 (4 * α)` and `p(n) ≤ 1 / 4`:
`(1 - α / (n * log n)) * p(n) ≤ p(n + 1)`, `(1 - α / (2 * log n)) * n * p(n) - 2 ≤ m0(n + 1) - m0(n)`,
`m0(n) ≤ m0(n + 1)`, and `n * q(p(n)) ≤ (n + 1) * q(p(n + 1))`. -/
lemma log_seq_step_bounds {α c : ℝ} (hα1 : 1 ≤ α) (hc0 : 0 < c) {n : ℕ}
    (hn : 10000 ≤ n) (hlog_ge : max 100 (4 * α) ≤ Real.log (n : ℝ))
    (hpn4 : c / (Real.log (n : ℝ)) ^ α ≤ 1 / 4)
    (hnp_ge4 : 4 ≤ (n : ℝ) * (c / (Real.log (n : ℝ)) ^ α)) :
    let p : ℕ → ℝ := fun j => c / (Real.log (j : ℝ)) ^ α
    let m0 : ℕ → ℕ := fun j => Nat.floor (p j * (j.choose 2 : ℝ))
    (1 - α / ((n : ℝ) * Real.log (n : ℝ))) * p n ≤ p (n + 1) ∧
    (1 - α / (2 * Real.log (n : ℝ))) * (n : ℝ) * p n - 2 ≤ ((m0 (n + 1) : ℝ) - (m0 n : ℝ)) ∧
    m0 n ≤ m0 (n + 1) ∧
    (n : ℝ) * (-Real.log (1 - p n)) ≤ ((n + 1 : ℕ) : ℝ) * (-Real.log (1 - p (n + 1))) := by
  intro p m0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlogn_ge100 : 100 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_ge
  have hlogn_ge4α : 4 * α ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_ge
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge100]
  have hlogn1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
  have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogn_pos hlogn1_ge
  have hpn_pos : 0 < p n := div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α)
  have hlog_ratio : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 1 + 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    have hdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
      have hrew : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
      linarith only [h, hrew]
    rw [div_le_iff₀ hlogn_pos]
    have hrw : (1 + 1 / ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) = Real.log (n : ℝ) + 1 / (n : ℝ) := by
      field_simp [hn_pos.ne', hlogn_pos.ne']
    linarith only [hdiff, hrw]
  have hratio : (1 - α / ((n : ℝ) * Real.log (n : ℝ))) * p n ≤ p (n + 1) := by
    have heq : p (n + 1) = (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ^ (-α) * p n := by
      dsimp only [p]
      rw [Real.rpow_neg (by positivity), Real.div_rpow hlogn1_pos.le hlogn_pos.le, inv_div]
      field_simp [(Real.rpow_pos_of_pos hlogn_pos α).ne', (Real.rpow_pos_of_pos hlogn1_pos α).ne']
    rw [heq]
    have h1 := one_sub_mul_le_rpow_neg (x := 1 / ((n : ℝ) * Real.log (n : ℝ))) (α := α) (by positivity) (by linarith only [hα1])
    have h2 : (1 + 1 / ((n : ℝ) * Real.log (n : ℝ))) ^ (-α) ≤ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
        (Real.rpow_le_rpow (by positivity) hlog_ratio (by linarith only [hα1]))
    have h3 : 1 - α / ((n : ℝ) * Real.log (n : ℝ)) ≤ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ^ (-α) := by
      linarith only [h1, h2, show α * (1 / ((n : ℝ) * Real.log (n : ℝ))) = α / ((n : ℝ) * Real.log (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right h3 hpn_pos.le
  have hN1 : ((n + 1).choose 2 : ℝ) = (n.choose 2 : ℝ) + (n : ℝ) := by
    exact_mod_cast (show (n + 1).choose 2 = n.choose 2 + n by rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]; ring)
  have hN_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := choose_two_cast n
  have hdiff_real : (1 - α / (2 * Real.log (n : ℝ))) * (n : ℝ) * p n - 1
      ≤ p (n + 1) * ((n + 1).choose 2 : ℝ) - p n * (n.choose 2 : ℝ) := by
    rw [hN1]
    have h1 : (1 - α / ((n : ℝ) * Real.log (n : ℝ))) * p n * ((n.choose 2 : ℝ) + (n : ℝ))
        ≤ p (n + 1) * ((n.choose 2 : ℝ) + (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    have h2 : (1 - α / ((n : ℝ) * Real.log (n : ℝ))) * p n * ((n.choose 2 : ℝ) + (n : ℝ)) - p n * (n.choose 2 : ℝ)
        = (1 - α / (2 * Real.log (n : ℝ))) * (n : ℝ) * p n - (α / (2 * Real.log (n : ℝ))) * p n := by
      rw [hN_eq]; field_simp [hn_pos.ne', hlogn_pos.ne']; ring
    have hap : (α / (2 * Real.log (n : ℝ))) * p n ≤ 1 := by
      have ha : α / (2 * Real.log (n : ℝ)) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn_ge4α]
      nlinarith only [ha, hpn_pos, hpn4]
    linarith only [h1, h2, hap]
  have hm0_diff : (1 - α / (2 * Real.log (n : ℝ))) * (n : ℝ) * p n - 2 ≤ (m0 (n + 1) : ℝ) - (m0 n : ℝ) := by
    have h1 : p (n + 1) * ((n + 1).choose 2 : ℝ) - 1 < (m0 (n + 1) : ℝ) := by
      have := Nat.lt_floor_add_one (p (n + 1) * ((n + 1).choose 2 : ℝ)); linarith
    have h2 : (m0 n : ℝ) ≤ p n * (n.choose 2 : ℝ) := Nat.floor_le (by positivity)
    linarith only [hdiff_real, h1, h2]
  have hm0_le : m0 n ≤ m0 (n + 1) := by
    have ha : α / (2 * Real.log (n : ℝ)) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn_ge4α]
    have hpos : (1 : ℝ) ≤ (1 - α / (2 * Real.log (n : ℝ))) * (n : ℝ) * p n := by
      have h1 : (7 / 8 : ℝ) ≤ 1 - α / (2 * Real.log (n : ℝ)) := by linarith only [ha]
      have hnp : 4 ≤ (n : ℝ) * p n := hnp_ge4
      nlinarith only [h1, hnp]
    exact Nat.floor_mono (by linarith only [hdiff_real, hpos])
  have hqn_mono : (n : ℝ) * (-Real.log (1 - p n)) ≤ ((n + 1 : ℕ) : ℝ) * (-Real.log (1 - p (n + 1))) := by
    have hp1_le : p (n + 1) ≤ p n := by
      dsimp only [p]
      exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlogn_pos α)
        (Real.rpow_le_rpow hlogn_pos.le hlogn1_ge (by linarith only [hα1]))
    have hp1_pos : 0 < p (n + 1) := div_pos hc0 (Real.rpow_pos_of_pos hlogn1_pos α)
    have h1u : 0 < 1 - p n := by linarith only [hpn4]
    have h1v : 0 < 1 - p (n + 1) := by linarith only [hp1_le, hpn4]
    have hq_diff : (-Real.log (1 - p n)) - (-Real.log (1 - p (n + 1))) ≤ (p n - p (n + 1)) / (1 - p n) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1v h1u)
      rw [Real.log_div h1v.ne' h1u.ne'] at hlog
      have hrew : (1 - p (n + 1)) / (1 - p n) - 1 = (p n - p (n + 1)) / (1 - p n) := by field_simp [h1u.ne']; ring
      linarith only [hlog, hrew]
    have hqv_ge : p (n + 1) ≤ -Real.log (1 - p (n + 1)) := by linarith [Real.log_le_sub_one_of_pos h1v]
    have h1u_ge : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hpn4]
    have hsub_le : p n - p (n + 1) ≤ α / ((n : ℝ) * Real.log (n : ℝ)) * p n := by linarith only [hratio]
    have hndiff : (n : ℝ) * ((p n - p (n + 1)) / (1 - p n)) ≤ (1 / 3 : ℝ) * p n := by
      have h1 : (p n - p (n + 1)) / (1 - p n) ≤ (α / ((n : ℝ) * Real.log (n : ℝ)) * p n) / (3 / 4 : ℝ) :=
        div_le_div₀ (by positivity) hsub_le (by norm_num) h1u_ge
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have hrw : (n : ℝ) * (α / ((n : ℝ) * Real.log (n : ℝ)) * p n / (3 / 4 : ℝ))
          = ((4 / 3 : ℝ) * (α / Real.log (n : ℝ))) * p n := by field_simp [hn_pos.ne', hlogn_pos.ne']
      have ha : α / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn_ge4α]
      nlinarith only [h2, hrw, ha, hpn_pos]
    have hv_ge : (1 / 2 : ℝ) * p n ≤ p (n + 1) := by
      have h1 : α / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith only [hlogn_ge4α, hn1, hlogn_pos, hα1]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) hpn_pos.le) hratio
    have hstep : (n : ℝ) * ((-Real.log (1 - p n)) - (-Real.log (1 - p (n + 1)))) ≤ -Real.log (1 - p (n + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hq_diff hn_pos.le
      linarith only [h1, hndiff, hv_ge, hqv_ge, hpn_pos]
    push_cast; linarith only [hstep]
  exact ⟨hratio, hm0_diff, hm0_le, hqn_mono⟩

/-- Sandwiched `q_n * (n / k)` closeness across `[n₁, n₂]` whenever `n ↦ n * (-log(1 - p(n)))`
is nondecreasing and `|q_{n_i} * (n_i / k) - 2 * log k| ≤ 200 / log a` at both endpoints. -/
lemma qs_close_on_Icc_of_endpoint_close {p : ℕ → ℝ} {a n₁ n₂ k : ℕ}
    (ha : 10000 ≤ a) (hlog_a : (10 : ℝ) ^ 12 ≤ Real.log (a : ℝ))
    (ha1 : a ≤ n₁) (hn12 : n₁ ≤ n₂) (hk1 : 1 ≤ k)
    (hp_bounds : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 < p n ∧ p n ≤ 1 / 4)
    (hqn_mono : ∀ n, n₁ ≤ n → n < n₂ →
      (n : ℝ) * (-Real.log (1 - p n)) ≤ ((n + 1 : ℕ) : ℝ) * (-Real.log (1 - p (n + 1))))
    (h1 : |(-Real.log (1 - (Nat.floor (p n₁ * (n₁.choose 2 : ℝ)) : ℝ) / (n₁.choose 2 : ℝ))) * ((n₁ : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 205 / Real.log (a : ℝ))
    (h2 : |(-Real.log (1 - (Nat.floor (p n₂ * (n₂.choose 2 : ℝ)) : ℝ) / (n₂.choose 2 : ℝ))) * ((n₂ : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 205 / Real.log (a : ℝ)) :
    ∀ n, n₁ ≤ n → n ≤ n₂ →
      |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
        ≤ 215 / Real.log (a : ℝ) := by
  have hmono_le : ∀ x y, n₁ ≤ x → x ≤ y → y ≤ n₂ →
      (x : ℝ) * (-Real.log (1 - p x)) ≤ (y : ℝ) * (-Real.log (1 - p y)) := by
    intro x y hx hxy hy
    induction y, hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ y hxy' ih => exact le_trans (ih (by omega)) (hqn_mono y (by omega) (by omega))
  have hq_approx : ∀ n, n₁ ≤ n → n ≤ n₂ →
      |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ))
        - (-Real.log (1 - p n)) * ((n : ℝ) / (k : ℝ))| ≤ 1 / Real.log (a : ℝ) := by
    intro n hn1 hn2
    have hna : a ≤ n := le_trans ha1 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 10000 ≤ n by omega)
      nlinarith only [hnR]
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    set m0 := Nat.floor (p n * (n.choose 2 : ℝ))
    set pn := (m0 : ℝ) / (n.choose 2 : ℝ)
    have hpn_le : pn ≤ p n := by
      dsimp only [pn, m0]; rw [div_le_iff₀ hN_pos]
      exact Nat.floor_le (mul_nonneg (hp_bounds n hn1 hn2).1.le hN_pos.le)
    have hpn_ge : p n - 1 / (n.choose 2 : ℝ) ≤ pn := by
      dsimp only [pn, m0]
      have hlt := Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith only [hlt]
    have h1p : 0 < 1 - p n := by linarith only [(hp_bounds n hn1 hn2).2]
    have h1pn : 0 < 1 - pn := by linarith only [hpn_le, (hp_bounds n hn1 hn2).2]
    have hq_le : -Real.log (1 - pn) ≤ -Real.log (1 - p n) := by
      have := Real.log_le_log h1p (by linarith only [hpn_le] : 1 - p n ≤ 1 - pn); linarith only [this]
    have hq_diff : (-Real.log (1 - p n)) - (-Real.log (1 - pn)) ≤ (p n - pn) / (1 - p n) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1pn h1p)
      rw [Real.log_div h1pn.ne' h1p.ne'] at hlog
      have hrew : (1 - pn) / (1 - p n) - 1 = (p n - pn) / (1 - p n) := by field_simp [h1p.ne']; ring
      linarith only [hlog, hrew]
    have hdiff_le : (-Real.log (1 - p n)) - (-Real.log (1 - pn)) ≤ 2 / (n.choose 2 : ℝ) := by
      have h1 : p n - pn ≤ 1 / (n.choose 2 : ℝ) := by linarith only [hpn_ge]
      have h2 : (p n - pn) / (1 - p n) ≤ (1 / (n.choose 2 : ℝ)) / (3 / 4 : ℝ) :=
        div_le_div₀ (by positivity) h1 (by norm_num) (by linarith only [(hp_bounds n hn1 hn2).2])
      have h3 : (1 / (n.choose 2 : ℝ)) / (3 / 4 : ℝ) ≤ 2 / (n.choose 2 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have hnn : (0 : ℝ) ≤ 1 / (n.choose 2 : ℝ) := by positivity
        linarith only [hnn, show 2 / (n.choose 2 : ℝ) * (3 / 4 : ℝ) = (3 / 2 : ℝ) * (1 / (n.choose 2 : ℝ)) by ring]
      exact le_trans hq_diff (le_trans h2 h3)
    have hmul : ((-Real.log (1 - p n)) - (-Real.log (1 - pn))) * ((n : ℝ) / (k : ℝ)) ≤ 8 / (n : ℝ) := by
      have h1 : (2 / (n.choose 2 : ℝ)) * ((n : ℝ) / (k : ℝ)) ≤ (2 / ((n : ℝ) ^ 2 / 4)) * (n : ℝ) := by
        refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hN_ge)
          (div_le_self hn_pos.le (by exact_mod_cast hk1)) (by positivity) (by positivity)
      have h2 : (2 / ((n : ℝ) ^ 2 / 4)) * (n : ℝ) = 8 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      exact le_trans (mul_le_mul_of_nonneg_right hdiff_le (by positivity)) (by linarith only [h1, h2])
    have h8n : 8 / (n : ℝ) ≤ 1 / Real.log (a : ℝ) := by
      have hloga_pos : 0 < Real.log (a : ℝ) := by linarith only [hlog_a]
      rw [div_le_div_iff₀ hn_pos hloga_pos, one_mul]
      have hlog_le : Real.log (a : ℝ) ≤ (a : ℝ) / 8 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (a : ℝ) / 100 by positivity)
        have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
        rw [Real.log_div ha_pos.ne' (by norm_num)] at h
        have hl100 : Real.log 100 ≤ 100 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)]
        have haR : (100000 : ℝ) ≤ (a : ℝ) := le_trans (by norm_num) (le_trans hlog_a (Real.log_le_self ha_pos.le))
        linarith only [h, hl100, haR]
      have ha_n : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna
      linarith only [hlog_le, ha_n]
    rw [abs_le]; constructor
    · linarith only [hmul, h8n]
    · have hnn : 0 ≤ ((-Real.log (1 - p n)) - (-Real.log (1 - pn))) * ((n : ℝ) / (k : ℝ)) :=
        mul_nonneg (by linarith only [hq_le]) (by positivity)
      have hpos : 0 < 1 / Real.log (a : ℝ) := by
        have hloga : 0 < Real.log (a : ℝ) := by linarith only [hlog_a]
        positivity
      linarith only [hnn, hpos]
  intro n hn1 hn2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h1a := abs_le.mp (hq_approx n₁ le_rfl hn12)
  have h2a := abs_le.mp (hq_approx n₂ hn12 le_rfl)
  have hna := abs_le.mp (hq_approx n hn1 hn2)
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hm1 : (-Real.log (1 - p n₁)) * ((n₁ : ℝ) / (k : ℝ)) ≤ (-Real.log (1 - p n)) * ((n : ℝ) / (k : ℝ)) := by
    have hm := div_le_div_of_nonneg_right (hmono_le n₁ n le_rfl hn1 hn2) hk_pos.le
    linarith only [hm, show (n₁ : ℝ) * (-Real.log (1 - p n₁)) / (k : ℝ) = (-Real.log (1 - p n₁)) * ((n₁ : ℝ) / (k : ℝ)) by ring,
      show (n : ℝ) * (-Real.log (1 - p n)) / (k : ℝ) = (-Real.log (1 - p n)) * ((n : ℝ) / (k : ℝ)) by ring]
  have hm2 : (-Real.log (1 - p n)) * ((n : ℝ) / (k : ℝ)) ≤ (-Real.log (1 - p n₂)) * ((n₂ : ℝ) / (k : ℝ)) := by
    have hm := div_le_div_of_nonneg_right (hmono_le n n₂ hn1 hn2 le_rfl) hk_pos.le
    linarith only [hm, show (n : ℝ) * (-Real.log (1 - p n)) / (k : ℝ) = (-Real.log (1 - p n)) * ((n : ℝ) / (k : ℝ)) by ring,
      show (n₂ : ℝ) * (-Real.log (1 - p n₂)) / (k : ℝ) = (-Real.log (1 - p n₂)) * ((n₂ : ℝ) / (k : ℝ)) by ring]
  have hpos : 0 < 1 / Real.log (a : ℝ) := by
    have hloga : 0 < Real.log (a : ℝ) := by linarith only [hlog_a]
    positivity
  rw [abs_le]; constructor <;> linarith only [h1a.1, h1a.2, h2a.1, h2a.2, hna.1, hna.2, h1'.1, h1'.2, h2'.1, h2'.2, hm1, hm2, hpos,
    show 215 / Real.log (a : ℝ) = 205 / Real.log (a : ℝ) + 10 * (1 / Real.log (a : ℝ)) by ring]

/-! ### Part 7: Unified Edge-Cancellation Helpers & Flagship Theorems 1.1(c) and 1.4(b) in `G(n, p)` -/

/-- Whenever `1 ≤ k` and `equitableMonoPairs n k + m ≤ n.choose 2`, both `Z_eq_gnm n m k` and
`Z_all_gnm n m k` are strictly positive. -/
lemma Z_eq_and_all_gnm_pos {n m k : ℕ} (hk1 : 1 ≤ k) (hFm : equitableMonoPairs n k + m ≤ n.choose 2) :
    0 < Z_eq_gnm n m k ∧ 0 < Z_all_gnm n m k := by
  have hcard_pos : 0 < (equitableColorings n k).card := by
    let α : Fin k → ℕ := fun c => if (c : ℕ) < n % k then n / k + 1 else n / k
    have hsum : ∑ c : Fin k, α c = n := by
      have h1 : ∑ c : Fin k, α c = (∑ c : Fin k, if (c : ℕ) < n % k then 1 else 0) + ∑ _c : Fin k, (n / k) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by dsimp only [α]; split_ifs <;> omega
      have h2 : ∑ c : Fin k, (if (c : ℕ) < n % k then 1 else 0) = n % k := by
        rw [Finset.sum_boole]
        have h3 : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => (c : ℕ) < n % k)).card = n % k := by
          trans (Finset.range (n % k)).card
          · refine Finset.card_bij (fun c _ => (c : ℕ)) (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
              (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, lt_trans (Finset.mem_range.mp hi) (Nat.mod_lt n hk1)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
          · exact Finset.card_range _
        simpa using h3
      rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; have := Nat.div_add_mod n k; omega
    have hmp := card_maps_with_profile_mul_prod_factorial α hsum
    have hsub : mapsWithProfile (n := n) α ⊆ equitableColorings n k := fun σ hσ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => by rw [(Finset.mem_filter.mp hσ).2 c]; dsimp only [α]; split_ifs <;> omega⟩
    have hmpos : 0 < (mapsWithProfile (n := n) α).card := by
      by_contra h0; push Not at h0
      change (mapsWithProfile (n := n) α).card * ∏ c : Fin k, (α c).factorial = n.factorial at hmp
      rw [Nat.le_zero.mp h0, zero_mul] at hmp; exact (Nat.factorial_pos n).ne' hmp.symm
    exact lt_of_lt_of_le hmpos (Finset.card_le_card hsub)
  have hZeq : 0 < Z_eq_gnm n m k := by
    rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk1]
    have h1 : (0 : ℝ) < ((equitableColorings n k).card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have h2 : (0 : ℝ) < (((n.choose 2 - equitableMonoPairs n k).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  exact ⟨hZeq, lt_of_lt_of_le hZeq (Z_eq_gnm_le_Z_all_gnm n m k)⟩

/-- Shared partial-cancellation bound for the `m0(n) → m0(n + 1)` edge increment:
if `(m0(n + 1) : ℝ) - (m0 n : ℝ) ≥ (1 - γ) * n * p_val - 2` with `m0 n ≤ m0(n + 1)`,
`m0 n / C(n, 2) ≤ p_val ≤ 1`, `0 ≤ γ ≤ 1`, `2 ≤ s ≤ n`, and `p_val * s ≤ n`:
`p_n * s - (m0(n + 1) - m0 n) * ((s - 1) / (n + 1)) ≤ γ * (p_val * s) + 4`! -/
lemma edge_increment_partial_cancel {n m m₁ : ℕ} {p_val s γ : ℝ}
    (hn : 10 ≤ n) (hmm1 : m ≤ m₁) (hp_nn : 0 ≤ p_val) (hp_le1 : p_val ≤ 1)
    (hpm_le : (m : ℝ) / (n.choose 2 : ℝ) ≤ p_val)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hs2 : 2 ≤ s) (hsn : s ≤ (n : ℝ)) (hps_n : p_val * s ≤ (n : ℝ))
    (hdiff : (1 - γ) * (n : ℝ) * p_val - 2 ≤ (m₁ : ℝ) - (m : ℝ)) :
    ((m : ℝ) / (n.choose 2 : ℝ)) * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ))
      ≤ γ * (p_val * s) + 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs1_nn : 0 ≤ s - 1 := by linarith only [hs2]
  have h1 : ((m : ℝ) / (n.choose 2 : ℝ)) * s ≤ p_val * s := mul_le_mul_of_nonneg_right hpm_le (by linarith only [hs2])
  have h2 : ((1 - γ) * (n : ℝ) * p_val - 2) * ((s - 1) / ((n + 1 : ℕ) : ℝ))
      ≤ ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hmm1]; exact mul_le_mul_of_nonneg_right hdiff (div_nonneg hs1_nn hn1_pos.le)
  -- Expand `p_val * s - ((1 - γ) * n * p_val - 2) * ((s - 1) / (n + 1))`:
  have h3 : p_val * s - ((1 - γ) * (n : ℝ) * p_val - 2) * ((s - 1) / ((n + 1 : ℕ) : ℝ))
      = γ * (p_val * s) + (1 - γ) * ((p_val * s + (n : ℝ) * p_val) / ((n + 1 : ℕ) : ℝ))
        + 2 * ((s - 1) / ((n + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [hn1_pos.ne']; ring
  have hterm1 : (p_val * s + (n : ℝ) * p_val) / ((n + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn1_pos]; push_cast
    have hnp : (n : ℝ) * p_val ≤ (n : ℝ) := by nlinarith only [hp_le1, hn_pos]
    linarith only [hps_n, hnp]
  have hterm1' : (1 - γ) * ((p_val * s + (n : ℝ) * p_val) / ((n + 1 : ℕ) : ℝ)) ≤ 2 := by
    have hnn : 0 ≤ (p_val * s + (n : ℝ) * p_val) / ((n + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [hterm1, hnn, hγ0, hγ1]
  have hterm2 : 2 * ((s - 1) / ((n + 1 : ℕ) : ℝ)) ≤ 2 := by
    have hle1 : (s - 1) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hn1_pos]; push_cast; linarith only [hsn]
    linarith only [hle1]
  linarith only [h1, h2, h3, hterm1', hterm2]

set_option maxHeartbeats 600000 in
/-- Uniform per-`n` threshold & parameter bounds at `m0 := ⌊p_val * C(n, 2)⌋₊` and
`M_lo := M_ceil n p_val ω_val`: gives `1 ≤ K ≤ K_eq ≤ n`, `n^{1/3} ≤ K`, `|q_{m0} * (n/K) - 2 log K| ≤ 205 / log n`,
`|q_{m0} * (n/K_eq) - 2 log K_eq| ≤ 205 / log n`, `K_eq ≤ 4 * n * (-log(1 - p_val)) / log n`,
and `(n / K) ≤ 12 * log n / (-log(1 - p_val))`! -/
lemma gnp_threshold_m0_bounds {ε : ℝ} (hε0 : 0 < ε) (_hε2 : ε < 2)
    {n : ℕ} {p_val ω_val : ℝ}
    (hn : 10000 ≤ n)
    (hlog : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hplo : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p_val)
    (hphi : p_val ≤ (2 - ε) / Real.log (n : ℝ))
    (hω4 : 4 ≤ ω_val) (hωhi : ω_val ≤ Real.log (n : ℝ))
    (hωp : ω_val * Real.sqrt p_val ≤ 1 / 100) :
    let N := n.choose 2
    let m0 := Nat.floor (p_val * (N : ℝ))
    let M_lo := M_ceil n p_val ω_val
    let K := K_gnm n M_lo (1 / ω_val)
    let K_eq := K_eq_gnm n M_lo (1 / ω_val)
    let q_m0 : ℝ := -Real.log (1 - (m0 : ℝ) / (N : ℝ))
    1 ≤ m0 ∧ m0 < N ∧
    (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m0 : ℝ) / (N : ℝ) ∧
    (m0 : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) ∧
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ) ∧ 1 ≤ K ∧ K ≤ K_eq ∧ K_eq ≤ n ∧
    (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (K_eq : ℝ) ∧
    |q_m0 * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ 205 / Real.log (n : ℝ) ∧
    |q_m0 * ((n : ℝ) / (K_eq : ℝ)) - 2 * Real.log (K_eq : ℝ)| ≤ 205 / Real.log (n : ℝ) ∧
    (K_eq : ℝ) ≤ 4 * (n : ℝ) * (-Real.log (1 - p_val)) / Real.log (n : ℝ) ∧
    (n : ℝ) / (K : ℝ) ≤ 6 * Real.log (n : ℝ) / (-Real.log (1 - p_val)) ∧
    (1 / 4 : ℝ) * Real.log (n : ℝ) / (-Real.log (1 - p_val)) ≤ (n : ℝ) / (K_eq : ℝ) := by
  intro N m0 M_lo K K_eq q_m0
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p_val := lt_of_lt_of_le (by positivity) hplo
  have hp_le14 : p_val ≤ 1 / 4 := by
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
    have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    linarith only [hphi, h1, h2]
  set r : ℝ := ω_val * Real.sqrt (p_val * (1 - p_val) * (N : ℝ))
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have h1p : 0 ≤ 1 - p_val := by linarith only [hp_le14]
    positivity
  have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p_val * (N : ℝ) := by
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
    rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
        = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at hm
    exact hm
  have hsqrt_big : 2000 * Real.log (n : ℝ) ≤ Real.sqrt (p_val * (N : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hn43 : (10 : ℝ) ^ 12 ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hn001 2
      conv_rhs at h1 => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num at h1
      exact le_trans (by linarith only [h1] : (10 : ℝ) ^ 12 ≤ (n : ℝ) ^ (1 / 500 : ℝ))
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    nlinarith only [hpN_ge, hn43, sq_pos_of_pos hlogn_pos]
  have hr_le_sq : r ≤ ω_val * Real.sqrt (p_val * (N : ℝ)) := by
    dsimp only [r]; refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith only [hω4])
    have h1p : 1 - p_val ≤ 1 := by linarith only [hp_pos]
    nlinarith only [h1p, mul_pos hp_pos hN_pos]
  have hr_sm : r + 2 ≤ (1 / 500 : ℝ) * (p_val * (N : ℝ)) := by
    have h1 : ω_val * Real.sqrt (p_val * (N : ℝ)) ≤ (1 / 2000 : ℝ) * (p_val * (N : ℝ)) := by
      have ha : ω_val ≤ (1 / 2000 : ℝ) * Real.sqrt (p_val * (N : ℝ)) := by linarith only [hωhi, hsqrt_big]
      have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (p_val * (N : ℝ)))
      rwa [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb
    have h2 : (2 : ℝ) ≤ (1 / 2000 : ℝ) * (p_val * (N : ℝ)) := by
      have : (2000 : ℝ) ≤ Real.sqrt (p_val * (N : ℝ)) := by linarith only [hsqrt_big, hlogn12]
      nlinarith [Real.sq_sqrt (show 0 ≤ p_val * (N : ℝ) by positivity)]
    linarith only [hr_le_sq, h1, h2]
  have hm0_le_pN : (m0 : ℝ) ≤ p_val * (N : ℝ) := Nat.floor_le (by positivity)
  have hm0_ge_pN : p_val * (N : ℝ) - 1 < (m0 : ℝ) := Nat.sub_one_lt_floor _
  have hm01 : 1 ≤ m0 := by exact_mod_cast (show (1 : ℝ) ≤ (m0 : ℝ) by linarith only [hm0_ge_pN, hr_sm, hr_nn])
  have hm0_lt : m0 < N := by exact_mod_cast (show (m0 : ℝ) < (N : ℝ) by nlinarith only [hm0_le_pN, hp_le14, hN_pos])
  have hpm0_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m0 : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    have h1 : (1 / 2 : ℝ) * (p_val * (N : ℝ)) ≤ (m0 : ℝ) := by linarith only [hm0_ge_pN, hr_sm, hr_nn]
    nlinarith only [h1, hplo, hN_pos]
  have hpm0_hi : (m0 : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
    have h1 : (m0 : ℝ) / (N : ℝ) ≤ p_val := (div_le_iff₀ hN_pos).mpr hm0_le_pN
    have h2 : (2 - ε) / Real.log (n : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
    linarith only [h1, hphi, h2]
  have hMlo_le_m0 : M_lo ≤ m0 := by
    have hge0 : 0 ≤ p_val * (N : ℝ) - r := by linarith only [hr_sm, hr_nn]
    have h1 : (M_lo : ℝ) < p_val * (N : ℝ) - r + 1 := by dsimp only [M_lo, M_ceil]; rw [max_eq_right hge0]; exact Nat.ceil_lt_add_one hge0
    have hr2 : 2 ≤ r := by
      have hpN1 : 4 ≤ p_val * (1 - p_val) * (N : ℝ) := by nlinarith only [hr_sm, hr_nn, hp_le14]
      have hsq2 : 2 ≤ Real.sqrt (p_val * (1 - p_val) * (N : ℝ)) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact hpN1
      dsimp only [r]; nlinarith only [hω4, hsq2]
    exact_mod_cast (show (M_lo : ℝ) ≤ (m0 : ℝ) by linarith only [h1, hm0_ge_pN, hr2])
  have hMlo_ge : p_val * (N : ℝ) - r ≤ (M_lo : ℝ) := by
    dsimp only [M_lo, M_ceil]; exact le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hMlo1 : 1 ≤ M_lo := by exact_mod_cast (show (1 : ℝ) ≤ (M_lo : ℝ) by linarith only [hMlo_ge, hr_sm, hr_nn])
  have hMlo_lt : M_lo < N := lt_of_le_of_lt hMlo_le_m0 hm0_lt
  have hpMlo_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M_lo : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    have h1 : (1 / 2 : ℝ) * (p_val * (N : ℝ)) ≤ (M_lo : ℝ) := by linarith only [hMlo_ge, hr_sm, hr_nn]
    nlinarith only [h1, hplo, hN_pos]
  have hpMlo_hi : (M_lo : ℝ) / (N : ℝ) ≤ 3 / Real.log (n : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hMlo_le_m0) hN_pos.le)
      (le_trans hpm0_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le))
  have hη_lo : 1 / Real.log (n : ℝ) ≤ 1 / ω_val := one_div_le_one_div_of_le (by linarith only [hω4]) hωhi
  have hη_hi : 1 / ω_val ≤ 1 := (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4])
  have hloc := threshold_qs_sharp_location hn hMlo1 hMlo_lt hlogn12 hn001 hpMlo_lo hpMlo_hi hη_lo hη_hi
  dsimp only at hloc
  obtain ⟨hK_lo, hK94, hK_le_Keq, hKeqn, hs_eq_lo, hK_qs, hKeq_qs⟩ := hloc
  have hK1 : 1 ≤ K := by omega
  have hKeq1 : 1 ≤ K_eq := by omega
  -- Bound `|q_m0 - q_{M_lo}| * (n / K) ≤ 1 / log n`!
  set q_Mlo : ℝ := -Real.log (1 - (M_lo : ℝ) / (N : ℝ))
  have hqm0_ge_Mlo : q_Mlo ≤ q_m0 := by
    have hpm0_1 : (m0 : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hm0_lt)
    have hle_p : (M_lo : ℝ) / (N : ℝ) ≤ (m0 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hMlo_le_m0) hN_pos.le
    dsimp only [q_Mlo, q_m0]; linarith [Real.log_le_log (by linarith only [hpm0_1]) (by linarith only [hle_p] : 1 - (m0 : ℝ) / (N : ℝ) ≤ 1 - (M_lo : ℝ) / (N : ℝ))]
  have hqm0_diff_K : (q_m0 - q_Mlo) * ((n : ℝ) / (K : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
    have hpm0_sm : (m0 : ℝ) / (N : ℝ) ≤ 1 / 2 := le_trans ((div_le_iff₀ hN_pos).mpr hm0_le_pN) (by linarith only [hp_le14])
    have h1 : 1 / 2 ≤ 1 - (m0 : ℝ) / (N : ℝ) := by linarith only [hpm0_sm]
    have hle_p : (M_lo : ℝ) / (N : ℝ) ≤ (m0 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hMlo_le_m0) hN_pos.le
    have hq_d : q_m0 - q_Mlo ≤ 2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ)) := by
      have hlog_eq : q_m0 - q_Mlo = Real.log ((1 - (M_lo : ℝ) / (N : ℝ)) / (1 - (m0 : ℝ) / (N : ℝ))) := by
        dsimp only [q_m0, q_Mlo]; rw [Real.log_div (by linarith only [h1, hle_p]) (by linarith only [h1])]; ring
      rw [hlog_eq]
      have hnum : 1 - (M_lo : ℝ) / (N : ℝ) = (1 - (m0 : ℝ) / (N : ℝ)) + ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub hMlo_le_m0]; ring
      rw [hnum, add_div, div_self (by linarith only [h1])]
      have hle_l := Real.log_le_sub_one_of_pos (show 0 < 1 + ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) / (1 - (m0 : ℝ) / (N : ℝ)) by positivity)
      have hfr : ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) / (1 - (m0 : ℝ) / (N : ℝ)) ≤ 2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ)) := by
        rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1, show (0 : ℝ) ≤ ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) by positivity]
      linarith only [hle_l, hfr]
    have hdiff_le : ((m0 - M_lo : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
      rw [Nat.cast_sub hMlo_le_m0]
      have hsqN : Real.sqrt (p_val * (N : ℝ)) ≤ Real.sqrt p_val * (n : ℝ) := by
        rw [Real.sqrt_mul hp_pos.le]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_iff]; exact ⟨hn_pos.le, by linarith only [hN_le, sq_nonneg (n : ℝ)]⟩
      have ha := mul_le_mul_of_nonneg_left hsqN (show 0 ≤ ω_val by linarith only [hω4])
      have hb := mul_le_mul_of_nonneg_right hωp hn_pos.le
      linarith only [hm0_le_pN, hMlo_ge, hr_le_sq, ha, hb, show ω_val * (Real.sqrt p_val * (n : ℝ)) = ω_val * Real.sqrt p_val * (n : ℝ) by ring]
    have hK_ge_log : Real.log (n : ℝ) ≤ (K : ℝ) := by
      have h1' : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
      exact le_trans h1' (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hK_lo)
    have h1' : 2 * (((m0 - M_lo : ℕ) : ℝ) / (N : ℝ)) * ((n : ℝ) / (K : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
      have ha : ((m0 - M_lo : ℕ) : ℝ) / (N : ℝ) ≤ ((1 / 100 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4) :=
        div_le_div₀ (by positivity) hdiff_le (by positivity) hN_ge
      have hb : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := div_le_div_of_nonneg_left hn_pos.le hlogn_pos hK_ge_log
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)) hb (by positivity) (by positivity)
      have hrew : 2 * (((1 / 100 : ℝ) * (n : ℝ)) / ((n : ℝ) ^ 2 / 4)) * ((n : ℝ) / Real.log (n : ℝ)) = (2 / 25 : ℝ) * (1 / Real.log (n : ℝ)) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']; ring
      have hpos : 0 < 1 / Real.log (n : ℝ) := by positivity
      linarith only [hm, hrew, hpos]
    exact le_trans (mul_le_mul_of_nonneg_right hq_d (by positivity)) h1'
  have hqm0_diff_Keq : (q_m0 - q_Mlo) * ((n : ℝ) / (K_eq : ℝ)) ≤ 1 / Real.log (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_le_Keq)) (by linarith only [hqm0_ge_Mlo])) hqm0_diff_K
  have hK_qs_m0 : |q_m0 * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ 205 / Real.log (n : ℝ) := by
    have h1 := abs_le.mp hK_qs
    have hge := mul_le_mul_of_nonneg_right hqm0_ge_Mlo (show 0 ≤ (n : ℝ) / (K : ℝ) by positivity)
    have hpos : 0 < 1 / Real.log (n : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hge, hqm0_diff_K, hpos, show 205 / Real.log (n : ℝ) = 200 / Real.log (n : ℝ) + 5 * (1 / Real.log (n : ℝ)) by ring]
  have hKeq_qs_m0 : |q_m0 * ((n : ℝ) / (K_eq : ℝ)) - 2 * Real.log (K_eq : ℝ)| ≤ 205 / Real.log (n : ℝ) := by
    have h1 := abs_le.mp hKeq_qs
    have hge := mul_le_mul_of_nonneg_right hqm0_ge_Mlo (show 0 ≤ (n : ℝ) / (K_eq : ℝ) by positivity)
    have hpos : 0 < 1 / Real.log (n : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hge, hqm0_diff_Keq, hpos, show 205 / Real.log (n : ℝ) = 200 / Real.log (n : ℝ) + 5 * (1 / Real.log (n : ℝ)) by ring]
  -- Parameter ratio bounds in terms of `q_p := -log (1 - p_val)`:
  set q_p : ℝ := -Real.log (1 - p_val)
  have hqp_pos : 0 < q_p := by dsimp only [q_p]; linarith only [log_one_sub_le (show p_val < 1 by linarith only [hp_le14]), hp_pos]
  have hqm0_le_qp : q_m0 ≤ q_p := by
    have h1 : (m0 : ℝ) / (N : ℝ) ≤ p_val := (div_le_iff₀ hN_pos).mpr hm0_le_pN
    dsimp only [q_m0, q_p]; linarith [Real.log_le_log (show 0 < 1 - p_val by linarith only [hp_le14]) (by linarith only [h1] : 1 - p_val ≤ 1 - (m0 : ℝ) / (N : ℝ))]
  have hqp_le_2qm0 : q_p ≤ 2 * q_m0 := by
    have hp_ge : (3 / 4 : ℝ) * p_val ≤ (m0 : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith only [hm0_ge_pN, hr_sm, hr_nn]
    have hqm0_ge_pm0 : (m0 : ℝ) / (N : ℝ) ≤ q_m0 := by
      dsimp only [q_m0]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hm0_lt : (m0 : ℝ) < (N : ℝ)))]
    have hqp_le : q_p ≤ (3 / 2 : ℝ) * p_val := by
      have h1 := le_log_one_sub_quad hp_pos.le (by linarith only [hp_le14])
      have hp2 : p_val ^ 2 ≤ (1 / 2 : ℝ) * p_val := by nlinarith only [hp_pos, hp_le14]
      dsimp only [q_p]; linarith only [h1, hp2]
    linarith only [hqp_le, hp_ge, hqm0_ge_pm0]
  have hlogK_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_lo; rwa [Real.log_rpow hn_pos] at this
  have hlogKeq_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K_eq : ℝ) :=
    le_trans hlogK_ge3 (Real.log_le_log (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_le_Keq))
  have h205 : 205 / Real.log (n : ℝ) ≤ 1 / 100 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
  have hKeq_ub : (K_eq : ℝ) ≤ 4 * (n : ℝ) * q_p / Real.log (n : ℝ) := by
    have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_m0 * ((n : ℝ) / (K_eq : ℝ)) := by
      linarith only [(abs_le.mp hKeq_qs_m0).1, h205, hlogKeq_ge3, hlogn12]
    have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_p * ((n : ℝ) / (K_eq : ℝ)) :=
      le_trans h1 (mul_le_mul_of_nonneg_right hqm0_le_qp (by positivity))
    rw [le_div_iff₀ hlogn_pos]
    have hKeq_pos : (0 : ℝ) < (K_eq : ℝ) := Nat.cast_pos.mpr hKeq1
    have h3 := mul_le_mul_of_nonneg_right h2 hKeq_pos.le
    rw [mul_assoc q_p, div_mul_cancel₀ _ hKeq_pos.ne'] at h3
    nlinarith only [h3, hqp_pos, hn_pos]
  have hsK_ub : (n : ℝ) / (K : ℝ) ≤ 6 * Real.log (n : ℝ) / q_p := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hK1) (by exact_mod_cast (le_trans hK_le_Keq hKeqn))
    have h1 : q_m0 * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
      linarith only [(abs_le.mp hK_qs_m0).2, h205, hlogK_le, hlogn12]
    rw [le_div_iff₀ hqp_pos]
    have h2 := mul_le_mul_of_nonneg_right hqp_le_2qm0 (show 0 ≤ (n : ℝ) / (K : ℝ) by positivity)
    linarith only [h1, h2, mul_comm ((n : ℝ) / (K : ℝ)) q_p]
  have hsKeq_lb : (1 / 4 : ℝ) * Real.log (n : ℝ) / q_p ≤ (n : ℝ) / (K_eq : ℝ) := by
    have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_p * ((n : ℝ) / (K_eq : ℝ)) := by
      have ha : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_m0 * ((n : ℝ) / (K_eq : ℝ)) := by
        linarith only [(abs_le.mp hKeq_qs_m0).1, h205, hlogKeq_ge3, hlogn12]
      exact le_trans ha (mul_le_mul_of_nonneg_right hqm0_le_qp (by positivity))
    rw [div_le_iff₀ hqp_pos]; linarith only [h1, mul_comm ((n : ℝ) / (K_eq : ℝ)) q_p, hlogn_pos]
  exact ⟨hm01, hm0_lt, hpm0_lo, hpm0_hi, hK_lo, hK1, hK_le_Keq, hKeqn, hs_eq_lo,
    hK_qs_m0, hKeq_qs_m0, hKeq_ub, hsK_ub, hsKeq_lb⟩

set_option maxHeartbeats 800000 in
/-- **THEOREM 1.1(c) (POLYNOMIAL DENSITIES `p(n) = n^{-β}`, `0 < β < 2/3`):**
There exists a natural-density-1 set `S ⊆ ℕ` with exceptional proportion `O(1 / log N₀)` on `[1, N₀]`
along which `P_{G(n, n^{-β})}(χ(G) = K(n, p(n))) → 1`! -/
theorem main_thm_1_1c_gnp_ae_one_point_poly {β : ℝ} (hβ0 : 0 < β) (hβhi : β < 2 / 3)
    (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    let p : ℕ → ℝ := fun n => (n : ℝ) ^ (-β)
    ∃ S : Set ℕ,
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ S →
        1 - δ ≤ gnpProb n (p n) (fun G =>
          G.chromaticNumber = (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop,
        (((Finset.Icc 1 N₀).filter (fun n => n ∉ S)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log (N₀ : ℝ)) := by
  intro p
  set S := goodSetGnpChi p ω
  have hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n := by
    have hlim := tendsto_log_pow_div_rpow_zero 2 (show 0 < (2 / 3 : ℝ) - β by linarith only [hβhi])
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ((2 / 3 : ℝ) - β) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hle
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))).le
    rwa [← Real.rpow_add hn_pos, show -(2 / 3 : ℝ) + ((2 / 3 : ℝ) - β) = -β by ring] at hmul
  have hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ 1 / Real.log (n : ℝ) := by
    have hlim := tendsto_log_pow_div_rpow_zero 1 hβ0
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    simp only [pow_one] at hle
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ β := (div_le_one (Real.rpow_pos_of_pos hn_pos β)).mp hle
    dsimp only [p]; rw [Real.rpow_neg hn_pos.le, ← one_div]
    exact one_div_le_one_div_of_le hlog_pos h1
  have hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (p n)) atTop (nhds 0) := by
    have hlim := tendsto_log_pow_div_rpow_zero 1 (show 0 < β / 2 by positivity)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 2, hω_top.eventually_ge_atTop (0 : ℝ), hω_ub] with n hn hω0 hωhi
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : Real.sqrt (p n) = ((n : ℝ) ^ (β / 2))⁻¹ := by
      dsimp only [p]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, show -β * (1 / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg hn_pos.le]
    rw [Real.norm_of_nonneg (mul_nonneg hω0 (Real.sqrt_nonneg _)), hsq, pow_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hωhi (Real.rpow_pos_of_pos hn_pos _).le
  have hred := gnp_one_point_reduction (ε := 1) (by norm_num) (by norm_num) p ω hp_lo
    (by filter_upwards [hp_hi] with n hn; rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω_top hω_ub hωp_zero
  refine ⟨S, hred.1, ?_⟩
  -- Choose threshold `M₀` above which all per-`n` conditions hold:
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      10000 ≤ n ∧ (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) ∧ (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n ∧
      p n ≤ 1 / Real.log (n : ℝ) ∧ 4 ≤ ω n ∧ ω n ≤ Real.log (n : ℝ) ∧
      ω n * Real.sqrt (p n) ≤ 1 / 100 ∧
      (n ∉ S →
        let k := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        (-(n : ℝ) / (k : ℝ) ≤ Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) ∧
         Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 10000, tendsto_log_nat_atTop.eventually_ge_atTop ((10 : ℝ) ^ 12),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 : ℝ) ^ 6),
      (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hp_lo, hp_hi, hω_top.eventually_ge_atTop (4 : ℝ), hω_ub,
      hωp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)), hred.2.1] with
      n hn hlog hn001 hlog2r hlo hhi hω4 hωhi hωp hbad
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact ⟨hn, hlog, hn001, (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r, hlo, hhi, hω4, hωhi, hωp, hbad⟩
  rw [Filter.eventually_atTop] at hall_ev
  rcases hall_ev with ⟨M₀, hM₀⟩
  -- Set `C := 100000 / (1 - β)`:
  refine ⟨100000 / (1 - β), by
    have h1mβ : 0 < 1 - β := by linarith only [hβhi]
    positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max ((M₀ + 2) ^ 2) 100000, fun N₀ hN₀ => ?_⟩
  have hM₀_lt : M₀ < Nat.sqrt N₀ := by
    have h1 : (M₀ + 2) ^ 2 ≤ N₀ := le_trans (le_max_left _ _) hN₀
    have h2 : M₀ + 2 ≤ Nat.sqrt N₀ := (Nat.le_sqrt).mpr (by nlinarith only [h1])
    omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN₀; omega)
  have hlogN₀_ge : (10 : ℝ) ^ 12 ≤ Real.log (N₀ : ℝ) :=
    (hM₀ N₀ (by have h1 := le_trans (le_max_left _ _) hN₀; nlinarith only [h1])).2.1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := by linarith only [hlogN₀_ge]
  -- Apply `dyadic_bad_count_le` with `m_lo := Nat.sqrt N₀`, `C_blk := 40000 / (1 - β)`, `G := Real.log N₀`!
  have hdyad := dyadic_bad_count_le (B := fun n => n ∉ S) (N₀ := N₀) (m_lo := Nat.sqrt N₀)
    (C := 40000 / (1 - β)) (G := Real.log (N₀ : ℝ))
    (by
      have h1mβ : 0 < 1 - β := by linarith only [hβhi]
      positivity) hlogN₀_pos ?_
  · have hsq_le : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) / Real.log (N₀ : ℝ) := by
      have hsq : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hN₀_pos.le, sq]; exact_mod_cast Nat.sqrt_le N₀
      have hlog_sq : Real.log (N₀ : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        have ha : Real.log (N₀ : ℝ) ≤ 4 * (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hN₀_pos] at h; linarith
        have hb : 4 ≤ (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ (N₀ : ℝ) := by norm_num; exact_mod_cast (show 256 ≤ N₀ by have := le_trans (le_max_right _ _) hN₀; omega)
          have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
        have hsp : (N₀ : ℝ) ^ (1 / 4 : ℝ) * (N₀ : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N₀ : ℝ) := by
          rw [← Real.rpow_add hN₀_pos, Real.sqrt_eq_rpow]; norm_num
        nlinarith only [ha, hb, hsp, Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ)]
      rw [le_div_iff₀ hlogN₀_pos]
      have h1 := mul_le_mul hsq hlog_sq hlogN₀_pos.le (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hN₀_pos.le] at h1
    rw [div_le_iff₀ hN₀_pos]
    have h1mβ : 0 < 1 - β := by linarith only [hβhi]
    have h1le : 1 ≤ 20000 / (1 - β) := by rw [one_le_div h1mβ]; linarith only [hβ0]
    have hcoeff : (2 * (40000 / (1 - β)) + 1) * (N₀ : ℝ) / Real.log (N₀ : ℝ)
        ≤ 100000 / (1 - β) / Real.log (N₀ : ℝ) * (N₀ : ℝ) := by
      rw [show 100000 / (1 - β) / Real.log (N₀ : ℝ) * (N₀ : ℝ) = (100000 / (1 - β)) * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [h1le, show 2 * (40000 / (1 - β)) + 20000 / (1 - β) = 100000 / (1 - β) by ring]) hN₀_pos.le) hlogN₀_pos.le
    linarith only [hdyad, hsq_le, hcoeff,
      show (N₀ : ℝ) / Real.log (N₀ : ℝ) + 2 * (40000 / (1 - β)) * (N₀ : ℝ) / Real.log (N₀ : ℝ)
        = (2 * (40000 / (1 - β)) + 1) * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
  · -- Dyadic block `[a, b]` with `Nat.sqrt N₀ < a ≤ b ≤ N₀`, `b ≤ 2 * a`!
    intro a b ha_gt hab hb_le hb2a
    have ha_ge : M₀ ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloga_ge : (10 : ℝ) ^ 12 ≤ Real.log (a : ℝ) := (hM₀ a ha_ge).2.1
    have hloga_pos : 0 < Real.log (a : ℝ) := by linarith only [hloga_ge]
    have hlogb_le2a : Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) := by
      have h1 : Real.log (b : ℝ) ≤ Real.log (2 * (a : ℝ)) := Real.log_le_log hb_pos (by exact_mod_cast hb2a)
      rw [Real.log_mul (by norm_num) ha_pos.ne'] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [h1, hl2, hloga_ge]
    have hlogN₀_le2a : Real.log (N₀ : ℝ) ≤ 3 * Real.log (a : ℝ) := by
      have hN₀_le_a2 : (N₀ : ℝ) ≤ (a : ℝ) ^ 2 := by
        have hnat : N₀ < (Nat.sqrt N₀ + 1) ^ 2 := Nat.lt_succ_sqrt' N₀
        have hle : N₀ ≤ a ^ 2 := by nlinarith only [hnat, ha_gt]
        exact_mod_cast hle
      have h1 := Real.log_le_log hN₀_pos hN₀_le_a2
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, hloga_pos]
    set q_b : ℝ := -Real.log (1 - p b)
    have hpb_pos : 0 < p b := Real.rpow_pos_of_pos hb_pos (-β)
    have hpb_le14 : p b ≤ 1 / 4 := by
      have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
      have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
      have h2 : 1 / Real.log (b : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith only [hloga_ge, hlogb_ge]) (by norm_num)]
        linarith only [hloga_ge, hlogb_ge]
      linarith only [h1, h2]
    have hqb_pos : 0 < q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14]), hpb_pos]
    set K_max : ℕ := Nat.ceil (4 * (b : ℝ) * q_b / Real.log (a : ℝ))
    set s_max : ℝ := 12 * Real.log (b : ℝ) / q_b
    have hsmax_pos : 0 < s_max := by
      dsimp only [s_max]
      have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
      have hlogb_pos : 0 < Real.log (b : ℝ) := lt_of_lt_of_le hloga_pos hlogb_ge
      positivity
    -- Every `n ∈ Icc a b` satisfies `K_gnm n ... ≤ K_max` and `n / K ≤ s_max`:
    have hn_prop : ∀ n ∈ Finset.Icc a b,
        let k := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        1 ≤ k ∧ k ≤ K_max ∧ (n : ℝ) / (k : ℝ) ≤ s_max ∧
        |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 205 / Real.log (a : ℝ) := by
      intro n hn_mem
      have hnb := Finset.mem_Icc.mp hn_mem
      have ha_n : M₀ ≤ n := le_trans ha_ge hnb.1
      obtain ⟨hn10, hlogn12, hn001, hlog2, hplo, hphi, hω4, hωhi, hωp, _⟩ := hM₀ n ha_n
      have hloc := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn10
        (by rw [one_pow, div_one, max_self]; exact hlogn12) hn001 hlog2 hplo (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4 hωhi hωp
      dsimp only at hloc
      obtain ⟨_, _, _, _, _, hK1, hK_Keq, _, _, hK_qs, _, hKeq_ub, hsK_ub, _⟩ := hloc
      -- Compare `n * q(p n) ≤ b * q_b` and `q(p n) ≥ q_b`:
      have hqn_mono : ∀ x, a ≤ x → x < b → (x : ℝ) * (-Real.log (1 - p x)) ≤ ((x + 1 : ℕ) : ℝ) * (-Real.log (1 - p (x + 1))) := by
        intro x hxa hxb
        have hxM : M₀ ≤ x := le_trans ha_ge hxa
        have hx10 := (hM₀ x hxM).1
        have hpx4 : p x ≤ 1 / 4 := by
          have h1 := (hM₀ x hxM).2.2.2.2.2.1
          have h2 : 1 / Real.log (x : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [(hM₀ x hxM).2.1]) (by norm_num)]; linarith only [(hM₀ x hxM).2.1]
          linarith only [h1, h2]
        exact (poly_seq_step_bounds hβ0 hβhi hx10 hpx4).2.2.2
      have hnq_le_bq : (n : ℝ) * (-Real.log (1 - p n)) ≤ (b : ℝ) * q_b := by
        have haux : ∀ y, n ≤ y → y ≤ b → (n : ℝ) * (-Real.log (1 - p n)) ≤ (y : ℝ) * (-Real.log (1 - p y)) := by
          intro y hny hyb
          induction y, hny using Nat.le_induction with
          | base => exact le_rfl
          | succ y hny' ih => exact le_trans (ih (by omega)) (hqn_mono y (by omega) (by omega))
        exact haux b hnb.2 le_rfl
      have hqp_ge_qb : q_b ≤ -Real.log (1 - p n) := by
        have hpb_le_pn : p b ≤ p n := by
          dsimp only [p]; rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ))]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnb.2) hβ0.le)
        have hpn4 : p n ≤ 1 / 4 := by
          have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hlogn12]) (by norm_num)]; linarith only [hlogn12]
          linarith only [hphi, h2]
        dsimp only [q_b]; linarith [Real.log_le_log (show 0 < 1 - p n by linarith only [hpn4]) (by linarith only [hpb_le_pn] : 1 - p n ≤ 1 - p b)]
      have hloga_le_n : Real.log (a : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hnb.1)
      have hlogn_le_b : Real.log (n : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hnb.2)
      have hk_le_Kmax : K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) ≤ K_max := by
        have h1 : (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) :=
          le_trans (by exact_mod_cast hK_Keq)
            (le_trans hKeq_ub (div_le_div₀ (by positivity) (by linarith only [hnq_le_bq]) hloga_pos hloga_le_n))
        have h2 : (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ (K_max : ℝ) := le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      have hs_le_smax : (n : ℝ) / (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ s_max := by
        dsimp only [s_max]
        have h1 : 6 * Real.log (n : ℝ) / (-Real.log (1 - p n)) ≤ 6 * Real.log (b : ℝ) / q_b :=
          div_le_div₀ (by positivity) (by linarith only [hlogn_le_b]) hqb_pos hqp_ge_qb
        have hpos : 0 < Real.log (b : ℝ) / q_b := div_pos (lt_of_lt_of_le hloga_pos (Real.log_le_log ha_pos (by exact_mod_cast hab))) hqb_pos
        linarith only [hsK_ub, h1, hpos, show 12 * Real.log (b : ℝ) / q_b = 6 * Real.log (b : ℝ) / q_b + 6 * (Real.log (b : ℝ) / q_b) by ring]
      have hqs_a : |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ)) - 2 * Real.log (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ)| ≤ 205 / Real.log (a : ℝ) :=
        le_trans hK_qs (div_le_div_of_nonneg_left (by norm_num) hloga_pos hloga_le_n)
      exact ⟨hK1, hk_le_Kmax, hs_le_smax, hqs_a⟩
    -- Partition `B_blk := (Icc a b).filter (· ∉ S)` by `k = K_gnm n ... ∈ Icc 1 K_max`!
    set B_blk := (Finset.Icc a b).filter (fun n => n ∉ S)
    have hpart : B_blk.card ≤ ∑ k ∈ Finset.Icc 1 K_max,
        (B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card := by
      have hsub : B_blk ⊆ (Finset.Icc 1 K_max).biUnion (fun k => B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)) := by
        intro n hn
        have hm := (Finset.mem_filter.mp hn).1
        have hp := hn_prop n hm
        exact Finset.mem_biUnion.mpr ⟨K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n),
          Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    -- Bound each fiber `S_k` by `100 * s_max / ((1 - β) * log a)`!
    have hfiber : ∀ k ∈ Finset.Icc 1 K_max,
        ((B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ)
          ≤ 100 * s_max / ((1 - β) * Real.log (a : ℝ)) := by
      intro k hk_mem
      set S_k := B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)
      by_cases hne : S_k.Nonempty
      · set n₁ := S_k.min' hne
        set n₂ := S_k.max' hne
        have hn1_mem := Finset.min'_mem S_k hne
        have hn2_mem := Finset.max'_mem S_k hne
        have hn1_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1_mem).1).1
        have hn2_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2_mem).1).1
        have hn12 : n₁ ≤ n₂ := Finset.min'_le S_k n₂ hn2_mem
        have hk_eq1 : K_gnm n₁ (M_ceil n₁ (p n₁) (ω n₁)) (1 / ω n₁) = k := (Finset.mem_filter.mp hn1_mem).2
        have hk_eq2 : K_gnm n₂ (M_ceil n₂ (p n₂) (ω n₂)) (1 / ω n₂) = k := (Finset.mem_filter.mp hn2_mem).2
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        -- Sandwiched `q_{m0} * (n / k)` closeness across `[n₁, n₂]`:
        have hqs_Icc : ∀ n, n₁ ≤ n → n ≤ n₂ →
            |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
              ≤ 215 / Real.log (a : ℝ) := by
          refine qs_close_on_Icc_of_endpoint_close (p := p) (a := a) (n₁ := n₁) (n₂ := n₂) (k := k)
            (hM₀ a ha_ge).1 hloga_ge hn1_ab.1 hn12 hk1 ?_ ?_ ?_ ?_
          · intro n hn1 hn2
            have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
            have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ n hnM).1; omega)
            have h1 := (hM₀ n hnM).2.2.2.2.2.1
            have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [(hM₀ n hnM).2.1]) (by norm_num)]; linarith only [(hM₀ n hnM).2.1]
            exact ⟨Real.rpow_pos_of_pos hn_pos' (-β), by linarith only [h1, h2]⟩
          · intro n hn1 hn2
            have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
            have h1 := (hM₀ n hnM).2.2.2.2.2.1
            have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [(hM₀ n hnM).2.1]) (by norm_num)]; linarith only [(hM₀ n hnM).2.1]
            exact (poly_seq_step_bounds hβ0 hβhi (hM₀ n hnM).1 (by linarith only [h1, h2])).2.2.2
          · have h := (hn_prop n₁ (Finset.mem_Icc.mpr hn1_ab)).2.2.2; rwa [hk_eq1] at h
          · have h := (hn_prop n₂ (Finset.mem_Icc.mpr hn2_ab)).2.2.2; rwa [hk_eq2] at h
        -- Also `k ≤ n₁` and `a^{1/3} ≤ k`:
        have hk_bounds1 : (n₁ : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧ k ≤ n₁ := by
          have hn1M : M₀ ≤ n₁ := le_trans ha_ge hn1_ab.1
          obtain ⟨hn10, hlogn12, hn001, hlog2, hplo, hphi, hω4, hωhi, hωp, _⟩ := hM₀ n₁ hn1M
          have hloc := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn10
            (by rw [one_pow, div_one, max_self]; exact hlogn12) hn001 hlog2 hplo (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4 hωhi hωp
          dsimp only at hloc
          rw [hk_eq1] at hloc
          exact ⟨hloc.2.2.2.2.1, le_trans hloc.2.2.2.2.2.2.1 hloc.2.2.2.2.2.2.2.1⟩
        have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (a : ℝ) ≤ Real.log (k : ℝ) := by
          have h1 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
            le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
          have := Real.log_le_log (Real.rpow_pos_of_pos ha_pos _) h1; rwa [Real.log_rpow ha_pos] at this
        -- Apply `count_window_of_periodic_drift` on `f n := log Z_all_gnm n (m0 n) k` with `r₁ = 0`, `D = ((1 - β) / 6) * log a`!
        let f : ℕ → ℝ := fun n => Real.log (Z_all_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k)
        have hS_sub : S_k ⊆ (Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max) := by
          intro n hn
          have hn_B := (Finset.mem_filter.mp hn).1
          have hkn_eq : K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k := (Finset.mem_filter.mp hn).2
          have hn_ab := (Finset.mem_filter.mp hn_B).1
          have hn_notS : n ∉ S := (Finset.mem_filter.mp hn_B).2
          have hbad := (hM₀ n (le_trans ha_ge (Finset.mem_Icc.mp hn_ab).1)).2.2.2.2.2.2.2.2.2 hn_notS
          dsimp only at hbad; rw [hkn_eq] at hbad
          have hs_le : (n : ℝ) / (k : ℝ) ≤ s_max := by have := (hn_prop n hn_ab).2.2.1; rwa [hkn_eq] at this
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le S_k n hn, Finset.le_max' S_k n hn⟩, ?_, ?_⟩
          · dsimp only [f]; linarith only [hbad.1, hs_le, show -(n : ℝ) / (k : ℝ) = -((n : ℝ) / (k : ℝ)) by ring]
          · dsimp only [f]; linarith only [hbad.2, hs_le]
        have hstep_drop : ∀ n, n₁ ≤ n → n < n₂ → f (n + 1) ≤ f n - ((1 - β) / 6) * Real.log (a : ℝ) := by
          intro n hn1 hn2
          have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
          have hn1M : M₀ ≤ n + 1 := by omega
          obtain ⟨hn10, hlogn12, hn001, hlog2, hplo, hphi, hω4, hωhi, hωp, _⟩ := hM₀ n hnM
          obtain ⟨hn1_10, hlogn1_12, hn1_001, hlog2_1, hplo1, hphi1, hω4_1, hωhi_1, hωp_1, _⟩ := hM₀ (n + 1) hn1M
          have hloc_n := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn10
            (by rw [one_pow, div_one, max_self]; exact hlogn12) hn001 hlog2 hplo (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4 hωhi hωp
          have hloc_n1 := gnp_threshold_m0_bounds (ε := 1) (by norm_num) (by norm_num) hn1_10
            (by rw [one_pow, div_one, max_self]; exact hlogn1_12) hn1_001 hlog2_1 hplo1 (by rwa [show (2 - 1 : ℝ) = 1 by norm_num]) hω4_1 hωhi_1 hωp_1
          dsimp only at hloc_n hloc_n1
          set m := Nat.floor (p n * (n.choose 2 : ℝ))
          set m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
          have hpn4 : p n ≤ 1 / 4 := by
            have h2 : 1 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hlogn12]) (by norm_num)]; linarith only [hlogn12]
            linarith only [hphi, h2]
          have hpoly := poly_seq_step_bounds hβ0 hβhi hn10 hpn4
          dsimp only at hpoly
          have hqs1_cl : |(-Real.log (1 - (m₁ : ℝ) / ((n + 1).choose 2 : ℝ))) * (((n + 1 : ℕ) : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
            le_trans (hqs_Icc (n + 1) (by omega) hn2) (by rw [div_le_div_iff₀ hloga_pos (by norm_num)]; linarith only [hloga_ge])
          have hqs_cl : |(-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
            le_trans (hqs_Icc n hn1 hn2.le) (by rw [div_le_div_iff₀ hloga_pos (by norm_num)]; linarith only [hloga_ge])
          have hm_close : (m₁ : ℝ) ≤ 2 * (m : ℝ) := by
            have hm1_le : (m₁ : ℝ) ≤ p (n + 1) * ((n + 1).choose 2 : ℝ) := Nat.floor_le (by positivity)
            have hp1_le : p (n + 1) ≤ p n := by
              dsimp only [p]; rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) hβ0.le)
            have hN1_le : ((n + 1).choose 2 : ℝ) ≤ (3 / 2 : ℝ) * (n.choose 2 : ℝ) := by
              rw [choose_two_cast, choose_two_cast]; push_cast
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              nlinarith only [hnR]
            have hm_ge : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (m : ℝ) := by
              have hlt := Nat.sub_one_lt_floor (p n * (n.choose 2 : ℝ))
              have hpN : (10 : ℝ) ≤ p n * (n.choose 2 : ℝ) := by
                have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                  rw [choose_two_cast]
                  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                  nlinarith only [hnR]
                have hnp : (1 : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 := by
                  rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
                  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
                have hl : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
                have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
                have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
                    = ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 2 / 4) := by ring
                nlinarith only [hm, hrw, hnp, hl]
              linarith only [hlt, hpN]
            have h1 := mul_le_mul hp1_le hN1_le (by positivity) (by positivity)
            nlinarith only [hm1_le, h1, hm_ge]
          have hstep := Z_all_gnm_succ_n_le (ε := 1) (by norm_num) (by norm_num)
            hn10 hk1 (le_trans hk_bounds1.2 hn1) hloc_n.1 hpoly.2.2.1 hloc_n1.2.1
            (by rw [one_pow, div_one, max_self]; exact hlogn12) hn001 hloc_n1.2.2.1 hloc_n1.2.2.2.1
            hloc_n.2.2.2.1 hqs1_cl hm_close
          dsimp only at hstep
          -- Show both `Z_all_gnm n m k > 0` and `Z_all_gnm (n + 1) m₁ k > 0`:
          have hZ_pos_both : 0 < Z_all_gnm n m k ∧ 0 < Z_all_gnm (n + 1) m₁ k := by
            have hFm_le : ∀ j mj : ℕ, 10000 ≤ j → k ≤ j → (j : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) →
                (mj : ℝ) / (j.choose 2 : ℝ) ≤ 1 / 4 → equitableMonoPairs j k + mj ≤ j.choose 2 := by
              intro j mj hj10 hkj hkj_lo hpmj
              have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
              have hN_ge : (j : ℝ) ^ 2 / 4 ≤ (j.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
                nlinarith only [hjR]
              have hN_pos : (0 : ℝ) < (j.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
              have hFeq := equitableMonoPairs_le_ns_half (n := j) hk1
              have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
                have h1 : (20 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) := by
                  have ha : (20 : ℝ) ^ (3 : ℕ) ≤ (j : ℝ) := by norm_num; exact_mod_cast (show 8000 ≤ j by omega)
                  have hb := Real.rpow_le_rpow (by norm_num) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
                linarith only [h1, hkj_lo]
              have hs_le : (j : ℝ) / (k : ℝ) ≤ (j : ℝ) / 10 := div_le_div_of_nonneg_left hj_pos.le (by norm_num) hk10
              have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
              have hF_le : (equitableMonoPairs j k : ℝ) ≤ (j.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le, hjR, hN_ge, hj_pos]
              have hm_le : (mj : ℝ) ≤ (j.choose 2 : ℝ) / 4 := by linarith only [(div_le_iff₀ hN_pos).mp hpmj]
              exact_mod_cast (show ((equitableMonoPairs j k + mj : ℕ) : ℝ) ≤ (j.choose 2 : ℝ) by push_cast; linarith only [hF_le, hm_le, hN_pos])
            have hn1_pos' : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
            have hk_n : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
              have hn_le2n1 : (n : ℝ) ≤ 2 * (n₁ : ℝ) := by exact_mod_cast (show n ≤ 2 * n₁ by omega)
              have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (n₁ : ℝ) ^ (1 / 3 : ℝ) := by
                have ha := Real.rpow_le_rpow (by positivity) hn_le2n1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                rw [Real.mul_rpow (by norm_num) hn1_pos'.le] at ha
                have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                  calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2
                nlinarith only [ha, h2, Real.rpow_pos_of_pos hn1_pos' (1 / 3 : ℝ)]
              linarith only [h1, hk_bounds1.1]
            have hk_n1 : ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
              have hn_le2n1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n₁ : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * n₁ by omega)
              have h1 : ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (n₁ : ℝ) ^ (1 / 3 : ℝ) := by
                have ha := Real.rpow_le_rpow (by positivity) hn_le2n1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                rw [Real.mul_rpow (by norm_num) hn1_pos'.le] at ha
                have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                  calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2
                nlinarith only [ha, h2, Real.rpow_pos_of_pos hn1_pos' (1 / 3 : ℝ)]
              linarith only [h1, hk_bounds1.1]
            have hpm_4 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 4 := by
              have h1 := hloc_n.2.2.2.1
              have h2 : (2 - 1 / 2 : ℝ) / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hlogn12]) (by norm_num)]; linarith only [hlogn12]
              linarith only [h1, h2]
            have hpm1_4 : (m₁ : ℝ) / ((n + 1).choose 2 : ℝ) ≤ 1 / 4 := by
              have h1 := hloc_n1.2.2.2.1
              have h2 : (2 - 1 / 2 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith only [hlogn1_12]) (by norm_num)]; linarith only [hlogn1_12]
              linarith only [h1, h2]
            exact ⟨(Z_eq_and_all_gnm_pos hk1 (hFm_le n m hn10 (le_trans hk_bounds1.2 hn1) hk_n hpm_4)).2,
              (Z_eq_and_all_gnm_pos hk1 (hFm_le (n + 1) m₁ hn1_10 (by omega) hk_n1 hpm1_4)).2⟩
          -- Take `Real.log` of `hstep` and apply `edge_increment_partial_cancel`:
          have hlog_step := Real.log_le_log hZ_pos_both.2 hstep
          rw [Real.log_mul (Real.exp_pos _).ne' hZ_pos_both.1.ne', Real.log_exp] at hlog_step
          set s : ℝ := (n : ℝ) / (k : ℝ)
          set q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
          have hpn_le : (m : ℝ) / (n.choose 2 : ℝ) ≤ p n := by
            have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
          have hs_ge2 : 2 ≤ s := by
            have hqn_le3 : q_n ≤ 3 / Real.log (n : ℝ) := by
              have h1 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / Real.log (n : ℝ) := le_trans hpn_le hphi
              have hnn : 0 ≤ (m : ℝ) / (n.choose 2 : ℝ) := by positivity
              have hhalf : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 := le_trans h1 (by rw [div_le_div_iff₀ (by linarith only [hlogn12]) (by norm_num)]; linarith only [hlogn12])
              have hq := le_log_one_sub_quad hnn hhalf
              have hsq : ((m : ℝ) / (n.choose 2 : ℝ)) ^ 2 ≤ (m : ℝ) / (n.choose 2 : ℝ) := by nlinarith only [hnn, hhalf]
              have h23 : 2 / Real.log (n : ℝ) ≤ 3 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by linarith only [hlogn12])
              dsimp only [q_n]; linarith only [hq, hsq, h1, h23, show 2 * (1 / Real.log (n : ℝ)) = 2 / Real.log (n : ℝ) by ring]
            have hqs_ge : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ q_n * s := by linarith only [(abs_le.mp hqs_cl).1, hlogk_ge3, hloga_ge]
            have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
            have hs_nn : 0 ≤ s := by positivity
            have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqn_le3 hs_nn)
            have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * s = 3 * s / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ 3 * s / Real.log (n : ℝ))
            nlinarith only [h2, hloga_ge, hlogn12]
          have hps_le : p n * s ≤ 2 * Real.log (k : ℝ) + 2 := by
            have hpn_ge : p n - 1 / (n.choose 2 : ℝ) ≤ (m : ℝ) / (n.choose 2 : ℝ) := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1s : (1 / (n.choose 2 : ℝ)) * s ≤ 1 := by
              have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                nlinarith only [hnR]
              have hs_n : s ≤ (n : ℝ) := div_le_self (by positivity) (by exact_mod_cast hk1)
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              have h1 : (n : ℝ) ≤ (n.choose 2 : ℝ) := by nlinarith only [hN_ge, hnR]
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [h1, hnR]
              rw [one_div_mul_eq_div, div_le_one hN_pos]; linarith only [hs_n, h1]
            have hm := mul_le_mul_of_nonneg_right (le_trans hpn_ge hqn_ge) (show 0 ≤ s by positivity)
            linarith only [hm, h1s, (abs_le.mp hqs_cl).2]
          have hps_le_n : p n * s ≤ (n : ℝ) := by
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast (le_trans hk_bounds1.2 hn1))
            have hlogn_le : 2 * Real.log (n : ℝ) + 2 ≤ (n : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 10 by positivity)
              rw [Real.log_div (by positivity) (by norm_num)] at h
              have hl10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              linarith only [h, hl10, hnR]
            linarith only [hps_le, hlk, hlogn_le]
          have hcancel := edge_increment_partial_cancel (n := n) (m := m) (m₁ := m₁) (p_val := p n) (s := s) (γ := β / 2)
            (by omega) hpoly.2.2.1 (Real.rpow_pos_of_pos (by positivity) (-β)).le (by linarith only [hpn4])
            hpn_le (by linarith only [hβ0]) (by linarith only [hβhi]) hs_ge2
            (div_le_self (by positivity) (by exact_mod_cast hk1)) hps_le_n hpoly.2.1
          have hdrift : Real.log (k : ℝ) - q_n * s + ((m : ℝ) / (n.choose 2 : ℝ)) * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) + 80
              ≤ -((1 - β) / 6) * Real.log (a : ℝ) := by
            have hβ_term : (β / 2) * (p n * s) ≤ β * Real.log (k : ℝ) + 1 := by
              nlinarith only [hps_le, hβ0, hβhi]
            have h90 : (90 : ℝ) ≤ ((1 - β) / 2) * Real.log (k : ℝ) := by
              have h1mβ : (1 / 3 : ℝ) ≤ 1 - β := by linarith only [hβhi]
              nlinarith only [h1mβ, hlogk_ge3, hloga_ge]
            have h1mβ_k : ((1 - β) / 6) * Real.log (a : ℝ) ≤ ((1 - β) / 2) * Real.log (k : ℝ) := by
              nlinarith only [hlogk_ge3, hβhi]
            linarith only [hcancel, hβ_term, (abs_le.mp hqs_cl).1, h90, h1mβ_k]
          dsimp only [f]
          linarith only [hlog_step, hdrift]
        have h1mβ : 0 < 1 - β := by linarith only [hβhi]
        have hcnt := count_window_of_periodic_drift (f := f) (a := n₁) (b := n₂) (k := k) (r₁ := 0)
          (lo := -s_max) (hi := 2 * s_max) (D := ((1 - β) / 6) * Real.log (a : ℝ)) (R_step := 0)
          hk1 (by omega) (by positivity) le_rfl
          (by linarith only [hsmax_pos]) (by simp; positivity)
          (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) (fun n h1 h2 _ => hstep_drop n h1 h2)
        have hS_le : (S_k.card : ℝ) ≤ (((Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hS_sub
        have h1_le : (1 : ℝ) ≤ s_max / ((1 - β) * Real.log (a : ℝ)) := by
          rw [one_le_div (by positivity)]
          have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
          have hlogb_pos : 0 < Real.log (b : ℝ) := lt_of_lt_of_le hloga_pos hlogb_ge
          have hqb_le : q_b ≤ 3 / Real.log (b : ℝ) := by
            have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
            have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
            have hp2 : p b ^ 2 ≤ p b := by nlinarith only [hpb_pos, hpb_le14]
            have h23 : 2 / Real.log (b : ℝ) ≤ 3 / Real.log (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogb_pos.le
            dsimp only [q_b]; linarith only [hq, hp2, h1, h23, show 2 * (1 / Real.log (b : ℝ)) = 2 / Real.log (b : ℝ) by ring]
          have hs_big : 4 * (Real.log (b : ℝ)) ^ 2 ≤ s_max := by
            dsimp only [s_max]; rw [le_div_iff₀ hqb_pos]
            have h1 := mul_le_mul_of_nonneg_left hqb_le (show 0 ≤ 4 * (Real.log (b : ℝ)) ^ 2 by positivity)
            have hrw : 4 * (Real.log (b : ℝ)) ^ 2 * (3 / Real.log (b : ℝ)) = 12 * Real.log (b : ℝ) := by field_simp [hlogb_pos.ne']; ring
            linarith only [h1, hrw]
          nlinarith only [hs_big, hlogb_ge, hloga_ge, hβ0]
        have hrew : 4 * (2 * s_max - -s_max + ((0 : ℕ) : ℝ) * 0) / (((1 - β) / 6) * Real.log (a : ℝ)) + ((0 : ℕ) : ℝ)
            = 72 * s_max / ((1 - β) * Real.log (a : ℝ)) := by
          push_cast; field_simp [h1mβ.ne', hloga_pos.ne']; ring
        have hpos_rat : (0 : ℝ) < s_max / ((1 - β) * Real.log (a : ℝ)) := by positivity
        have h72 : 72 * s_max / ((1 - β) * Real.log (a : ℝ)) + s_max / ((1 - β) * Real.log (a : ℝ))
            = 73 * s_max / ((1 - β) * Real.log (a : ℝ)) := by ring
        have h100 : 73 * s_max / ((1 - β) * Real.log (a : ℝ)) ≤ 100 * s_max / ((1 - β) * Real.log (a : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith only [hsmax_pos]) (by positivity)
        linarith only [hS_le, hcnt, hrew, h1_le, h72, h100]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have h1mβ : 0 < 1 - β := by linarith only [hβhi]
        positivity
    -- Sum over `k ∈ Icc 1 K_max`:
    have hsum : (B_blk.card : ℝ) ≤ (K_max : ℝ) * (100 * s_max / ((1 - β) * Real.log (a : ℝ))) := by
      have h1 : (B_blk.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K_max,
          ((B_blk.filter (fun n => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ) := by exact_mod_cast hpart
      have h2 := Finset.sum_le_sum hfiber
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
      exact le_trans h1 h2
    have hKmax_smax : (K_max : ℝ) * s_max ≤ 120 * (b : ℝ) := by
      have hK_lt : (K_max : ℝ) ≤ 5 * (b : ℝ) * q_b / Real.log (a : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * (b : ℝ) * q_b / Real.log (a : ℝ) by positivity)
        have hge1 : 1 ≤ (b : ℝ) * q_b / Real.log (a : ℝ) := by
          rw [one_le_div hloga_pos]
          have hqb_ge : p b ≤ q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14])]
          have hplo_b := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.1
          have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
          have hbp : (b : ℝ) ^ (1 / 3 : ℝ) * (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have hm := mul_le_mul_of_nonneg_left hplo_b hb_pos.le
            have hsp : (b : ℝ) * (b : ℝ) ^ (-(2 / 3 : ℝ)) = (b : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (b : ℝ)]
              rw [← Real.rpow_add hb_pos]; norm_num
            rwa [← mul_assoc, hsp] at hm
          have h1b : (1 : ℝ) ≤ (b : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hb_ge1 (by norm_num)
          have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
          have hlogb_sq : Real.log (a : ℝ) ≤ (Real.log (b : ℝ)) ^ 2 := by nlinarith only [hlogb_ge, hloga_ge]
          have hbp_ge : (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * p b := by
            have h1 := mul_le_mul_of_nonneg_right h1b (sq_nonneg (Real.log (b : ℝ)))
            linarith only [hbp, h1]
          have hbq : (b : ℝ) * p b ≤ (b : ℝ) * q_b := mul_le_mul_of_nonneg_left hqb_ge hb_pos.le
          linarith only [hlogb_sq, hbp_ge, hbq]
        linarith only [hlt, hge1, show 4 * (b : ℝ) * q_b / Real.log (a : ℝ) + (b : ℝ) * q_b / Real.log (a : ℝ) = 5 * (b : ℝ) * q_b / Real.log (a : ℝ) by ring]
      have hprod : (5 * (b : ℝ) * q_b / Real.log (a : ℝ)) * s_max ≤ 120 * (b : ℝ) := by
        dsimp only [s_max]
        have hrw : 5 * (b : ℝ) * q_b / Real.log (a : ℝ) * (12 * Real.log (b : ℝ) / q_b)
            = 60 * (b : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) := by field_simp [hqb_pos.ne', hloga_pos.ne']; ring
        rw [hrw]
        have hrat : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 2 := (div_le_iff₀ hloga_pos).mpr hlogb_le2a
        nlinarith only [hrat, hb_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hK_lt hsmax_pos.le) hprod
    have hfin : (K_max : ℝ) * (100 * s_max / ((1 - β) * Real.log (a : ℝ)))
        ≤ 40000 / (1 - β) * (b : ℝ) / Real.log (N₀ : ℝ) := by
      have h1mβ : 0 < 1 - β := by linarith only [hβhi]
      have hrw1 : (K_max : ℝ) * (100 * s_max / ((1 - β) * Real.log (a : ℝ)))
          = 100 * ((K_max : ℝ) * s_max) / ((1 - β) * Real.log (a : ℝ)) := by ring
      rw [hrw1]
      have h1 : 100 * ((K_max : ℝ) * s_max) / ((1 - β) * Real.log (a : ℝ))
          ≤ 12000 * (b : ℝ) / ((1 - β) * Real.log (a : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith only [hKmax_smax]) (by positivity)
      have h2 : 12000 * (b : ℝ) / ((1 - β) * Real.log (a : ℝ))
          ≤ 36000 * (b : ℝ) / ((1 - β) * Real.log (N₀ : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hlogN₀_le2a (show 0 ≤ 12000 * (b : ℝ) * (1 - β) by positivity)
        linarith only [hmul, show 12000 * (b : ℝ) * ((1 - β) * Real.log (N₀ : ℝ)) = 12000 * (b : ℝ) * (1 - β) * Real.log (N₀ : ℝ) by ring,
          show 36000 * (b : ℝ) * ((1 - β) * Real.log (a : ℝ)) = 12000 * (b : ℝ) * (1 - β) * (3 * Real.log (a : ℝ)) by ring]
      have h3 : 36000 * (b : ℝ) / ((1 - β) * Real.log (N₀ : ℝ))
          ≤ 40000 / (1 - β) * (b : ℝ) / Real.log (N₀ : ℝ) := by
        rw [show 40000 / (1 - β) * (b : ℝ) / Real.log (N₀ : ℝ) = 40000 * (b : ℝ) / ((1 - β) * Real.log (N₀ : ℝ)) by
          field_simp [h1mβ.ne', hlogN₀_pos.ne']]
        exact div_le_div_of_nonneg_right (by nlinarith only [hb_pos]) (by positivity)
      exact le_trans h1 (le_trans h2 h3)
    exact le_trans hsum hfin

end ChiGnpE2E
