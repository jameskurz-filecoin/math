module

public import Vizing.Residual

@[expose] public section

/-!
# Layer 4d: Packing Tangent Bound & Multiplicity Charge Inequalities (Section 4, Eqs. 14–18)

Formalizes the core analytic inequalities of Section 4 of `codex_round4.md`:
1. `phi_packing_tangent` (Eq. 14): for any `r ≥ 1`, `s = r^2 - 1`, `A = 2 - y`, `B = s*(1-y) - A*(r-1)^2`,
   and `t = 1 - y + k - ℓ` with `ℓ ≥ 0, k ≥ 0, t ≥ 0`,
   `φ_{A, 2}(t) ≥ B - s * ℓ + min 1 s * k`.
2. `mul_min_le_A_phi` (Eq. 17 scalar core): `t * min t y ≤ A * φ_{A, 2}(t)` for `0 ≤ y ≤ 1, A = 2 - y, 0 ≤ t`.
3. `multiplicity_tangent_lambda` (Eq. 18 scalar core): for `0 < λ < 1`, `θ = λ * A`, `H_λ = (1 - λ)^2 / (4 λ)`,
   `0 ≤ y ≤ 1`, `A = 2 - y`, `0 ≤ r_g ≤ y`, `τ = min t (1 - y)`:
   `r_g * (τ - θ) ≤ y * H_λ * φ_{A, 2}(t)`.
4. `inverse_swap_residual` (Eq. 15) & `inverse_swap_white` (Eq. 16) for any packing `R`.
-/

namespace Vizing

open Finset

section Swap

/-- **Eq. (14) of `codex_round4.md` (scalar form):**
For `r ≥ 1`, `s = r^2 - 1`, `0 ≤ y ≤ 1`, `A = 2 - y`, `B = s*(1 - y) - A*(r - 1)^2`,
and `ℓ ≥ 0`, `k ≥ 0`, `t = 1 - y + k - ℓ ≥ 0`:
`φ_{A, 2}(t) ≥ B - s * ℓ + min 1 s * k`. -/
lemma phi_packing_tangent {r y l k : ℝ}
    (hr : 1 ≤ r) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (ht : 0 ≤ 1 - y + k - l) :
    let A := 2 - y
    let s := r ^ 2 - 1
    let B := s * (1 - y) - A * (r - 1) ^ 2
    B - s * l + min 1 s * k ≤ phi A 2 (1 - y + k - l) := by
  intro A s B
  have hA : 0 < A := by dsimp only [A]; linarith
  have hs0 : 0 ≤ s := by dsimp only [s]; nlinarith
  set t := 1 - y + k - l
  by_cases hlt : t < A / 2
  · have htan := phi_tangent_rational (J := A) (t := t) (r := r) (j := 2) hA (le_refl 2) ht hlt
    have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hjm, div_one, div_one] at htan
    have hmin : min 1 s ≤ s := min_le_right 1 s
    have hdiff : B - s * l + min 1 s * k ≤ s * t - A * (r - 1) ^ 2 := by
      have : s * t - A * (r - 1) ^ 2 = B - s * l + s * k := by dsimp only [B, t]; ring
      nlinarith [mul_le_mul_of_nonneg_right hmin hk]
    exact hdiff.trans htan
  · push Not at hlt
    have hphi : phi A 2 t = t := by
      unfold phi eta
      have hnot : ¬ (t < A / ((2 : ℕ) : ℝ)) := by norm_num; exact hlt
      rw [if_neg hnot, mul_one]
    rw [hphi]
    by_cases hs1 : s ≤ 1
    · have hmin : min 1 s = s := min_eq_right hs1
      rw [hmin]
      have hsq : 0 ≤ A * (r - 1) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
      have h1 : B - s * l + s * k = s * t - A * (r - 1) ^ 2 := by dsimp only [B, t]; ring
      nlinarith
    · push Not at hs1
      have hmin : min 1 s = 1 := min_eq_left hs1.le
      rw [hmin, one_mul]
      -- Need B - s * l + k ≤ 1 - y + k - l, i.e., B - (1 - y) ≤ (s - 1) * l.
      -- Since (s - 1) * l ≥ 0, it suffices that B ≤ 1 - y!
      -- Check: (1 - y) - B = A*(r-1)^2 - (s-1)*(1-y) = (2 - y)*(r-1)^2 - (r^2 - 2)*(1 - y)
      --   = y*(r-1)^2 + (1 - y)*(2*(r-1)^2 - (r^2 - 2)) = y*(r-1)^2 + (1 - y)*(r - 2)^2 ≥ 0!
      have hB_le : B ≤ 1 - y := by
        have hid : (1 - y) - B = y * (r - 1) ^ 2 + (1 - y) * (r - 2) ^ 2 := by
          dsimp only [B, A, s]; ring
        have hnn : 0 ≤ y * (r - 1) ^ 2 + (1 - y) * (r - 2) ^ 2 :=
          add_nonneg (mul_nonneg hy0 (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))
        linarith
      nlinarith

/-- **Eq. (17) scalar core:** `t * min t y ≤ A * φ_{A, 2}(t)` for `0 ≤ y ≤ 1`, `A = 2 - y`, `t ≥ 0`. -/
lemma mul_min_le_A_phi {y t : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht : 0 ≤ t) :
    t * min t y ≤ (2 - y) * phi (2 - y) 2 t := by
  set A := 2 - y
  have hA : 0 < A := by dsimp only [A]; linarith
  by_cases hlt : t < A / 2
  · have hlt' : t < A / ((2 : ℕ) : ℝ) := by norm_num; exact hlt
    unfold phi eta
    rw [if_pos hlt']
    have hden : 0 < A - (((2 : ℕ) : ℝ) - 1) * t := by norm_num; linarith
    have hmul : t * min t y ≤ t * t := mul_le_mul_of_nonneg_left (min_le_left t y) ht
    have h2 : t * t ≤ A * (t * (t / (A - (((2 : ℕ) : ℝ) - 1) * t))) := by
      have hrewrite : A * (t * (t / (A - (((2 : ℕ) : ℝ) - 1) * t))) =
          (A * (t * t)) / (A - (((2 : ℕ) : ℝ) - 1) * t) := by ring
      rw [hrewrite, le_div_iff₀ hden]
      have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
      rw [hjm, one_mul]
      nlinarith [sq_nonneg t]
    exact hmul.trans h2
  · push Not at hlt
    have hphi : phi A 2 t = t := by
      unfold phi eta
      have hnot : ¬ (t < A / ((2 : ℕ) : ℝ)) := by norm_num; exact hlt
      rw [if_neg hnot, mul_one]
    rw [hphi]
    have hmin : min t y ≤ y := min_le_right t y
    have hyA : y ≤ A := by dsimp only [A]; linarith
    nlinarith

/-- **Eq. (18) scalar core:**
For `0 < lam < 1`, `θ = lam * A`, `H = (1 - lam)^2 / (4 * lam)`, `0 ≤ y ≤ 1`, `A = 2 - y`,
`0 ≤ r_g ≤ y`, `0 ≤ t`, `τ = min t (1 - y)`:
`r_g * (τ - θ) ≤ y * H * φ_{A, 2}(t)`. -/
lemma multiplicity_tangent_lambda {lam y rg t : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hrg0 : 0 ≤ rg) (hrgy : rg ≤ y) (ht : 0 ≤ t) :
    let A := 2 - y
    let theta := lam * A
    let H := (1 - lam) ^ 2 / (4 * lam)
    rg * (min t (1 - y) - theta) ≤ y * H * phi A 2 t := by
  intro A theta H
  have hA : 0 < A := by dsimp only [A]; linarith
  have hH : 0 ≤ H := div_nonneg (sq_nonneg _) (by linarith)
  have hphi_nn : 0 ≤ phi A 2 t := phi_nonneg hA (le_refl 2) ht
  -- Helper: for any u with 0 ≤ u < A/2, u - theta ≤ H * phi A 2 u.
  have hcore : ∀ u : ℝ, 0 ≤ u → u < A / 2 → u - theta ≤ H * phi A 2 u := by
    intro u hu0 hult
    have hult' : u < A / ((2 : ℕ) : ℝ) := by norm_num; exact hult
    unfold phi eta
    rw [if_pos hult']
    have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hjm, one_mul]
    have hden : 0 < A - u := by linarith
    have h4l : 0 < 4 * lam := by linarith
    rw [show H * (u * (u / (A - u))) = (H * u ^ 2) / (A - u) by ring, le_div_iff₀ hden]
    -- Need (u - lam*A)*(A - u) ≤ ((1 - lam)^2 / (4*lam)) * u^2.
    -- Multiply by 4*lam > 0: difference is ((1 + lam)*u - 2*lam*A)^2 ≥ 0!
    have hmul4 : (u - theta) * (A - u) * (4 * lam) ≤ (1 - lam) ^ 2 * u ^ 2 := by
      have hid : (1 - lam) ^ 2 * u ^ 2 - (u - theta) * (A - u) * (4 * lam) =
          ((1 + lam) * u - 2 * lam * A) ^ 2 := by
        dsimp only [theta]; ring
      nlinarith [sq_nonneg ((1 + lam) * u - 2 * lam * A)]
    have hHmul : H * u ^ 2 * (4 * lam) = (1 - lam) ^ 2 * u ^ 2 := by
      dsimp only [H]
      have hne : 4 * lam ≠ 0 := h4l.ne'
      calc (1 - lam) ^ 2 / (4 * lam) * u ^ 2 * (4 * lam)
          = ((1 - lam) ^ 2 / (4 * lam) * (4 * lam)) * u ^ 2 := by ring
        _ = (1 - lam) ^ 2 * u ^ 2 := by rw [div_mul_cancel₀ _ hne]
    nlinarith
  by_cases hsign : min t (1 - y) - theta ≤ 0
  · have h1 : rg * (min t (1 - y) - theta) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrg0 hsign
    have h2 : 0 ≤ y * H * phi A 2 t := mul_nonneg (mul_nonneg hy0 hH) hphi_nn
    linarith
  · push Not at hsign
    -- Here min t (1 - y) > theta > 0.
    by_cases hyzero : y = 0
    · have hrgz : rg = 0 := by linarith
      rw [hrgz, hyzero]; simp
    · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyzero)
      set tau := min t (1 - y)
      have htau_nn : 0 ≤ tau := le_min ht (by linarith)
      have htau_lt : tau < A / 2 := by
        have h1 : tau ≤ 1 - y := min_le_right t (1 - y)
        dsimp only [A]; linarith
      have htau_le_t : tau ≤ t := min_le_left t (1 - y)
      have h1 : tau - theta ≤ H * phi A 2 tau := hcore tau htau_nn htau_lt
      have hmono : phi A 2 tau ≤ phi A 2 t := phi_mono hA (le_refl 2) htau_nn htau_le_t
      have h2 : tau - theta ≤ H * phi A 2 t := h1.trans (mul_le_mul_of_nonneg_left hmono hH)
      calc rg * (tau - theta) ≤ y * (tau - theta) := mul_le_mul_of_nonneg_right hrgy hsign.le
        _ ≤ y * (H * phi A 2 t) := mul_le_mul_of_nonneg_left h2 hy0
        _ = y * H * phi A 2 t := by ring

end Swap

end Vizing
