module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic
public import ChiGnpUnified.BreakdownAndMultiGiant

/-!
# Exact Zero-Stirling Equitable Step Bounds, Quiet Planting Contiguity, and Chebyshev LLN Sandwich

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Genuine finite-combinatorics and finite-probability engines for equitable chromatic concentration,
quiet planting / information-theoretic contiguity, and the law of large numbers:

1. `equitableMonoPairs_drop_ge_s0` & `zero_stirling_step_eq_ge_s0`: exact monochromatic-pair drop
   `F_k - F_{k+1} = C(s₀ + 1, 2)` and exact zero-Stirling factorial ratio lower bound
   `U_{k+1} / U_k ≥ (s₀ + 1)^s₀ / (k + 1)^(s₀ + 1)` for `r ≥ s₀`.
2. `equitableMonoPairs_drop_lt_s0` & `zero_stirling_step_eq_lt_s0`: exact monochromatic-pair drop
   `F_k - F_{k+1} = C(s₀, 2) + r` and exact zero-Stirling factorial ratio lower bound
   `U_{k+1} / U_k ≥ (1 / s₀) * (s₀ / k)^(s₀ - 1)` for `0 ≤ r < s₀ ≤ k`.
3. `quiet_planting_tv_le_half_sqrt_second_moment`: finite-space quiet planting / Achlioptas–Coja-Oghlan
   contiguity bound `TV(Q_planted, P) ≤ (1 / 2) * sqrt(E[Z^2] / E[Z]^2 - 1)` for the exact
   size-biased (Nishimori) planted law `Q_planted(ω) = (Z(ω) / E[Z]) * P(ω)`.
4. `pointwise_coloring_sandwich`, `chebyshev_ratio_lln`, and `sandwich_lln_transfer`: exact
   pointwise colouring sandwich `Z_tame ≤ Z_surj ≤ Z_all` for every graph `G`, finite-space
   Chebyshev LLN `P(|Z / E[Z] - 1| ≥ ε) ≤ (1 / ε^2) * (E[Z^2] / E[Z]^2 - 1)`, and unconditional
   LLN remainder transfer to any `Z_mid ∈ [Z_tame, Z_all]`.
-/

@[expose] public section

namespace ChiGnpUnified

open Finset
open scoped Classical

/-! ### Exact Zero-Stirling Equitable Step Bounds (`STEP_eq`) -/

/-- Exact monochromatic-pair count `F_k = (k - r) * C(s₀, 2) + r * C(s₀ + 1, 2)` for an
equitable `k`-colouring of `n = k * s₀ + r` vertices. -/
def equitableMonoPairs (k s₀ r : ℕ) : ℕ :=
  (k - r) * s₀.choose 2 + r * (s₀ + 1).choose 2

/-- Unordered equitable `k`-colouring count
`U_k = n! / (r! * (k - r)! * (s₀!)^(k - r) * ((s₀ + 1)!)^r)` over `ℝ`. -/
noncomputable def equitableCount (n k s₀ r : ℕ) : ℝ :=
  (n.factorial : ℝ) /
    ((r.factorial : ℝ) * ((k - r).factorial : ℝ)
      * ((s₀.factorial : ℝ) ^ (k - r)) * (((s₀ + 1).factorial : ℝ) ^ r))

private lemma factorial_add_le_mul_pow (a d M : ℕ) (hM : a + d ≤ M) :
    (a + d).factorial ≤ a.factorial * M ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h1, Nat.factorial_succ, pow_succ]
    have hstep : a + d + 1 ≤ M := by omega
    have ih' := ih (by omega)
    calc
      (a + d + 1) * (a + d).factorial
          ≤ M * (a.factorial * M ^ d) := Nat.mul_le_mul hstep ih'
      _ = a.factorial * (M ^ d * M) := by ring

private lemma choose_two_eq_mul_sub (m : ℕ) :
    2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have h := Nat.even_mul_pred_self m
  obtain ⟨t, ht⟩ := h
  omega

/-- **Theorem 14a (Exact Equitable Monochromatic-Pair Drop, `r ≥ s₀`):**
`F_k = F_{k+1} + C(s₀ + 1, 2)` in `ℕ` whenever `s₀ ≤ r < k`. -/
theorem equitableMonoPairs_drop_ge_s0 {k s₀ r : ℕ} (hr_lo : s₀ ≤ r) (hr_hi : r < k) :
    equitableMonoPairs k s₀ r
      = equitableMonoPairs (k + 1) s₀ (r - s₀) + (s₀ + 1).choose 2 := by
  unfold equitableMonoPairs
  have h1 : k + 1 - (r - s₀) = (k - r) + (s₀ + 1) := by omega
  rw [h1]
  have hch : (s₀ + 1).choose 2 = s₀.choose 2 + s₀ := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ s₀ 1
  zify [hr_lo, le_of_lt hr_hi]
  have hchZ : (((s₀ + 1).choose 2 : ℕ) : ℤ) = (s₀.choose 2 : ℤ) + (s₀ : ℤ) := by
    exact_mod_cast hch
  have h2Z : 2 * (s₀.choose 2 : ℤ) = (s₀ : ℤ) * ((s₀ : ℤ) - 1) := by
    cases s₀ with
    | zero => simp
    | succ m =>
      have h := choose_two_eq_mul_sub (m + 1)
      have hZ : 2 * ((m + 1).choose 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
        exact_mod_cast h
      push_cast at hZ ⊢
      nlinarith
  nlinarith

/-- **Theorem 14b (Zero-Stirling Exact Equitable Ratio & Lower Bound, `r ≥ s₀`):**
For any `n, k, s₀, r : ℕ` with `s₀ ≤ r < k`, the exact ratio `U_{k+1} / U_k` equals
`r! * (k - r)! * (s₀ + 1)^s₀ / ((r - s₀)! * (k - r + s₀ + 1)! * s₀!)`
and is bounded below (without Stirling) by `(s₀ + 1)^s₀ / (k + 1)^(s₀ + 1)`. -/
theorem zero_stirling_step_eq_ge_s0 (n : ℕ) {k s₀ r : ℕ} (hr_lo : s₀ ≤ r) (hr_hi : r < k) :
    equitableCount n (k + 1) s₀ (r - s₀) / equitableCount n k s₀ r
      = (r.factorial : ℝ) * ((k - r).factorial : ℝ) * ((s₀ + 1 : ℝ) ^ s₀)
          / (((r - s₀).factorial : ℝ) * ((k - r + s₀ + 1).factorial : ℝ) * (s₀.factorial : ℝ))
    ∧ ((s₀ + 1 : ℝ) ^ s₀) / ((k + 1 : ℝ) ^ (s₀ + 1))
        ≤ equitableCount n (k + 1) s₀ (r - s₀) / equitableCount n k s₀ r := by
  have hkr1 : k + 1 - (r - s₀) = k - r + s₀ + 1 := by omega
  have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_r : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hfac_rs : (0 : ℝ) < ((r - s₀).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (r - s₀)
  have hfac_kr : (0 : ℝ) < ((k - r).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k - r)
  have hfac_krs : (0 : ℝ) < ((k - r + s₀ + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k - r + s₀ + 1)
  have hfac_s : (0 : ℝ) < (s₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s₀
  have hfac_s1 : (0 : ℝ) < ((s₀ + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (s₀ + 1)
  have hratio :
      equitableCount n (k + 1) s₀ (r - s₀) / equitableCount n k s₀ r
        = (r.factorial : ℝ) * ((k - r).factorial : ℝ) * ((s₀ + 1 : ℝ) ^ s₀)
            / (((r - s₀).factorial : ℝ) * ((k - r + s₀ + 1).factorial : ℝ) * (s₀.factorial : ℝ)) := by
    unfold equitableCount
    rw [hkr1]
    have hs1 : ((s₀ + 1).factorial : ℝ) = ((s₀ : ℝ) + 1) * (s₀.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ s₀
    have hpow_r : (((s₀ + 1).factorial : ℝ) ^ r)
        = (((s₀ + 1).factorial : ℝ) ^ (r - s₀)) * (((s₀ + 1).factorial : ℝ) ^ s₀) := by
      rw [← pow_add, Nat.sub_add_cancel hr_lo]
    have hpow_kr : ((s₀.factorial : ℝ) ^ (k - r + s₀ + 1))
        = ((s₀.factorial : ℝ) ^ (k - r)) * ((s₀.factorial : ℝ) ^ s₀) * (s₀.factorial : ℝ) := by
      rw [pow_succ, pow_add]
    rw [hpow_r, hpow_kr, hs1, mul_pow]
    field_simp [ne_of_gt hfac_n, ne_of_gt hfac_r, ne_of_gt hfac_rs, ne_of_gt hfac_kr,
      ne_of_gt hfac_krs, ne_of_gt hfac_s, ne_of_gt hfac_s1, ne_of_gt (pow_pos hfac_s _),
      ne_of_gt (pow_pos hfac_s1 _)]
    rw [mul_pow]
  refine ⟨hratio, ?_⟩
  rw [hratio]
  have hch_ge : ((r - s₀).factorial : ℝ) * (s₀.factorial : ℝ) ≤ (r.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hr_lo
    have hpos : 1 ≤ r.choose s₀ := Nat.choose_pos hr_lo
    have hnat : (r - s₀).factorial * s₀.factorial ≤ r.factorial := by
      calc
        (r - s₀).factorial * s₀.factorial
            ≤ r.choose s₀ * s₀.factorial * (r - s₀).factorial := by
              have : 1 * (s₀.factorial * (r - s₀).factorial)
                  ≤ r.choose s₀ * (s₀.factorial * (r - s₀).factorial) :=
                Nat.mul_le_mul_right _ hpos
              nlinarith
        _ = r.factorial := h
    exact_mod_cast hnat
  have hkr_le : ((k - r + s₀ + 1).factorial : ℝ)
      ≤ ((k - r).factorial : ℝ) * ((k + 1 : ℝ) ^ (s₀ + 1)) := by
    have hnat := factorial_add_le_mul_pow (k - r) (s₀ + 1) (k + 1) (by omega)
    have hcast : (((k - r + (s₀ + 1)).factorial : ℕ) : ℝ)
        ≤ (((k - r).factorial * (k + 1) ^ (s₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have heq : k - r + (s₀ + 1) = k - r + s₀ + 1 := by omega
    rw [heq] at hcast
    push_cast at hcast
    exact hcast
  have hden1 : (0 : ℝ) < (k + 1 : ℝ) ^ (s₀ + 1) := by positivity
  have hden2 : (0 : ℝ) < ((r - s₀).factorial : ℝ) * ((k - r + s₀ + 1).factorial : ℝ)
      * (s₀.factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hprod : ((r - s₀).factorial : ℝ) * ((k - r + s₀ + 1).factorial : ℝ) * (s₀.factorial : ℝ)
      ≤ (r.factorial : ℝ) * ((k - r).factorial : ℝ) * ((k + 1 : ℝ) ^ (s₀ + 1)) := by
    calc
      ((r - s₀).factorial : ℝ) * ((k - r + s₀ + 1).factorial : ℝ) * (s₀.factorial : ℝ)
          = (((r - s₀).factorial : ℝ) * (s₀.factorial : ℝ)) * ((k - r + s₀ + 1).factorial : ℝ) := by ring
      _ ≤ (r.factorial : ℝ) * (((k - r).factorial : ℝ) * ((k + 1 : ℝ) ^ (s₀ + 1))) :=
          mul_le_mul hch_ge hkr_le (by positivity) (by positivity)
      _ = (r.factorial : ℝ) * ((k - r).factorial : ℝ) * ((k + 1 : ℝ) ^ (s₀ + 1)) := by ring
  have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (s₀ + 1 : ℝ) ^ s₀)
  nlinarith

/-- **Theorem 15a (Exact Equitable Monochromatic-Pair Drop, `0 ≤ r < s₀ ≤ k`):**
With `t := s₀ - 1 - r`, `F_k = F_{k+1} + C(s₀, 2) + r` in `ℕ`. -/
theorem equitableMonoPairs_drop_lt_s0 {k s₀ r : ℕ}
    (hs₀ : 0 < s₀) (hr : r < s₀) (hsk : s₀ ≤ k) :
    equitableMonoPairs k s₀ r
      = equitableMonoPairs (k + 1) (s₀ - 1) (k - (s₀ - 1 - r)) + s₀.choose 2 + r := by
  unfold equitableMonoPairs
  set t := s₀ - 1 - r
  have hsub1 : k + 1 - (k - t) = t + 1 := by omega
  have hsub2 : s₀ - 1 + 1 = s₀ := by omega
  rw [hsub1, hsub2]
  have hch_s1 : (s₀ + 1).choose 2 = s₀.choose 2 + s₀ := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ s₀ 1
  have hch_sm1 : s₀.choose 2 = (s₀ - 1).choose 2 + (s₀ - 1) := by
    cases s₀ with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ m 1
  have ht_eq : r + t + 1 = s₀ := by omega
  have ht_le : t ≤ k := by omega
  have hr_le : r ≤ k := by omega
  zify [ht_le, hr_le, hs₀]
  have hch1Z : (((s₀ + 1).choose 2 : ℕ) : ℤ) = (s₀.choose 2 : ℤ) + (s₀ : ℤ) := by
    exact_mod_cast hch_s1
  have hch2Z : ((s₀.choose 2 : ℕ) : ℤ) = ((s₀ - 1).choose 2 : ℤ) + ((s₀ - 1 : ℕ) : ℤ) := by
    exact_mod_cast hch_sm1
  have h2Z : 2 * (s₀.choose 2 : ℤ) = (s₀ : ℤ) * ((s₀ : ℤ) - 1) := by
    cases s₀ with
    | zero => omega
    | succ m =>
      have h := choose_two_eq_mul_sub (m + 1)
      have hZ : 2 * ((m + 1).choose 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
        exact_mod_cast h
      push_cast at hZ ⊢
      nlinarith
  have hsm1Z : ((s₀ - 1 : ℕ) : ℤ) = (s₀ : ℤ) - 1 := by omega
  have htZ : (t : ℤ) = (s₀ : ℤ) - 1 - (r : ℤ) := by omega
  nlinarith

/-- **Theorem 15b (Zero-Stirling Exact Equitable Ratio & Lower Bound, `0 ≤ r < s₀ ≤ k`):**
With `t := s₀ - 1 - r`, the exact ratio `U_{k+1} / U_k` equals
`r! * (k - r)! * (s₀ + 1)^r * s₀^(t + 1) / ((k - t)! * (t + 1)! * s₀!)`
and is bounded below (without Stirling) by `(1 / s₀) * (s₀ / k)^(s₀ - 1)`. -/
theorem zero_stirling_step_eq_lt_s0 (n : ℕ) {k s₀ r : ℕ}
    (hs₀ : 0 < s₀) (hr : r < s₀) (hsk : s₀ ≤ k) :
    let t := s₀ - 1 - r
    equitableCount n (k + 1) (s₀ - 1) (k - t) / equitableCount n k s₀ r
      = (r.factorial : ℝ) * ((k - r).factorial : ℝ)
          * ((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1))
          / (((k - t).factorial : ℝ) * ((t + 1).factorial : ℝ) * (s₀.factorial : ℝ))
    ∧ (1 / (s₀ : ℝ)) * ((s₀ : ℝ) / (k : ℝ)) ^ (s₀ - 1)
        ≤ equitableCount n (k + 1) (s₀ - 1) (k - t) / equitableCount n k s₀ r := by
  intro t
  have hsub1 : k + 1 - (k - t) = t + 1 := by omega
  have hsub2 : s₀ - 1 + 1 = s₀ := by omega
  have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_r : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hfac_kr : (0 : ℝ) < ((k - r).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - r)
  have hfac_kt : (0 : ℝ) < ((k - t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - t)
  have hfac_t : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hfac_t1 : (0 : ℝ) < ((t + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (t + 1)
  have hfac_s : (0 : ℝ) < (s₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s₀
  have hfac_sm1 : (0 : ℝ) < ((s₀ - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (s₀ - 1)
  have hfac_s1 : (0 : ℝ) < ((s₀ + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (s₀ + 1)
  have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hs₀ hsk
  have hratio :
      equitableCount n (k + 1) (s₀ - 1) (k - t) / equitableCount n k s₀ r
        = (r.factorial : ℝ) * ((k - r).factorial : ℝ)
            * ((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1))
            / (((k - t).factorial : ℝ) * ((t + 1).factorial : ℝ) * (s₀.factorial : ℝ)) := by
    unfold equitableCount
    rw [hsub1, hsub2]
    have hs_pred : (s₀.factorial : ℝ) = (s₀ : ℝ) * ((s₀ - 1).factorial : ℝ) := by
      cases s₀ with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        exact_mod_cast Nat.factorial_succ m
    have hs_succ : ((s₀ + 1).factorial : ℝ) = ((s₀ : ℝ) + 1) * (s₀.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ s₀
    have hpow_num : ((s₀.factorial : ℝ) ^ (k - r)) * (((s₀ + 1).factorial : ℝ) ^ r)
        = ((s₀.factorial : ℝ) ^ k) * ((s₀ + 1 : ℝ) ^ r) := by
      rw [hs_succ, mul_pow]
      have hkr : k - r + r = k := by omega
      calc
        ((s₀.factorial : ℝ) ^ (k - r)) * (((s₀ : ℝ) + 1) ^ r * (s₀.factorial : ℝ) ^ r)
            = ((s₀.factorial : ℝ) ^ (k - r) * (s₀.factorial : ℝ) ^ r) * ((s₀ : ℝ) + 1) ^ r := by ring
        _ = (s₀.factorial : ℝ) ^ (k - r + r) * ((s₀ : ℝ) + 1) ^ r := by rw [← pow_add]
        _ = (s₀.factorial : ℝ) ^ k * ((s₀ : ℝ) + 1) ^ r := by rw [hkr]
    have hpow_den : (((s₀ - 1).factorial : ℝ) ^ (t + 1)) * ((s₀.factorial : ℝ) ^ (k - t))
        * ((s₀ : ℝ) ^ (t + 1))
        = ((s₀.factorial : ℝ) ^ k) * (s₀.factorial : ℝ) := by
      have hkt : (t + 1) + (k - t) = k + 1 := by omega
      calc
        (((s₀ - 1).factorial : ℝ) ^ (t + 1)) * ((s₀.factorial : ℝ) ^ (k - t)) * ((s₀ : ℝ) ^ (t + 1))
            = (((s₀ : ℝ) * ((s₀ - 1).factorial : ℝ)) ^ (t + 1)) * ((s₀.factorial : ℝ) ^ (k - t)) := by
              rw [mul_pow]; ring
        _ = ((s₀.factorial : ℝ) ^ (t + 1)) * ((s₀.factorial : ℝ) ^ (k - t)) := by rw [← hs_pred]
        _ = (s₀.factorial : ℝ) ^ ((t + 1) + (k - t)) := by rw [← pow_add]
        _ = (s₀.factorial : ℝ) ^ (k + 1) := by rw [hkt]
        _ = (s₀.factorial : ℝ) ^ k * (s₀.factorial : ℝ) := by rw [pow_succ]
    have hden_eq : (((s₀ - 1).factorial : ℝ) ^ (t + 1)) * ((s₀.factorial : ℝ) ^ (k - t))
        = ((s₀.factorial : ℝ) ^ k * (s₀.factorial : ℝ)) / ((s₀ : ℝ) ^ (t + 1)) := by
      rw [eq_div_iff (ne_of_gt (pow_pos hs₀_pos _))]
      exact hpow_den
    rw [mul_assoc ((r.factorial : ℝ) * ((k - r).factorial : ℝ)), hpow_num]
    rw [mul_assoc (((k - t).factorial : ℝ) * ((t + 1).factorial : ℝ)), hden_eq]
    field_simp [ne_of_gt hfac_n, ne_of_gt hfac_r, ne_of_gt hfac_kr, ne_of_gt hfac_kt,
      ne_of_gt hfac_t1, ne_of_gt hfac_s, ne_of_gt (pow_pos hfac_s _), ne_of_gt (pow_pos hs₀_pos _)]
  refine ⟨hratio, ?_⟩
  rw [hratio]
  -- Four exact elementary inequalities:
  -- (1) t! * (k - t)! ≤ k!
  have h1 : (t.factorial : ℝ) * ((k - t).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    have ht_le : t ≤ k := by omega
    have h := Nat.choose_mul_factorial_mul_factorial ht_le
    have hpos : 1 ≤ k.choose t := Nat.choose_pos ht_le
    have hnat : t.factorial * (k - t).factorial ≤ k.factorial := by
      have : 1 * (t.factorial * (k - t).factorial)
          ≤ k.choose t * (t.factorial * (k - t).factorial) := Nat.mul_le_mul_right _ hpos
      nlinarith
    exact_mod_cast hnat
  -- (2) k! ≤ (k - r)! * k^r
  have h2 : (k.factorial : ℝ) ≤ ((k - r).factorial : ℝ) * ((k : ℝ) ^ r) := by
    have hnat := factorial_add_le_mul_pow (k - r) r k (by omega)
    have heq : k - r + r = k := by omega
    rw [heq] at hnat
    exact_mod_cast hnat
  -- (3) s₀! ≤ r! * s₀^(s₀ - r)
  have h3 : (s₀.factorial : ℝ) ≤ (r.factorial : ℝ) * ((s₀ : ℝ) ^ (s₀ - r)) := by
    have hnat := factorial_add_le_mul_pow r (s₀ - r) s₀ (by omega)
    have heq : r + (s₀ - r) = s₀ := by omega
    rw [heq] at hnat
    exact_mod_cast hnat
  -- (4) s₀^s₀ ≤ (s₀ + 1)^r * s₀^(t + 1)
  have h4 : (s₀ : ℝ) ^ s₀ ≤ ((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1)) := by
    have hexp : r + (t + 1) = s₀ := by omega
    calc
      (s₀ : ℝ) ^ s₀ = (s₀ : ℝ) ^ r * (s₀ : ℝ) ^ (t + 1) := by rw [← pow_add, hexp]
      _ ≤ ((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀_pos.le (by linarith) r) (by positivity)
  -- Combine (1)–(4) to get `(1 / (t + 1)) * (s₀ / k)^r ≤ ratio`
  have ht1_fac : ((t + 1).factorial : ℝ) = ((t + 1 : ℕ) : ℝ) * (t.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ t
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hmid : (1 / ((t + 1 : ℕ) : ℝ)) * ((s₀ : ℝ) / (k : ℝ)) ^ r
      ≤ (r.factorial : ℝ) * ((k - r).factorial : ℝ)
          * ((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1))
          / (((k - t).factorial : ℝ) * ((t + 1).factorial : ℝ) * (s₀.factorial : ℝ)) := by
    rw [div_pow, ht1_fac]
    have hdenL : (0 : ℝ) < (k : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) := by positivity
    have hdenR : (0 : ℝ) < ((k - t).factorial : ℝ) * (((t + 1 : ℕ) : ℝ) * (t.factorial : ℝ))
        * (s₀.factorial : ℝ) := by positivity
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ hdenL hdenR]
    have hcomb1 : ((k - t).factorial : ℝ) * (t.factorial : ℝ)
        ≤ ((k - r).factorial : ℝ) * ((k : ℝ) ^ r) := by linarith [h1, h2]
    have hsr : (s₀ : ℝ) ^ r * (s₀ : ℝ) ^ (s₀ - r) = (s₀ : ℝ) ^ s₀ := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hr)]
    have hcomb2 : (s₀ : ℝ) ^ r * (s₀.factorial : ℝ)
        ≤ (r.factorial : ℝ) * (((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1))) := by
      calc
        (s₀ : ℝ) ^ r * (s₀.factorial : ℝ)
            ≤ (s₀ : ℝ) ^ r * ((r.factorial : ℝ) * ((s₀ : ℝ) ^ (s₀ - r))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (r.factorial : ℝ) * ((s₀ : ℝ) ^ r * (s₀ : ℝ) ^ (s₀ - r)) := by ring
        _ = (r.factorial : ℝ) * ((s₀ : ℝ) ^ s₀) := by rw [hsr]
        _ ≤ (r.factorial : ℝ) * (((s₀ + 1 : ℝ) ^ r) * ((s₀ : ℝ) ^ (t + 1))) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
    have hprod := mul_le_mul hcomb1 hcomb2 (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod ht1_pos.le
    nlinarith
  -- Step down `(1 / s₀) * (s₀ / k)^(s₀ - 1) ≤ (1 / (t + 1)) * (s₀ / k)^r`
  have hstep_down : (1 / (s₀ : ℝ)) * ((s₀ : ℝ) / (k : ℝ)) ^ (s₀ - 1)
      ≤ (1 / ((t + 1 : ℕ) : ℝ)) * ((s₀ : ℝ) / (k : ℝ)) ^ r := by
    have hinv : 1 / (s₀ : ℝ) ≤ 1 / ((t + 1 : ℕ) : ℝ) := by
      apply one_div_le_one_div_of_le ht1_pos
      exact_mod_cast (show t + 1 ≤ s₀ by omega)
    have hsk_le : (s₀ : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      exact_mod_cast hsk
    have hpow_le : ((s₀ : ℝ) / (k : ℝ)) ^ (s₀ - 1) ≤ ((s₀ : ℝ) / (k : ℝ)) ^ r :=
      pow_le_pow_of_le_one (by positivity) hsk_le (by omega)
    exact mul_le_mul hinv hpow_le (by positivity) (by positivity)
  exact le_trans hstep_down hmid

/-! ### Finite-Space Quiet Planting / Achlioptas–Coja-Oghlan Contiguity Theorem -/

/-- Planted (size-biased / Nishimori) distribution `Q(ω) = (Z(ω) / E_P[Z]) * P(ω)`. -/
noncomputable def plantedLaw {Ω : Type*} [Fintype Ω] (P Z : Ω → ℝ) (ω : Ω) : ℝ :=
  (Z ω / finExpect P Z) * P ω

/-- Total variation distance `TV(Q, P) = (1 / 2) * ∑ ω, |Q ω - P ω|`. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (Q P : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω : Ω, |Q ω - P ω|

lemma plantedLaw_nonneg {Ω : Type*} [Fintype Ω] (P Z : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (hEZ_pos : 0 < finExpect P Z)
    (ω : Ω) : 0 ≤ plantedLaw P Z ω := by
  unfold plantedLaw
  exact mul_nonneg (div_nonneg (hZ_nonneg ω) hEZ_pos.le) (hP_nonneg ω)

lemma plantedLaw_sum_eq_one {Ω : Type*} [Fintype Ω] (P Z : Ω → ℝ)
    (hEZ_pos : 0 < finExpect P Z) :
    ∑ ω : Ω, plantedLaw P Z ω = 1 := by
  unfold plantedLaw finExpect
  have h1 : ∑ ω : Ω, (Z ω / ∑ x : Ω, P x * Z x) * P ω
      = (∑ ω : Ω, P ω * Z ω) / (∑ x : Ω, P x * Z x) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [h1]
  exact div_self (ne_of_gt hEZ_pos)

/-- Variance identity `E_P[(Z / E[Z] - 1)^2] = E_P[Z^2] / E_P[Z]^2 - 1`. -/
private lemma expect_ratio_sub_one_sq {Ω : Type*} [Fintype Ω] (P Z : Ω → ℝ)
    (hP_sum : ∑ ω : Ω, P ω = 1) (hEZ_pos : 0 < finExpect P Z) :
    finExpect P (fun ω => (Z ω / finExpect P Z - 1) ^ 2)
      = finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 - 1 := by
  set μ := finExpect P Z
  have hμ : μ ≠ 0 := ne_of_gt hEZ_pos
  have hexp : ∀ ω : Ω,
      P ω * (Z ω / μ - 1) ^ 2
        = (1 / μ ^ 2) * (P ω * Z ω ^ 2) - (2 / μ) * (P ω * Z ω) + P ω := by
    intro ω; field_simp [hμ]; ring
  unfold finExpect
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_sum]
  change (1 / μ ^ 2) * finExpect P (fun ω => Z ω ^ 2) - (2 / μ) * μ + 1
    = finExpect P (fun ω => Z ω ^ 2) / μ ^ 2 - 1
  field_simp [hμ]
  ring

/-- **Theorem 16 (Quiet Planting / Contiguity Total Variation Bound):**
Over any finite probability space `(Ω, P)` with `Z ≥ 0` and `E_P[Z] > 0`, the size-biased
planted distribution `plantedLaw P Z` satisfies
`TV(plantedLaw P Z, P) ≤ (1 / 2) * sqrt(E_P[Z^2] / E_P[Z]^2 - 1)`. -/
theorem quiet_planting_tv_le_half_sqrt_second_moment {Ω : Type*} [Fintype Ω]
    (P Z : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : ∑ ω : Ω, P ω = 1)
    (hEZ_pos : 0 < finExpect P Z) :
    tvDist (plantedLaw P Z) P
      ≤ (1 / 2 : ℝ) * Real.sqrt (finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 - 1) := by
  unfold tvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrew : ∑ ω : Ω, |plantedLaw P Z ω - P ω|
      = ∑ ω : Ω, Real.sqrt (P ω) * (Real.sqrt (P ω) * |Z ω / finExpect P Z - 1|) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold plantedLaw
    have hfac : (Z ω / finExpect P Z) * P ω - P ω = P ω * (Z ω / finExpect P Z - 1) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (hP_nonneg ω)]
    have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt (hP_nonneg ω)
    calc
      P ω * |Z ω / finExpect P Z - 1|
          = (Real.sqrt (P ω) * Real.sqrt (P ω)) * |Z ω / finExpect P Z - 1| := by rw [hsq]
      _ = Real.sqrt (P ω) * (Real.sqrt (P ω) * |Z ω / finExpect P Z - 1|) := by ring
  rw [hrew]
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω)
    (fun ω => Real.sqrt (P ω))
    (fun ω => Real.sqrt (P ω) * |Z ω / finExpect P Z - 1|)
  have h1 : ∑ ω : Ω, Real.sqrt (P ω) ^ 2 = 1 := by
    calc
      ∑ ω : Ω, Real.sqrt (P ω) ^ 2 = ∑ ω : Ω, P ω :=
        Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (hP_nonneg ω)
      _ = 1 := hP_sum
  have h2 : ∑ ω : Ω, (Real.sqrt (P ω) * |Z ω / finExpect P Z - 1|) ^ 2
      = finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 - 1 := by
    rw [← expect_ratio_sub_one_sq P Z hP_sum hEZ_pos]
    unfold finExpect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hP_nonneg ω), sq_abs]
  rw [h1, one_mul, h2] at hcs
  exact hcs

/-! ### Pointwise Colouring Sandwich and Finite-Space Chebyshev LLN -/

/-- Proper `k`-colouring predicate on a finite vertex set `V`. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (σ : V → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → σ u ≠ σ v

/-- `(lo, hi)`-tame profile predicate: every colour class has size in `[lo, hi]`. -/
noncomputable def IsTameColoring {V : Type*} [Fintype V] {k : ℕ} (lo hi : ℕ)
    (σ : V → Fin k) : Prop :=
  ∀ i : Fin k, lo ≤ (univ.filter (fun v : V => σ v = i)).card ∧
    (univ.filter (fun v : V => σ v = i)).card ≤ hi

/-- Normalized unordered tame proper `k`-colouring count `Z_tame = Y_tame / k!`. -/
noncomputable def Z_tame {V : Type*} [Fintype V] (G : SimpleGraph V) (k lo hi : ℕ) : ℝ :=
  ((univ.filter (fun σ : V → Fin k => IsProperColoring G σ ∧ IsTameColoring lo hi σ)).card : ℝ)
    / (k.factorial : ℝ)

/-- Normalized unordered surjective proper `k`-colouring count `Z_surj = Y_surj / k!`. -/
noncomputable def Z_surj {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  ((univ.filter (fun σ : V → Fin k => IsProperColoring G σ ∧ Function.Surjective σ)).card : ℝ)
    / (k.factorial : ℝ)

/-- Normalized unordered all proper `k`-colouring count `Z_all = Y_all / k!`. -/
noncomputable def Z_all {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  ((univ.filter (fun σ : V → Fin k => IsProperColoring G σ)).card : ℝ)
    / (k.factorial : ℝ)

/-- **Theorem 17a (Exact Pointwise Colouring Sandwich):**
Whenever `1 ≤ lo`, every `(lo, hi)`-tame proper `k`-colouring is surjective, giving the exact
pointwise sandwich `Z_tame(G) ≤ Z_surj(G) ≤ Z_all(G)` for every graph `G`. -/
theorem pointwise_coloring_sandwich {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k lo hi : ℕ} (hlo : 1 ≤ lo) :
    Z_tame G k lo hi ≤ Z_surj G k ∧ Z_surj G k ≤ Z_all G k := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  constructor
  · unfold Z_tame Z_surj
    apply div_le_div_of_nonneg_right _ hfac.le
    exact_mod_cast Finset.card_le_card (by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨hσ.1, fun i => ?_⟩
      have hcard : 0 < (univ.filter (fun v : V => σ v = i)).card :=
        lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hlo) (hσ.2 i).1
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v, hv⟩)
  · unfold Z_surj Z_all
    apply div_le_div_of_nonneg_right _ hfac.le
    exact_mod_cast Finset.card_le_card (by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ.1)

/-- **Theorem 17b (Finite-Space Chebyshev Ratio LLN):**
Over any finite probability space `(Ω, P)` with `E_P[Z] > 0` and `ε > 0`,
`P(|Z / E_P[Z] - 1| ≥ ε) ≤ (1 / ε^2) * (E_P[Z^2] / E_P[Z]^2 - 1)`. -/
theorem chebyshev_ratio_lln {Ω : Type*} [Fintype Ω] (P Z : Ω → ℝ) {ε : ℝ}
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : ∑ ω : Ω, P ω = 1)
    (hEZ_pos : 0 < finExpect P Z)
    (hε : 0 < ε) :
    finProb P (fun ω => ε ≤ |Z ω / finExpect P Z - 1|)
      ≤ (1 / ε ^ 2) * (finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 - 1) := by
  rw [← expect_ratio_sub_one_sq P Z hP_sum hEZ_pos]
  have hle : ε ^ 2 * finProb P (fun ω => ε ≤ |Z ω / finExpect P Z - 1|)
      ≤ finExpect P (fun ω => (Z ω / finExpect P Z - 1) ^ 2) := by
    unfold finProb finExpect
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ univ.filter (fun ω => ε ≤ |Z ω / finExpect P Z - 1|), ε ^ 2 * P ω
          ≤ ∑ ω ∈ univ.filter (fun ω => ε ≤ |Z ω / finExpect P Z - 1|),
              P ω * (Z ω / finExpect P Z - 1) ^ 2 := by
            refine Finset.sum_le_sum fun ω hω => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
            have hsq : ε ^ 2 ≤ (Z ω / finExpect P Z - 1) ^ 2 := by
              rw [← sq_abs (Z ω / finExpect P Z - 1)]
              exact pow_le_pow_left₀ hε.le hω 2
            have hmul := mul_le_mul_of_nonneg_left hsq (hP_nonneg ω)
            nlinarith
      _ ≤ ∑ ω : Ω, P ω * (Z ω / finExpect P Z - 1) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hP_nonneg ω) (sq_nonneg _)
  have hpos : 0 < ε ^ 2 := pow_pos hε 2
  have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hpos.le)
  have hsimp : (1 / ε ^ 2) * (ε ^ 2 * finProb P (fun ω => ε ≤ |Z ω / finExpect P Z - 1|))
      = finProb P (fun ω => ε ≤ |Z ω / finExpect P Z - 1|) := by
    field_simp [ne_of_gt hpos]
  nlinarith

/-- **Theorem 17c (Unconditional Sandwich LLN Remainder Transfer):**
Whenever `0 ≤ Z_tame ≤ Z_mid ≤ Z_all` pointwise, `E[Z_tame] > 0`, and
`E[Z_all - Z_tame] ≤ δ * E[Z_tame]` (`δ ≥ 0`), then for EVERY `ε > 0`:
`P(|Z_mid / E[Z_mid] - 1| ≥ ε) ≤ (9 / ε^2) * (E[Z_tame^2] / E[Z_tame]^2 - 1) + (3 / ε) * δ`. -/
theorem sandwich_lln_transfer {Ω : Type*} [Fintype Ω]
    (P Z_t Z_m Z_a : Ω → ℝ) {δ ε : ℝ}
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hP_sum : ∑ ω : Ω, P ω = 1)
    (hZt_nonneg : ∀ ω, 0 ≤ Z_t ω)
    (hZt_le_Zm : ∀ ω, Z_t ω ≤ Z_m ω)
    (hZm_le_Za : ∀ ω, Z_m ω ≤ Z_a ω)
    (hEZt_pos : 0 < finExpect P Z_t)
    (hδ_nonneg : 0 ≤ δ)
    (hrem : finExpect P (fun ω => Z_a ω - Z_t ω) ≤ δ * finExpect P Z_t)
    (hε : 0 < ε) :
    finProb P (fun ω => ε ≤ |Z_m ω / finExpect P Z_m - 1|)
      ≤ (9 / ε ^ 2) * (finExpect P (fun ω => Z_t ω ^ 2) / (finExpect P Z_t) ^ 2 - 1)
        + (3 / ε) * δ := by
  have hvar_nonneg : 0 ≤ finExpect P (fun ω => Z_t ω ^ 2) / (finExpect P Z_t) ^ 2 - 1 := by
    rw [← expect_ratio_sub_one_sq P Z_t hP_sum hEZt_pos]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hP_nonneg ω) (sq_nonneg _)
  rcases lt_or_ge (ε / 3) δ with hδ_big | hδ_small
  · -- When `δ > ε / 3`, `(3 / ε) * δ > 1 ≥ finProb P _` trivially
    have hprob_le_one : finProb P (fun ω => ε ≤ |Z_m ω / finExpect P Z_m - 1|) ≤ 1 := by
      unfold finProb
      calc
        ∑ ω ∈ univ.filter (fun ω => ε ≤ |Z_m ω / finExpect P Z_m - 1|), P ω
            ≤ ∑ ω : Ω, P ω := Finset.sum_le_univ_sum_of_nonneg hP_nonneg
        _ = 1 := hP_sum
    have hbig : 1 < (3 / ε) * δ := by
      have := mul_lt_mul_of_pos_left hδ_big (show (0 : ℝ) < 3 / ε by positivity)
      have hsimp : (3 / ε) * (ε / 3) = 1 := by field_simp [ne_of_gt hε]
      nlinarith
    have hterm_nn : 0 ≤ (9 / ε ^ 2) * (finExpect P (fun ω => Z_t ω ^ 2) / (finExpect P Z_t) ^ 2 - 1) :=
      mul_nonneg (by positivity) hvar_nonneg
    nlinarith
  · -- Core case: `δ ≤ ε / 3`
    have hEZt_le_EZm : finExpect P Z_t ≤ finExpect P Z_m :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hZt_le_Zm ω) (hP_nonneg ω)
    have hEZm_le_EZa : finExpect P Z_m ≤ finExpect P Z_a :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hZm_le_Za ω) (hP_nonneg ω)
    have hEZm_pos : 0 < finExpect P Z_m := lt_of_lt_of_le hEZt_pos hEZt_le_EZm
    have hEZa_le : finExpect P Z_a ≤ (1 + δ) * finExpect P Z_t := by
      have hdiff : finExpect P (fun ω => Z_a ω - Z_t ω) = finExpect P Z_a - finExpect P Z_t := by
        unfold finExpect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      nlinarith
    have hEZm_le : finExpect P Z_m ≤ (1 + δ) * finExpect P Z_t := le_trans hEZm_le_EZa hEZa_le
    -- Event inclusion into Chebyshev(Z_t, ε/3) ∪ Markov(Z_a - Z_t, ε/3)
    let A := univ.filter (fun ω : Ω => ε / 3 ≤ |Z_t ω / finExpect P Z_t - 1|)
    let B := univ.filter (fun ω : Ω => ε / 3 ≤ (Z_a ω - Z_t ω) / finExpect P Z_t)
    have hsub : univ.filter (fun ω : Ω => ε ≤ |Z_m ω / finExpect P Z_m - 1|) ⊆ A ∪ B := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      by_contra hnot
      simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_le] at hnot
      obtain ⟨hA, hB⟩ := hnot
      have hA_lo : -(ε / 3) < Z_t ω / finExpect P Z_t - 1 := (abs_lt.mp hA).1
      have hA_hi : Z_t ω / finExpect P Z_t - 1 < ε / 3 := (abs_lt.mp hA).2
      have hupper : Z_m ω / finExpect P Z_m - 1 < ε := by
        have h1 : Z_m ω / finExpect P Z_m ≤ Z_a ω / finExpect P Z_t := by
          calc
            Z_m ω / finExpect P Z_m
                ≤ Z_a ω / finExpect P Z_m := div_le_div_of_nonneg_right (hZm_le_Za ω) hEZm_pos.le
            _ ≤ Z_a ω / finExpect P Z_t :=
                div_le_div_of_nonneg_left (le_trans (hZt_nonneg ω) (le_trans (hZt_le_Zm ω) (hZm_le_Za ω)))
                  hEZt_pos hEZt_le_EZm
        have h2 : Z_a ω / finExpect P Z_t - 1
            = (Z_t ω / finExpect P Z_t - 1) + (Z_a ω - Z_t ω) / finExpect P Z_t := by
          field_simp [ne_of_gt hEZt_pos]
          ring
        nlinarith
      have hlower : -(ε) < Z_m ω / finExpect P Z_m - 1 := by
        have h1 : Z_t ω / ((1 + δ) * finExpect P Z_t) ≤ Z_m ω / finExpect P Z_m := by
          calc
            Z_t ω / ((1 + δ) * finExpect P Z_t)
                ≤ Z_t ω / finExpect P Z_m :=
                  div_le_div_of_nonneg_left (hZt_nonneg ω) hEZm_pos hEZm_le
            _ ≤ Z_m ω / finExpect P Z_m :=
                  div_le_div_of_nonneg_right (hZt_le_Zm ω) hEZm_pos.le
        have h1d : 0 < 1 + δ := by linarith
        have h2 : 1 - Z_t ω / ((1 + δ) * finExpect P Z_t) < ε := by
          have heq : 1 - Z_t ω / ((1 + δ) * finExpect P Z_t)
              = (δ + (1 - Z_t ω / finExpect P Z_t)) / (1 + δ) := by
            field_simp [ne_of_gt h1d, ne_of_gt hEZt_pos]
            ring
          rw [heq, div_lt_iff₀ h1d]
          nlinarith
        nlinarith
      have habs : |Z_m ω / finExpect P Z_m - 1| < ε := abs_lt.mpr ⟨hlower, hupper⟩
      nlinarith
    have hunion : finProb P (fun ω => ε ≤ |Z_m ω / finExpect P Z_m - 1|)
        ≤ (∑ ω ∈ A, P ω) + (∑ ω ∈ B, P ω) := by
      unfold finProb
      calc
        ∑ ω ∈ univ.filter (fun ω => ε ≤ |Z_m ω / finExpect P Z_m - 1|), P ω
            ≤ ∑ ω ∈ A ∪ B, P ω := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hP_nonneg ω
        _ ≤ (∑ ω ∈ A, P ω) + (∑ ω ∈ B, P ω) := by
            have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := P)
            have hinter : 0 ≤ ∑ ω ∈ A ∩ B, P ω := Finset.sum_nonneg fun ω _ => hP_nonneg ω
            linarith
    have hA_bound : ∑ ω ∈ A, P ω
        ≤ (9 / ε ^ 2) * (finExpect P (fun ω => Z_t ω ^ 2) / (finExpect P Z_t) ^ 2 - 1) := by
      have hc := chebyshev_ratio_lln P Z_t hP_nonneg hP_sum hEZt_pos (ε := ε / 3) (by positivity)
      have h9 : 1 / (ε / 3) ^ 2 = 9 / ε ^ 2 := by field_simp [ne_of_gt hε]; ring
      rw [h9] at hc
      exact hc
    have hB_bound : ∑ ω ∈ B, P ω ≤ (3 / ε) * δ := by
      have hmarkov : (ε / 3) * (∑ ω ∈ B, P ω)
          ≤ finExpect P (fun ω => (Z_a ω - Z_t ω) / finExpect P Z_t) := by
        unfold finExpect
        rw [Finset.mul_sum]
        calc
          ∑ ω ∈ B, (ε / 3) * P ω
              ≤ ∑ ω ∈ B, P ω * ((Z_a ω - Z_t ω) / finExpect P Z_t) := by
                refine Finset.sum_le_sum fun ω hω => ?_
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hω
                have := mul_le_mul_of_nonneg_left hω (hP_nonneg ω)
                nlinarith
          _ ≤ ∑ ω : Ω, P ω * ((Z_a ω - Z_t ω) / finExpect P Z_t) :=
                Finset.sum_le_univ_sum_of_nonneg fun ω =>
                  mul_nonneg (hP_nonneg ω) (div_nonneg (sub_nonneg.mpr (le_trans (hZt_le_Zm ω) (hZm_le_Za ω))) hEZt_pos.le)
      have hE_div : finExpect P (fun ω => (Z_a ω - Z_t ω) / finExpect P Z_t) ≤ δ := by
        have hrew : finExpect P (fun ω => (Z_a ω - Z_t ω) / finExpect P Z_t)
            = finExpect P (fun ω => Z_a ω - Z_t ω) / finExpect P Z_t := by
          unfold finExpect
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hrew, div_le_iff₀ hEZt_pos]
        exact hrem
      have hmul := mul_le_mul_of_nonneg_left (le_trans hmarkov hE_div)
        (show (0 : ℝ) ≤ 3 / ε by positivity)
      have hsimp : (3 / ε) * ((ε / 3) * ∑ ω ∈ B, P ω) = ∑ ω ∈ B, P ω := by
        field_simp [ne_of_gt hε]
      nlinarith
    nlinarith

end ChiGnpUnified

end
