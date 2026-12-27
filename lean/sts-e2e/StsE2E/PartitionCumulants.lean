module

public import StsE2E.Defs
public import StsE2E.LinearAlgebraAndReserveBijection
public import StsE2E.ComplexZeroFreeMatching
public import StsE2E.InverseGammaSaddle
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Stirling Asymptotics, Formal Cumulants, and Partition-Lattice Möbius Inversion (`StsE2E.PartitionCumulants`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

First-principles combinatorial and analytic infrastructure for **Proposition 3.4** (`prop:direct-trace-pm`)
of Paper 18 (`v2`):
1. Elementary Stirling approximation `log_factorial_stirling_err`, `stirling_pm_base` (`eq:stirling-pm-base`),
   and matching-rate increment asymptotics `lambda_r_asymp`.
2. Formal Taylor exponential/logarithm recursion (`taylor_exp_recursion`, `taylor_log_unique_of_exp_formula`,
   `taylor_log_eq_bell_log`).
3. Partition-lattice Möbius inversion (`finpartition_mobius_inj`) and connected multigraph expansion
   `matchingPolyCoeff_eq_exp_tildeL` (`ℓ_j = [z^j] log R_B(z)`).
4. Inverse-Gamma cumulant expansion (`logWB_coeff_eq_cumulant_sum`) and `O_i(k^{1 - χ})` cumulant
   scaling (`abs_kappaCumulant_le`) via Boolean Möbius inversion and connected hypergraph spanning bounds.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset

namespace StsE2E

/-! ### Part 1: Elementary Stirling Approximation & Matching-Rate Asymptotics -/

/-- Helper: coefficient of a `Finset.sum` of polynomials equals the sum of coefficients. -/
lemma poly_finset_sum_coeff {R α : Type*} [Semiring R] [DecidableEq α]
    (s : Finset α) (f : α → Polynomial R) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Helper: if `U ∈ π.parts` and `x ∈ U`, then `π.part x = U`. -/
lemma finpart_part_eq_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    (π : Finpartition s) {U : Finset α} (hU : U ∈ π.parts) {x : α} (hx : x ∈ U) :
    π.part x = U :=
  (π.part_eq_iff_mem hU).mpr hx

/-- Helper: every block of a `Finpartition` is nonempty. -/
lemma finpart_nonempty {α : Type*} [DecidableEq α] {s : Finset α}
    (π : Finpartition s) {U : Finset α} (hU : U ∈ π.parts) : U.Nonempty :=
  Finset.ne_empty_iff_nonempty.mp fun h => π.bot_notMem (by rwa [Finset.bot_eq_empty, ← h])

/-- Helper: dependent left-inverse transport for fiberwise bijections. -/
private lemma fiber_equiv_left_inv {α β : Type*} (f f₀ : α → β)
    (e : ∀ r : β, {x // f x = r} ≃ {x // f₀ x = r}) (x : α) :
    ((e (f₀ (e (f x) ⟨x, rfl⟩).1)).symm ⟨(e (f x) ⟨x, rfl⟩).1, rfl⟩).1 = x := by
  have hgen : ∀ (r : β) (hx : f x = r) (y : α) (r' : β) (hy : f₀ y = r') (hrr : r' = r)
      (hyeq : y = (e r ⟨x, hx⟩).1), ((e r').symm ⟨y, hy⟩).1 = x := by
    intro r hx y r' hy hrr hyeq
    subst hrr
    have hsub : (⟨y, hy⟩ : {z // f₀ z = r'}) = e r' ⟨x, hx⟩ := Subtype.ext hyeq
    rw [hsub, Equiv.symm_apply_apply]
  exact hgen (f x) rfl (e (f x) ⟨x, rfl⟩).1 (f₀ (e (f x) ⟨x, rfl⟩).1) rfl (e (f x) ⟨x, rfl⟩).2 rfl

/-- Helper: dependent right-inverse transport for fiberwise bijections. -/
private lemma fiber_equiv_right_inv {α β : Type*} (f f₀ : α → β)
    (e : ∀ r : β, {x // f x = r} ≃ {x // f₀ x = r}) (x : α) :
    (e (f ((e (f₀ x)).symm ⟨x, rfl⟩).1) ⟨((e (f₀ x)).symm ⟨x, rfl⟩).1, rfl⟩).1 = x := by
  have hgen : ∀ (r : β) (hx : f₀ x = r) (y : α) (r' : β) (hy : f y = r') (hrr : r' = r)
      (hyeq : y = ((e r).symm ⟨x, hx⟩).1), (e r' ⟨y, hy⟩).1 = x := by
    intro r hx y r' hy hrr hyeq
    subst hrr
    have hsub : (⟨y, hy⟩ : {z // f z = r'}) = (e r').symm ⟨x, hx⟩ := Subtype.ext hyeq
    rw [hsub, Equiv.apply_symm_apply]
  exact hgen (f₀ x) rfl ((e (f₀ x)).symm ⟨x, rfl⟩).1 (f ((e (f₀ x)).symm ⟨x, rfl⟩).1) rfl ((e (f₀ x)).symm ⟨x, rfl⟩).2 rfl

/-- Elementary 4th-order Taylor bounds on `Real.log (1 + t)` for `0 ≤ t ≤ 1`. -/
lemma log_one_add_bounds {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) ∧
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  have hFTC : ∫ u in (0 : ℝ)..t, (1 + u)⁻¹ = Real.log (1 + t) := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + u)⁻¹ u := fun u hu => by
      have hu' : u ∈ Set.Icc (0 : ℝ) t := by simpa [Set.uIcc_of_le ht0] using hu
      have hpos : 0 < 1 + u := by linarith [hu'.1]
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 u := (hasDerivAt_id u).const_add 1
      exact (h1.log hpos.ne').congr_deriv (by ring)
    have hcont : ContinuousOn (fun u : ℝ => (1 + u)⁻¹) (Set.Icc 0 t) := fun u hu =>
      ((continuousAt_const.add continuousAt_id).inv₀ (show 1 + u ≠ 0 by linarith [hu.1])).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.mono (by rw [Set.uIcc_of_le ht0])).intervalIntegrable
    simpa using h
  have hint_inv : IntervalIntegrable (fun u : ℝ => (1 + u)⁻¹) MeasureTheory.volume 0 t :=
    (ContinuousOn.mono (fun u (hu : u ∈ Set.Icc (0 : ℝ) t) =>
      ((continuousAt_const.add continuousAt_id).inv₀ (show 1 + u ≠ 0 by linarith [hu.1])).continuousWithinAt)
      (by rw [Set.uIcc_of_le ht0])).intervalIntegrable
  constructor
  · have hlo : ∀ u ∈ Set.Icc (0 : ℝ) t, 1 - u + u ^ 2 - u ^ 3 ≤ (1 + u)⁻¹ := fun u hu => by
      have hpos : 0 < 1 + u := by linarith [hu.1]
      rw [← mul_le_mul_iff_left₀ hpos, inv_mul_cancel₀ hpos.ne']
      have : (1 - u + u ^ 2 - u ^ 3) * (1 + u) = 1 - u ^ 4 := by ring
      rw [this]; nlinarith [pow_nonneg hu.1 4]
    have hint_lo : IntervalIntegrable (fun u : ℝ => 1 - u + u ^ 2 - u ^ 3) MeasureTheory.volume 0 t :=
      (by fun_prop : Continuous fun u : ℝ => 1 - u + u ^ 2 - u ^ 3).intervalIntegrable 0 t
    have hmon := intervalIntegral.integral_mono_on ht0 hint_lo hint_inv hlo
    have heval : ∫ u in (0 : ℝ)..t, (1 - u + u ^ 2 - u ^ 3) = t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4) (1 - u + u ^ 2 - u ^ 3) u := fun u _ => by
        have h1 := hasDerivAt_id u
        have h2 := (hasDerivAt_pow 2 u).div_const 2
        have h3 := (hasDerivAt_pow 3 u).div_const 3
        have h4 := (hasDerivAt_pow 4 u).div_const 4
        exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lo]; ring
    linarith
  · have hhi : ∀ u ∈ Set.Icc (0 : ℝ) t, (1 + u)⁻¹ ≤ 1 - u + u ^ 2 := fun u hu => by
      have hpos : 0 < 1 + u := by linarith [hu.1]
      rw [← mul_le_mul_iff_left₀ hpos, inv_mul_cancel₀ hpos.ne']
      have : (1 - u + u ^ 2) * (1 + u) = 1 + u ^ 3 := by ring
      rw [this]; nlinarith [pow_nonneg hu.1 3]
    have hint_hi : IntervalIntegrable (fun u : ℝ => 1 - u + u ^ 2) MeasureTheory.volume 0 t :=
      (by fun_prop : Continuous fun u : ℝ => 1 - u + u ^ 2).intervalIntegrable 0 t
    have hmon := intervalIntegral.integral_mono_on ht0 hint_inv hint_hi hhi
    have heval : ∫ u in (0 : ℝ)..t, (1 - u + u ^ 2) = t - t ^ 2 / 2 + t ^ 3 / 3 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - u + u ^ 2) u := fun u _ => by
        have h1 := hasDerivAt_id u
        have h2 := (hasDerivAt_pow 2 u).div_const 2
        have h3 := (hasDerivAt_pow 3 u).div_const 3
        exact ((h1.sub h2).add h3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_hi]; ring
    linarith

/-- Elementary 3rd-order Taylor bound on `Real.log (1 - u)` for `0 ≤ u ≤ 1/2`. -/
lemma log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ u ^ 3 := by
  have hFTC : ∫ t in (0 : ℝ)..u, (1 - t)⁻¹ = -Real.log (1 - u) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 - t)⁻¹ t := fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) u := by simpa [Set.uIcc_of_le hu0] using ht
      have hpos : 0 < 1 - t := by linarith [ht'.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)
      exact (h1.log hpos.ne').neg.congr_deriv (by ring)
    have hcont : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (Set.Icc 0 u) := fun t ht =>
      ((continuousAt_const.sub continuousAt_id).inv₀ (show 1 - t ≠ 0 by linarith [ht.2])).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.mono (by rw [Set.uIcc_of_le hu0])).intervalIntegrable
    simpa using h
  have hint_inv : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) MeasureTheory.volume 0 u :=
    (ContinuousOn.mono (fun t (ht : t ∈ Set.Icc (0 : ℝ) u) =>
      ((continuousAt_const.sub continuousAt_id).inv₀ (show 1 - t ≠ 0 by linarith [ht.2])).continuousWithinAt)
      (by rw [Set.uIcc_of_le hu0])).intervalIntegrable
  have hlo_pt : ∀ t ∈ Set.Icc (0 : ℝ) u, 1 + t ≤ (1 - t)⁻¹ := fun t ht => by
    have hpos : 0 < 1 - t := by linarith [ht.2]
    rw [← mul_le_mul_iff_left₀ hpos, inv_mul_cancel₀ hpos.ne']
    nlinarith [sq_nonneg t]
  have hhi_pt : ∀ t ∈ Set.Icc (0 : ℝ) u, (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := fun t ht => by
    have hpos : 0 < 1 - t := by linarith [ht.2]
    rw [← mul_le_mul_iff_left₀ hpos, inv_mul_cancel₀ hpos.ne']
    have : (1 + t + 2 * t ^ 2) * (1 - t) = 1 + t ^ 2 * (1 - 2 * t) := by ring
    rw [this]; nlinarith [sq_nonneg t, ht.2]
  have hint_lo : IntervalIntegrable (fun t : ℝ => 1 + t) MeasureTheory.volume 0 u :=
    (continuous_const.add continuous_id).intervalIntegrable 0 u
  have hint_hi : IntervalIntegrable (fun t : ℝ => 1 + t + 2 * t ^ 2) MeasureTheory.volume 0 u :=
    (by fun_prop : Continuous fun t : ℝ => 1 + t + 2 * t ^ 2).intervalIntegrable 0 u
  have hmon1 := intervalIntegral.integral_mono_on hu0 hint_lo hint_inv hlo_pt
  have hmon2 := intervalIntegral.integral_mono_on hu0 hint_inv hint_hi hhi_pt
  have hev1 : ∫ t in (0 : ℝ)..u, (1 + t) = u + u ^ 2 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + t) t := fun t _ =>
      ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lo]; ring
  have hev2 : ∫ t in (0 : ℝ)..u, (1 + t + 2 * t ^ 2) = u + u ^ 2 / 2 + 2 * u ^ 3 / 3 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s : ℝ => s + s ^ 2 / 2 + 2 * s ^ 3 / 3) (1 + t + 2 * t ^ 2) t := fun t _ =>
      (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_hi]; ring
  rw [abs_le]
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  constructor <;> linarith

/-- Elementary Stirling error bound: for every `n ≥ 1`,
    `|log(n!) - (n log n - n + ½ log n)| ≤ 2`. -/
lemma log_factorial_stirling_err (n : ℕ) (hn : 1 ≤ n) :
    |Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ))| ≤ 2 := by
  let err : ℕ → ℝ := fun k =>
    Real.log (k.factorial : ℝ) - ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (k : ℝ))
  have hstep : ∀ k : ℕ, 1 ≤ k → |err (k + 1) - err k| ≤ (1 / 2 : ℝ) / ((k : ℝ) ^ 2) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdiff_eq : err (k + 1) - err k = 1 - ((k : ℝ) + 1 / 2) * Real.log (1 + (k : ℝ)⁻¹) := by
      dsimp [err]
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1_pos.ne' hfac_pos.ne']
      have hrat : 1 + (k : ℝ)⁻¹ = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hrat, Real.log_div hk1_pos.ne' hk_pos.ne']
      push_cast; ring
    rw [hdiff_eq]
    have ht0 : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
    have ht1 : (k : ℝ)⁻¹ ≤ 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact inv_le_one_of_one_le₀ this
    have ⟨hlo, hhi⟩ := log_one_add_bounds ht0 ht1
    have hk_half_nn : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hlo hk_half_nn
    have h2 := mul_le_mul_of_nonneg_left hhi hk_half_nn
    have hmul_lo : ((k : ℝ) + 1 / 2) * ((k : ℝ)⁻¹ - (k : ℝ)⁻¹ ^ 2 / 2 + (k : ℝ)⁻¹ ^ 3 / 3 - (k : ℝ)⁻¹ ^ 4 / 4) =
        1 + 1 / (12 * (k : ℝ) ^ 2) - 1 / (12 * (k : ℝ) ^ 3) - 1 / (8 * (k : ℝ) ^ 4) := by
      field_simp [hk_pos.ne']; ring
    have hmul_hi : ((k : ℝ) + 1 / 2) * ((k : ℝ)⁻¹ - (k : ℝ)⁻¹ ^ 2 / 2 + (k : ℝ)⁻¹ ^ 3 / 3) =
        1 + 1 / (12 * (k : ℝ) ^ 2) + 1 / (6 * (k : ℝ) ^ 3) := by
      field_simp [hk_pos.ne']; ring
    rw [hmul_lo] at h1; rw [hmul_hi] at h2
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
    have hk4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by nlinarith [sq_nonneg (k : ℝ)]
    have hinv3 : 1 / ((k : ℝ) ^ 3) ≤ 1 / ((k : ℝ) ^ 2) := one_div_le_one_div_of_le (pow_pos hk_pos 2) hk3
    have hinv4 : 1 / ((k : ℝ) ^ 4) ≤ 1 / ((k : ℝ) ^ 2) := one_div_le_one_div_of_le (pow_pos hk_pos 2) hk4
    have ha : 1 / (12 * (k : ℝ) ^ 3) = (1 / 12 : ℝ) * (1 / (k : ℝ) ^ 3) := by ring
    have hb : 1 / (8 * (k : ℝ) ^ 4) = (1 / 8 : ℝ) * (1 / (k : ℝ) ^ 4) := by ring
    have hc : 1 / (6 * (k : ℝ) ^ 3) = (1 / 6 : ℝ) * (1 / (k : ℝ) ^ 3) := by ring
    have hd : 1 / (12 * (k : ℝ) ^ 2) = (1 / 12 : ℝ) * (1 / (k : ℝ) ^ 2) := by ring
    have he : (1 / 2 : ℝ) / (k : ℝ) ^ 2 = (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2) := by ring
    rw [abs_le]
    constructor <;> linarith
  -- Prove ∑_{k=1}^{m-1} 1/k^2 ≤ 2!
  have hsum2 : ∀ m : ℕ, 1 ≤ m → |err m - err 1| ≤ 1 := by
    intro m hm
    -- Use clean shifted sum: ∑_{k=1}^r 1/k^2 ≤ 2 - 1/r (holds for ALL r ≥ 1)!
    have hbasel : ∀ r : ℕ, 1 ≤ r → ∑ k ∈ Finset.Icc 1 r, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (r : ℝ) := by
      intro r hr
      induction r with
      | zero => omega
      | succ s ihs =>
        by_cases hs0 : s = 0
        · subst hs0; norm_num
        · have hs1 : 1 ≤ s := by omega
          rw [show Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) by ext x; simp; omega,
            Finset.sum_insert (by simp)]
          have ih := ihs hs1
          have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
          have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
          have hle : (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (s : ℝ) - 1 / ((s + 1 : ℕ) : ℝ) := by
            rw [show 1 / (s : ℝ) - 1 / ((s + 1 : ℕ) : ℝ) = 1 / ((s : ℝ) * ((s + 1 : ℕ) : ℝ)) by
              push_cast; field_simp [hs_pos.ne', hs1_pos.ne']; ring]
            exact one_div_le_one_div_of_le (mul_pos hs_pos hs1_pos) (by push_cast; nlinarith)
          linarith
    have htri_sum : ∀ r : ℕ, 1 ≤ r → |err r - err 1| ≤ ∑ k ∈ Finset.Ico 1 r, |err (k + 1) - err k| := by
      intro r hr
      induction r with
      | zero => omega
      | succ s ihs =>
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hs1 : 1 ≤ s := by omega
          rw [Finset.sum_Ico_succ_top hs1]
          have h1 : |err (s + 1) - err 1| ≤ |err (s + 1) - err s| + |err s - err 1| := by
            have := abs_add_le (err (s + 1) - err s) (err s - err 1)
            simpa [sub_add_sub_cancel] using this
          linarith [ihs hs1]
    have h1 := htri_sum m hm
    have h2 : ∑ k ∈ Finset.Ico 1 m, |err (k + 1) - err k| ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.Ico 1 m, |err (k + 1) - err k|
          ≤ ∑ k ∈ Finset.Ico 1 m, (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2) :=
            Finset.sum_le_sum fun k hk => by
              have := hstep k (Finset.mem_Ico.mp hk).1
              linarith [show (1 / 2 : ℝ) / (k : ℝ) ^ 2 = (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2) by ring]
        _ ≤ ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
              simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; exact ⟨hx.1, hx.2.le⟩)
              (fun _ _ _ => by positivity)
    have h3 := hbasel m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h4 : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have herr1 : err 1 = 1 := by simp [err]
  have h1 := hsum2 n hn
  rw [herr1] at h1
  have := abs_add_le (err n - 1) 1
  simp only [sub_add_cancel, abs_one] at this
  linarith

/-- **Stirling base formula (`paper.tex` eq. `eq:stirling-pm-base`)**:
    for even `k = 2 * m` (`m ≥ 2`), `r ≥ 1`,
    `|log((2m - 1)!! * (r / (2m - 1))^m) - (k / 2) * (log r - 1)| ≤ 8`. -/
lemma stirling_pm_base {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    |Real.log (((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) *
        ((r : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) ^ m) -
      (m : ℝ) * (Real.log (r : ℝ) - 1)| ≤ 8 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have h2m1_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  -- Exact double-factorial identity: (∏_{j<m} (2j+1)) * (2^m * m!) = (2m)!
  have hfact_id : (∏ j ∈ Finset.range m, (2 * j + 1)) * (2 ^ m * m.factorial) = (2 * m).factorial := by
    have hgen : ∀ n : ℕ, (∏ j ∈ Finset.range n, (2 * j + 1)) * (2 ^ n * n.factorial) = (2 * n).factorial := by
      intro n; induction n with
      | zero => simp
      | succ s ihs =>
        rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ,
          show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        calc (∏ j ∈ Finset.range s, (2 * j + 1)) * (2 * s + 1) * (2 ^ s * 2 * ((s + 1) * s.factorial))
            = ((∏ j ∈ Finset.range s, (2 * j + 1)) * (2 ^ s * s.factorial)) * ((2 * s + 1) * (2 * s + 2)) := by ring
          _ = (2 * s).factorial * ((2 * s + 1) * (2 * s + 2)) := by rw [ihs]
          _ = (2 * s + 1 + 1) * ((2 * s + 1) * (2 * s).factorial) := by ring
    exact hgen m
  have hdf_pos : (0 : ℝ) < ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => by omega)
  have hfac_m_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_2m_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  have hdf_eq : ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) =
      ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
    have hR : ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
        ((2 * m).factorial : ℝ) := by exact_mod_cast hfact_id
    exact eq_div_of_mul_eq (by positivity) hR
  rw [Real.log_mul hdf_pos.ne' (pow_pos (div_pos hr_pos h2m1_pos) m).ne',
    hdf_eq, Real.log_div hfac_2m_pos.ne' (by positivity),
    Real.log_mul (by positivity) hfac_m_pos.ne', Real.log_pow, Real.log_pow,
    Real.log_div hr_pos.ne' h2m1_pos.ne']
  have hs2m := log_factorial_stirling_err (2 * m) (by omega)
  have hsm := log_factorial_stirling_err m (by omega)
  have hlog2m : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hm_pos.ne']
  have hlog_ratio : |Real.log ((2 * m : ℕ) : ℝ) - Real.log ((2 * m - 1 : ℕ) : ℝ)| ≤ 1 / (m : ℝ) := by
    rw [← Real.log_div h2m_pos.ne' h2m1_pos.ne']
    have hgt1 : 1 ≤ ((2 * m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) := by
      rw [one_le_div h2m1_pos]; exact_mod_cast (by omega : 2 * m - 1 ≤ 2 * m)
    rw [abs_of_nonneg (Real.log_nonneg hgt1)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos h2m_pos h2m1_pos)
    have hsub : ((2 * m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) - 1 = 1 / ((2 * m - 1 : ℕ) : ℝ) := by
      have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; push_cast; field_simp [show (2 * (m : ℝ) - 1) ≠ 0 by linarith]; ring
    have hle : 1 / ((2 * m - 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_pos (by exact_mod_cast (by omega : m ≤ 2 * m - 1))
    linarith
  have hm_ratio : |(m : ℝ) * (Real.log ((2 * m : ℕ) : ℝ) - Real.log ((2 * m - 1 : ℕ) : ℝ))| ≤ 1 := by
    rw [abs_mul, abs_of_pos hm_pos]
    calc (m : ℝ) * |Real.log ((2 * m : ℕ) : ℝ) - Real.log ((2 * m - 1 : ℕ) : ℝ)|
        ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_ratio hm_pos.le
      _ = 1 := by field_simp [hm_pos.ne']
  have hlog2_le : |Real.log 2| ≤ 1 := by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcomb :
      Real.log ((2 * m).factorial : ℝ) - ((m : ℝ) * Real.log 2 + Real.log (m.factorial : ℝ)) +
        (m : ℝ) * (Real.log (r : ℝ) - Real.log ((2 * m - 1 : ℕ) : ℝ)) -
        (m : ℝ) * (Real.log (r : ℝ) - 1) =
      (Real.log ((2 * m).factorial : ℝ) - (((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) -
        ((2 * m : ℕ) : ℝ) + (1 / 2 : ℝ) * Real.log ((2 * m : ℕ) : ℝ))) -
      (Real.log (m.factorial : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ))) +
      (m : ℝ) * (Real.log ((2 * m : ℕ) : ℝ) - Real.log ((2 * m - 1 : ℕ) : ℝ)) +
      (1 / 2 : ℝ) * Real.log 2 := by
    rw [hlog2m]; push_cast; ring
  rw [hcomb]
  have h1 := abs_le.mp hs2m
  have h2 := abs_le.mp hsm
  have h3 := abs_le.mp hm_ratio
  have h4 := abs_le.mp hlog2_le
  rw [abs_le]; constructor <;> linarith

/-- **Matching-rate increment asymptotics (`paper.tex` line 751)**:
    for every `r ≥ 2`, `λ_r = gRate r - gRate (r - 1) = ½ (log r - 1) + 1 / (4 r) + O(r⁻²)`. -/
lemma lambda_r_asymp {r : ℕ} (hr : 2 ≤ r) :
    |(gRate r - gRate (r - 1)) - ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ)))| ≤
      2 / ((r : ℝ) ^ 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (r - 1))
  have hr0 : r ≠ 0 := by omega
  have hr10 : r - 1 ≠ 0 := by omega
  have hdiff : gRate r - gRate (r - 1) =
      (1 / 2 : ℝ) * Real.log (r : ℝ) + (((r : ℝ) - 1) / 2) * Real.log (1 - (r : ℝ)⁻¹) := by
    unfold gRate
    simp only [hr0, hr10, ↓reduceIte]
    have hfac : r.factorial = r * (r - 1).factorial := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    rw [hfac, Nat.cast_mul, Real.log_mul hr_pos.ne' hfac_pos.ne']
    have hrat : 1 - (r : ℝ)⁻¹ = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hr_pos.ne']
    rw [hrat, Real.log_div hr1_pos.ne' hr_pos.ne', Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hdiff]
  have hu0 : 0 ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr hr_pos.le
  have hu1 : (r : ℝ)⁻¹ ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [inv_le_comm₀ hr_pos (by norm_num)]; linarith
  have hlog := log_one_sub_bounds hu0 hu1
  have hrew : (1 / 2 : ℝ) * Real.log (r : ℝ) + (((r : ℝ) - 1) / 2) * Real.log (1 - (r : ℝ)⁻¹) -
      ((1 / 2 : ℝ) * (Real.log (r : ℝ) - 1) + 1 / (4 * (r : ℝ))) =
      (((r : ℝ) - 1) / 2) * (Real.log (1 - (r : ℝ)⁻¹) + (r : ℝ)⁻¹ + (r : ℝ)⁻¹ ^ 2 / 2) +
      1 / (4 * (r : ℝ) ^ 2) := by
    field_simp [hr_pos.ne']; ring
  rw [hrew]
  have hr_sub_nn : 0 ≤ ((r : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have h1 : |(((r : ℝ) - 1) / 2) * (Real.log (1 - (r : ℝ)⁻¹) + (r : ℝ)⁻¹ + (r : ℝ)⁻¹ ^ 2 / 2)| ≤
      1 / (2 * (r : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_nonneg hr_sub_nn]
    calc (((r : ℝ) - 1) / 2) * |Real.log (1 - (r : ℝ)⁻¹) + (r : ℝ)⁻¹ + (r : ℝ)⁻¹ ^ 2 / 2|
        ≤ (((r : ℝ) - 1) / 2) * (r : ℝ)⁻¹ ^ 3 := mul_le_mul_of_nonneg_left hlog hr_sub_nn
      _ ≤ ((r : ℝ) / 2) * (r : ℝ)⁻¹ ^ 3 := by gcongr; linarith
      _ = 1 / (2 * (r : ℝ) ^ 2) := by field_simp [hr_pos.ne']
  have h2 := abs_add_le ((((r : ℝ) - 1) / 2) * (Real.log (1 - (r : ℝ)⁻¹) + (r : ℝ)⁻¹ + (r : ℝ)⁻¹ ^ 2 / 2))
    (1 / (4 * (r : ℝ) ^ 2))
  rw [abs_of_pos (show (0 : ℝ) < 1 / (4 * (r : ℝ) ^ 2) by positivity)] at h2
  have hpos2 : 0 ≤ 1 / ((r : ℝ) ^ 2) := by positivity
  linarith [show 1 / (2 * (r : ℝ) ^ 2) = (1 / 2 : ℝ) * (1 / (r : ℝ) ^ 2) by ring,
    show 1 / (4 * (r : ℝ) ^ 2) = (1 / 4 : ℝ) * (1 / (r : ℝ) ^ 2) by ring,
    show 2 / (r : ℝ) ^ 2 = 2 * (1 / (r : ℝ) ^ 2) by ring]

/-! ### Part 2: Formal Exponential & Logarithm Taylor Recursions -/

/-- Set of all positive integer compositions of `n` into `q` parts:
    `α : Fin q → ℕ` with `∀ i, 1 ≤ α i` and `∑ i, α i = n`. -/
def posComp (q n : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q => Finset.Icc 1 n).filter (fun α => ∑ i : Fin q, α i = n)

lemma mem_posComp {q n : ℕ} {α : Fin q → ℕ} :
    α ∈ posComp q n ↔ (∀ i : Fin q, 1 ≤ α i) ∧ ∑ i : Fin q, α i = n := by
  simp only [posComp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i => (h1 i).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨h1 i, ?_⟩, h2⟩
    calc α i ≤ ∑ j : Fin q, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = n := h2

/-- Leibniz rule for complex `iteratedDeriv` of a product of two holomorphic functions on a ball. -/
lemma iteratedDeriv_mul_on_ball {u v : ℂ → ℂ} {R : ℝ} (_hR : 0 < R)
    (hu : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) R))
    (hv : DifferentiableOn ℂ v (Metric.ball (0 : ℂ) R)) :
    ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R →
      iteratedDeriv n (fun w => u w * v w) z =
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n - j) v z := by
  have hdiff_iter : ∀ (m : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) →
      DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (0 : ℂ) R) := by
    intro m
    induction m with
    | zero => intro f hf; simpa [iteratedDeriv_zero] using hf
    | succ m ihm =>
      intro f hf
      have h1 : iteratedDeriv (m + 1) f = deriv (iteratedDeriv m f) := by
        ext w; rw [iteratedDeriv_succ]
      rw [h1]
      exact (ihm f hf).deriv Metric.isOpen_ball
  intro n
  induction n with
  | zero => intro z _; simp [iteratedDeriv_zero]
  | succ n ihn =>
    intro z hz
    have heq : (fun w => iteratedDeriv n (fun x => u x * v x) w) =ᶠ[nhds z]
        (fun w => ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u w * iteratedDeriv (n - j) v w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact ihn w hw
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hterm_d : ∀ j ∈ Finset.range (n + 1),
        HasDerivAt (fun w => ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u w * iteratedDeriv (n - j) v w)
          (((n.choose j : ℕ) : ℂ) * iteratedDeriv (j + 1) u z * iteratedDeriv (n - j) v z +
            ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n - j + 1) v z) z := by
      intro j _
      have hu_d : HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u z) z := by
        rw [iteratedDeriv_succ]
        exact ((hdiff_iter j u hu).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hv_d : HasDerivAt (iteratedDeriv (n - j) v) (iteratedDeriv (n - j + 1) v z) z := by
        rw [iteratedDeriv_succ]
        exact ((hdiff_iter (n - j) v hv).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      exact ((hu_d.const_mul _).mul hv_d).congr_deriv (by ring)
    have hsum_d := HasDerivAt.fun_sum hterm_d
    rw [hsum_d.deriv, Finset.sum_add_distrib]
    -- Pascal identity regrouping: ∑_{j=0}^n C(n, j) u^{(j+1)} v^{(n-j)} + ∑_{j=0}^n C(n, j) u^{(j)} v^{(n+1-j)}!
    have hshift : (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv (j + 1) u z * iteratedDeriv (n - j) v z) =
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv (j + 1) u z * iteratedDeriv (n + 1 - (j + 1)) v z :=
      Finset.sum_congr rfl fun j _ => by congr 2; omega
    have hS1 : (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv (j + 1) u z * iteratedDeriv (n - j) v z) =
        ∑ j ∈ Finset.Ico 1 (n + 2), ((n.choose (j - 1) : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z := by
      rw [hshift]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; simp
    have hS2 : (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n - j + 1) v z) =
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z :=
      Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; congr 2; omega
    rw [hS1, hS2]
    -- Expand RHS into j = 0, j ∈ Ico 1 (n+1), j = n+1!
    have hRHS_split :
        (∑ j ∈ Finset.range (n + 2), (((n + 1).choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z) =
        (((n + 1).choose 0 : ℕ) : ℂ) * iteratedDeriv 0 u z * iteratedDeriv (n + 1) v z +
        (∑ j ∈ Finset.Ico 1 (n + 1), (((n + 1).choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z) +
        (((n + 1).choose (n + 1) : ℕ) : ℂ) * iteratedDeriv (n + 1) u z * iteratedDeriv 0 v z := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      simp only [Nat.sub_zero, Nat.sub_self]
    have hS1_split :
        (∑ j ∈ Finset.Ico 1 (n + 2), ((n.choose (j - 1) : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z) =
        (∑ j ∈ Finset.Ico 1 (n + 1), ((n.choose (j - 1) : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z) +
        ((n.choose n : ℕ) : ℂ) * iteratedDeriv (n + 1) u z * iteratedDeriv 0 v z := by
      rw [Finset.sum_Ico_succ_top (by omega)]; simp
    have hS2_split :
        (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z) =
        ((n.choose 0 : ℕ) : ℂ) * iteratedDeriv 0 u z * iteratedDeriv (n + 1) v z +
        ∑ j ∈ Finset.Ico 1 (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]; simp
    rw [hRHS_split, hS1_split, hS2_split]
    have hmid :
        (∑ j ∈ Finset.Ico 1 (n + 1), ((n.choose (j - 1) : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z) +
        (∑ j ∈ Finset.Ico 1 (n + 1), ((n.choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z) =
        ∑ j ∈ Finset.Ico 1 (n + 1), (((n + 1).choose j : ℕ) : ℂ) * iteratedDeriv j u z * iteratedDeriv (n + 1 - j) v z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hpasc : (n + 1).choose j = n.choose (j - 1) + n.choose j := by
        cases j with
        | zero => omega
        | succ m => simpa using Nat.choose_succ_succ n m
      rw [hpasc, Nat.cast_add]; ring
    simp only [Nat.choose_zero_right, Nat.choose_self]
    linear_combination hmid

/-- **Exact Taylor Exponential-Logarithm Recursion**:
    if `exp(f z) = g z` on `Metric.ball 0 R` (`R > 0`) with `f, g` holomorphic on `ball 0 R`, then
    the Taylor coefficients `c n = f^(n)(0) / n!` and `d n = g^(n)(0) / n!` satisfy
    `(n + 1) * d (n + 1) = ∑_{j=0}^n (j + 1) * c (j + 1) * d (n - j)`. -/
theorem taylor_exp_recursion {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R))
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (f z) = g z) :
    ∀ n : ℕ,
      ((n + 1 : ℕ) : ℂ) * (iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)) =
        ∑ j ∈ Finset.range (n + 1),
          ((j + 1 : ℕ) : ℂ) * (iteratedDeriv (j + 1) f 0 / ((j + 1).factorial : ℂ)) *
          (iteratedDeriv (n - j) g 0 / ((n - j).factorial : ℂ)) := by
  -- Step 1: deriv g = deriv f * g on ball 0 R!
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) R, deriv g z = deriv f z * g z := fun z hz => by
    have h1 : g =ᶠ[nhds z] (fun w => Complex.exp (f w)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; exact (hexp w hw).symm
    have hfd : HasDerivAt f (deriv f z) z := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgd : HasDerivAt g (Complex.exp (f z) * deriv f z) z :=
      (hfd.cexp).congr_of_eventuallyEq h1
    rw [hgd.deriv, hexp z hz, mul_comm]
  have hiter_eq : ∀ n : ℕ, iteratedDeriv (n + 1) g 0 =
      iteratedDeriv n (fun w => deriv f w * g w) 0 := fun n => by
    have heq : deriv g =ᶠ[nhds (0 : ℂ)] (fun w => deriv f w * g w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with w hw
      exact hderiv_eq w hw
    have hsucc : iteratedDeriv (n + 1) g 0 = iteratedDeriv n (deriv g) 0 := by rw [iteratedDeriv_succ']
    rw [hsucc, heq.iteratedDeriv_eq]
  have hdf : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) R) := hf.deriv Metric.isOpen_ball
  intro n
  rw [hiter_eq n, iteratedDeriv_mul_on_ball hR hdf hg n 0 (Metric.mem_ball_self hR)]
  have hfac_n1 : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfac_n1, ← mul_div_assoc, mul_div_mul_left _ _ hn1_ne, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by rw [Finset.mem_range] at hj; omega
  have hiter_f : iteratedDeriv j (deriv f) 0 = iteratedDeriv (j + 1) f 0 := by rw [iteratedDeriv_succ']
  rw [hiter_f]
  have hch : ((n.choose j : ℕ) : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj1_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hjf_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf_ne : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hfac_j1 : ((j + 1).factorial : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hch_ne : ((n.choose j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
  rw [hfac_j1, ← hch]
  field_simp [hch_ne, hj1_ne, hjf_ne, hnjf_ne]

/-- Uniqueness of solutions to the formal exponential-logarithm recursion:
    if `d 0 = 1`, `c 0 = c' 0 = 0`, and both `c, c'` satisfy
    `(n + 1) d (n + 1) = ∑_{j=0}^n (j + 1) c (j + 1) d (n - j)` for `n < L`,
    then `c n = c' n` for all `n ≤ L`. -/
lemma taylor_log_unique_of_recursion {c c' d : ℕ → ℂ} {L : ℕ}
    (hd0 : d 0 = 1) (hc0 : c 0 = 0) (hc'0 : c' 0 = 0)
    (hrec : ∀ n < L, ((n + 1 : ℕ) : ℂ) * d (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * c (j + 1) * d (n - j))
    (hrec' : ∀ n < L, ((n + 1 : ℕ) : ℂ) * d (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * c' (j + 1) * d (n - j)) :
    ∀ n ≤ L, c n = c' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnL
    cases n with
    | zero => exact hc0.trans hc'0.symm
    | succ m =>
      have hmL : m < L := by omega
      have h1 := hrec m hmL
      have h2 := hrec' m hmL
      rw [Finset.sum_range_succ] at h1 h2
      have hprefix : ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℂ) * c (j + 1) * d (m - j) =
          ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℂ) * c' (j + 1) * d (m - j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.mem_range] at hj
          rw [ih (j + 1) (by omega) (by omega)]
      simp only [Nat.sub_self, hd0, mul_one] at h1 h2
      have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have heq : ((m + 1 : ℕ) : ℂ) * c (m + 1) = ((m + 1 : ℕ) : ℂ) * c' (m + 1) := by
        linear_combination h2 - h1 - hprefix
      exact mul_left_cancel₀ hm1_ne heq

/-- Polynomial coefficient of `(∑_{i=1}^L C (u i) * X^i)^q` at degree `n` (`1 ≤ n ≤ L`) equals
    the positive-composition sum `∑ α ∈ posComp q n, ∏ r : Fin q, u (α r)`. -/
lemma poly_pow_coeff_eq_posComp (u : ℕ → ℂ) (L : ℕ) :
    ∀ (q n : ℕ), 1 ≤ q → n ≤ L →
      ((∑ i ∈ Finset.Icc 1 L, Polynomial.C (u i) * Polynomial.X ^ i) ^ q).coeff n =
        ∑ α ∈ posComp q n, ∏ r : Fin q, u (α r) := by
  intro q
  induction q with
  | zero => intro _ h; omega
  | succ q ihq =>
    intro n _ hnL
    by_cases hq0 : q = 0
    · subst hq0
      simp only [Nat.zero_add, pow_one, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hn0 : n = 0
      · subst hn0
        have hemp : posComp 1 0 = ∅ := by
          ext α; simp only [mem_posComp, Finset.notMem_empty, iff_false, not_and]
          intro h1 hsum
          have : 1 ≤ α 0 := h1 0
          simp at hsum; omega
        rw [hemp, Finset.sum_empty]
        refine Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_Icc] at hi; simp [show (0 : ℕ) ≠ i by omega]
      · have hn1 : 1 ≤ n := by omega
        have hLHS : (∑ i ∈ Finset.Icc 1 L, u i * if n = i then 1 else 0) = u n := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_Icc.mpr ⟨hn1, hnL⟩)).elim
        rw [hLHS]
        have hsing : posComp 1 n = {fun _ => n} := by
          ext α; simp only [mem_posComp, Finset.mem_singleton, Fin.sum_univ_one]
          constructor
          · rintro ⟨_, hsum⟩; ext i; fin_cases i; exact hsum
          · rintro rfl; exact ⟨fun _ => hn1, rfl⟩
        rw [hsing, Finset.sum_singleton, Fin.prod_univ_one]
    · have hq1 : 1 ≤ q := by omega
      rw [pow_succ, Polynomial.coeff_mul]
      set P := ∑ i ∈ Finset.Icc 1 L, Polynomial.C (u i) * Polynomial.X ^ i
      have hP_coeff : ∀ j : ℕ, j ≤ L → P.coeff j = if 1 ≤ j then u j else 0 := fun j hj => by
        dsimp [P]
        simp only [poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hj1
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_Icc.mpr ⟨hj1, hj⟩)).elim
        · refine Finset.sum_eq_zero fun i hi => by
            rw [Finset.mem_Icc] at hi; simp [show j ≠ i by omega]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P ^ q).coeff a * P.coeff b) n]
      -- Split posComp (q + 1) n by the last coordinate α (Fin.last q) = b = n - a!
      have hLHS_rew : (∑ a ∈ Finset.range (n + 1), (P ^ q).coeff a * P.coeff (n - a)) =
          ∑ b ∈ Finset.Icc 1 n, (∑ α ∈ posComp q (n - b), ∏ r : Fin q, u (α r)) * u b := by
        -- Reindex by b = n - a ∈ Finset.range (n + 1); b = 0 contributes 0 since P.coeff 0 = 0!
        have hrev : (∑ a ∈ Finset.range (n + 1), (P ^ q).coeff a * P.coeff (n - a)) =
            ∑ b ∈ Finset.range (n + 1), (P ^ q).coeff (n - b) * P.coeff b := by
          rw [← Finset.sum_range_reflect (fun a => (P ^ q).coeff a * P.coeff (n - a)) (n + 1)]
          refine Finset.sum_congr rfl fun b hb => by
            rw [Finset.mem_range] at hb
            have h1 : n + 1 - 1 - b = n - b := by omega
            have h2 : n - (n - b) = b := by omega
            rw [h1, h2]
        rw [hrev, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
        have h0 : P.coeff 0 = 0 := by rw [hP_coeff 0 (Nat.zero_le L)]; simp
        rw [h0, mul_zero, zero_add]
        have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_Icc] at hb
        rw [hP_coeff b (by omega), ite_eq_left_iff.mpr (fun h => (h hb.1).elim), ihq (n - b) hq1 (by omega)]
      rw [hLHS_rew]
      -- Biject posComp (q + 1) n with Σ b ∈ Icc 1 n, posComp q (n - b) via Fin.snoc!
      have hmaps : ∀ α ∈ posComp (q + 1) n, α (Fin.last q) ∈ Finset.Icc 1 n := fun α hα => by
        rw [mem_posComp] at hα; rw [Finset.mem_Icc]
        refine ⟨hα.1 _, ?_⟩
        calc α (Fin.last q) ≤ ∑ i : Fin (q + 1), α i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          _ = n := hα.2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_Icc] at hb
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun α _ => Fin.snoc (α := fun _ => ℕ) α b) ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_filter, mem_posComp]
        rw [mem_posComp] at hα
        refine ⟨⟨fun i => ?_, ?_⟩, by simp⟩
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hb.1
          · simpa using hα.1 j
        · rw [Fin.sum_univ_castSucc]; simp [hα.2]; omega
      · intro α₁ _ α₂ _ hEq
        ext j
        have := congrFun hEq j.castSucc
        simpa using this
      · intro β hβ
        rw [Finset.mem_filter, mem_posComp] at hβ
        refine ⟨fun j => β j.castSucc, mem_posComp.mpr ⟨fun j => hβ.1.1 _, ?_⟩, ?_⟩
        · have hsum := hβ.1.2
          rw [Fin.sum_univ_castSucc, hβ.2] at hsum; omega
        · ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [hβ.2]
          · simp
      · intro α _
        rw [Fin.prod_univ_castSucc]; simp

/-- **Formal Bell Exponential Identity**:
    if `c 0 = 0`, `d 0 = 1`, and for all `1 ≤ n ≤ L`,
    `d n = ∑_{q=1}^n (1 / q!) ∑_{α ∈ posComp q n} ∏_r c (α r)`,
    then `c, d` satisfy the exact recursion `(n + 1) d (n + 1) = ∑_{j=0}^n (j + 1) c (j + 1) d (n - j)`! -/
lemma bell_exp_satisfies_recursion {c d : ℕ → ℂ} {L : ℕ}
    (_hc0 : c 0 = 0) (hd0 : d 0 = 1)
    (hbell : ∀ n ∈ Finset.Icc 1 L,
      d n = ∑ q ∈ Finset.Icc 1 n, ((q.factorial : ℂ)⁻¹) * ∑ α ∈ posComp q n, ∏ r : Fin q, c (α r)) :
    ∀ n < L, ((n + 1 : ℕ) : ℂ) * d (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * c (j + 1) * d (n - j) := by
  set U : Polynomial ℂ := ∑ i ∈ Finset.Icc 1 L, Polynomial.C (c i) * Polynomial.X ^ i
  set E : Polynomial ℂ := ∑ q ∈ Finset.range (L + 1), Polynomial.C ((q.factorial : ℂ)⁻¹) * U ^ q
  -- Step 1: E.coeff k = d k for all k ≤ L!
  have hE_coeff : ∀ k ≤ L, E.coeff k = d k := by
    intro k hkL
    dsimp [E]
    rw [poly_finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul]
    by_cases hk0 : k = 0
    · subst hk0
      rw [Finset.sum_eq_single 0]
      · simp [hd0]
      · intro q _ hq0
        have hU0 : U.coeff 0 = 0 := by
          dsimp [U]; simp only [poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          exact Finset.sum_eq_zero fun i hi => by rw [Finset.mem_Icc] at hi; simp [show (0 : ℕ) ≠ i by omega]
        have hUq0 : (U ^ q).coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
            hU0, zero_pow hq0]
        rw [hUq0, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos L))).elim
    · have hk1 : 1 ≤ k := by omega
      rw [hbell k (Finset.mem_Icc.mpr ⟨hk1, hkL⟩)]
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos L)]
      have h0 : (U ^ 0).coeff k = 0 := by rw [pow_zero, Polynomial.coeff_one]; simp [hk0]
      rw [h0, mul_zero, zero_add]
      have hsplit : Finset.Ico 1 (L + 1) = Finset.Icc 1 k ∪ Finset.Ioc k L := by
        ext q; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k L) :=
        Finset.disjoint_left.mpr fun q h1 h2 => by
          rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail0 : ∑ q ∈ Finset.Ioc k L, ((q.factorial : ℂ)⁻¹) * (U ^ q).coeff k = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [Finset.mem_Ioc] at hq
        rw [poly_pow_coeff_eq_posComp c L q k (by omega) hkL]
        have hemp : posComp q k = ∅ := by
          ext α; simp only [mem_posComp, Finset.notMem_empty, iff_false, not_and]
          intro h1 hsum
          have : q ≤ ∑ i : Fin q, α i := by
            calc q = ∑ _i : Fin q, 1 := by simp
              _ ≤ ∑ i : Fin q, α i := Finset.sum_le_sum fun i _ => h1 i
          omega
        rw [hemp, Finset.sum_empty, mul_zero]
      rw [htail0, add_zero]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      rw [poly_pow_coeff_eq_posComp c L q k hq.1 hkL]
  -- Step 2: E.derivative = U.derivative * (E - C (1 / L!) * U^L), so for n < L, coeff n agrees!
  have hE_deriv : Polynomial.derivative E =
      Polynomial.derivative U * (E - Polynomial.C ((L.factorial : ℂ)⁻¹) * U ^ L) := by
    dsimp [E]
    rw [map_sum, Finset.sum_range_succ (fun q => Polynomial.C ((q.factorial : ℂ)⁻¹) * U ^ q) L,
      add_sub_cancel_right, Finset.mul_sum]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hfac : (((q + 1).factorial : ℂ)⁻¹) * ((q + 1 : ℕ) : ℂ) = (q.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hne : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
      field_simp [hne]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hfac, Nat.add_sub_cancel]
    ring
  -- Step 3: Extract coeff n of hE_deriv for any n < L!
  intro n hnL
  have h1 := congrArg (fun P : Polynomial ℂ => P.coeff n) hE_deriv
  rw [Polynomial.coeff_derivative] at h1
  have hLHS : E.coeff (n + 1) * ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) * d (n + 1) := by
    rw [hE_coeff (n + 1) (by omega)]; push_cast; ring
  rw [hLHS] at h1
  rw [h1, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Polynomial.derivative U).coeff a *
      (E - Polynomial.C ((L.factorial : ℂ)⁻¹) * U ^ L).coeff b)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hUd : (Polynomial.derivative U).coeff j = ((j + 1 : ℕ) : ℂ) * c (j + 1) := by
    rw [Polynomial.coeff_derivative]
    dsimp [U]
    simp only [poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (j + 1)]
    · simp; ring
    · intro i _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  have hUL : (U ^ L).coeff (n - j) = 0 := by
    by_cases hL0 : L = 0
    · omega
    · rw [poly_pow_coeff_eq_posComp c L L (n - j) (by omega) (by omega)]
      have hemp : posComp L (n - j) = ∅ := by
        ext α; simp only [mem_posComp, Finset.notMem_empty, iff_false, not_and]
        intro h1 hsum
        have : L ≤ ∑ i : Fin L, α i := by
          calc L = ∑ _i : Fin L, 1 := by simp
            _ ≤ ∑ i : Fin L, α i := Finset.sum_le_sum fun i _ => h1 i
        omega
      rw [hemp, Finset.sum_empty]
  rw [hUd, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hUL, mul_zero, sub_zero, hE_coeff (n - j) (by omega)]

/-- **Formal Bell Logarithm Identity**:
    if `d 0 = 1`, `c 0 = 0`, and `(n + 1) d (n + 1) = ∑_{j=0}^n (j + 1) c (j + 1) d (n - j)` for `n < L`,
    then for every `1 ≤ n ≤ L`,
    `c n = ∑_{q=1}^n ((-1)^{q-1} / q) ∑_{α ∈ posComp q n} ∏_r d (α r)`. -/
lemma taylor_log_eq_bell_log {c d : ℕ → ℂ} {L : ℕ}
    (hd0 : d 0 = 1) (hc0 : c 0 = 0)
    (hrec : ∀ n < L, ((n + 1 : ℕ) : ℂ) * d (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * c (j + 1) * d (n - j)) :
    ∀ n ∈ Finset.Icc 1 L,
      c n = ∑ q ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) *
        ∑ α ∈ posComp q n, ∏ r : Fin q, d (α r) := by
  set U : Polynomial ℂ := ∑ i ∈ Finset.Icc 1 L, Polynomial.C (d i) * Polynomial.X ^ i
  set G : Polynomial ℂ := 1 + U
  set F : Polynomial ℂ := ∑ q ∈ Finset.Icc 1 L, Polynomial.C ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) * U ^ q
  -- Show F.coeff 0 = 0 and F.coeff n = Bell log formula for 1 ≤ n ≤ L!
  have hU0 : U.coeff 0 = 0 := by
    dsimp [U]; simp only [poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact Finset.sum_eq_zero fun i hi => by rw [Finset.mem_Icc] at hi; simp [show (0 : ℕ) ≠ i by omega]
  have hF0 : F.coeff 0 = 0 := by
    dsimp [F]; rw [poly_finset_sum_coeff]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_Icc] at hq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hU0, zero_pow (by omega), mul_zero]
  have hG_coeff : ∀ k ≤ L, G.coeff k = d k := fun k hkL => by
    change (1 + U).coeff k = d k
    rw [Polynomial.coeff_add, Polynomial.coeff_one]
    change (if k = 0 then (1 : ℂ) else 0) + (∑ i ∈ Finset.Icc 1 L, Polynomial.C (d i) * Polynomial.X ^ i).coeff k = d k
    rw [poly_finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : ∑ i ∈ Finset.Icc 1 L, d i * (if (0 : ℕ) = i then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [Finset.mem_Icc] at hi; simp [show (0 : ℕ) ≠ i by omega]
      rw [h0]; simp [hd0]
    · simp only [hk0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, hkL⟩)).elim
  -- Exact polynomial identity: F.derivative * G = G.derivative - (-1)^L * U^L * U.derivative!
  have hFG : Polynomial.derivative F * G =
      Polynomial.derivative G - Polynomial.C ((-1 : ℂ) ^ L) * U ^ L * Polynomial.derivative U := by
    have hF_deriv : Polynomial.derivative F =
        Polynomial.derivative U * ∑ q ∈ Finset.range L, Polynomial.C ((-1 : ℂ) ^ q) * U ^ q := by
      dsimp [F]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega
      · intro q₁ hq₁ q₂ hq₂ h; rw [Finset.mem_Icc] at hq₁ hq₂; omega
      · intro b hb; rw [Finset.mem_range] at hb; exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro q hq
        rw [Finset.mem_Icc] at hq
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
        have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsimp : (-1 : ℂ) ^ (q - 1) / (q : ℂ) * (q : ℂ) = (-1 : ℂ) ^ (q - 1) := div_mul_cancel₀ _ hq_ne
        rw [← mul_assoc, ← mul_assoc, ← map_mul, hsimp]
        ring
    have hgeom : (∑ q ∈ Finset.range L, Polynomial.C ((-1 : ℂ) ^ q) * U ^ q) * (1 + U) =
        1 - Polynomial.C ((-1 : ℂ) ^ L) * U ^ L := by
      have h1 : ∀ m : ℕ, (∑ q ∈ Finset.range m, (-U) ^ q) * (1 + U) = 1 - (-U) ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, add_mul, ihm, pow_succ]
          ring
      have hCneg : ∀ q : ℕ, Polynomial.C ((-1 : ℂ) ^ q) * U ^ q = (-U) ^ q := fun q => by
        rw [map_pow, ← mul_pow, Polynomial.C_neg, Polynomial.C_1, neg_one_mul]
      have hrew : (∑ q ∈ Finset.range L, Polynomial.C ((-1 : ℂ) ^ q) * U ^ q) =
          ∑ q ∈ Finset.range L, (-U) ^ q := Finset.sum_congr rfl fun q _ => hCneg q
      rw [hrew, h1 L, ← hCneg L]
    have hGd : Polynomial.derivative G = Polynomial.derivative U := by
      dsimp [G]; simp
    rw [hF_deriv, hGd, mul_assoc, show G = 1 + U from rfl, hgeom]
    ring
  -- Show c' n := F.coeff n satisfies the SAME recursion as c!
  have hrec' : ∀ n < L, ((n + 1 : ℕ) : ℂ) * d (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * F.coeff (j + 1) * d (n - j) := by
    intro n hnL
    have h1 := congrArg (fun P : Polynomial ℂ => P.coeff n) hFG
    have hrem0 : (Polynomial.C ((-1 : ℂ) ^ L) * U ^ L * Polynomial.derivative U).coeff n = 0 := by
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Polynomial.C ((-1 : ℂ) ^ L) * U ^ L).coeff a * (Polynomial.derivative U).coeff b)]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [Polynomial.coeff_C_mul]
      have hUL : (U ^ L).coeff a = 0 := by
        by_cases hL0 : L = 0
        · omega
        · rw [poly_pow_coeff_eq_posComp d L L a (by omega) (by omega)]
          have hemp : posComp L a = ∅ := by
            ext α; simp only [mem_posComp, Finset.notMem_empty, iff_false, not_and]
            intro h1' hsum
            have : L ≤ ∑ i : Fin L, α i := by
              calc L = ∑ _i : Fin L, 1 := by simp
                _ ≤ ∑ i : Fin L, α i := Finset.sum_le_sum fun i _ => h1' i
            omega
          rw [hemp, Finset.sum_empty]
      rw [hUL, mul_zero, zero_mul]
    rw [Polynomial.coeff_sub, hrem0, sub_zero, Polynomial.coeff_derivative, hG_coeff (n + 1) (by omega)] at h1
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Polynomial.derivative F).coeff a * G.coeff b)] at h1
    have hLHS : d (n + 1) * ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) * d (n + 1) := by push_cast; ring
    rw [← hLHS, ← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_derivative, hG_coeff (n - j) (by omega)]
    push_cast; ring
  have huniq := taylor_log_unique_of_recursion hd0 hc0 hF0 hrec hrec'
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [huniq n hn.2]
  dsimp [F]
  rw [poly_finset_sum_coeff]
  have hsplit : Finset.Icc 1 L = Finset.Icc 1 n ∪ Finset.Ioc n L := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Ioc n L) :=
    Finset.disjoint_left.mpr fun q h1 h2 => by rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail0 : ∑ q ∈ Finset.Ioc n L, (Polynomial.C ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) * U ^ q).coeff n = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_Ioc] at hq
    rw [Polynomial.coeff_C_mul, poly_pow_coeff_eq_posComp d L q n (by omega) hn.2]
    have hemp : posComp q n = ∅ := by
      ext α; simp only [mem_posComp, Finset.notMem_empty, iff_false, not_and]
      intro h1 hsum
      have : q ≤ ∑ i : Fin q, α i := by
        calc q = ∑ _i : Fin q, 1 := by simp
          _ ≤ ∑ i : Fin q, α i := Finset.sum_le_sum fun i _ => h1 i
      omega
    rw [hemp, Finset.sum_empty, mul_zero]
  rw [htail0, add_zero]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_Icc] at hq
  rw [Polynomial.coeff_C_mul, poly_pow_coeff_eq_posComp d L q n hq.1 hn.2]

/-! ### Part 3: Partition-Lattice Möbius Inversion & Connected Multigraph Expansion (`paper.tex` lines 692–702) -/

/-- Partition-lattice Möbius weight `μ(0̂, π) = ∏_{U ∈ π} (-1)^{|U|-1} (|U|-1)!`. -/
def partMu {α : Type*} [DecidableEq α] {s : Finset α} (π : Finpartition s) : ℤ :=
  ∏ U ∈ π.parts, (-1 : ℤ) ^ (U.card - 1) * ((U.card - 1).factorial : ℤ)

/-- Map `φ : α → β` is constant on every block of `π : Finpartition s`. -/
def RespectsPart {α β : Type*} [DecidableEq α] {s : Finset α} (π : Finpartition s) (φ : α → β) : Prop :=
  ∀ U ∈ π.parts, ∀ x ∈ U, ∀ y ∈ U, φ x = φ y

instance instDecidableRespectsPart {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} (π : Finpartition s) (φ : α → β) : Decidable (RespectsPart π φ) := by
  unfold RespectsPart; infer_instance

/-- **Partition-Lattice Möbius Inversion for Injective Maps (`paper.tex` line 696)**:
    For any finite `s : Finset α`, finite `β`, and `F : (α → β) → ℂ`,
    `∑ φ with InjOn φ s, F φ = ∑ π : Finpartition s, μ(0̂, π) * ∑ φ with RespectsPart π φ, F φ`. -/
theorem finpartition_mobius_inj {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (s : Finset α) (F : (α → β) → ℂ) :
    (∑ φ : α → β, if Set.InjOn φ (s : Set α) then F φ else 0) =
      ∑ π : Finpartition s, (partMu π : ℂ) *
        ∑ φ : α → β, if RespectsPart π φ then F φ else 0 := by
  classical
  -- Prove by induction on s using Finset.induction_on generalizing F!
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have hL : ∀ φ : α → β, Set.InjOn φ ((∅ : Finset α) : Set α) := fun _ _ h => by simp at h
    simp only [hL, ↓reduceIte]
    have huniq : (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {Finpartition.empty (Finset α)} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext U; simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
      intro hU
      have hUe : U = ∅ := Finset.subset_empty.mp (π.le hU)
      exact π.bot_notMem (by convert hU; rw [Finset.bot_eq_empty, hUe])
    rw [huniq, Finset.sum_singleton]
    have hmu : partMu (Finpartition.empty (Finset α)) = 1 := by simp [partMu]
    have hresp : ∀ φ : α → β, RespectsPart (Finpartition.empty (Finset α)) φ := by
      intro φ U hU; simp at hU
    simp [hmu, hresp]
  | @insert a t ha iht =>
    -- Key pointwise identity on φ:
    -- 1_{InjOn φ (insert a t)} = 1_{InjOn φ t} * (1 - ∑_{x ∈ t} 1_{φ a = φ x})!
    have hpt : ∀ φ : α → β,
        (if Set.InjOn φ ((insert a t : Finset α) : Set α) then F φ else 0) =
        (if Set.InjOn φ (t : Set α) then F φ else 0) -
          ∑ x ∈ t, if Set.InjOn φ (t : Set α) ∧ φ a = φ x then F φ else 0 := by
      intro φ
      by_cases hinj_t : Set.InjOn φ (t : Set α)
      · by_cases hhit : ∃ x ∈ t, φ a = φ x
        · obtain ⟨x₀, hx₀, hfx₀⟩ := hhit
          have hnot_ins : ¬ Set.InjOn φ ((insert a t : Finset α) : Set α) := fun h => by
            have heq : a = x₀ := h (by simp) (by simp [hx₀]) hfx₀
            exact ha (heq ▸ hx₀)
          simp only [hnot_ins, hinj_t, ↓reduceIte, true_and]
          have hsum_one : (∑ x ∈ t, if φ a = φ x then F φ else 0) = F φ := by
            rw [Finset.sum_eq_single x₀]
            · simp [hfx₀]
            · intro x hx hne
              have hneq : φ a ≠ φ x := fun h => hne (hinj_t hx hx₀ (h.symm.trans hfx₀))
              simp [hneq]
            · intro h; exact (h hx₀).elim
          rw [hsum_one, sub_self]
        · push Not at hhit
          have hins : Set.InjOn φ ((insert a t : Finset α) : Set α) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
            rcases hx with rfl | hxt <;> rcases hy with rfl | hyt
            · rfl
            · exact (hhit y hyt hxy).elim
            · exact (hhit x hxt hxy.symm).elim
            · exact hinj_t hxt hyt hxy
          simp only [hins, hinj_t, ↓reduceIte, true_and]
          have hsum_zero : (∑ x ∈ t, if φ a = φ x then F φ else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hhit x hx]
          rw [hsum_zero, sub_zero]
      · have hnot_ins : ¬ Set.InjOn φ ((insert a t : Finset α) : Set α) := fun h =>
          hinj_t (h.mono (by simp))
        simp only [hnot_ins, hinj_t, ↓reduceIte, false_and, Finset.sum_const_zero, sub_zero]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    -- Apply IH to F and to each F_x φ := if φ a = φ x then F φ else 0!
    rw [iht F]
    have hterm_x : ∀ x ∈ t,
        (∑ φ : α → β, if Set.InjOn φ (t : Set α) ∧ φ a = φ x then F φ else 0) =
        ∑ π : Finpartition t, (partMu π : ℂ) *
          ∑ φ : α → β, if RespectsPart π φ ∧ φ a = φ x then F φ else 0 := fun x _ => by
      have h1 : (∑ φ : α → β, if Set.InjOn φ (t : Set α) ∧ φ a = φ x then F φ else 0) =
          ∑ φ : α → β, if Set.InjOn φ (t : Set α) then (if φ a = φ x then F φ else 0) else 0 :=
        Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp_all
      rw [h1, iht (fun φ => if φ a = φ x then F φ else 0)]
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1; refine Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hterm_x]
    -- Swap sum over x ∈ t and sum over π : Finpartition t, then group x ∈ U for U ∈ π.parts!
    rw [Finset.sum_comm]
    have hgroup : ∀ π : Finpartition t,
        (∑ x ∈ t, (partMu π : ℂ) * ∑ φ : α → β, if RespectsPart π φ ∧ φ a = φ x then F φ else 0) =
        ∑ U ∈ π.parts, ((U.card : ℂ) * (partMu π : ℂ)) *
          ∑ φ : α → β, if RespectsPart π φ ∧ ∀ y ∈ U, φ a = φ y then F φ else 0 := by
      intro π
      have hbi : t = π.parts.biUnion id := by
        ext x; simp only [Finset.mem_biUnion, id_eq]
        constructor
        · intro hx; exact ⟨π.part x, π.part_mem.mpr hx, π.mem_part hx⟩
        · rintro ⟨U, hU, hxU⟩; exact π.le hU hxU
      have hsum_bi : (∑ x ∈ t, (partMu π : ℂ) * ∑ φ : α → β, if RespectsPart π φ ∧ φ a = φ x then F φ else 0) =
          ∑ x ∈ π.parts.biUnion id, (partMu π : ℂ) * ∑ φ : α → β, if RespectsPart π φ ∧ φ a = φ x then F φ else 0 :=
        Finset.sum_congr hbi fun _ _ => rfl
      rw [hsum_bi, Finset.sum_biUnion (fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne)]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hconst : ∀ x ∈ U,
          (partMu π : ℂ) * (∑ φ : α → β, if RespectsPart π φ ∧ φ a = φ x then F φ else 0) =
          (partMu π : ℂ) * (∑ φ : α → β, if RespectsPart π φ ∧ ∀ y ∈ U, φ a = φ y then F φ else 0) := by
        intro x hx
        congr 1; refine Finset.sum_congr rfl fun φ _ => ?_
        have hiff : (RespectsPart π φ ∧ φ a = φ x) ↔ (RespectsPart π φ ∧ ∀ y ∈ U, φ a = φ y) := by
          constructor
          · rintro ⟨hr, hax⟩; exact ⟨hr, fun y hy => hax.trans (hr U hU x hx y hy)⟩
          · rintro ⟨hr, hall⟩; exact ⟨hr, hall x hx⟩
        simp only [hiff]
      simp only [id_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
    simp_rw [hgroup]
    -- Now partition Finpartition (insert a t) into:
    -- (A) {a} is a singleton part (bijects with Finpartition t, same partMu), and
    -- (B) a belongs to a part V of size ≥ 2 (bijects with Σ π : Finpartition t, π.parts, multiplying partMu by -|U|)!
    have hsplit_RHS :
        (∑ π' : Finpartition (insert a t), (partMu π' : ℂ) *
          ∑ φ : α → β, if RespectsPart π' φ then F φ else 0) =
        (∑ π' ∈ Finset.univ.filter (fun π' : Finpartition (insert a t) => {a} ∈ π'.parts),
          (partMu π' : ℂ) * ∑ φ : α → β, if RespectsPart π' φ then F φ else 0) +
        (∑ π' ∈ Finset.univ.filter (fun π' : Finpartition (insert a t) => {a} ∉ π'.parts),
          (partMu π' : ℂ) * ∑ φ : α → β, if RespectsPart π' φ then F φ else 0) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_RHS]
    -- Part (A): bijection π ↦ insertSingleton a π!
    have hPartA :
        (∑ π : Finpartition t, (partMu π : ℂ) * ∑ φ : α → β, if RespectsPart π φ then F φ else 0) =
        ∑ π' ∈ Finset.univ.filter (fun π' : Finpartition (insert a t) => {a} ∈ π'.parts),
          (partMu π' : ℂ) * ∑ φ : α → β, if RespectsPart π' φ then F φ else 0 := by
      -- Map π : Finpartition t to π' with parts = insert {a} π.parts!
      let mkSing : Finpartition t → Finpartition (insert a t) := fun π =>
        { parts := insert {a} π.parts
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro U hU V hV hne
            rcases Finset.mem_insert.mp hU with rfl | hUt <;>
            rcases Finset.mem_insert.mp hV with rfl | hVt
            · exact (hne rfl).elim
            · change Disjoint {a} V; rw [Finset.disjoint_singleton_left]; intro haV; exact ha (π.le hVt haV)
            · change Disjoint U {a}; rw [Finset.disjoint_singleton_right]; intro haU; exact ha (π.le hUt haU)
            · exact π.supIndep.pairwiseDisjoint hUt hVt hne
          sup_parts := by
            rw [Finset.sup_insert, π.sup_parts]; ext x; simp
          bot_notMem := by
            intro h; rcases Finset.mem_insert.mp h with h1 | h2
            · exact ((Finset.singleton_nonempty a).ne_empty h1.symm).elim
            · exact π.bot_notMem h2 }
      refine Finset.sum_bij (fun π _ => mkSing π) ?_ ?_ ?_ ?_
      · intro π _; simp [mkSing]
      · intro π₁ _ π₂ _ hEq
        have hp : insert ({a} : Finset α) π₁.parts = insert ({a} : Finset α) π₂.parts :=
          congrArg Finpartition.parts hEq
        have ha1 : ({a} : Finset α) ∉ π₁.parts := fun h => ha (π₁.le h (Finset.mem_singleton_self a))
        have ha2 : ({a} : Finset α) ∉ π₂.parts := fun h => ha (π₂.le h (Finset.mem_singleton_self a))
        ext U
        have := Finset.ext_iff.mp hp U
        simp only [Finset.mem_insert] at this
        constructor
        · intro h1; rcases this.mp (Or.inr h1) with rfl | h2; exact (ha1 h1).elim; exact h2
        · intro h2; rcases this.mpr (Or.inr h2) with rfl | h1; exact (ha2 h2).elim; exact h1
      · intro π' hπ'
        have ha_mem : ({a} : Finset α) ∈ π'.parts := (Finset.mem_filter.mp hπ').2
        let π : Finpartition t :=
          { parts := π'.parts.erase {a}
            supIndep := π'.supIndep.subset (Finset.erase_subset _ _)
            sup_parts := by
              ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase]
              constructor
              · rintro ⟨U, ⟨hne, hU⟩, hxU⟩
                have hx_ins : x ∈ insert a t := π'.le hU hxU
                rcases Finset.mem_insert.mp hx_ins with hxa | hxt
                · exfalso
                  have hdisj := π'.supIndep.pairwiseDisjoint hU ha_mem hne
                  exact Finset.disjoint_left.mp hdisj (hxa ▸ hxU) (Finset.mem_singleton_self a)
                · exact hxt
              · intro hxt
                have hx_ins : x ∈ insert a t := Finset.mem_insert_of_mem hxt
                refine ⟨π'.part x, ⟨?_, π'.part_mem.mpr hx_ins⟩, π'.mem_part hx_ins⟩
                intro hEq; have hx_in : x ∈ ({a} : Finset α) := hEq ▸ π'.mem_part hx_ins
                rw [Finset.mem_singleton] at hx_in; exact ha (hx_in ▸ hxt)
            bot_notMem := fun h => π'.bot_notMem (Finset.mem_of_mem_erase h) }
        refine ⟨π, Finset.mem_univ _, ?_⟩
        ext U; simp only [mkSing, π, Finset.insert_erase ha_mem]
      · intro π _
        have ha_not : ({a} : Finset α) ∉ π.parts := fun h => ha (π.le h (Finset.mem_singleton_self a))
        have hmu : partMu (mkSing π) = partMu π := by
          unfold partMu; dsimp [mkSing]
          rw [Finset.prod_insert ha_not]; simp
        have hresp : ∀ φ : α → β, RespectsPart (mkSing π) φ ↔ RespectsPart π φ := fun φ => by
          unfold RespectsPart; dsimp [mkSing]
          constructor
          · intro h U hU; exact h U (Finset.mem_insert_of_mem hU)
          · intro h U hU x hx y hy
            rcases Finset.mem_insert.mp hU with rfl | hUt
            · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
            · exact h U hUt x hx y hy
        rw [hmu]
        congr 1; refine Finset.sum_congr rfl fun φ _ => by simp only [hresp]
    -- Part (B): bijection (π, U ∈ π.parts) ↦ replace U by insert a U!
    have hPartB :
        -(∑ π : Finpartition t, ∑ U ∈ π.parts, ((U.card : ℂ) * (partMu π : ℂ)) *
          ∑ φ : α → β, if RespectsPart π φ ∧ ∀ y ∈ U, φ a = φ y then F φ else 0) =
        ∑ π' ∈ Finset.univ.filter (fun π' : Finpartition (insert a t) => {a} ∉ π'.parts),
          (partMu π' : ℂ) * ∑ φ : α → β, if RespectsPart π' φ then F φ else 0 := by
      -- Index pairs as Sigma type { p : Σ π : Finpartition t, Finset α // p.2 ∈ p.1.parts } via Finset.sum_sigma'!
      let pairs : Finset (Σ _ : Finpartition t, Finset α) := Finset.univ.sigma (fun π => π.parts)
      have hLHS_sig :
          -(∑ π : Finpartition t, ∑ U ∈ π.parts, ((U.card : ℂ) * (partMu π : ℂ)) *
            ∑ φ : α → β, if RespectsPart π φ ∧ ∀ y ∈ U, φ a = φ y then F φ else 0) =
          ∑ p ∈ pairs, (-((p.2.card : ℂ) * (partMu p.1 : ℂ))) *
            ∑ φ : α → β, if RespectsPart p.1 φ ∧ ∀ y ∈ p.2, φ a = φ y then F φ else 0 := by
        rw [← Finset.sum_neg_distrib, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U _ => by ring
      rw [hLHS_sig]
      -- Construct mergePart (π, U) with parts = insert (insert a U) (π.parts.erase U)!
      let mergePart : ∀ p ∈ pairs, Finpartition (insert a t) := fun p hp =>
        let π := p.1
        let U := p.2
        have hU : U ∈ π.parts := (Finset.mem_sigma.mp hp).2
        have haU : a ∉ U := fun h => ha (π.le hU h)
        { parts := insert (insert a U) (π.parts.erase U)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro V hV W hW hne
            rcases Finset.mem_insert.mp hV with rfl | hVt <;>
            rcases Finset.mem_insert.mp hW with rfl | hWt
            · exact (hne rfl).elim
            · change Disjoint (insert a U) W; rw [Finset.disjoint_insert_left]
              have ⟨hWne, hWp⟩ := Finset.mem_erase.mp hWt
              exact ⟨fun haW => ha (π.le hWp haW), π.supIndep.pairwiseDisjoint hU hWp hWne.symm⟩
            · change Disjoint V (insert a U); rw [Finset.disjoint_insert_right]
              have ⟨hVne, hVp⟩ := Finset.mem_erase.mp hVt
              exact ⟨fun haV => ha (π.le hVp haV), π.supIndep.pairwiseDisjoint hVp hU hVne⟩
            · exact π.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hVt) (Finset.mem_of_mem_erase hWt) hne
          sup_parts := by
            ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨V, rfl | ⟨_, hVp⟩, hxV⟩
              · rcases Finset.mem_insert.mp hxV with hxa | hxU
                · exact Or.inl hxa
                · exact Or.inr (π.le hU hxU)
              · exact Or.inr (π.le hVp hxV)
            · rintro (hxa | hxt)
              · exact ⟨insert a U, Or.inl rfl, hxa ▸ Finset.mem_insert_self a U⟩
              · by_cases hxU : x ∈ U
                · exact ⟨insert a U, Or.inl rfl, Finset.mem_insert_of_mem hxU⟩
                · refine ⟨π.part x, Or.inr ⟨fun hEq => hxU (hEq ▸ π.mem_part hxt), π.part_mem.mpr hxt⟩, π.mem_part hxt⟩
          bot_notMem := by
            intro h; rcases Finset.mem_insert.mp h with h1 | h2
            · exact ((Finset.insert_nonempty a U).ne_empty h1.symm).elim
            · exact π.bot_notMem (Finset.mem_of_mem_erase h2) }
      refine Finset.sum_bij mergePart ?_ ?_ ?_ ?_
      · intro p hp
        have hU : p.2 ∈ p.1.parts := (Finset.mem_sigma.mp hp).2
        have hU_ne : p.2.Nonempty := finpart_nonempty p.1 hU
        have haU : a ∉ p.2 := fun h => ha (p.1.le hU h)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mergePart, Finset.mem_insert,
          Finset.mem_erase, not_or]
        refine ⟨?_, fun h => ha (p.1.le h.2 (Finset.mem_singleton_self a))⟩
        intro hEq
        obtain ⟨u, hu⟩ := hU_ne
        have hu_in : u ∈ ({a} : Finset α) := hEq ▸ Finset.mem_insert_of_mem hu
        rw [Finset.mem_singleton] at hu_in; exact haU (hu_in ▸ hu)
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hU1 : p₁.2 ∈ p₁.1.parts := (Finset.mem_sigma.mp hp₁).2
        have hU2 : p₂.2 ∈ p₂.1.parts := (Finset.mem_sigma.mp hp₂).2
        have haU1 : a ∉ p₁.2 := fun h => ha (p₁.1.le hU1 h)
        have haU2 : a ∉ p₂.2 := fun h => ha (p₂.1.le hU2 h)
        -- The unique part of mergePart containing a is insert a p.2!
        have hpart_a : insert a p₁.2 = insert a p₂.2 := by
          have h1 : insert a p₁.2 ∈ (mergePart p₂ hp₂).parts := hEq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp h1 with h | h
          · exact h
          · exact (ha (p₂.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p₁.2))).elim
        have hU_eq : p₁.2 = p₂.2 := by
          have := congrArg (fun s => s.erase a) hpart_a
          simpa [Finset.erase_insert haU1, Finset.erase_insert haU2] using this
        have hπ_eq : p₁.1 = p₂.1 := by
          have hparts : insert (insert a p₁.2) (p₁.1.parts.erase p₁.2) =
              insert (insert a p₂.2) (p₂.1.parts.erase p₂.2) := congrArg Finpartition.parts hEq
          have hnot1 : insert a p₁.2 ∉ p₁.1.parts.erase p₁.2 :=
            fun h => ha (p₁.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p₁.2))
          have hnot2 : insert a p₂.2 ∉ p₂.1.parts.erase p₂.2 :=
            fun h => ha (p₂.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p₂.2))
          have her : p₁.1.parts.erase p₁.2 = p₂.1.parts.erase p₂.2 := by
            have := congrArg (fun s => s.erase (insert a p₁.2)) hparts
            rw [Finset.erase_insert hnot1, hpart_a, Finset.erase_insert hnot2] at this
            exact this
          ext V
          rw [← Finset.insert_erase hU1, ← Finset.insert_erase hU2, her, hU_eq]
        cases p₁; cases p₂; dsimp at hπ_eq hU_eq; subst hπ_eq; subst hU_eq; rfl
      · intro π' hπ'
        have ha_not_sing : ({a} : Finset α) ∉ π'.parts := (Finset.mem_filter.mp hπ').2
        let V : Finset α := π'.part a
        have hV_mem : V ∈ π'.parts := π'.part_mem.mpr (Finset.mem_insert_self a t)
        have haV : a ∈ V := π'.mem_part (Finset.mem_insert_self a t)
        let U : Finset α := V.erase a
        have hU_ne : U ≠ ∅ := by
          intro h0
          have hV_eq : V = {a} := by
            ext x; simp only [Finset.mem_singleton]
            constructor
            · intro hxV
              by_contra hxa
              have : x ∈ U := Finset.mem_erase.mpr ⟨hxa, hxV⟩
              rw [h0] at this; exact Finset.notMem_empty x this
            · rintro rfl; exact haV
          exact ha_not_sing (hV_eq ▸ hV_mem)
        have hU_not_in : U ∉ π'.parts.erase V := by
          intro h
          have ⟨hUneV, hUp⟩ := Finset.mem_erase.mp h
          have hdisj := π'.supIndep.pairwiseDisjoint hUp hV_mem hUneV
          obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hU_ne
          exact Finset.disjoint_left.mp hdisj hu (Finset.mem_of_mem_erase hu)
        let π : Finpartition t :=
          { parts := insert U (π'.parts.erase V)
            supIndep := by
              rw [Finset.supIndep_iff_pairwiseDisjoint]
              intro X hX Y hY hne
              rcases Finset.mem_insert.mp hX with rfl | hXt <;>
              rcases Finset.mem_insert.mp hY with rfl | hYt
              · exact (hne rfl).elim
              · have ⟨hYne, hYp⟩ := Finset.mem_erase.mp hYt
                exact (π'.supIndep.pairwiseDisjoint hV_mem hYp hYne.symm).mono_left (Finset.erase_subset a V)
              · have ⟨hXne, hXp⟩ := Finset.mem_erase.mp hXt
                exact (π'.supIndep.pairwiseDisjoint hXp hV_mem hXne).mono_right (Finset.erase_subset a V)
              · exact π'.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hXt) (Finset.mem_of_mem_erase hYt) hne
            sup_parts := by
              ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨W, rfl | ⟨hWne, hWp⟩, hxW⟩
                · have hxa : x ≠ a := (Finset.mem_erase.mp hxW).1
                  have hxins : x ∈ insert a t := π'.le hV_mem (Finset.mem_of_mem_erase hxW)
                  exact (Finset.mem_insert.mp hxins).resolve_left hxa
                · have hxins : x ∈ insert a t := π'.le hWp hxW
                  have hxa : x ≠ a := fun h =>
                    Finset.disjoint_left.mp (π'.supIndep.pairwiseDisjoint hWp hV_mem hWne) (h ▸ hxW) haV
                  exact (Finset.mem_insert.mp hxins).resolve_left hxa
              · intro hxt
                have hxa : x ≠ a := fun h => ha (h ▸ hxt)
                have hxins : x ∈ insert a t := Finset.mem_insert_of_mem hxt
                by_cases hxV : x ∈ V
                · exact ⟨U, Or.inl rfl, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
                · refine ⟨π'.part x, Or.inr ⟨fun hEq => hxV (hEq ▸ π'.mem_part hxins), π'.part_mem.mpr hxins⟩, π'.mem_part hxins⟩
            bot_notMem := by
              intro h; rcases Finset.mem_insert.mp h with h1 | h2
              · exact hU_ne h1.symm
              · exact π'.bot_notMem (Finset.mem_of_mem_erase h2) }
        refine ⟨⟨π, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self U _⟩, ?_⟩
        ext W
        dsimp [mergePart, π]
        rw [Finset.erase_insert hU_not_in, Finset.insert_erase haV, Finset.insert_erase hV_mem]
      · intro p hp
        have hU : p.2 ∈ p.1.parts := (Finset.mem_sigma.mp hp).2
        have haU : a ∉ p.2 := fun h => ha (p.1.le hU h)
        have hU_pos : 1 ≤ p.2.card := Finset.card_pos.mpr (finpart_nonempty p.1 hU)
        have hnot_in : insert a p.2 ∉ p.1.parts.erase p.2 :=
          fun h => ha (p.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p.2))
        have hmu : (partMu (mergePart p hp) : ℂ) = -((p.2.card : ℂ) * (partMu p.1 : ℂ)) := by
          have hZ : partMu (mergePart p hp) = -((p.2.card : ℤ) * partMu p.1) := by
            unfold partMu; dsimp [mergePart]
            rw [Finset.prod_insert hnot_in, ← Finset.mul_prod_erase p.1.parts _ hU,
              Finset.card_insert_of_notMem haU, Nat.add_sub_cancel]
            have hfac_eq : p.2.card.factorial = p.2.card * (p.2.card - 1).factorial := by
              conv_lhs => rw [show p.2.card = (p.2.card - 1) + 1 by omega, Nat.factorial_succ]
              congr 1; omega
            have hpow_eq : (-1 : ℤ) ^ p.2.card = -((-1 : ℤ) ^ (p.2.card - 1)) := by
              conv_lhs => rw [show p.2.card = (p.2.card - 1) + 1 by omega, pow_succ]
              ring
            rw [hfac_eq, hpow_eq, Nat.cast_mul]; ring
          exact_mod_cast hZ
        have hresp : ∀ φ : α → β,
            RespectsPart (mergePart p hp) φ ↔ (RespectsPart p.1 φ ∧ ∀ y ∈ p.2, φ a = φ y) := fun φ => by
          unfold RespectsPart; dsimp [mergePart]
          constructor
          · intro h
            refine ⟨fun W hW x hx y hy => ?_, fun y hy => h (insert a p.2) (Finset.mem_insert_self _ _)
              a (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)⟩
            by_cases hWU : W = p.2
            · rw [hWU] at hx hy
              exact h (insert a p.2) (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
                y (Finset.mem_insert_of_mem hy)
            · exact h W (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hWU, hW⟩)) x hx y hy
          · rintro ⟨hr, hall⟩ W hW x hx y hy
            rcases Finset.mem_insert.mp hW with rfl | hWe
            · rcases Finset.mem_insert.mp hx with rfl | hxU <;> rcases Finset.mem_insert.mp hy with rfl | hyU
              · rfl
              · exact hall y hyU
              · exact (hall x hxU).symm
              · exact hr p.2 hU x hxU y hyU
            · exact hr W (Finset.mem_of_mem_erase hWe) x hx y hy
        rw [hmu]
        congr 1; refine Finset.sum_congr rfl fun φ _ => by simp only [hresp]
    rw [← hPartA, ← hPartB, sub_eq_add_neg]

/-- Homomorphism weight `hom(G_π, B) = ∑_{φ respects π} ∏_{m : Fin j} B_{φ(m,0), φ(m,1)}`. -/
noncomputable def homWeight {k j : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (π : Finpartition (Finset.univ : Finset (Fin j × Fin 2))) : ℂ :=
  ∑ φ : Fin j × Fin 2 → Fin k,
    if RespectsPart π φ then ∏ m : Fin j, B (φ (m, 0)) (φ (m, 1)) else 0

/-- Exact partition-lattice Möbius expansion of `[z^j] R_B(z)` (`paper.tex` line 696):
    for symmetric `B` with zero diagonal,
    `matchingPolyCoeff B j = (2^j * j!)⁻¹ * ∑ π : Finpartition (Fin j × Fin 2), μ(0̂, π) * homWeight B π`. -/
theorem matchingPolyCoeff_eq_mobius_hom {k j : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (hB_symm : Bᵀ = B) (_hB_diag : ∀ a, B a a = 0) :
    matchingPolyCoeff B j =
      ((2 ^ j * j.factorial : ℕ) : ℂ)⁻¹ *
        ∑ π : Finpartition (Finset.univ : Finset (Fin j × Fin 2)), (partMu π : ℂ) * homWeight B π := by
  -- Step 1: By finpartition_mobius_inj, the RHS sum equals ∑_{φ injective} ∏_m B_{φ(m,0), φ(m,1)}!
  have hmob := finpartition_mobius_inj (Finset.univ : Finset (Fin j × Fin 2))
    (fun φ : Fin j × Fin 2 → Fin k => ∏ m : Fin j, B (φ (m, 0)) (φ (m, 1)))
  have hRHS_eq : (∑ π : Finpartition (Finset.univ : Finset (Fin j × Fin 2)), (partMu π : ℂ) * homWeight B π) =
      ∑ φ : Fin j × Fin 2 → Fin k, if Function.Injective φ then ∏ m : Fin j, B (φ (m, 0)) (φ (m, 1)) else 0 := by
    simp only [homWeight]
    rw [← hmob]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hiff : Set.InjOn φ ((Finset.univ : Finset (Fin j × Fin 2)) : Set (Fin j × Fin 2)) ↔ Function.Injective φ := by
      simp [Set.InjOn, Function.Injective]
    simp only [hiff]
  rw [hRHS_eq]
  -- Step 2: Fiber injective maps φ over the matching S(φ) := Finset.univ.image (fun m => s(φ (m, 0), φ (m, 1)))!
  -- Every matching S of size j has EXACTLY 2^j * j! injective maps φ with S(φ) = S, each with the same product ∏_{e ∈ S} B_e!
  let toMatch : (Fin j × Fin 2 → Fin k) → Finset (Sym2 (Fin k)) :=
    fun φ => Finset.univ.image fun m : Fin j => s(φ (m, 0), φ (m, 1))
  have hmaps : ∀ φ ∈ (Finset.univ : Finset (Fin j × Fin 2 → Fin k)).filter Function.Injective,
      toMatch φ ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (fun S => IsMatching S ∧ S.card = j) := by
    intro φ hφ
    have hinj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mk_isDiag_iff]; intro hEq
      have := hinj hEq; simp at this
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have hm_ne : m₁ ≠ m₂ := fun h => hne (by rw [h])
      change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [mem_edgeVerts, Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        (have := hinj h; simp [hm_ne] at this)
    · dsimp [toMatch]
      rw [Finset.card_image_of_injective]
      · simp
      · intro m₁ m₂ hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Prod.mk.inj (hinj h1)).1
        · exact absurd (Prod.mk.inj (hinj h1)).2 (by decide)
  have hsum_inj : (∑ φ : Fin j × Fin 2 → Fin k, if Function.Injective φ then ∏ m : Fin j, B (φ (m, 0)) (φ (m, 1)) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (fun S => IsMatching S ∧ S.card = j),
        ∑ φ ∈ ((Finset.univ : Finset (Fin j × Fin 2 → Fin k)).filter Function.Injective).filter (fun φ => toMatch φ = S),
          ∏ m : Fin j, B (φ (m, 0)) (φ (m, 1)) := by
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [hsum_inj]
  have hfiber_val : ∀ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (fun S => IsMatching S ∧ S.card = j),
      (∑ φ ∈ ((Finset.univ : Finset (Fin j × Fin 2 → Fin k)).filter Function.Injective).filter (fun φ => toMatch φ = S),
        ∏ m : Fin j, B (φ (m, 0)) (φ (m, 1))) =
      ((2 ^ j * j.factorial : ℕ) : ℂ) * ∏ e ∈ S, symMatEntry B e := by
    intro S hS
    have ⟨hSm, hSc⟩ := (Finset.mem_filter.mp hS).2
    -- Every φ in the fiber has ∏ m, B (φ (m,0)) (φ (m,1)) = ∏ e ∈ S, symMatEntry B e!
    have hprod_eq : ∀ φ ∈ ((Finset.univ : Finset (Fin j × Fin 2 → Fin k)).filter Function.Injective).filter (fun φ => toMatch φ = S),
        ∏ m : Fin j, B (φ (m, 0)) (φ (m, 1)) = ∏ e ∈ S, symMatEntry B e := by
      intro φ hφ
      have hinj : Function.Injective φ := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
      have hto : toMatch φ = S := (Finset.mem_filter.mp hφ).2
      rw [← hto]; dsimp [toMatch]
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun m _ => ?_
        exact (symMatEntry_mk_of_symm hB_symm (φ (m, 0)) (φ (m, 1))).symm
      · intro m₁ _ m₂ _ hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Prod.mk.inj (hinj h1)).1
        · exact absurd (Prod.mk.inj (hinj h1)).2 (by decide)
    rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count the fiber size = 2^j * j! by bijection with Equiv.Perm (Fin j) × (Fin j → Bool)!
    -- Fix an equivalence eS : Fin j ≃ S (since S.card = j) and for each e ∈ S fix an orientation (a_e, b_e) with s(a_e, b_e) = e!
    have hcard_S : Fintype.card S = j := by rw [Fintype.card_coe, hSc]
    let eS : Fin j ≃ S := (Fintype.equivFinOfCardEq hcard_S).symm
    have hex_pair : ∀ e : S, ∃ p : Fin k × Fin k, s(p.1, p.2) = e.1 ∧ p.1 ≠ p.2 := fun e => by
      have hnd : ¬ e.1.IsDiag := hSm.1 e.1 e.2
      induction h : e.1 using Sym2.ind with
      | _ a b =>
        refine ⟨(a, b), rfl, fun hEq => hnd ?_⟩
        dsimp at hEq; rw [h, hEq]; exact Sym2.mk_isDiag_iff.mpr rfl
    let orient : S → Fin k × Fin k := fun e => (hex_pair e).choose
    have horient_eq : ∀ e : S, s((orient e).1, (orient e).2) = e.1 := fun e => (hex_pair e).choose_spec.1
    have horient_ne : ∀ e : S, (orient e).1 ≠ (orient e).2 := fun e => (hex_pair e).choose_spec.2
    -- Map (σ, flip) : Equiv.Perm (Fin j) × (Fin j → Bool) to φ(m, 0/1)!
    let mkPhi : Equiv.Perm (Fin j) × (Fin j → Bool) → (Fin j × Fin 2 → Fin k) := fun ⟨σ, fl⟩ ⟨m, side⟩ =>
      let p := orient (eS (σ m))
      if (side = 0) = (fl m) then p.1 else p.2
    have hcard_eq : (((Finset.univ : Finset (Fin j × Fin 2 → Fin k)).filter Function.Injective).filter (fun φ => toMatch φ = S)).card =
        (Finset.univ : Finset (Equiv.Perm (Fin j) × (Fin j → Bool))).card := by
      refine (Finset.card_bij (fun x _ => mkPhi x) ?_ ?_ ?_).symm
      · intro ⟨σ, fl⟩ _
        rw [Finset.mem_filter, Finset.mem_filter]
        have hinj : Function.Injective (mkPhi (σ, fl)) := by
          intro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ hEq
          by_cases hm : m₁ = m₂
          · subst hm
            have hne := horient_ne (eS (σ m₁))
            dsimp [mkPhi] at hEq
            fin_cases s₁ <;> fin_cases s₂
            · rfl
            · exfalso; cases hfl : fl m₁ <;> simp [hfl] at hEq <;> exact hne (by first | exact hEq | exact hEq.symm)
            · exfalso; cases hfl : fl m₁ <;> simp [hfl] at hEq <;> exact hne (by first | exact hEq | exact hEq.symm)
            · rfl
          · exfalso
            have he_ne : (eS (σ m₁)).1 ≠ (eS (σ m₂)).1 := fun h => hm (σ.injective (eS.injective (Subtype.ext h)))
            have hdisj := hSm.2 _ (eS (σ m₁)).2 _ (eS (σ m₂)).2 he_ne
            have h1 : mkPhi (σ, fl) (m₁, s₁) ∈ edgeVerts (eS (σ m₁)).1 := by
              rw [mem_edgeVerts, ← horient_eq]; dsimp [mkPhi]; split_ifs
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _
            have h2 : mkPhi (σ, fl) (m₂, s₂) ∈ edgeVerts (eS (σ m₂)).1 := by
              rw [mem_edgeVerts, ← horient_eq]; dsimp [mkPhi]; split_ifs
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _
            exact Finset.disjoint_left.mp hdisj h1 (hEq ▸ h2)
        refine ⟨⟨Finset.mem_univ _, hinj⟩, ?_⟩
        ext e; simp only [toMatch, Finset.mem_image, Finset.mem_univ, true_and]
        have hmk : ∀ m : Fin j, s(mkPhi (σ, fl) (m, 0), mkPhi (σ, fl) (m, 1)) = (eS (σ m)).1 := fun m => by
          by_cases hfl : fl m = true
          · simp [mkPhi, hfl]; exact horient_eq _
          · simp [mkPhi, hfl]; rw [Sym2.eq_swap]; exact horient_eq _
        simp_rw [hmk]
        constructor
        · rintro ⟨m, rfl⟩; exact (eS (σ m)).2
        · intro heS; exact ⟨σ.symm (eS.symm ⟨e, heS⟩), by simp⟩
      · intro ⟨σ₁, fl₁⟩ _ ⟨σ₂, fl₂⟩ _ hEq
        have hσ : σ₁ = σ₂ := by
          ext m
          have h0 : mkPhi (σ₁, fl₁) (m, 0) = mkPhi (σ₂, fl₂) (m, 0) := congrFun hEq (m, 0)
          have h1 : mkPhi (σ₁, fl₁) (m, 1) = mkPhi (σ₂, fl₂) (m, 1) := congrFun hEq (m, 1)
          have hpair : (eS (σ₁ m)).1 = (eS (σ₂ m)).1 := by
            have ha : s(mkPhi (σ₁, fl₁) (m, 0), mkPhi (σ₁, fl₁) (m, 1)) = (eS (σ₁ m)).1 := by
              by_cases hfl : fl₁ m = true
              · simp [mkPhi, hfl]; exact horient_eq _
              · simp [mkPhi, hfl]; rw [Sym2.eq_swap]; exact horient_eq _
            have hb : s(mkPhi (σ₂, fl₂) (m, 0), mkPhi (σ₂, fl₂) (m, 1)) = (eS (σ₂ m)).1 := by
              by_cases hfl : fl₂ m = true
              · simp [mkPhi, hfl]; exact horient_eq _
              · simp [mkPhi, hfl]; rw [Sym2.eq_swap]; exact horient_eq _
            rw [← ha, ← hb, h0, h1]
          exact congrArg Fin.val (eS.injective (Subtype.ext hpair))
        subst hσ
        have hfl : fl₁ = fl₂ := by
          ext m
          have h0 : mkPhi (σ₁, fl₁) (m, 0) = mkPhi (σ₁, fl₂) (m, 0) := congrFun hEq (m, 0)
          dsimp [mkPhi] at h0
          have hne := horient_ne (eS (σ₁ m))
          cases h1 : fl₁ m <;> cases h2 : fl₂ m <;> simp [h1, h2] at h0 ⊢
          · exact (hne h0.symm).elim
          · exact (hne h0).elim
        subst hfl; rfl
      · intro φ hφ
        have hinj : Function.Injective φ := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
        have hto : toMatch φ = S := (Finset.mem_filter.mp hφ).2
        have hmem_S : ∀ m : Fin j, s(φ (m, 0), φ (m, 1)) ∈ S := fun m => by
          rw [← hto]; exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
        let f_idx : Fin j → Fin j := fun m => eS.symm ⟨s(φ (m, 0), φ (m, 1)), hmem_S m⟩
        have hf_inj : Function.Injective f_idx := fun m₁ m₂ hEq => by
          have h1 : s(φ (m₁, 0), φ (m₁, 1)) = s(φ (m₂, 0), φ (m₂, 1)) :=
            congrArg Subtype.val (eS.symm.injective hEq)
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact (Prod.mk.inj (hinj ha)).1
          · exact absurd (Prod.mk.inj (hinj ha)).2 (by decide)
        let σ : Equiv.Perm (Fin j) := Equiv.ofBijective f_idx (Finite.injective_iff_bijective.mp hf_inj)
        let fl : Fin j → Bool := fun m => decide (φ (m, 0) = (orient (eS (σ m))).1)
        refine ⟨(σ, fl), Finset.mem_univ _, ?_⟩
        ext ⟨m, side⟩
        have hs_eq : s(φ (m, 0), φ (m, 1)) = s((orient (eS (σ m))).1, (orient (eS (σ m))).2) := by
          rw [horient_eq]; dsimp [σ, f_idx]; simp
        rw [Sym2.eq_iff] at hs_eq
        have hne := horient_ne (eS (σ m))
        dsimp [mkPhi, fl]
        rcases hs_eq with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · fin_cases side
          · simp [h0]
          · simp [h0, h1]
        · have hneq : φ (m, 0) ≠ (orient (eS (σ m))).1 := by rw [h0]; exact hne.symm
          fin_cases side
          · simp [h0, hne.symm]
          · simp [hneq, h1]
    rw [hcard_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, mul_comm]
  rw [Finset.sum_congr rfl hfiber_val, ← Finset.mul_sum]
  have hne : ((2 ^ j * j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rfl

/-- Two edge indices `m₁, m₂ : Fin j` are adjacent in `π : Finpartition (Fin j × Fin 2)`
    if they share a block in `π`. -/
def partEdgeAdj {j : ℕ} (π : Finpartition (Finset.univ : Finset (Fin j × Fin 2))) (m₁ m₂ : Fin j) : Prop :=
  ∃ s₁ s₂ : Fin 2, π.part (m₁, s₁) = π.part (m₂, s₂)

/-- The quotient multigraph `G_π` on `Fin j` edges is connected iff every pair of edges
    `m₁, m₂ : Fin j` is connected by `Relation.ReflTransGen (partEdgeAdj π)`. -/
def IsConnectedPart {j : ℕ} (π : Finpartition (Finset.univ : Finset (Fin j × Fin 2))) : Prop :=
  ∀ m₁ m₂ : Fin j, Relation.ReflTransGen (partEdgeAdj π) m₁ m₂

/-- Connected-multigraph cumulant `ℓ̃_q(B) := (2^q q!)⁻¹ ∑_{π conn.} μ(0̂, π) hom(G_π, B)`
    (`paper.tex` line 700). -/
noncomputable def tildeL {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (q : ℕ) : ℂ := by
  classical
  exact if q = 0 then 0 else
    ((2 ^ q * q.factorial : ℕ) : ℂ)⁻¹ *
      ∑ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
        if IsConnectedPart π then (partMu π : ℂ) * homWeight B π else 0

/-- **Connected-Component Exponential Decomposition of `matchingPolyCoeff` (`paper.tex` lines 698–702)**:
    for symmetric `B` with zero diagonal and every `j ≥ 1`,
    `matchingPolyCoeff B j = ∑_{c=1}^j (1 / c!) ∑_{α ∈ posComp c j} ∏_{r : Fin c} tildeL B (α r)`. -/
theorem matchingPolyCoeff_eq_bell_exp_tildeL {k j : ℕ} (hj : 1 ≤ j)
    (B : Matrix (Fin k) (Fin k) ℂ) (hB_symm : Bᵀ = B) (hB_diag : ∀ a, B a a = 0) :
    matchingPolyCoeff B j =
      ∑ c ∈ Finset.Icc 1 j, ((c.factorial : ℂ)⁻¹) *
        ∑ α ∈ posComp c j, ∏ r : Fin c, tildeL B (α r) := by
  classical
  -- Step 1: Work on the edge-component partition σ(π) : Finpartition (Finset.univ : Finset (Fin j))!
  -- Every π : Finpartition (Fin j × Fin 2) induces an equivalence relation on Fin j via ReflTransGen (partEdgeAdj π),
  -- whose equivalence classes form a Finpartition σ of Fin j!
  -- Define for any nonempty S : Finset (Fin j) the connected sum over Finpartition (S ×ˢ univ : Finset (Fin j × Fin 2)):
  let edgeSet (S : Finset (Fin j)) : Finset (Fin j × Fin 2) := S ×ˢ Finset.univ
  let isConnOn (S : Finset (Fin j)) (π : Finpartition (edgeSet S)) : Prop :=
    ∀ m₁ ∈ S, ∀ m₂ ∈ S, Relation.ReflTransGen
      (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ s₁ s₂ : Fin 2, π.part (a, s₁) = π.part (b, s₂)) m₁ m₂
  -- Handle k = 0 cleanly first so Fin k is Nonempty!
  by_cases hk0 : k = 0
  · subst hk0
    have hL : matchingPolyCoeff B j = 0 := by
      unfold matchingPolyCoeff
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSc : S.card = j := (Finset.mem_filter.mp hS).2.2
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      induction e using Sym2.ind with
      | _ a _ => exact Fin.elim0 a
    have htilde0 : ∀ q : ℕ, 1 ≤ q → tildeL B q = 0 := fun q hq => by
      unfold tildeL; simp only [show q ≠ 0 by omega, ↓reduceIte]
      have hhom0 : ∀ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)), homWeight B π = 0 := fun π => by
        unfold homWeight
        have hemp : IsEmpty (Fin q × Fin 2 → Fin 0) := ⟨fun φ => Fin.elim0 (φ (⟨0, hq⟩, 0))⟩
        exact Fintype.sum_empty _
      simp [hhom0]
    rw [hL]; symm
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_Icc] at hc
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α hα => ?_)
    rw [mem_posComp] at hα
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hc.1⟩ : Fin c)) (htilde0 _ (hα.1 _))
  -- Now k ≥ 1, so we have a default vertex v₀ : Fin k!
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let v₀ : Fin k := ⟨0, hk_pos⟩
  -- Define local homWeight & connected sum on any subset S : Finset (Fin j) cleanly using maps (edgeSet S → Fin k)!
  let homSub (S : Finset (Fin j)) (π : Finpartition (edgeSet S)) : ℂ :=
    ∑ φ : {x : Fin j × Fin 2 // x ∈ edgeSet S} → Fin k,
      if (∀ U ∈ π.parts, ∀ x : {x // x ∈ edgeSet S}, x.1 ∈ U → ∀ y : {x // x ∈ edgeSet S}, y.1 ∈ U → φ x = φ y)
      then ∏ m : {m : Fin j // m ∈ S},
        B (φ ⟨(m.1, 0), Finset.mem_product.mpr ⟨m.2, Finset.mem_univ _⟩⟩)
          (φ ⟨(m.1, 1), Finset.mem_product.mpr ⟨m.2, Finset.mem_univ _⟩⟩)
      else 0
  let connWeight (S : Finset (Fin j)) : ℂ :=
    ∑ π : Finpartition (edgeSet S), if isConnOn S π then (partMu π : ℂ) * homSub S π else 0
  -- Key Lemma A: connWeight S depends ONLY on S.card = q and equals (2^q * q!) * tildeL B q!
  have hconn_card : ∀ (S : Finset (Fin j)), S.Nonempty →
      connWeight S = ((2 ^ S.card * S.card.factorial : ℕ) : ℂ) * tildeL B S.card := by
    intro S hS
    set q := S.card
    have hq_pos : 1 ≤ q := Finset.card_pos.mpr hS
    unfold tildeL
    simp only [show q ≠ 0 by omega, ↓reduceIte]
    have hne : ((2 ^ q * q.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    -- Fix equivalence eS : Fin q ≃ {m : Fin j // m ∈ S}!
    let eS : Fin q ≃ {m : Fin j // m ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let eEdge : Fin q × Fin 2 ≃ {x : Fin j × Fin 2 // x ∈ edgeSet S} :=
      { toFun := fun p => ⟨((eS p.1).1, p.2), Finset.mem_product.mpr ⟨(eS p.1).2, Finset.mem_univ _⟩⟩
        invFun := fun x => (eS.symm ⟨x.1.1, (Finset.mem_product.mp x.2).1⟩, x.1.2)
        left_inv := fun ⟨m, s⟩ => by simp
        right_inv := fun ⟨⟨m, s⟩, hx⟩ => by simp }
    -- Pushforward Finpartition along eEdge!
    let pushPart : Finpartition (Finset.univ : Finset (Fin q × Fin 2)) → Finpartition (edgeSet S) := fun π =>
      { parts := π.parts.image fun U => U.image fun p => (eEdge p).1
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A hA B' hB' hne
          obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hB'
          have hUV : U ≠ V := fun h => hne (by rw [h])
          change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxU hxV
          obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hxU
          obtain ⟨p₂, hp₂, hEq⟩ := Finset.mem_image.mp hxV
          have hpEq : p₁ = p₂ := eEdge.injective (Subtype.ext hEq.symm)
          exact Finset.disjoint_left.mp (π.supIndep.pairwiseDisjoint hU hV hUV) hp₁ (hpEq ▸ hp₂)
        sup_parts := by
          ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨U, _, rfl⟩, hx⟩
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
            exact (eEdge p).2
          · intro hx
            let p := eEdge.symm ⟨x, hx⟩
            refine ⟨(π.part p).image fun r => (eEdge r).1, ⟨π.part p, π.part_mem.mpr (Finset.mem_univ p), rfl⟩,
              Finset.mem_image.mpr ⟨p, π.mem_part (Finset.mem_univ p), by simp [p]⟩⟩
        bot_notMem := by
          intro h; obtain ⟨U, hU, hEq⟩ := Finset.mem_image.mp h
          have hUe : U = ∅ := Finset.image_eq_empty.mp hEq
          exact π.bot_notMem (by rwa [Finset.bot_eq_empty, ← hUe]) }
    have hinj_e : Function.Injective (fun p : Fin q × Fin 2 => (eEdge p).1) :=
      fun _ _ h => eEdge.injective (Subtype.ext h)
    have hpush_bij : Function.Bijective pushPart := by
      constructor
      · intro π₁ π₂ hEq
        have hp := congrArg Finpartition.parts hEq
        ext U
        have hmem_iff : ∀ π : Finpartition (Finset.univ : Finset (Fin q × Fin 2)),
            U.image (fun p => (eEdge p).1) ∈ (pushPart π).parts ↔ U ∈ π.parts := fun π => by
          simp only [pushPart, Finset.mem_image]
          constructor
          · rintro ⟨V, hV, hVeq⟩
            have : V = U := Finset.image_injective hinj_e hVeq
            exact this ▸ hV
          · intro hU; exact ⟨U, hU, rfl⟩
        rw [← hmem_iff π₁, ← hmem_iff π₂, hp]
      · intro π'
        let pull : Finpartition (Finset.univ : Finset (Fin q × Fin 2)) :=
          { parts := π'.parts.image fun V => Finset.univ.filter fun p => (eEdge p).1 ∈ V
            supIndep := by
              rw [Finset.supIndep_iff_pairwiseDisjoint]
              intro A hA B' hB' hne
              obtain ⟨V₁, hV₁, rfl⟩ := Finset.mem_image.mp hA
              obtain ⟨V₂, hV₂, rfl⟩ := Finset.mem_image.mp hB'
              have hVne : V₁ ≠ V₂ := fun h => hne (by rw [h])
              change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
              exact Finset.disjoint_left.mp (π'.supIndep.pairwiseDisjoint hV₁ hV₂ hVne)
                (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
            sup_parts := by
              ext p; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
              exact ⟨_, ⟨π'.part (eEdge p).1, π'.part_mem.mpr (eEdge p).2, rfl⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, π'.mem_part (eEdge p).2⟩⟩
            bot_notMem := by
              intro h; obtain ⟨V, hV, hEq⟩ := Finset.mem_image.mp h
              have hV_ne : V.Nonempty := finpart_nonempty π' hV
              obtain ⟨x, hxV⟩ := hV_ne
              have hx_es : x ∈ edgeSet S := π'.le hV hxV
              have hmem : eEdge.symm ⟨x, hx_es⟩ ∈ Finset.univ.filter (fun p => (eEdge p).1 ∈ V) := by
                simp [hxV]
              rw [hEq] at hmem; exact Finset.notMem_empty _ hmem }
        refine ⟨pull, ?_⟩
        ext V; simp only [pushPart, pull, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
          have heqW : (Finset.univ.filter fun p => (eEdge p).1 ∈ W).image (fun p => (eEdge p).1) = W := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨p, hp, rfl⟩; exact hp
            · intro hxW; exact ⟨eEdge.symm ⟨x, π'.le hW hxW⟩, by simpa using hxW, by simp⟩
          exact heqW.symm ▸ hW
        · intro hV
          refine ⟨Finset.univ.filter fun p => (eEdge p).1 ∈ V, ⟨V, hV, rfl⟩, ?_⟩
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨p, hp, rfl⟩; exact hp
          · intro hxV; exact ⟨eEdge.symm ⟨x, π'.le hV hxV⟩, by simpa using hxV, by simp⟩
    refine (Finset.sum_bij (fun π _ => pushPart π) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => hpush_bij.1 h) (fun π' _ => by obtain ⟨π, rfl⟩ := hpush_bij.2 π'; exact ⟨π, Finset.mem_univ _, rfl⟩)
      (fun π _ => ?_)).symm
    -- Show partMu, homWeight/homSub, and IsConnectedPart/isConnOn match under pushPart!
    have hmu : partMu (pushPart π) = partMu π := by
      unfold partMu; dsimp [pushPart]
      rw [Finset.prod_image (fun U _ V _ h => Finset.image_injective hinj_e h)]
      exact Finset.prod_congr rfl fun U _ => by rw [Finset.card_image_of_injective U hinj_e]
    have hpart_push : ∀ p : Fin q × Fin 2, (pushPart π).part (eEdge p).1 = (π.part p).image (fun r => (eEdge r).1) := by
      intro p
      have hmem1 : (π.part p).image (fun r => (eEdge r).1) ∈ (pushPart π).parts :=
        Finset.mem_image.mpr ⟨π.part p, π.part_mem.mpr (Finset.mem_univ p), rfl⟩
      have hmem2 : (eEdge p).1 ∈ (π.part p).image (fun r => (eEdge r).1) :=
        Finset.mem_image.mpr ⟨p, π.mem_part (Finset.mem_univ p), rfl⟩
      exact (Finpartition.part_eq_iff_mem (pushPart π) hmem1).mpr hmem2
    have hconn_iff : IsConnectedPart π ↔ isConnOn S (pushPart π) := by
      constructor
      · intro hc m₁ hm₁ m₂ hm₂
        have hstep := hc (eS.symm ⟨m₁, hm₁⟩) (eS.symm ⟨m₂, hm₂⟩)
        -- Map ReflTransGen along fun i => (eS i).1!
        have hmap : ∀ a b : Fin q, Relation.ReflTransGen (partEdgeAdj π) a b →
            Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ ∃ s₁ s₂ : Fin 2, (pushPart π).part (x, s₁) = (pushPart π).part (y, s₂))
              (eS a).1 (eS b).1 := by
          intro a b hab
          induction hab with
          | refl => exact Relation.ReflTransGen.refl
          | @tail y z _ hyz ih =>
            refine ih.tail ⟨(eS y).2, (eS z).2, ?_⟩
            obtain ⟨s₁, s₂, hEq⟩ := hyz
            refine ⟨s₁, s₂, ?_⟩
            change (pushPart π).part (eEdge (y, s₁)).1 = (pushPart π).part (eEdge (z, s₂)).1
            rw [hpart_push, hpart_push, hEq]
        simpa using hmap _ _ hstep
      · intro hc a b
        have hstep := hc (eS a).1 (eS a).2 (eS b).1 (eS b).2
        have hmap : ∀ x y : Fin j,
            Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ ∃ s₁ s₂ : Fin 2, (pushPart π).part (u, s₁) = (pushPart π).part (v, s₂)) x y →
            ∀ (hx : x ∈ S) (hy : y ∈ S), Relation.ReflTransGen (partEdgeAdj π) (eS.symm ⟨x, hx⟩) (eS.symm ⟨y, hy⟩) := by
          intro x y hxy
          induction hxy with
          | refl => intro hx hy; exact Relation.ReflTransGen.refl
          | @tail u v _ huv ih =>
            intro hx hv
            have hu : u ∈ S := huv.1
            refine (ih hx hu).tail ?_
            obtain ⟨s₁, s₂, hEq⟩ := huv.2.2
            refine ⟨s₁, s₂, ?_⟩
            have h1 : (eEdge (eS.symm ⟨u, hu⟩, s₁)).1 = (u, s₁) := by simp [eEdge]
            have h2 : (eEdge (eS.symm ⟨v, hv⟩, s₂)).1 = (v, s₂) := by simp [eEdge]
            rw [← h1, ← h2, hpart_push, hpart_push] at hEq
            exact Finset.image_injective hinj_e hEq
        simpa using hmap _ _ hstep (eS a).2 (eS b).2
    have hhom_eq : homWeight B π = homSub S (pushPart π) := by
      unfold homWeight; dsimp [homSub]
      refine Finset.sum_bij (fun φ _ => φ ∘ eEdge.symm) (fun _ _ => Finset.mem_univ _)
        (fun φ₁ _ φ₂ _ hEq => funext fun p => by simpa using congrFun hEq (eEdge p))
        (fun ψ _ => ⟨ψ ∘ eEdge, Finset.mem_univ _, funext fun x => by simp⟩)
        (fun φ _ => ?_)
      have hresp : RespectsPart π φ ↔
          (∀ U ∈ (pushPart π).parts, ∀ x : {x // x ∈ edgeSet S}, x.1 ∈ U → ∀ y : {x // x ∈ edgeSet S}, y.1 ∈ U →
            (φ ∘ eEdge.symm) x = (φ ∘ eEdge.symm) y) := by
        constructor
        · intro hr V hV x hx y hy
          obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
          obtain ⟨p₁, hp₁, h1⟩ := Finset.mem_image.mp hx
          obtain ⟨p₂, hp₂, h2⟩ := Finset.mem_image.mp hy
          have hx1 : eEdge.symm x = p₁ := eEdge.symm_apply_eq.mpr (Subtype.ext h1.symm)
          have hy2 : eEdge.symm y = p₂ := eEdge.symm_apply_eq.mpr (Subtype.ext h2.symm)
          simp only [Function.comp_apply, hx1, hy2]
          exact hr U hU p₁ hp₁ p₂ hp₂
        · intro hr U hU p₁ hp₁ p₂ hp₂
          have hV : U.image (fun p => (eEdge p).1) ∈ (pushPart π).parts := Finset.mem_image.mpr ⟨U, hU, rfl⟩
          have h1 := hr _ hV (eEdge p₁) (Finset.mem_image.mpr ⟨p₁, hp₁, rfl⟩)
            (eEdge p₂) (Finset.mem_image.mpr ⟨p₂, hp₂, rfl⟩)
          simpa using h1
      simp only [hresp]
      split_ifs
      · refine (Fintype.prod_equiv eS _ _ fun m => ?_)
        dsimp [eEdge]; simp
      · rfl
    simp only [hconn_iff, hmu, hhom_eq]
  -- Step 2: Factor the full Möbius sum over edge-component partitions σ : Finpartition (Finset.univ : Finset (Fin j))!
  rw [matchingPolyCoeff_eq_mobius_hom B hB_symm hB_diag]
  -- Define component partition compPart π : Finpartition (Finset.univ : Finset (Fin j))!
  let equivRel (π : Finpartition (Finset.univ : Finset (Fin j × Fin 2))) : Fin j → Fin j → Prop :=
    Relation.ReflTransGen (partEdgeAdj π)
  have hequiv_symm : ∀ π (a b : Fin j), equivRel π a b → equivRel π b a := by
    intro π a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      obtain ⟨s₁, s₂, hEq⟩ := hyz
      exact Relation.ReflTransGen.head ⟨s₂, s₁, hEq.symm⟩ ih
  let compClass (π : Finpartition (Finset.univ : Finset (Fin j × Fin 2))) (m : Fin j) : Finset (Fin j) :=
    Finset.univ.filter fun m' => equivRel π m m'
  let compPart (π : Finpartition (Finset.univ : Finset (Fin j × Fin 2))) : Finpartition (Finset.univ : Finset (Fin j)) :=
    { parts := Finset.univ.image (compClass π)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B' hB' hne
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB'
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxa hxb
        have ha : equivRel π a x := (Finset.mem_filter.mp hxa).2
        have hb : equivRel π b x := (Finset.mem_filter.mp hxb).2
        have hab : equivRel π a b := ha.trans (hequiv_symm π b x hb)
        exact hne (by
          ext y; simp only [compClass, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hay => (hequiv_symm π a b hab).trans hay, fun hby => hab.trans hby⟩)
      sup_parts := by
        ext m; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨compClass π m, ⟨m, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      bot_notMem := by
        intro h; obtain ⟨m, _, hEq⟩ := Finset.mem_image.mp h
        have hm : m ∈ compClass π m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        rw [hEq] at hm; exact Finset.notMem_empty m hm }
  -- Fiber the sum over π by σ = compPart π : Finpartition (Finset.univ : Finset (Fin j))!
  rw [← Finset.sum_fiberwise_of_maps_to (g := compPart) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  -- For each σ : Finpartition (Fin j), the fiber sum equals ∏ S ∈ σ.parts, connWeight S!
  have hfiber_sigma : ∀ σ : Finpartition (Finset.univ : Finset (Fin j)),
      (∑ π ∈ Finset.univ.filter (fun π => compPart π = σ), (partMu π : ℂ) * homWeight B π) =
      ∏ S ∈ σ.parts, connWeight S := by
    intro σ
    -- Expand ∏ S ∈ σ.parts, connWeight S via Fintype.prod_sum!
    dsimp [connWeight]
    rw [Finset.prod_sum]
    -- Biject choices f : (S : σ.parts) → {π_S // isConnOn S π_S} with {π // compPart π = σ}!
    let validChoices := (Finset.pi σ.parts fun S =>
      (Finset.univ : Finset (Finpartition (edgeSet S))).filter (isConnOn S))
    have hRHS_rew : (∑ f ∈ σ.parts.pi (fun S => (Finset.univ : Finset (Finpartition (edgeSet S)))),
        ∏ S ∈ σ.parts.attach, if isConnOn S.1 (f S.1 S.2) then (partMu (f S.1 S.2) : ℂ) * homSub S.1 (f S.1 S.2) else 0) =
        ∑ f ∈ validChoices, ∏ S ∈ σ.parts.attach, (partMu (f S.1 S.2) : ℂ) * homSub S.1 (f S.1 S.2) := by
      have hsub : validChoices ⊆ σ.parts.pi (fun S => (Finset.univ : Finset (Finpartition (edgeSet S)))) := by
        intro f hf; rw [Finset.mem_pi] at hf ⊢; intro S hS; exact Finset.mem_univ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun f hf => Finset.prod_congr rfl fun S _ => ?_
        have hconn : isConnOn S.1 (f S.1 S.2) := (Finset.mem_filter.mp (Finset.mem_pi.mp hf S.1 S.2)).2
        simp [hconn]
      · intro f _ hf_not
        rw [Finset.mem_pi] at hf_not; push Not at hf_not
        obtain ⟨S, hS, hnot⟩ := hf_not
        have hnc : ¬ isConnOn S (f S hS) := by simpa using hnot
        exact Finset.prod_eq_zero (Finset.mem_attach σ.parts ⟨S, hS⟩) (by simp [hnc])
    rw [hRHS_rew]
    -- Glue f ∈ validChoices into a global π : Finpartition (Fin j × Fin 2)!
    let glue : ∀ f ∈ validChoices, Finpartition (Finset.univ : Finset (Fin j × Fin 2)) := fun f hf =>
      { parts := σ.parts.attach.biUnion fun S => (f S.1 S.2).parts
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro U hU V hV hne
          obtain ⟨S₁, _, hUS₁⟩ := Finset.mem_biUnion.mp hU
          obtain ⟨S₂, _, hVS₂⟩ := Finset.mem_biUnion.mp hV
          by_cases hS : S₁ = S₂
          · subst hS; exact (f S₁.1 S₁.2).supIndep.pairwiseDisjoint hUS₁ hVS₂ hne
          · have hS_val : S₁.1 ≠ S₂.1 := fun h => hS (Subtype.ext h)
            have hdisjS := σ.supIndep.pairwiseDisjoint S₁.2 S₂.2 hS_val
            change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxU hxV
            have hx1 := (Finset.mem_product.mp ((f S₁.1 S₁.2).le hUS₁ hxU)).1
            have hx2 := (Finset.mem_product.mp ((f S₂.1 S₂.2).le hVS₂ hxV)).1
            exact Finset.disjoint_left.mp hdisjS hx1 hx2
        sup_parts := by
          ext ⟨m, s⟩
          simp only [Finset.mem_sup, id_eq, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_univ, iff_true]
          let Sm : {S // S ∈ σ.parts} := ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩
          have hm : (m, s) ∈ edgeSet Sm.1 := Finset.mem_product.mpr ⟨σ.mem_part (Finset.mem_univ m), Finset.mem_univ s⟩
          exact ⟨(f Sm.1 Sm.2).part (m, s), ⟨Sm, (f Sm.1 Sm.2).part_mem.mpr hm⟩, (f Sm.1 Sm.2).mem_part hm⟩
        bot_notMem := by
          intro h; obtain ⟨S, _, hbot⟩ := Finset.mem_biUnion.mp h
          exact (f S.1 S.2).bot_notMem hbot }
    -- Prove bijection between validChoices and filter (compPart · = σ)!
    refine (Finset.sum_bij glue ?_ ?_ ?_ ?_).symm
    · intro f hf
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      -- Every block of glue f is contained in edgeSet S for a unique S ∈ σ.parts!
      have hpart_eq : ∀ (S : {S // S ∈ σ.parts}) (m : Fin j) (hm : m ∈ S.1) (s : Fin 2),
          (glue f hf).part (m, s) = (f S.1 S.2).part (m, s) := fun S m hm s => by
        have hx : (m, s) ∈ edgeSet S.1 := Finset.mem_product.mpr ⟨hm, Finset.mem_univ s⟩
        have hmem1 : (f S.1 S.2).part (m, s) ∈ (glue f hf).parts :=
          Finset.mem_biUnion.mpr ⟨S, Finset.mem_attach _ _, (f S.1 S.2).part_mem.mpr hx⟩
        exact (Finpartition.part_eq_iff_mem (glue f hf) hmem1).mpr ((f S.1 S.2).mem_part hx)
      have heq_rel : ∀ a b : Fin j, equivRel (glue f hf) a b ↔ σ.part a = σ.part b := by
        intro a b
        constructor
        · intro hab
          induction hab with
          | refl => rfl
          | @tail y z _ hyz ih =>
            rw [ih]
            obtain ⟨s₁, s₂, hEq⟩ := hyz
            let Sy : {S // S ∈ σ.parts} := ⟨σ.part y, σ.part_mem.mpr (Finset.mem_univ y)⟩
            let Sz : {S // S ∈ σ.parts} := ⟨σ.part z, σ.part_mem.mpr (Finset.mem_univ z)⟩
            rw [hpart_eq Sy y (σ.mem_part (Finset.mem_univ y)) s₁,
              hpart_eq Sz z (σ.mem_part (Finset.mem_univ z)) s₂] at hEq
            have hy_in : (y, s₁) ∈ (f Sz.1 Sz.2).part (z, s₂) := hEq ▸ (f Sy.1 Sy.2).mem_part
              (Finset.mem_product.mpr ⟨σ.mem_part (Finset.mem_univ y), Finset.mem_univ _⟩)
            have hy_Sz : y ∈ σ.part z := (Finset.mem_product.mp
              ((f Sz.1 Sz.2).le ((f Sz.1 Sz.2).part_mem.mpr (Finset.mem_product.mpr ⟨σ.mem_part (Finset.mem_univ z), Finset.mem_univ _⟩)) hy_in)).1
            exact (Finpartition.part_eq_iff_mem σ (σ.part_mem.mpr (Finset.mem_univ z))).mpr hy_Sz
        · intro hEq
          let Sa : {S // S ∈ σ.parts} := ⟨σ.part a, σ.part_mem.mpr (Finset.mem_univ a)⟩
          have haS : a ∈ Sa.1 := σ.mem_part (Finset.mem_univ a)
          have hbS : b ∈ Sa.1 := by dsimp [Sa]; rw [hEq]; exact σ.mem_part (Finset.mem_univ b)
          have hconn : isConnOn Sa.1 (f Sa.1 Sa.2) := (Finset.mem_filter.mp (Finset.mem_pi.mp hf Sa.1 Sa.2)).2
          have hrel := hconn a haS b hbS
          clear hEq hbS
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | @tail y z _ hyz ih =>
            refine Relation.ReflTransGen.tail ih ?_
            obtain ⟨hy, hz, s₁, s₂, hpEq⟩ := hyz
            refine ⟨s₁, s₂, ?_⟩
            rw [hpart_eq Sa y hy s₁, hpart_eq Sa z hz s₂, hpEq]
      ext S; simp only [compPart, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩
        have hcc : compClass (glue f hf) m = σ.part m := by
          ext x; simp only [compClass, Finset.mem_filter, Finset.mem_univ, true_and, heq_rel]
          exact ⟨fun h => h ▸ σ.mem_part (Finset.mem_univ x),
            fun h => ((Finpartition.part_eq_iff_mem σ (σ.part_mem.mpr (Finset.mem_univ m))).mpr h).symm⟩
        rw [hcc]; exact σ.part_mem.mpr (Finset.mem_univ m)
      · intro hS
        have hSne : S.Nonempty := finpart_nonempty σ hS
        obtain ⟨m, hm⟩ := hSne
        refine ⟨m, ?_⟩
        have hpm : σ.part m = S := (Finpartition.part_eq_iff_mem σ hS).mpr hm
        ext x; simp only [compClass, Finset.mem_filter, Finset.mem_univ, true_and, heq_rel, hpm]
        exact ⟨fun h => h ▸ σ.mem_part (Finset.mem_univ x),
          fun h => ((Finpartition.part_eq_iff_mem σ hS).mpr h).symm⟩
    · intro f₁ hf₁ f₂ hf₂ hEq
      have hparts := congrArg Finpartition.parts hEq
      ext S hS U
      have hmem_iff : ∀ (f : ∀ a ∈ σ.parts, Finpartition (edgeSet a)) (hf : f ∈ validChoices),
          U ∈ (f S hS).parts ↔ (U ∈ (glue f hf).parts ∧ U ⊆ edgeSet S) := fun f hf => by
        constructor
        · intro hU
          exact ⟨Finset.mem_biUnion.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, hU⟩, (f S hS).le hU⟩
        · rintro ⟨hU, hUsub⟩
          obtain ⟨T, _, hUT⟩ := Finset.mem_biUnion.mp hU
          have hUne : U.Nonempty := finpart_nonempty (f T.1 T.2) hUT
          obtain ⟨⟨m, s⟩, hmU⟩ := hUne
          have hmS : m ∈ S := (Finset.mem_product.mp (hUsub hmU)).1
          have hmT : m ∈ T.1 := (Finset.mem_product.mp ((f T.1 T.2).le hUT hmU)).1
          have hST : T.1 = S := by
            by_contra hne
            exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint T.2 hS hne) hmT hmS
          cases T; dsimp at hST; subst hST; exact hUT
      rw [hmem_iff f₁ hf₁, hmem_iff f₂ hf₂, hparts]
    · intro π hπ
      have hcomp : compPart π = σ := (Finset.mem_filter.mp hπ).2
      -- Restrict π to each S ∈ σ.parts!
      have hblock_sub : ∀ (U : Finset (Fin j × Fin 2)), U ∈ π.parts → ∃ S ∈ σ.parts, U ⊆ edgeSet S := fun U hU => by
        have hUne : U.Nonempty := finpart_nonempty π hU
        obtain ⟨⟨m₀, s₀⟩, hm₀U⟩ := hUne
        refine ⟨compClass π m₀, hcomp ▸ Finset.mem_image.mpr ⟨m₀, Finset.mem_univ m₀, rfl⟩, fun ⟨m, s⟩ hmU => ?_⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩, Finset.mem_univ s⟩
        have h1 : π.part (m₀, s₀) = U := (Finpartition.part_eq_iff_mem π hU).mpr hm₀U
        have h2 : π.part (m, s) = U := (Finpartition.part_eq_iff_mem π hU).mpr hmU
        exact Relation.ReflTransGen.single ⟨s₀, s, h1.trans h2.symm⟩
      let restrict (S : Finset (Fin j)) (hS : S ∈ σ.parts) : Finpartition (edgeSet S) :=
        { parts := π.parts.filter fun U => U ⊆ edgeSet S
          supIndep := π.supIndep.subset (Finset.filter_subset _ _)
          sup_parts := by
            ext ⟨m, s⟩; simp only [Finset.mem_sup, id_eq, Finset.mem_filter]
            constructor
            · rintro ⟨U, ⟨_, hUsub⟩, hmU⟩; exact hUsub hmU
            · intro hms
              have hmS : m ∈ S := (Finset.mem_product.mp hms).1
              have hUp := π.part_mem.mpr (Finset.mem_univ (m, s))
              obtain ⟨T, hT, hsubT⟩ := hblock_sub _ hUp
              have hmT : m ∈ T := (Finset.mem_product.mp (hsubT (π.mem_part (Finset.mem_univ (m, s))))).1
              have hTS : T = S := by
                by_contra hne
                exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint hT hS hne) hmT hmS
              exact ⟨π.part (m, s), ⟨hUp, hTS ▸ hsubT⟩, π.mem_part (Finset.mem_univ (m, s))⟩
          bot_notMem := fun h => π.bot_notMem (Finset.mem_filter.mp h).1 }
      have hres_valid : restrict ∈ validChoices := by
        rw [Finset.mem_pi]; intro S hS
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun m₁ hm₁ m₂ hm₂ => ?_⟩
        -- Since S ∈ σ.parts = (compPart π).parts, m₁, m₂ are in the same compClass!
        have hS_in : S ∈ (compPart π).parts := hcomp.symm ▸ hS
        obtain ⟨m₀, _, rfl⟩ := Finset.mem_image.mp hS_in
        have h1 : equivRel π m₀ m₁ := (Finset.mem_filter.mp hm₁).2
        have h2 : equivRel π m₀ m₂ := (Finset.mem_filter.mp hm₂).2
        have h12 : equivRel π m₁ m₂ := (hequiv_symm π m₀ m₁ h1).trans h2
        -- Lift every step of h12 into compClass π m₀!
        have hpart_res : ∀ (m : Fin j) (hm : m ∈ compClass π m₀) (s : Fin 2),
            (restrict (compClass π m₀) hS).part (m, s) = π.part (m, s) := fun m hm s => by
          have hUp := π.part_mem.mpr (Finset.mem_univ (m, s))
          obtain ⟨T, hT, hsubT⟩ := hblock_sub _ hUp
          have hmT : m ∈ T := (Finset.mem_product.mp (hsubT (π.mem_part (Finset.mem_univ (m, s))))).1
          have hTS : T = compClass π m₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint hT hS hne) hmT hm
          have hmem : π.part (m, s) ∈ (restrict (compClass π m₀) hS).parts :=
            Finset.mem_filter.mpr ⟨hUp, hTS ▸ hsubT⟩
          exact (Finpartition.part_eq_iff_mem (restrict _ hS) hmem).mpr
            (π.mem_part (Finset.mem_univ _))
        have hlift : ∀ a b : Fin j, equivRel π a b → a ∈ compClass π m₀ →
            Relation.ReflTransGen
              (fun x y => x ∈ compClass π m₀ ∧ y ∈ compClass π m₀ ∧
                ∃ s₁ s₂ : Fin 2, (restrict (compClass π m₀) hS).part (x, s₁) = (restrict (compClass π m₀) hS).part (y, s₂)) a b := by
          intro a b hab
          induction hab with
          | refl => intro _; exact Relation.ReflTransGen.refl
          | @tail y z hay hyz ih =>
            intro ha
            have hy : y ∈ compClass π m₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp ha).2.trans hay⟩
            have hz : z ∈ compClass π m₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hy).2.trans (Relation.ReflTransGen.single hyz)⟩
            refine (ih ha).tail ⟨hy, hz, ?_⟩
            obtain ⟨s₁, s₂, hEq⟩ := hyz
            exact ⟨s₁, s₂, by rw [hpart_res y hy s₁, hpart_res z hz s₂, hEq]⟩
        exact hlift m₁ m₂ h12 hm₁
      refine ⟨restrict, hres_valid, ?_⟩
      ext U; dsimp [glue, restrict]
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, hU, _⟩; exact hU
      · intro hU; obtain ⟨S, hS, hsub⟩ := hblock_sub U hU; exact ⟨⟨S, hS⟩, hU, hsub⟩
    · intro f hf
      -- Multiplicativity of partMu and homWeight over disjoint component blocks!
      have hdisj_parts : Set.PairwiseDisjoint (σ.parts.attach : Set {S // S ∈ σ.parts})
          (fun S => (f S.1 S.2).parts) := by
        intro S₁ _ S₂ _ hne
        have hS_val : S₁.1 ≠ S₂.1 := fun h => hne (Subtype.ext h)
        change Disjoint _ _; rw [Finset.disjoint_left]; intro U hU1 hU2
        have hUne : U.Nonempty := finpart_nonempty (f S₁.1 S₁.2) hU1
        obtain ⟨⟨m, s⟩, hmU⟩ := hUne
        exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint S₁.2 S₂.2 hS_val)
          (Finset.mem_product.mp ((f S₁.1 S₁.2).le hU1 hmU)).1
          (Finset.mem_product.mp ((f S₂.1 S₂.2).le hU2 hmU)).1
      have hmu_prod : (partMu (glue f hf) : ℂ) = ∏ S ∈ σ.parts.attach, (partMu (f S.1 S.2) : ℂ) := by
        have hZ : partMu (glue f hf) = ∏ S ∈ σ.parts.attach, partMu (f S.1 S.2) := by
          unfold partMu; dsimp [glue]
          exact Finset.prod_biUnion hdisj_parts
        rw [hZ, Int.cast_prod]
      have hhom_prod : homWeight B (glue f hf) = ∏ S ∈ σ.parts.attach, homSub S.1 (f S.1 S.2) := by
        -- Equivalence (Fin j × Fin 2 → Fin k) ≃ ∀ S : σ.parts, ({x // x ∈ edgeSet S.1} → Fin k)!
        let splitPhi : (Fin j × Fin 2 → Fin k) ≃ (∀ S : {S // S ∈ σ.parts}, {x // x ∈ edgeSet S.1} → Fin k) :=
          { toFun := fun φ S x => φ x.1
            invFun := fun ψ ⟨m, s⟩ =>
              ψ ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩
                ⟨(m, s), Finset.mem_product.mpr ⟨σ.mem_part (Finset.mem_univ m), Finset.mem_univ s⟩⟩
            left_inv := fun φ => funext fun ⟨m, s⟩ => rfl
            right_inv := fun ψ => funext fun S => funext fun ⟨⟨m, s⟩, hx⟩ => by
              have hmS : m ∈ S.1 := (Finset.mem_product.mp hx).1
              have hpm : σ.part m = S.1 := (Finpartition.part_eq_iff_mem σ S.2).mpr hmS
              have hSub : (⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩ : {S // S ∈ σ.parts}) = S := Subtype.ext hpm
              cases S; dsimp at hpm; subst hpm; rfl }
        unfold homWeight
        rw [← Finset.univ_eq_attach]
        simp only [homSub]
        rw [Fintype.prod_sum]
        refine Fintype.sum_equiv splitPhi _ _ fun φ => ?_
        have hresp : RespectsPart (glue f hf) φ ↔
            ∀ S : {S // S ∈ σ.parts}, ∀ U ∈ (f S.1 S.2).parts,
              ∀ x : {x // x ∈ edgeSet S.1}, x.1 ∈ U → ∀ y : {x // x ∈ edgeSet S.1}, y.1 ∈ U →
                splitPhi φ S x = splitPhi φ S y := by
          constructor
          · intro hr S U hU x hx y hy
            exact hr U (Finset.mem_biUnion.mpr ⟨S, Finset.mem_attach _ _, hU⟩) x.1 hx y.1 hy
          · intro hr U hU x hx y hy
            obtain ⟨S, _, hUS⟩ := Finset.mem_biUnion.mp hU
            exact hr S U hUS ⟨x, (f S.1 S.2).le hUS hx⟩ hx ⟨y, (f S.1 S.2).le hUS hy⟩ hy
        by_cases hR : RespectsPart (glue f hf) φ
        · simp only [hR, ↓reduceIte]
          have hR' := hresp.mp hR
          have hRHS_eq : (∏ S : {S // S ∈ σ.parts},
              if (∀ U ∈ (f S.1 S.2).parts, ∀ x : {x // x ∈ edgeSet S.1}, x.1 ∈ U →
                  ∀ y : {x // x ∈ edgeSet S.1}, y.1 ∈ U → splitPhi φ S x = splitPhi φ S y)
              then ∏ m : {m : Fin j // m ∈ S.1},
                B (splitPhi φ S ⟨(m.1, 0), Finset.mem_product.mpr ⟨m.2, Finset.mem_univ _⟩⟩)
                  (splitPhi φ S ⟨(m.1, 1), Finset.mem_product.mpr ⟨m.2, Finset.mem_univ _⟩⟩)
              else 0) =
              ∏ S ∈ σ.parts.attach, ∏ m ∈ S.1, B (φ (m, 0)) (φ (m, 1)) := by
            rw [← Finset.univ_eq_attach]
            refine Finset.prod_congr rfl fun S _ => ?_
            split_ifs with hcond
            · simpa [splitPhi] using Finset.prod_coe_sort S.1 (fun m => B (φ (m, 0)) (φ (m, 1)))
            · exact (hcond (hR' S)).elim
          rw [hRHS_eq]
          have huniv : (Finset.univ : Finset (Fin j)) = σ.parts.attach.biUnion (fun S => S.1) := by
            ext m; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_attach, true_and, true_iff]
            exact ⟨⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩, σ.mem_part (Finset.mem_univ m)⟩
          conv_lhs => rw [huniv]
          exact Finset.prod_biUnion fun S₁ _ S₂ _ hne =>
            σ.supIndep.pairwiseDisjoint S₁.2 S₂.2 (fun h => hne (Subtype.ext h))
        · simp only [hR, ↓reduceIte]
          have hnot : ¬ ∀ S : {S // S ∈ σ.parts}, ∀ U ∈ (f S.1 S.2).parts,
              ∀ x : {x // x ∈ edgeSet S.1}, x.1 ∈ U → ∀ y : {x // x ∈ edgeSet S.1}, y.1 ∈ U →
                splitPhi φ S x = splitPhi φ S y := fun h => hR (hresp.mpr h)
          push Not at hnot
          obtain ⟨S, hS_bad⟩ := hnot
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ S) ?_
          split_ifs with hcond
          · exfalso
            obtain ⟨U, hU, x, hx, y, hy, hne⟩ := hS_bad
            exact hne (hcond U hU x hx y hy)
          · rfl
      rw [hmu_prod, hhom_prod, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun σ _ => hfiber_sigma σ)]
  -- Step 3: Substitute connWeight S = (2^{|S|} * |S|!) * tildeL B |S| and group by (c = σ.parts.card, ordered part sizes)!
  have hprod_sigma : ∀ σ : Finpartition (Finset.univ : Finset (Fin j)),
      ∏ S ∈ σ.parts, connWeight S =
        ((2 ^ j : ℕ) : ℂ) * (∏ S ∈ σ.parts, (S.card.factorial : ℂ)) * ∏ S ∈ σ.parts, tildeL B S.card := by
    intro σ
    have h1 : ∀ S ∈ σ.parts, connWeight S = ((2 ^ S.card : ℕ) : ℂ) * (S.card.factorial : ℂ) * tildeL B S.card := by
      intro S hS
      have hSne : S.Nonempty := finpart_nonempty σ hS
      rw [hconn_card S hSne, Nat.cast_mul]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 2
    have hsum_card : ∑ S ∈ σ.parts, S.card = j := by
      have huniv : (Finset.univ : Finset (Fin j)) = σ.parts.biUnion id := by
        ext m; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
        exact ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m), σ.mem_part (Finset.mem_univ m)⟩
      have := congrArg Finset.card huniv
      rw [Finset.card_univ, Fintype.card_fin,
        Finset.card_biUnion (fun U hU V hV hne => σ.supIndep.pairwiseDisjoint hU hV hne)] at this
      exact this.symm
    rw [← Nat.cast_prod, Finset.prod_pow_eq_pow_sum, hsum_card]
  rw [Finset.sum_congr rfl fun σ _ => hprod_sigma σ]
  -- Cancel 2^j and count ordered partitions of Fin j with block sizes α ∈ posComp c j:
  -- Each σ with c parts has c! orderings, and for fixed α ∈ posComp c j there are j! / ∏_r (α r)! ordered partitions!
  have h2j_ne : ((2 ^ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hjf_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [Nat.cast_mul, mul_inv, mul_comm ((2 ^ j : ℕ) : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
  have hcancel2 : ∀ σ : Finpartition (Finset.univ : Finset (Fin j)),
      ((2 ^ j : ℕ) : ℂ)⁻¹ * (((2 ^ j : ℕ) : ℂ) * (∏ S ∈ σ.parts, (S.card.factorial : ℂ)) * ∏ S ∈ σ.parts, tildeL B S.card) =
        (∏ S ∈ σ.parts, (S.card.factorial : ℂ)) * ∏ S ∈ σ.parts, tildeL B S.card := fun σ => by
    field_simp [h2j_ne]
  rw [Finset.sum_congr rfl fun σ _ => hcancel2 σ]
  -- Group σ by σ.parts.card = c ∈ Finset.Icc 1 j!
  have hmaps_c : ∀ σ ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin j)))),
      σ.parts.card ∈ Finset.Icc 1 j := fun σ _ => by
    rw [Finset.mem_Icc]
    have h1 : 1 ≤ σ.parts.card := by
      have hne : σ.parts.Nonempty := ⟨σ.part ⟨0, hj⟩, σ.part_mem.mpr (Finset.mem_univ _)⟩
      exact Finset.card_pos.mpr hne
    have h2 : σ.parts.card ≤ j := by
      calc σ.parts.card = ∑ _S ∈ σ.parts, 1 := by simp
        _ ≤ ∑ S ∈ σ.parts, S.card := Finset.sum_le_sum fun S hS =>
            Finset.card_pos.mpr (finpart_nonempty σ hS)
        _ = j := by
            have huniv : (Finset.univ : Finset (Fin j)) = σ.parts.biUnion id := by
              ext m; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
              exact ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m), σ.mem_part (Finset.mem_univ m)⟩
            have := congrArg Finset.card huniv
            rw [Finset.card_univ, Fintype.card_fin,
              Finset.card_biUnion (fun U hU V hV hne => σ.supIndep.pairwiseDisjoint hU hV hne)] at this
            exact this.symm
    exact ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_Icc] at hc
  -- Show: (j!)⁻¹ * ∑_{σ, |σ| = c} (∏ |S|!) * (∏ tildeL |S|) = (c!)⁻¹ * ∑_{α ∈ posComp c j} ∏ tildeL (α r)!
  -- Multiply both sides by (j! * c!):
  -- LHS * (j! * c!) = ∑_{σ, |σ| = c} c! * (∏ |S|!) * (∏ tildeL |S|)
  --                 = ∑_{(f : Fin j → Fin c) surjective} (∏_r |f⁻¹ r|!) * (∏_r tildeL |f⁻¹ r|)
  --                 = ∑_{α ∈ posComp c j} (∑_{f : Fin j → Fin c, ∀ r, |f⁻¹ r| = α r} ∏_r (α r)!) * (∏_r tildeL (α r))
  --                 = ∑_{α ∈ posComp c j} j! * ∏_r tildeL (α r) = RHS * (j! * c!)!
  have hcf_ne : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  -- Step 3a: For fixed α ∈ posComp c j, #{f : Fin j → Fin c | ∀ r, |f⁻¹ r| = α r} * ∏_r (α r)! = j!!
  have hmultinom : ∀ α ∈ posComp c j,
      (((Finset.univ : Finset (Fin j → Fin c)).filter (fun f => ∀ r : Fin c, (Finset.univ.filter (fun m => f m = r)).card = α r)).card : ℕ) *
        (∏ r : Fin c, (α r).factorial) = j.factorial := by
    intro α hα
    rw [mem_posComp] at hα
    -- Count pairs (f, bijections on each fiber) = Perm (Fin j)!
    -- Equivalently: Perm (Fin j) surjects onto {f | ∀ r, |f⁻¹ r| = α r} with fibers of size ∏_r (α r)!
    -- Fix a canonical reference map f₀ : Fin j → Fin c with |f₀⁻¹ r| = α r!
    have hex_f0 : ∃ f₀ : Fin j → Fin c, ∀ r : Fin c, (Finset.univ.filter (fun m => f₀ m = r)).card = α r := by
      -- Map m : Fin j to the unique r with ∑_{i < r} α i ≤ m < ∑_{i ≤ r} α i!
      let pref : ℕ → ℕ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin c => i.1 < r), α i
      have hpref_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → pref r₁ ≤ pref r₂ := fun r₁ r₂ hle =>
        Finset.sum_le_sum_of_subset (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      have hpref_succ : ∀ r : Fin c, pref (r.1 + 1) = pref r.1 + α r := fun r => by
        dsimp [pref]
        have hins : Finset.univ.filter (fun i : Fin c => i.1 < r.1 + 1) =
            insert r (Finset.univ.filter (fun i : Fin c => i.1 < r.1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hins, Finset.sum_insert (by simp), add_comm]
      have hpref0 : pref 0 = 0 := by dsimp [pref]; simp
      have hprefc : pref c = j := by
        dsimp [pref]
        have : Finset.univ.filter (fun i : Fin c => i.1 < c) = Finset.univ := by ext i; simp
        rw [this]; exact hα.2
      have hex_r : ∀ m : Fin j, ∃ r : Fin c, pref r.1 ≤ m.1 ∧ m.1 < pref (r.1 + 1) := by
        intro m
        have hS_ne : (Finset.univ.filter (fun r : Fin c => m.1 < pref (r.1 + 1))).Nonempty := by
          refine ⟨⟨c - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [show c - 1 + 1 = c by omega, hprefc]; exact m.2
        let r₀ := (Finset.univ.filter (fun r : Fin c => m.1 < pref (r.1 + 1))).min' hS_ne
        have hr₀_mem := Finset.min'_mem _ hS_ne
        refine ⟨r₀, ?_, (Finset.mem_filter.mp hr₀_mem).2⟩
        by_cases hz : r₀.1 = 0
        · rw [hz, hpref0]; omega
        · let rprev : Fin c := ⟨r₀.1 - 1, by omega⟩
          have hnot : rprev ∉ Finset.univ.filter (fun r : Fin c => m.1 < pref (r.1 + 1)) := by
            intro hmem
            have hle := Finset.min'_le _ rprev hmem
            have : r₀.1 ≤ rprev.1 := hle
            dsimp [rprev] at this; omega
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          simpa [rprev, show r₀.1 - 1 + 1 = r₀.1 by omega] using hnot
      refine ⟨fun m => (hex_r m).choose, fun r => ?_⟩
      have hfilt : Finset.univ.filter (fun m : Fin j => (hex_r m).choose = r) =
          Finset.univ.filter (fun m : Fin j => pref r.1 ≤ m.1 ∧ m.1 < pref (r.1 + 1)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := (hex_r m).choose_spec
        constructor
        · rintro rfl; exact hspec
        · intro hm
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h1 : pref ((hex_r m).choose.1 + 1) ≤ pref r.1 := hpref_mono _ _ (by omega)
            omega
          · have h1 : pref (r.1 + 1) ≤ pref (hex_r m).choose.1 := hpref_mono _ _ (by omega)
            omega
      rw [hfilt]
      have hle_j : pref (r.1 + 1) ≤ j := by rw [← hprefc]; exact hpref_mono _ _ (by omega)
      have hbij : (Finset.univ.filter (fun m : Fin j => pref r.1 ≤ m.1 ∧ m.1 < pref (r.1 + 1))).card =
          (Finset.Ico (pref r.1) (pref (r.1 + 1))).card := by
        refine Finset.card_bij (fun m _ => m.1)
          (fun m hm => by rw [Finset.mem_filter] at hm; exact Finset.mem_Ico.mpr hm.2)
          (fun m₁ _ m₂ _ h => Fin.ext h)
          (fun n hn => by
            rw [Finset.mem_Ico] at hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)
      rw [hbij, Nat.card_Ico, hpref_succ]; omega
    obtain ⟨f₀, hf₀⟩ := hex_f0
    -- Fiber Equiv.Perm (Fin j) by τ ↦ f₀ ∘ τ!
    have hmaps_p : ∀ τ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin j))) : Set (Equiv.Perm (Fin j))),
        (fun m => f₀ (τ m)) ∈ (((Finset.univ : Finset (Fin j → Fin c)).filter
          (fun f => ∀ r : Fin c, (Finset.univ.filter (fun m => f m = r)).card = α r)) : Set (Fin j → Fin c)) := fun τ _ => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r
      rw [← hf₀ r]
      refine Finset.card_bij (fun m _ => τ m)
        (fun m hm => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm)
        (fun _ _ _ _ h => τ.injective h)
        (fun m hm => ⟨τ.symm m, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa using hm, by simp⟩)
    have hcard_perm : j.factorial = (Finset.univ : Finset (Equiv.Perm (Fin j))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_perm, Finset.card_eq_sum_card_fiberwise hmaps_p]
    have hfib : ∀ f ∈ (Finset.univ : Finset (Fin j → Fin c)).filter
        (fun f => ∀ r : Fin c, (Finset.univ.filter (fun m => f m = r)).card = α r),
        ((Finset.univ : Finset (Equiv.Perm (Fin j))).filter (fun τ => (fun m => f₀ (τ m)) = f)).card =
          ∏ r : Fin c, (α r).factorial := by
      intro f hf
      have hfc := (Finset.mem_filter.mp hf).2
      -- Pick one τ₀ with f₀ ∘ τ₀ = f, then fiber bijects with ∏ r, Perm (f₀⁻¹ r)!
      have hbij_fib : ∀ r : Fin c,
          {m : Fin j // f m = r} ≃ {m : Fin j // f₀ m = r} := fun r =>
        Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype, Fintype.card_subtype, hfc r, hf₀ r])
      let τ₀ : Equiv.Perm (Fin j) :=
        { toFun := fun m => (hbij_fib (f m) ⟨m, rfl⟩).1
          invFun := fun m => ((hbij_fib (f₀ m)).symm ⟨m, rfl⟩).1
          left_inv := fun m => fiber_equiv_left_inv f f₀ hbij_fib m
          right_inv := fun m => fiber_equiv_right_inv f f₀ hbij_fib m }
      have hτ₀_eq : (fun m => f₀ (τ₀ m)) = f := funext fun m => (hbij_fib (f m) ⟨m, rfl⟩).2
      -- Biject {τ | f₀ ∘ τ = f} with (∀ r : Fin c, Equiv.Perm {m // f₀ m = r}) via τ ↦ (τ ∘ τ₀⁻¹ restricted)!
      have hcard_prod : (∏ r : Fin c, (α r).factorial) =
          Fintype.card (∀ r : Fin c, Equiv.Perm {m : Fin j // f₀ m = r}) := by
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun r _ => by
          rw [Fintype.card_perm, Fintype.card_subtype, hf₀ r]
      rw [hcard_prod, ← Finset.card_univ]
      refine (Finset.card_bij
        (fun (g : ∀ r : Fin c, Equiv.Perm {m : Fin j // f₀ m = r}) _ =>
          ({ toFun := fun m => (g (f₀ (τ₀ m)) ⟨τ₀ m, rfl⟩).1
             invFun := fun m => τ₀.symm ((g (f₀ m)).symm ⟨m, rfl⟩).1
             left_inv := fun m => by
               dsimp only
               rw [fiber_equiv_left_inv f₀ f₀ g (τ₀ m), τ₀.symm_apply_apply]
             right_inv := fun m => by
               dsimp only
               have hrew : ∀ (y : Fin j), y = ((g (f₀ m)).symm ⟨m, rfl⟩).1 →
                   (g (f₀ y) ⟨y, rfl⟩).1 = m := by
                 intro y hy; rw [hy]; exact fiber_equiv_right_inv f₀ f₀ g m
               exact hrew _ (τ₀.apply_symm_apply _) } : Equiv.Perm (Fin j))) ?_ ?_ ?_).symm
      · intro g _
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, funext fun m => ?_⟩
        exact ((g (f₀ (τ₀ m)) ⟨τ₀ m, rfl⟩).2).trans (congrFun hτ₀_eq m)
      · intro g₁ _ g₂ _ hEq
        ext r ⟨m, hm⟩
        have h1 : (g₁ (f₀ m) ⟨m, rfl⟩).1 = (g₂ (f₀ m) ⟨m, rfl⟩).1 := by
          have h0 := congrArg (fun τ : Equiv.Perm (Fin j) => τ (τ₀.symm m)) hEq
          dsimp at h0
          have hrew : ∀ (x : Fin j) (hx : x = m),
              (g₁ (f₀ x) ⟨x, rfl⟩).1 = (g₂ (f₀ x) ⟨x, rfl⟩).1 →
              (g₁ (f₀ m) ⟨m, rfl⟩).1 = (g₂ (f₀ m) ⟨m, rfl⟩).1 := by
            intro x hx h; subst hx; exact h
          exact hrew (τ₀ (τ₀.symm m)) (τ₀.apply_symm_apply m) h0
        subst hm; exact congrArg Fin.val h1
      · intro τ hτ
        have hτf : (fun m => f₀ (τ m)) = f := (Finset.mem_filter.mp hτ).2
        have hpres : ∀ m : Fin j, f₀ (τ (τ₀.symm m)) = f₀ m := fun m => by
          rw [congrFun hτf, ← congrFun hτ₀_eq, τ₀.apply_symm_apply]
        have hpres_inv : ∀ m : Fin j, f₀ (τ₀ (τ.symm m)) = f₀ m := fun m => by
          rw [congrFun hτ₀_eq, ← congrFun hτf, τ.apply_symm_apply]
        let g : ∀ r : Fin c, Equiv.Perm {m : Fin j // f₀ m = r} := fun r =>
          { toFun := fun x => ⟨τ (τ₀.symm x.1), (hpres x.1).trans x.2⟩
            invFun := fun x => ⟨τ₀ (τ.symm x.1), (hpres_inv x.1).trans x.2⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        refine ⟨g, Finset.mem_univ _, ?_⟩
        ext m; simp [g]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- Step 3b: Compare surjective maps f : Fin j → Fin c with pairs (σ with c parts, ordering Fin c ≃ σ.parts)!
  have hsurj_eq :
      ((c.factorial : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Finpartition (Finset.univ : Finset (Fin j)) => σ.parts.card = c),
        (∏ S ∈ σ.parts, (S.card.factorial : ℂ)) * ∏ S ∈ σ.parts, tildeL B S.card) =
      (j.factorial : ℂ) * ∑ α ∈ posComp c j, ∏ r : Fin c, tildeL B (α r) := by
    -- Middle expression: sum over surjective f : Fin j → Fin c of ∏ r, |f⁻¹ r|! * tildeL |f⁻¹ r|!
    let surjF := (Finset.univ : Finset (Fin j → Fin c)).filter Function.Surjective
    have hmid1 :
        ((c.factorial : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Finpartition (Finset.univ : Finset (Fin j)) => σ.parts.card = c),
          (∏ S ∈ σ.parts, (S.card.factorial : ℂ)) * ∏ S ∈ σ.parts, tildeL B S.card) =
        ∑ f ∈ surjF, (∏ r : Fin c, ((Finset.univ.filter (fun m => f m = r)).card.factorial : ℂ)) *
          ∏ r : Fin c, tildeL B (Finset.univ.filter (fun m => f m = r)).card := by
      -- Map each f ∈ surjF to its kernel Finpartition σ_f of size c!
      let kerPart : ∀ f ∈ surjF, Finpartition (Finset.univ : Finset (Fin j)) := fun f hf =>
        { parts := Finset.univ.image fun r : Fin c => Finset.univ.filter fun m => f m = r
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B' hB' hne
            obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hB'
            have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
            change Disjoint _ _; rw [Finset.disjoint_left]; intro m h1 h2
            exact hrne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          sup_parts := by
            ext m; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
            exact ⟨_, ⟨f m, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          bot_notMem := by
            intro h; obtain ⟨r, _, hEq⟩ := Finset.mem_image.mp h
            obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hf).2 r
            have hmem : m ∈ Finset.univ.filter (fun x => f x = r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            rw [hEq] at hmem; exact Finset.notMem_empty m hmem }
      have hker_card : ∀ f (hf : f ∈ surjF), (kerPart f hf).parts.card = c := fun f hf => by
        dsimp [kerPart]
        rw [Finset.card_image_of_injective]
        · simp
        · intro r₁ r₂ hEq
          obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hf).2 r₁
          have hmem : m ∈ Finset.univ.filter (fun x => f x = r₂) := by
            dsimp only at hEq; rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          exact hm.symm.trans (Finset.mem_filter.mp hmem).2
      -- Group surjF by σ = kerPart f!
      let kerMap : (Fin j → Fin c) → Finpartition (Finset.univ : Finset (Fin j)) := fun f =>
        if hf : f ∈ surjF then kerPart f hf else Finpartition.indiscrete (by simp [Fin.pos_iff_nonempty.mp hj])
      rw [← Finset.sum_fiberwise_of_maps_to (g := kerMap)
        (t := Finset.univ.filter (fun σ : Finpartition (Finset.univ : Finset (Fin j)) => σ.parts.card = c))
        (fun f hf => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, kerMap, hf, ↓reduceDIte]; exact hker_card f hf),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσc : σ.parts.card = c := (Finset.mem_filter.mp hσ).2
      have hterm_eq : ∀ f ∈ surjF.filter (fun f => kerMap f = σ),
          (∏ r : Fin c, ((Finset.univ.filter (fun m => f m = r)).card.factorial : ℂ)) *
            (∏ r : Fin c, tildeL B (Finset.univ.filter (fun m => f m = r)).card) =
          (∏ S ∈ σ.parts, (S.card.factorial : ℂ)) * ∏ S ∈ σ.parts, tildeL B S.card := by
        intro f hf
        have hfs : f ∈ surjF := (Finset.mem_filter.mp hf).1
        have hfeq : kerPart f hfs = σ := by
          have := (Finset.mem_filter.mp hf).2; simpa [kerMap, hfs] using this
        have hparts_eq : σ.parts = Finset.univ.image (fun r : Fin c => Finset.univ.filter fun m => f m = r) :=
          congrArg Finpartition.parts hfeq.symm
        have hinj : Function.Injective (fun r : Fin c => Finset.univ.filter fun m => f m = r) := fun r₁ r₂ hEq => by
          obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hfs).2 r₁
          have hmem : m ∈ Finset.univ.filter (fun x => f x = r₂) := by
            dsimp only at hEq; rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          exact hm.symm.trans (Finset.mem_filter.mp hmem).2
        rw [hparts_eq, Finset.prod_image (fun r₁ _ r₂ _ h => hinj h),
          Finset.prod_image (fun r₁ _ r₂ _ h => hinj h)]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      congr 1
      -- Fiber cardinality = c! (bijects with Fin c ≃ σ.parts)!
      have hcard_eq : (surjF.filter (fun f => kerMap f = σ)).card = c.factorial := by
        have heq_fintype : c.factorial = Fintype.card (Fin c ≃ σ.parts) := by
          have h1 : Fintype.card (Fin c ≃ σ.parts) = Fintype.card (Equiv.Perm (Fin c)) :=
            Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin c)) (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hσc])))
          rw [h1, Fintype.card_perm, Fintype.card_fin]
        rw [heq_fintype, ← Finset.card_univ]
        refine (Finset.card_bij (fun (e : Fin c ≃ σ.parts) _ => fun m : Fin j => e.symm ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩)
          ?_ ?_ ?_).symm
        · intro e _
          have hsurj : Function.Surjective (fun m : Fin j => e.symm ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩) := fun r => by
            have hne : (e r).1.Nonempty := finpart_nonempty σ (e r).2
            obtain ⟨m, hm⟩ := hne
            refine ⟨m, ?_⟩
            have hpm : σ.part m = (e r).1 := (Finpartition.part_eq_iff_mem σ (e r).2).mpr hm
            have hsub : (⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩ : σ.parts) = e r := Subtype.ext hpm
            dsimp only; rw [hsub]; simp
          have hmem_s : (fun m : Fin j => e.symm ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩) ∈ surjF :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurj⟩
          rw [Finset.mem_filter]; refine ⟨hmem_s, ?_⟩
          simp only [kerMap, hmem_s, ↓reduceDIte]
          ext S; dsimp [kerPart]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, rfl⟩
            have hfilt : Finset.univ.filter (fun m : Fin j => e.symm ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩ = r) = (e r).1 := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_eq, Subtype.ext_iff]
              exact ⟨fun h => h ▸ σ.mem_part (Finset.mem_univ m),
                fun h => (Finpartition.part_eq_iff_mem σ (e r).2).mpr h⟩
            rw [hfilt]; exact (e r).2
          · intro hS
            refine ⟨e.symm ⟨S, hS⟩, ?_⟩
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
            exact ⟨fun h => h ▸ σ.mem_part (Finset.mem_univ m),
              fun h => (Finpartition.part_eq_iff_mem σ hS).mpr h⟩
        · intro e₁ _ e₂ _ hEq
          apply Equiv.ext; intro r
          have hne : (e₁ r).1.Nonempty := finpart_nonempty σ (e₁ r).2
          obtain ⟨m, hm⟩ := hne
          have hpm : σ.part m = (e₁ r).1 := (Finpartition.part_eq_iff_mem σ (e₁ r).2).mpr hm
          have h1 := congrFun hEq m
          have h2 : e₁.symm ⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩ = r := by
            rw [show (⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩ : σ.parts) = e₁ r from Subtype.ext hpm]; simp
          rw [h2] at h1
          have h3 : (⟨σ.part m, σ.part_mem.mpr (Finset.mem_univ m)⟩ : σ.parts) = e₂ r := e₂.symm_apply_eq.mp h1.symm
          exact (Subtype.ext hpm).symm.trans h3
        · intro f hf
          have hfs : f ∈ surjF := (Finset.mem_filter.mp hf).1
          have hfeq : kerPart f hfs = σ := by
            have := (Finset.mem_filter.mp hf).2; simpa [kerMap, hfs] using this
          let toS : Fin c → σ.parts := fun r =>
            ⟨Finset.univ.filter (fun m => f m = r),
              hfeq ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
          have htoS_inj : Function.Injective toS := fun r₁ r₂ hEq => by
            obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hfs).2 r₁
            have hEq' : Finset.univ.filter (fun m => f m = r₁) = Finset.univ.filter (fun m => f m = r₂) :=
              congrArg Subtype.val hEq
            have hmem : m ∈ Finset.univ.filter (fun x => f x = r₂) := by
              rw [← hEq']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            exact hm.symm.trans (Finset.mem_filter.mp hmem).2
          have htoS_bij : Function.Bijective toS :=
            (Fintype.bijective_iff_injective_and_card toS).mpr ⟨htoS_inj, by rw [Fintype.card_fin, Fintype.card_coe, hσc]⟩
          let e : Fin c ≃ σ.parts := Equiv.ofBijective toS htoS_bij
          refine ⟨e, Finset.mem_univ _, funext fun m => ?_⟩
          apply e.symm_apply_eq.mpr
          ext x; dsimp [e, toS]
          have hpm : σ.part m = Finset.univ.filter (fun y => f y = f m) :=
            (Finpartition.part_eq_iff_mem σ (toS (f m)).2).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          rw [hpm]
      exact_mod_cast hcard_eq.symm
    rw [hmid1]
    -- Fiber surjF by size profile α(f) := fun r => (univ.filter (f · = r)).card ∈ posComp c j!
    let prof : (Fin j → Fin c) → (Fin c → ℕ) := fun f r => (Finset.univ.filter fun m => f m = r).card
    have hmaps_p : ∀ f ∈ surjF, prof f ∈ posComp c j := fun f hf => by
      rw [mem_posComp]; refine ⟨fun r => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hf).2 r
        exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      · dsimp [prof]
        rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        simp
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hfilt_eq : surjF.filter (fun f => prof f = α) =
        (Finset.univ : Finset (Fin j → Fin c)).filter (fun f => ∀ r : Fin c, (Finset.univ.filter (fun m => f m = r)).card = α r) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, surjF, funext_iff, prof]
      constructor
      · exact And.right
      · intro hall; refine ⟨fun r => ?_, hall⟩
        have hpos : 0 < (Finset.univ.filter fun m => f m = r).card := by
          rw [hall r]; exact (mem_posComp.mp hα).1 r
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
        exact ⟨m, (Finset.mem_filter.mp hm).2⟩
    rw [hfilt_eq]
    have hterm : ∀ f ∈ (Finset.univ : Finset (Fin j → Fin c)).filter
        (fun f => ∀ r : Fin c, (Finset.univ.filter (fun m => f m = r)).card = α r),
        (∏ r : Fin c, ((Finset.univ.filter (fun m => f m = r)).card.factorial : ℂ)) *
          (∏ r : Fin c, tildeL B (Finset.univ.filter (fun m => f m = r)).card) =
        (∏ r : Fin c, ((α r).factorial : ℂ)) * ∏ r : Fin c, tildeL B (α r) := fun f hf => by
      have hall := (Finset.mem_filter.mp hf).2
      simp_rw [hall]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 1
    have hmC : (((Finset.univ : Finset (Fin j → Fin c)).filter
        (fun f => ∀ r : Fin c, (Finset.univ.filter (fun m => f m = r)).card = α r)).card : ℂ) *
        (∏ r : Fin c, ((α r).factorial : ℂ)) = (j.factorial : ℂ) := by
      have := hmultinom α hα
      rw [← Nat.cast_prod]
      exact_mod_cast this
    exact hmC
  -- Finish by dividing hsurj_eq by j! * c!!
  have h1 : (j.factorial : ℂ)⁻¹ *
      (∑ σ ∈ Finset.univ.filter (fun σ : Finpartition (Finset.univ : Finset (Fin j)) => σ.parts.card = c),
        (∏ S ∈ σ.parts, (S.card.factorial : ℂ)) * ∏ S ∈ σ.parts, tildeL B S.card) =
      (c.factorial : ℂ)⁻¹ * ∑ α ∈ posComp c j, ∏ r : Fin c, tildeL B (α r) := by
    apply mul_left_cancel₀ (mul_ne_zero hjf_ne hcf_ne)
    calc (j.factorial : ℂ) * (c.factorial : ℂ) * ((j.factorial : ℂ)⁻¹ * _)
        = (c.factorial : ℂ) * _ := by field_simp [hjf_ne]
      _ = (j.factorial : ℂ) * _ := hsurj_eq
      _ = (j.factorial : ℂ) * (c.factorial : ℂ) * ((c.factorial : ℂ)⁻¹ * _) := by field_simp [hcf_ne]
  exact h1

/-! ### Part 4: Inverse-Gamma Cumulants `κ_χ(j_1, …, j_χ)` and `O_i(k^{1 - χ})` Scaling (`paper.tex` lines 703–730) -/

/-- Inverse-Gamma cumulant `κ_χ(j_1, …, j_χ) := ∑_{π ∈ Π([χ])} (-1)^{|π|-1} (|π|-1)! ∏_{U ∈ π} a_{j_U}`
    (`paper.tex` line 712). -/
noncomputable def kappaCumulant (k χ : ℕ) (j : Fin χ → ℕ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin χ)),
    (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
      ∏ U ∈ π.parts, invGammaCoeff k (∑ q ∈ U, j q)

/-- **Exact Cumulant Expansion of `[t^i] log W_B(t)` (`paper.tex` line 709)**:
    for even `k = 2 * m`, `1 ≤ i ≤ L ≤ m`, symmetric zero-diagonal `B`, if `c_i` satisfies the
    Taylor log recursion for `d_q = a_q * matchingPolyCoeff B q`, then
    `c_i = ∑_{χ=1}^i (1 / χ!) ∑_{j ∈ posComp χ i} κ_χ(j) ∏_{q : Fin χ} tildeL B (j q)`. -/
theorem logWB_coeff_eq_cumulant_sum {m L : ℕ} (_hLm : L ≤ m)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (hB_symm : Bᵀ = B) (hB_diag : ∀ a, B a a = 0)
    (c : ℕ → ℂ) (hc0 : c 0 = 0)
    (hrec : ∀ n < L, ((n + 1 : ℕ) : ℂ) * ((invGammaCoeff (2 * m) (n + 1) : ℂ) * matchingPolyCoeff B (n + 1)) =
      ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * c (j + 1) *
        ((invGammaCoeff (2 * m) (n - j) : ℂ) * matchingPolyCoeff B (n - j))) :
    ∀ i ∈ Finset.Icc 1 L,
      c i = ∑ χ ∈ Finset.Icc 1 i, ((χ.factorial : ℂ)⁻¹) *
        ∑ j ∈ posComp χ i, (kappaCumulant (2 * m) χ j : ℂ) * ∏ q : Fin χ, tildeL B (j q) := by
  classical
  let k := 2 * m
  let d : ℕ → ℂ := fun n => (invGammaCoeff k n : ℂ) * matchingPolyCoeff B n
  have hd0 : d 0 = 1 := by
    dsimp [d, invGammaCoeff]
    have hcoeff0 : matchingPolyCoeff B 0 = 1 := by
      unfold matchingPolyCoeff
      have h1 : (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter (fun S => IsMatching S ∧ S.card = 0) = {∅} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ ⟨by simp, by simp⟩, h⟩⟩
      rw [h1, Finset.sum_singleton]; simp
    simp [hcoeff0]
  intro i hi
  rw [taylor_log_eq_bell_log hd0 hc0 hrec i hi]
  rw [Finset.mem_Icc] at hi
  -- Substitute d (α r) = a_{α r} * ∑_{c_r = 1}^{α r} (1 / c_r!) ∑_{β_r ∈ posComp c_r (α r)} ∏ tildeL!
  -- Group by total number of factors χ = ∑_r c_r ∈ Icc 1 i and the ordered tuple j ∈ posComp χ i!
  -- For fixed χ and j ∈ posComp χ i, an ordered q-tuple of nonempty blocks partitioning Fin χ
  -- (with q = |π| and q! orderings per unordered partition π ∈ Finpartition (Fin χ)) gives
  -- ((-1)^{q-1} / q) * (q! / χ!) * ∏_{U ∈ π} a_{j_U} = (1 / χ!) * (-1)^{|π|-1} (|π|-1)! ∏_{U ∈ π} a_{j_U}!
  -- Prove this cleanest via the finite polynomial / truncated ring evaluation:
  -- For each r : Fin q and each α ∈ posComp q i, expand ∏_r d (α r) over ordered tuples of blocks!
  -- Equivalently: directly show that for every q ∈ Icc 1 i,
  -- ∑ α ∈ posComp q i, ∏ r : Fin q, d (α r) =
  --   ∑ χ ∈ Finset.Icc q i, (χ.factorial : ℂ)⁻¹ *
  --     ∑ j ∈ posComp χ i, (∑ f ∈ (univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
  --       ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ univ.filter (f · = r), j s) : ℂ)) * ∏ s : Fin χ, tildeL B (j s)!
  have hq_exp : ∀ q ∈ Finset.Icc 1 i,
      (∑ α ∈ posComp q i, ∏ r : Fin q, d (α r)) =
      ∑ χ ∈ Finset.Icc q i, ((χ.factorial : ℂ)⁻¹) *
        ∑ j ∈ posComp χ i,
          (∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
            ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
          ∏ s : Fin χ, tildeL B (j s) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    -- First expand each d (α r) using matchingPolyCoeff_eq_bell_exp_tildeL!
    have hstep1 : (∑ α ∈ posComp q i, ∏ r : Fin q, d (α r)) =
        ∑ α ∈ posComp q i, ∑ cvec ∈ Fintype.piFinset (fun r : Fin q => Finset.Icc 1 (α r)),
          (∏ r : Fin q, ((invGammaCoeff k (α r) : ℂ) * ((cvec r).factorial : ℂ)⁻¹)) *
          ∑ β ∈ Fintype.piFinset (fun r : Fin q => posComp (cvec r) (α r)),
            ∏ r : Fin q, ∏ t : Fin (cvec r), tildeL B (β r t) := by
      refine Finset.sum_congr rfl fun α hα => ?_
      have hα_pos : ∀ r : Fin q, 1 ≤ α r := (mem_posComp.mp hα).1
      have hfactor : ∀ r : Fin q, d (α r) =
          ∑ c_r ∈ Finset.Icc 1 (α r),
            ((invGammaCoeff k (α r) : ℂ) * ((c_r.factorial : ℂ)⁻¹)) *
            ∑ β_r ∈ posComp c_r (α r), ∏ t : Fin c_r, tildeL B (β_r t) := fun r => by
        dsimp [d]
        rw [matchingPolyCoeff_eq_bell_exp_tildeL (hα_pos r) B hB_symm hB_diag, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c_r _ => by ring
      simp_rw [hfactor]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun cvec _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_univ_sum]
    rw [hstep1]
    -- Re-index the RHS: for each χ ∈ Icc q i, j ∈ posComp χ i, surjective f : Fin χ → Fin q,
    -- fiber f by (cvec r = |f⁻¹ r|, α r = ∑_{s ∈ f⁻¹ r} j s)!
    -- Look! For fixed χ, cvec ∈ posComp q χ, and α ∈ posComp q i with ∀ r, cvec r ≤ α r,
    -- each β ∈ ∏_r posComp (cvec r) (α r) corresponds to (χ! / ∏_r (cvec r)!) pairs (j ∈ posComp χ i, f : Fin χ → Fin q surj)!
    -- Wait: check that! Given f with |f⁻¹ r| = cvec r (there are χ! / ∏_r (cvec r)! such f),
    -- picking j : Fin χ → ℕ with ∑_{s ∈ f⁻¹ r} j s = α r is IDENTICAL to picking β_r ∈ posComp (cvec r) (α r)
    -- via the unique order-preserving bijection {s // f s = r} ≃ Fin (cvec r)!!
    -- OH!! THAT'S ONE SINGLE BIJECTION WITH ZERO DOUBLE-COUNTING!!
    have hRHS_rew :
        (∑ χ ∈ Finset.Icc q i, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ i,
            (∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
              ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
            ∏ s : Fin χ, tildeL B (j s)) =
        ∑ χ ∈ Finset.Icc q i, ∑ cvec ∈ posComp q χ,
          ∑ α ∈ (posComp q i).filter (fun α => ∀ r : Fin q, cvec r ≤ α r),
            (∏ r : Fin q, ((invGammaCoeff k (α r) : ℂ) * ((cvec r).factorial : ℂ)⁻¹)) *
            ∑ β ∈ Fintype.piFinset (fun r : Fin q => posComp (cvec r) (α r)),
              ∏ r : Fin q, ∏ t : Fin (cvec r), tildeL B (β r t) := by
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [Finset.mem_Icc] at hχ
      -- Swap sums over j and f!
      have hswap : (∑ j ∈ posComp χ i,
          (∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
            ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
          ∏ s : Fin χ, tildeL B (j s)) =
          ∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
            ∑ j ∈ posComp χ i,
              (∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
              ∏ s : Fin χ, tildeL B (j s) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hswap]
      -- Group surjective f by cvec(f) := fun r => (univ.filter (f · = r)).card ∈ posComp q χ!
      let prof : (Fin χ → Fin q) → (Fin q → ℕ) := fun f r => (Finset.univ.filter fun s => f s = r).card
      have hmaps_p : ∀ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
          prof f ∈ posComp q χ := fun f hf => by
        rw [mem_posComp]; refine ⟨fun r => ?_, ?_⟩
        · obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hf).2 r
          exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
        · dsimp [prof]
          rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          simp
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cvec hcvec => ?_
      -- For EVERY f with prof f = cvec, the inner sum over j ∈ posComp χ i is IDENTICAL!
      have hinner_eq : ∀ f ∈ ((Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective).filter (fun f => prof f = cvec),
          (∑ j ∈ posComp χ i,
            (∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
            ∏ s : Fin χ, tildeL B (j s)) =
          ∑ α ∈ (posComp q i).filter (fun α => ∀ r : Fin q, cvec r ≤ α r),
            (∏ r : Fin q, (invGammaCoeff k (α r) : ℂ)) *
            ∑ β ∈ Fintype.piFinset (fun r : Fin q => posComp (cvec r) (α r)),
              ∏ r : Fin q, ∏ t : Fin (cvec r), tildeL B (β r t) := by
        intro f hf
        have hprof : ∀ r : Fin q, (Finset.univ.filter fun s => f s = r).card = cvec r :=
          fun r => congrFun (Finset.mem_filter.mp hf).2 r
        -- Map j ∈ posComp χ i to α(j) := fun r => ∑ s ∈ univ.filter (f · = r), j s!
        let sumByF : (Fin χ → ℕ) → (Fin q → ℕ) := fun j r => ∑ s ∈ Finset.univ.filter (fun s => f s = r), j s
        have hmaps_a : ∀ j ∈ posComp χ i,
            sumByF j ∈ (posComp q i).filter (fun α => ∀ r : Fin q, cvec r ≤ α r) := fun j hj => by
          rw [mem_posComp] at hj
          rw [Finset.mem_filter, mem_posComp]
          have hge : ∀ r : Fin q, cvec r ≤ sumByF j r := fun r => by
            dsimp [sumByF]; rw [← hprof r]
            calc (Finset.univ.filter fun s => f s = r).card
                = ∑ _s ∈ Finset.univ.filter (fun s => f s = r), 1 := by simp
              _ ≤ ∑ s ∈ Finset.univ.filter (fun s => f s = r), j s := Finset.sum_le_sum fun s _ => hj.1 s
          refine ⟨⟨fun r => le_trans ((mem_posComp.mp hcvec).1 r) (hge r), ?_⟩, hge⟩
          dsimp [sumByF]
          rw [Finset.sum_fiberwise_of_maps_to (g := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          exact hj.2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_a]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [Finset.mul_sum]
        -- Fix equivs eF r : Fin (cvec r) ≃ {s : Fin χ // f s = r}!
        let eF : ∀ r : Fin q, Fin (cvec r) ≃ {s : Fin χ // f s = r} := fun r =>
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hprof r])).symm
        -- Helper to convert subtype sums/products over {s // f s = r} to filtered finset sums/products
        have hsub_sum : ∀ (r : Fin q) (g : Fin χ → ℕ),
            (∑ s : {s : Fin χ // f s = r}, g s.1) = ∑ s ∈ Finset.univ.filter (fun s => f s = r), g s := fun r g => by
          rw [← Finset.sum_coe_sort (Finset.univ.filter fun s => f s = r) g]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun s => by simp) _ _ fun _ => rfl
        have hsub_prod : ∀ (r : Fin q) (g : Fin χ → ℂ),
            (∏ s : {s : Fin χ // f s = r}, g s.1) = ∏ s ∈ Finset.univ.filter (fun s => f s = r), g s := fun r g => by
          rw [← Finset.prod_coe_sort (Finset.univ.filter fun s => f s = r) g]
          exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun s => by simp) _ _ fun _ => rfl
        -- Biject j ∈ (posComp χ i).filter (sumByF · = α) with β ∈ piFinset (fun r => posComp (cvec r) (α r))!
        refine Finset.sum_bij (fun j _ r t => j (eF r t).1) ?_ ?_ ?_ ?_
        · intro j hj
          have ⟨hj_pc, hj_eq⟩ := Finset.mem_filter.mp hj
          rw [Fintype.mem_piFinset]; intro r
          rw [mem_posComp]; refine ⟨fun t => (mem_posComp.mp hj_pc).1 _, ?_⟩
          have h1 : ∑ t : Fin (cvec r), j (eF r t).1 = ∑ s : {s : Fin χ // f s = r}, j s.1 :=
            Fintype.sum_equiv (eF r) _ _ fun _ => rfl
          rw [h1, hsub_sum r j]
          exact congrFun hj_eq r
        · intro j₁ _ j₂ _ hEq
          ext s
          let t := (eF (f s)).symm ⟨s, rfl⟩
          have ht : (eF (f s) t).1 = s := by simp [t]
          have h1 := congrFun (congrFun hEq (f s)) t
          simpa [ht] using h1
        · intro β hβ
          rw [Fintype.mem_piFinset] at hβ
          let j : Fin χ → ℕ := fun s => β (f s) ((eF (f s)).symm ⟨s, rfl⟩)
          have hj_eval : ∀ (r : Fin q) (t : Fin (cvec r)), j (eF r t).1 = β r t := fun r t => by
            dsimp [j]
            have hgen : ∀ (y : Fin χ) (r' : Fin q) (h : f y = r') (hrr : r' = r) (hy : y = (eF r t).1),
                β r' ((eF r').symm ⟨y, h⟩) = β r t := by
              intro y r' h hrr hy; subst hrr
              have hsub : (⟨y, h⟩ : {s // f s = r'}) = eF r' t := Subtype.ext hy
              rw [hsub, Equiv.symm_apply_apply]
            exact hgen _ _ rfl (eF r t).2 rfl
          have hj_sum : ∀ r : Fin q, ∑ s ∈ Finset.univ.filter (fun s => f s = r), j s = α r := fun r => by
            rw [← hsub_sum r j]
            have h1 : (∑ s : {s : Fin χ // f s = r}, j s.1) = ∑ t : Fin (cvec r), β r t :=
              (Fintype.sum_equiv (eF r) _ _ fun t => (hj_eval r t).symm).symm
            rw [h1]; exact (mem_posComp.mp (hβ r)).2
          refine ⟨j, Finset.mem_filter.mpr ⟨mem_posComp.mpr ⟨fun s => (mem_posComp.mp (hβ (f s))).1 _, ?_⟩, funext hj_sum⟩, ?_⟩
          · rw [← Finset.sum_fiberwise_of_maps_to (g := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            simp_rw [hj_sum]; exact (mem_posComp.mp (Finset.mem_filter.mp hα).1).2
          · ext r t; exact hj_eval r t
        · intro j hj
          have hj_eq : sumByF j = α := (Finset.mem_filter.mp hj).2
          congr 1
          · refine Finset.prod_congr rfl fun r _ => by rw [← congrFun hj_eq r]
          · rw [← Finset.prod_fiberwise_of_maps_to (g := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [← hsub_prod r (fun s => tildeL B (j s))]
            exact (Fintype.prod_equiv (eF r) _ _ fun _ => rfl).symm
      rw [Finset.sum_congr rfl hinner_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.mul_sum]
      -- Now use multinomial count: (χ!)⁻¹ * #{f | prof f = cvec} = (∏ r, (cvec r)!)⁻¹!
      -- Wait: reuse the EXACT same multinomial identity (just on Fin χ → Fin q with profile cvec)!
      have hcard_mult :
          ((((Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective).filter (fun f => prof f = cvec)).card : ℂ) *
            (∏ r : Fin q, ((cvec r).factorial : ℂ)) = (χ.factorial : ℂ) := by
        -- Same Perm (Fin χ) fiber proof!
        have hfilt_c : (((Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective).filter (fun f => prof f = cvec)) =
            (Finset.univ : Finset (Fin χ → Fin q)).filter (fun f => ∀ r : Fin q, (Finset.univ.filter fun s => f s = r).card = cvec r) := by
          ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, prof]
          constructor
          · exact And.right
          · intro hall; refine ⟨fun r => ?_, hall⟩
            have hpos : 0 < (Finset.univ.filter fun s => f s = r).card := by
              rw [hall r]; exact (mem_posComp.mp hcvec).1 r
            obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
            exact ⟨s, (Finset.mem_filter.mp hs).2⟩
        rw [hfilt_c]
        have hnat : (((Finset.univ : Finset (Fin χ → Fin q)).filter
            (fun f => ∀ r : Fin q, (Finset.univ.filter fun s => f s = r).card = cvec r)).card : ℕ) *
            (∏ r : Fin q, (cvec r).factorial) = χ.factorial := by
          -- Construct reference f₀ : Fin χ → Fin q via prefix sums of cvec!
          have hex_f0 : ∃ f₀ : Fin χ → Fin q, ∀ r : Fin q, (Finset.univ.filter fun s => f₀ s = r).card = cvec r := by
            let pref : ℕ → ℕ := fun r => ∑ s ∈ Finset.univ.filter (fun s : Fin q => s.1 < r), cvec s
            have hpm : ∀ a b, a ≤ b → pref a ≤ pref b := fun a b h =>
              Finset.sum_le_sum_of_subset fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
            have hps : ∀ r : Fin q, pref (r.1 + 1) = pref r.1 + cvec r := fun r => by
              dsimp [pref]
              have hins : Finset.univ.filter (fun s : Fin q => s.1 < r.1 + 1) =
                  insert r (Finset.univ.filter (fun s : Fin q => s.1 < r.1)) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              rw [hins, Finset.sum_insert (by simp), add_comm]
            have hp0 : pref 0 = 0 := by dsimp [pref]; simp
            have hpq : pref q = χ := by
              dsimp [pref]
              have : Finset.univ.filter (fun s : Fin q => s.1 < q) = Finset.univ := by ext s; simp
              rw [this]; exact (mem_posComp.mp hcvec).2
            have hex_r : ∀ s : Fin χ, ∃ r : Fin q, pref r.1 ≤ s.1 ∧ s.1 < pref (r.1 + 1) := by
              intro s
              have hne : (Finset.univ.filter (fun r : Fin q => s.1 < pref (r.1 + 1))).Nonempty := by
                refine ⟨⟨q - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                rw [show q - 1 + 1 = q by omega, hpq]; exact s.2
              let r₀ := (Finset.univ.filter (fun r : Fin q => s.1 < pref (r.1 + 1))).min' hne
              refine ⟨r₀, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
              by_cases hz : r₀.1 = 0
              · rw [hz, hp0]; omega
              · let rp : Fin q := ⟨r₀.1 - 1, by omega⟩
                have hnot : rp ∉ Finset.univ.filter (fun r : Fin q => s.1 < pref (r.1 + 1)) := fun hm => by
                  have hle : r₀.1 ≤ rp.1 := Finset.min'_le _ rp hm
                  dsimp [rp] at hle; omega
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                simpa [rp, show r₀.1 - 1 + 1 = r₀.1 by omega] using hnot
            refine ⟨fun s => (hex_r s).choose, fun r => ?_⟩
            have hfilt : Finset.univ.filter (fun s : Fin χ => (hex_r s).choose = r) =
                Finset.univ.filter (fun s : Fin χ => pref r.1 ≤ s.1 ∧ s.1 < pref (r.1 + 1)) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hspec := (hex_r s).choose_spec
              constructor
              · rintro rfl; exact hspec
              · intro hs; by_contra hne
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                · have := hpm ((hex_r s).choose.1 + 1) r.1 (by omega); omega
                · have := hpm (r.1 + 1) (hex_r s).choose.1 (by omega); omega
            rw [hfilt]
            have hle_χ : pref (r.1 + 1) ≤ χ := by rw [← hpq]; exact hpm _ _ (by omega)
            have hbij : (Finset.univ.filter (fun s : Fin χ => pref r.1 ≤ s.1 ∧ s.1 < pref (r.1 + 1))).card =
                (Finset.Ico (pref r.1) (pref (r.1 + 1))).card :=
              Finset.card_bij (fun s _ => s.1)
                (fun s hs => Finset.mem_Ico.mpr (Finset.mem_filter.mp hs).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun n hn => by rw [Finset.mem_Ico] at hn; exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)
            rw [hbij, Nat.card_Ico, hps]; omega
          obtain ⟨f₀, hf₀⟩ := hex_f0
          have hcard_p : χ.factorial = (Finset.univ : Finset (Equiv.Perm (Fin χ))).card := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          rw [hcard_p, Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin χ) => fun s => f₀ (τ s))
            (t := (Finset.univ : Finset (Fin χ → Fin q)).filter (fun f => ∀ r : Fin q, (Finset.univ.filter fun s => f s = r).card = cvec r))
            (fun τ _ => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              intro r
              rw [← hf₀ r]
              exact Finset.card_bij (fun s _ => τ s)
                (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs)
                (fun _ _ _ _ h => τ.injective h)
                (fun s hs => ⟨τ.symm s, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; simpa using hs, by simp⟩))]
          have hfib : ∀ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter
              (fun f => ∀ r : Fin q, (Finset.univ.filter fun s => f s = r).card = cvec r),
              ((Finset.univ : Finset (Equiv.Perm (Fin χ))).filter (fun τ => (fun s => f₀ (τ s)) = f)).card =
                ∏ r : Fin q, (cvec r).factorial := by
            intro f hf
            have hfc := (Finset.mem_filter.mp hf).2
            have hbf : ∀ r : Fin q, {s : Fin χ // f s = r} ≃ {s : Fin χ // f₀ s = r} := fun r =>
              Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hfc r, hf₀ r])
            let τ₀ : Equiv.Perm (Fin χ) :=
              { toFun := fun s => (hbf (f s) ⟨s, rfl⟩).1
                invFun := fun s => ((hbf (f₀ s)).symm ⟨s, rfl⟩).1
                left_inv := fun s => fiber_equiv_left_inv f f₀ hbf s
                right_inv := fun s => fiber_equiv_right_inv f f₀ hbf s }
            have hτ₀ : (fun s => f₀ (τ₀ s)) = f := funext fun s => (hbf (f s) ⟨s, rfl⟩).2
            have hcp : (∏ r : Fin q, (cvec r).factorial) = Fintype.card (∀ r : Fin q, Equiv.Perm {s : Fin χ // f₀ s = r}) := by
              rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun r _ => by rw [Fintype.card_perm, Fintype.card_subtype, hf₀ r]
            rw [hcp, ← Finset.card_univ]
            refine (Finset.card_bij
              (fun (g : ∀ r : Fin q, Equiv.Perm {s : Fin χ // f₀ s = r}) _ =>
                ({ toFun := fun s => (g (f₀ (τ₀ s)) ⟨τ₀ s, rfl⟩).1
                   invFun := fun s => τ₀.symm ((g (f₀ s)).symm ⟨s, rfl⟩).1
                   left_inv := fun s => by
                     dsimp only
                     rw [fiber_equiv_left_inv f₀ f₀ g (τ₀ s), τ₀.symm_apply_apply]
                   right_inv := fun s => by
                     dsimp only
                     have hrew : ∀ (y : Fin χ), y = ((g (f₀ s)).symm ⟨s, rfl⟩).1 →
                         (g (f₀ y) ⟨y, rfl⟩).1 = s := by
                       intro y hy; rw [hy]; exact fiber_equiv_right_inv f₀ f₀ g s
                     exact hrew _ (τ₀.apply_symm_apply _) } : Equiv.Perm (Fin χ))) ?_ ?_ ?_).symm
            · intro g _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, funext fun s => ?_⟩
              exact ((g (f₀ (τ₀ s)) ⟨τ₀ s, rfl⟩).2).trans (congrFun hτ₀ s)
            · intro g₁ _ g₂ _ hEq; ext r ⟨s, hs⟩
              have h1 : (g₁ (f₀ s) ⟨s, rfl⟩).1 = (g₂ (f₀ s) ⟨s, rfl⟩).1 := by
                have h0 := congrArg (fun τ : Equiv.Perm (Fin χ) => τ (τ₀.symm s)) hEq
                dsimp at h0
                have hrew : ∀ (x : Fin χ) (hx : x = s),
                    (g₁ (f₀ x) ⟨x, rfl⟩).1 = (g₂ (f₀ x) ⟨x, rfl⟩).1 →
                    (g₁ (f₀ s) ⟨s, rfl⟩).1 = (g₂ (f₀ s) ⟨s, rfl⟩).1 := by
                  intro x hx h; subst hx; exact h
                exact hrew (τ₀ (τ₀.symm s)) (τ₀.apply_symm_apply s) h0
              subst hs; exact congrArg Fin.val h1
            · intro τ hτ
              have hτf : (fun s => f₀ (τ s)) = f := (Finset.mem_filter.mp hτ).2
              have hp1 : ∀ s : Fin χ, f₀ (τ (τ₀.symm s)) = f₀ s := fun s => by
                rw [congrFun hτf, ← congrFun hτ₀, τ₀.apply_symm_apply]
              have hp2 : ∀ s : Fin χ, f₀ (τ₀ (τ.symm s)) = f₀ s := fun s => by
                rw [congrFun hτ₀, ← congrFun hτf, τ.apply_symm_apply]
              refine ⟨fun r => { toFun := fun x => ⟨τ (τ₀.symm x.1), (hp1 x.1).trans x.2⟩
                                 invFun := fun x => ⟨τ₀ (τ.symm x.1), (hp2 x.1).trans x.2⟩
                                 left_inv := fun x => Subtype.ext (by simp)
                                 right_inv := fun x => Subtype.ext (by simp) }, Finset.mem_univ _, ?_⟩
              ext s; simp
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
        rw [← Nat.cast_prod]; exact_mod_cast hnat
      have hχf_ne : (χ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero χ)
      have hprod_ne : (∏ r : Fin q, ((cvec r).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hcoef : ((χ.factorial : ℂ)⁻¹) *
          ((((Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective).filter (fun f => prof f = cvec)).card : ℂ) =
          ∏ r : Fin q, ((cvec r).factorial : ℂ)⁻¹ := by
        rw [Finset.prod_inv_distrib]
        apply mul_left_cancel₀ (mul_ne_zero hχf_ne hprod_ne)
        calc (χ.factorial : ℂ) * (∏ r : Fin q, ((cvec r).factorial : ℂ)) * (((χ.factorial : ℂ)⁻¹) * _)
            = _ * (∏ r : Fin q, ((cvec r).factorial : ℂ)) := by field_simp [hχf_ne]
          _ = (χ.factorial : ℂ) := hcard_mult
          _ = (χ.factorial : ℂ) * (∏ r : Fin q, ((cvec r).factorial : ℂ)) * (∏ r : Fin q, ((cvec r).factorial : ℂ))⁻¹ := by
              field_simp [hprod_ne]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← mul_assoc, hcoef, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun r _ => mul_comm _ _
    rw [hRHS_rew]
    -- Finally swap the outer sums: ∑_{α ∈ posComp q i} ∑_{cvec : 1 ≤ cvec r ≤ α r} = ∑_{χ ∈ Icc q i} ∑_{cvec ∈ posComp q χ} ∑_{α ≥ cvec}!
    have hswap_outer :
        (∑ α ∈ posComp q i, ∑ cvec ∈ Fintype.piFinset (fun r : Fin q => Finset.Icc 1 (α r)),
          (∏ r : Fin q, ((invGammaCoeff k (α r) : ℂ) * ((cvec r).factorial : ℂ)⁻¹)) *
          ∑ β ∈ Fintype.piFinset (fun r : Fin q => posComp (cvec r) (α r)),
            ∏ r : Fin q, ∏ t : Fin (cvec r), tildeL B (β r t)) =
        ∑ χ ∈ Finset.Icc q i, ∑ cvec ∈ posComp q χ,
          ∑ α ∈ (posComp q i).filter (fun α => ∀ r : Fin q, cvec r ≤ α r),
            (∏ r : Fin q, ((invGammaCoeff k (α r) : ℂ) * ((cvec r).factorial : ℂ)⁻¹)) *
            ∑ β ∈ Fintype.piFinset (fun r : Fin q => posComp (cvec r) (α r)),
              ∏ r : Fin q, ∏ t : Fin (cvec r), tildeL B (β r t) := by
      -- Both sides sum the same function g(α, cvec) over {(α, cvec) | α ∈ posComp q i ∧ ∀ r, 1 ≤ cvec r ∧ cvec r ≤ α r}!
      let G : (Fin q → ℕ) → (Fin q → ℕ) → ℂ := fun α cvec =>
        (∏ r : Fin q, ((invGammaCoeff k (α r) : ℂ) * ((cvec r).factorial : ℂ)⁻¹)) *
        ∑ β ∈ Fintype.piFinset (fun r : Fin q => posComp (cvec r) (α r)),
          ∏ r : Fin q, ∏ t : Fin (cvec r), tildeL B (β r t)
      have hL : (∑ α ∈ posComp q i, ∑ cvec ∈ Fintype.piFinset (fun r : Fin q => Finset.Icc 1 (α r)), G α cvec) =
          ∑ p ∈ (posComp q i).sigma (fun α => Fintype.piFinset (fun r : Fin q => Finset.Icc 1 (α r))), G p.1 p.2 := by
        rw [Finset.sum_sigma]
      have hR : (∑ χ ∈ Finset.Icc q i, ∑ cvec ∈ posComp q χ,
          ∑ α ∈ (posComp q i).filter (fun α => ∀ r : Fin q, cvec r ≤ α r), G α cvec) =
          ∑ p ∈ ((Finset.Icc q i).sigma (fun χ => posComp q χ)).sigma
            (fun u => (posComp q i).filter (fun α => ∀ r : Fin q, u.2 r ≤ α r)), G p.2 p.1.2 := by
        rw [Finset.sum_sigma, Finset.sum_sigma]
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ => ⟨⟨∑ r : Fin q, p.2 r, p.2⟩, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨α, cvec⟩ hp
        rw [Finset.mem_sigma, Fintype.mem_piFinset] at hp
        have hα_pc := mem_posComp.mp hp.1
        rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_Icc, mem_posComp, Finset.mem_filter]
        refine ⟨⟨⟨?_, ?_⟩, fun r => (Finset.mem_Icc.mp (hp.2 r)).1, rfl⟩, hp.1, fun r => (Finset.mem_Icc.mp (hp.2 r)).2⟩
        · calc q = ∑ _r : Fin q, 1 := by simp
            _ ≤ ∑ r : Fin q, cvec r := Finset.sum_le_sum fun r _ => (Finset.mem_Icc.mp (hp.2 r)).1
        · calc ∑ r : Fin q, cvec r ≤ ∑ r : Fin q, α r := Finset.sum_le_sum fun r _ => (Finset.mem_Icc.mp (hp.2 r)).2
            _ = i := hα_pc.2
      · intro ⟨α₁, c₁⟩ _ ⟨α₂, c₂⟩ _ hEq
        have h1 : α₁ = α₂ := congrArg Sigma.snd hEq
        have h2 : c₁ = c₂ := by
          have := congrArg (fun x => x.1.2) hEq; simpa using this
        subst h1; subst h2; rfl
      · intro ⟨⟨χ, cvec⟩, α⟩ hp
        rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_Icc, mem_posComp, Finset.mem_filter] at hp
        refine ⟨⟨α, cvec⟩, Finset.mem_sigma.mpr ⟨hp.2.1, Fintype.mem_piFinset.mpr fun r =>
          Finset.mem_Icc.mpr ⟨hp.1.2.1 r, hp.2.2 r⟩⟩, ?_⟩
        dsimp; rw [hp.1.2.2]
      · intro _ _; rfl
    exact hswap_outer
  -- Now plug hq_exp into the outer sum ∑_{q=1}^i ((-1)^{q-1} / q) * ... and swap ∑_q and ∑_χ!
  rw [Finset.sum_congr rfl fun q hq => by rw [hq_exp q hq]]
  have hswap_qχ :
      (∑ q ∈ Finset.Icc 1 i, ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) *
        ∑ χ ∈ Finset.Icc q i, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ i,
            (∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
              ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
            ∏ s : Fin χ, tildeL B (j s)) =
      ∑ χ ∈ Finset.Icc 1 i, ((χ.factorial : ℂ)⁻¹) *
        ∑ j ∈ posComp χ i,
          (∑ q ∈ Finset.Icc 1 χ, ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) *
            ∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
              ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
          ∏ s : Fin χ, tildeL B (j s) := by
    -- Swap q ∈ Icc 1 i and χ ∈ Icc q i to χ ∈ Icc 1 i and q ∈ Icc 1 χ!
    have h1 : ∀ q ∈ Finset.Icc 1 i,
        ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) *
        (∑ χ ∈ Finset.Icc q i, ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ i,
            (∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
              ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
            ∏ s : Fin χ, tildeL B (j s)) =
        ∑ χ ∈ Finset.Icc 1 i, if q ≤ χ then
          ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) * ((χ.factorial : ℂ)⁻¹) *
          ∑ j ∈ posComp χ i,
            (∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
              ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
            ∏ s : Fin χ, tildeL B (j s)
        else 0 := fun q hq => by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 i).filter (fun χ => q ≤ χ) = Finset.Icc q i := by
        ext χ; simp only [Finset.mem_filter, Finset.mem_Icc]
        rw [Finset.mem_Icc] at hq; omega
      rw [hfilt]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [Finset.mem_Icc] at hχ
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 i).filter (fun q => q ≤ χ) = Finset.Icc 1 χ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    have hpull : (∑ q ∈ Finset.Icc 1 χ, ((-1 : ℂ) ^ (q - 1) / (q : ℂ)) * ((χ.factorial : ℂ)⁻¹) *
        ∑ j ∈ posComp χ i,
          (∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
            ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
          ∏ s : Fin χ, tildeL B (j s)) =
        ((χ.factorial : ℂ)⁻¹) *
        ∑ q ∈ Finset.Icc 1 χ, ∑ j ∈ posComp χ i,
          (((-1 : ℂ) ^ (q - 1) / (q : ℂ)) *
            ∑ f ∈ (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective,
              ∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) *
          ∏ s : Fin χ, tildeL B (j s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [hswap_qχ]
  -- Finally identify the inner q-sum over surjective f : Fin χ → Fin q with (kappaCumulant k χ j : ℂ)!
  -- Because each unordered Finpartition π of Fin χ with q = π.parts.card has EXACTLY q! surjective maps f,
  -- and ((-1)^{q-1} / q) * q! = (-1)^{q-1} * (q - 1)! = (-1)^{|π|-1} * (|π|-1)!!
  refine Finset.sum_congr rfl fun χ hχ => ?_
  rw [Finset.mem_Icc] at hχ
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold kappaCumulant
  push_cast
  -- Group Finpartition (Fin χ) by q = π.parts.card ∈ Finset.Icc 1 χ!
  have hmaps_q : ∀ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin χ)))),
      π.parts.card ∈ Finset.Icc 1 χ := fun π _ => by
    rw [Finset.mem_Icc]
    have h1 : 1 ≤ π.parts.card := Finset.card_pos.mpr ⟨π.part ⟨0, hχ.1⟩, π.part_mem.mpr (Finset.mem_univ _)⟩
    have h2 : π.parts.card ≤ χ := by
      calc π.parts.card = ∑ _U ∈ π.parts, 1 := by simp
        _ ≤ ∑ U ∈ π.parts, U.card := Finset.sum_le_sum fun U hU =>
            Finset.card_pos.mpr (finpart_nonempty π hU)
        _ = χ := by
            have huniv : (Finset.univ : Finset (Fin χ)) = π.parts.biUnion id := by
              ext s; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
              exact ⟨π.part s, π.part_mem.mpr (Finset.mem_univ s), π.mem_part (Finset.mem_univ s)⟩
            have := congrArg Finset.card huniv
            rw [Finset.card_univ, Fintype.card_fin,
              Finset.card_biUnion (fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne)] at this
            exact this.symm
    exact ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_q]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_Icc] at hq
  -- Each π with |π| = q has q! surjective maps f : Fin χ → Fin q with kernel partition π!
  let surjF := (Finset.univ : Finset (Fin χ → Fin q)).filter Function.Surjective
  let kerPart : ∀ f ∈ surjF, Finpartition (Finset.univ : Finset (Fin χ)) := fun f hf =>
    { parts := Finset.univ.image fun r : Fin q => Finset.univ.filter fun s => f s = r
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B' hB' hne
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hB'
        have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
        change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
        exact hrne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      sup_parts := by
        ext s; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨_, ⟨f s, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      bot_notMem := by
        intro h; obtain ⟨r, _, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hf).2 r
        have hmem : s ∈ Finset.univ.filter (fun x => f x = r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        rw [hEq] at hmem; exact Finset.notMem_empty s hmem }
  let kerMap : (Fin χ → Fin q) → Finpartition (Finset.univ : Finset (Fin χ)) := fun f =>
    if hf : f ∈ surjF then kerPart f hf else Finpartition.indiscrete (by simp [Fin.pos_iff_nonempty.mp hχ.1])
  have hmaps_k : ∀ f ∈ surjF, kerMap f ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin χ)) => π.parts.card = q) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kerMap, hf, ↓reduceDIte, kerPart]
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ hEq
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hf).2 r₁
      have hmem : s ∈ Finset.univ.filter (fun x => f x = r₂) := by
        dsimp only at hEq; rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      exact hs.symm.trans (Finset.mem_filter.mp hmem).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hπc : π.parts.card = q := (Finset.mem_filter.mp hπ).2
  have hterm : ∀ f ∈ surjF.filter (fun f => kerMap f = π),
      (∏ r : Fin q, (invGammaCoeff k (∑ s ∈ Finset.univ.filter (fun s => f s = r), j s) : ℂ)) =
      ∏ U ∈ π.parts, (invGammaCoeff k (∑ s ∈ U, j s) : ℂ) := fun f hf => by
    have hfs : f ∈ surjF := (Finset.mem_filter.mp hf).1
    have hfeq : kerPart f hfs = π := by have := (Finset.mem_filter.mp hf).2; simpa [kerMap, hfs] using this
    have hparts_eq : π.parts = Finset.univ.image (fun r : Fin q => Finset.univ.filter fun s => f s = r) :=
      congrArg Finpartition.parts hfeq.symm
    have hinj : Function.Injective (fun r : Fin q => Finset.univ.filter fun s => f s = r) := fun r₁ r₂ hEq => by
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hfs).2 r₁
      have hmem : s ∈ Finset.univ.filter (fun x => f x = r₂) := by
        dsimp only at hEq; rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      exact hs.symm.trans (Finset.mem_filter.mp hmem).2
    rw [hparts_eq, Finset.prod_image (fun _ _ _ _ h => hinj h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  -- Fiber size = q! (bijects with Fin q ≃ π.parts), and ((-1)^{q-1} / q) * q! = (-1)^{q-1} * (q-1)!!
  have hcard_q : (surjF.filter (fun f => kerMap f = π)).card = q.factorial := by
    have hfe : q.factorial = Fintype.card (Fin q ≃ π.parts) := by
      have h1 : Fintype.card (Fin q ≃ π.parts) = Fintype.card (Equiv.Perm (Fin q)) :=
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin q)) (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hπc])))
      rw [h1, Fintype.card_perm, Fintype.card_fin]
    rw [hfe, ← Finset.card_univ]
    refine (Finset.card_bij (fun (e : Fin q ≃ π.parts) _ => fun s : Fin χ => e.symm ⟨π.part s, π.part_mem.mpr (Finset.mem_univ s)⟩)
      ?_ ?_ ?_).symm
    · intro e _
      have hsurj : Function.Surjective (fun s : Fin χ => e.symm ⟨π.part s, π.part_mem.mpr (Finset.mem_univ s)⟩) := fun r => by
        obtain ⟨s, hs⟩ := finpart_nonempty π (e r).2
        refine ⟨s, ?_⟩
        have hps : π.part s = (e r).1 := (Finpartition.part_eq_iff_mem π (e r).2).mpr hs
        dsimp only
        rw [show (⟨π.part s, π.part_mem.mpr (Finset.mem_univ s)⟩ : π.parts) = e r from Subtype.ext hps]; simp
      have hmem_s : (fun s : Fin χ => e.symm ⟨π.part s, π.part_mem.mpr (Finset.mem_univ s)⟩) ∈ surjF :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurj⟩
      rw [Finset.mem_filter]; refine ⟨hmem_s, ?_⟩
      simp only [kerMap, hmem_s, ↓reduceDIte]
      ext U; dsimp [kerPart]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        have hfilt : Finset.univ.filter (fun s : Fin χ => e.symm ⟨π.part s, π.part_mem.mpr (Finset.mem_univ s)⟩ = r) = (e r).1 := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_eq, Subtype.ext_iff]
          exact ⟨fun h => h ▸ π.mem_part (Finset.mem_univ s),
            fun h => (Finpartition.part_eq_iff_mem π (e r).2).mpr h⟩
        rw [hfilt]; exact (e r).2
      · intro hU
        refine ⟨e.symm ⟨U, hU⟩, ?_⟩
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
        exact ⟨fun h => h ▸ π.mem_part (Finset.mem_univ s),
          fun h => (Finpartition.part_eq_iff_mem π hU).mpr h⟩
    · intro e₁ _ e₂ _ hEq; apply Equiv.ext; intro r
      obtain ⟨s, hs⟩ := finpart_nonempty π (e₁ r).2
      have hps : π.part s = (e₁ r).1 := (Finpartition.part_eq_iff_mem π (e₁ r).2).mpr hs
      have h1 := congrFun hEq s
      have h2 : e₁.symm ⟨π.part s, π.part_mem.mpr (Finset.mem_univ s)⟩ = r := by
        rw [show (⟨π.part s, π.part_mem.mpr (Finset.mem_univ s)⟩ : π.parts) = e₁ r from Subtype.ext hps]; simp
      rw [h2] at h1
      exact (Subtype.ext hps).symm.trans (e₂.symm_apply_eq.mp h1.symm)
    · intro f hf
      have hfs : f ∈ surjF := (Finset.mem_filter.mp hf).1
      have hfeq : kerPart f hfs = π := by have := (Finset.mem_filter.mp hf).2; simpa [kerMap, hfs] using this
      let toU : Fin q → π.parts := fun r =>
        ⟨Finset.univ.filter (fun s => f s = r), hfeq ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
      have hinj : Function.Injective toU := fun r₁ r₂ hEq => by
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hfs).2 r₁
        have hEq' : Finset.univ.filter (fun s => f s = r₁) = Finset.univ.filter (fun s => f s = r₂) :=
          congrArg Subtype.val hEq
        have hm : s ∈ Finset.univ.filter (fun x => f x = r₂) := by
          rw [← hEq']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        exact hs.symm.trans (Finset.mem_filter.mp hm).2
      let e : Fin q ≃ π.parts := Equiv.ofBijective toU
        ((Fintype.bijective_iff_injective_and_card toU).mpr ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hπc]⟩)
      refine ⟨e, Finset.mem_univ _, funext fun s => ?_⟩
      apply e.symm_apply_eq.mpr; ext x; dsimp [e, toU]
      rw [(Finpartition.part_eq_iff_mem π (toU (f s)).2).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
  rw [hcard_q, hπc]
  have hfac : q.factorial = q * (q - 1).factorial := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ]
    congr 1; omega
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac, Nat.cast_mul]; field_simp [hq_ne]

/-- Faulhaber polynomiality: for every `m : ℕ`, there exists a polynomial `Q : Polynomial ℝ`
    of degree `≤ m + 1` such that `∀ j : ℕ, Q.eval (j : ℝ) = ∑ s ∈ Finset.range j, (2 * (s : ℝ) + 1) ^ m`. -/
lemma exists_faulhaber_odd_poly (m : ℕ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ m + 1 ∧
      ∀ j : ℕ, Q.eval (j : ℝ) = ∑ s ∈ Finset.range j, (2 * (s : ℝ) + 1) ^ m := by
  -- Strong induction on m via telescoping ∑_{s < j} ((2s + 3)^{m+1} - (2s + 1)^{m+1}) = (2j + 1)^{m+1} - 1!
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    -- Expand (2s + 3)^{m+1} - (2s + 1)^{m+1} = ∑_{r=0}^m C(m+1, r) * 2^{m+1-r} * (2s + 1)^r!
    have htele : ∀ j : ℕ,
        ((2 * (j : ℝ) + 1) ^ (m + 1) - 1) =
        ∑ r ∈ Finset.range (m + 1),
          (((m + 1).choose r : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - r) *
          ∑ s ∈ Finset.range j, (2 * (s : ℝ) + 1) ^ r := by
      intro j
      have h1 : (2 * (j : ℝ) + 1) ^ (m + 1) - 1 =
          ∑ s ∈ Finset.range j, ((2 * ((s + 1 : ℕ) : ℝ) + 1) ^ (m + 1) - (2 * (s : ℝ) + 1) ^ (m + 1)) := by
        induction j with
        | zero => simp
        | succ t iht => rw [Finset.sum_range_succ, ← iht]; ring
      rw [h1]
      have hbin : ∀ s : ℕ,
          (2 * ((s + 1 : ℕ) : ℝ) + 1) ^ (m + 1) - (2 * (s : ℝ) + 1) ^ (m + 1) =
          ∑ r ∈ Finset.range (m + 1), (((m + 1).choose r : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - r) * (2 * (s : ℝ) + 1) ^ r := by
        intro s
        have heq : 2 * ((s + 1 : ℕ) : ℝ) + 1 = (2 * (s : ℝ) + 1) + 2 := by push_cast; ring
        rw [heq, add_pow, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hbin]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    -- Isolate the top term r = m (coefficient (m + 1) * 2 ≠ 0) and apply IH to r < m!
    have hchoice : ∀ r ∈ Finset.range m, ∃ Qr : Polynomial ℝ, Qr.natDegree ≤ r + 1 ∧
        ∀ j : ℕ, Qr.eval (j : ℝ) = ∑ s ∈ Finset.range j, (2 * (s : ℝ) + 1) ^ r :=
      fun r hr => ih r (Finset.mem_range.mp hr)
    let Qsub : ℕ → Polynomial ℝ := fun r =>
      if hr : r ∈ Finset.range m then (hchoice r hr).choose else 0
    have hQsub_deg : ∀ r ∈ Finset.range m, (Qsub r).natDegree ≤ r + 1 := fun r hr => by
      dsimp [Qsub]; simp only [hr, ↓reduceDIte]; exact (hchoice r hr).choose_spec.1
    have hQsub_ev : ∀ r ∈ Finset.range m, ∀ j : ℕ,
        (Qsub r).eval (j : ℝ) = ∑ s ∈ Finset.range j, (2 * (s : ℝ) + 1) ^ r := fun r hr j => by
      dsimp [Qsub]; simp only [hr, ↓reduceDIte]; exact (hchoice r hr).choose_spec.2 j
    let leadP : Polynomial ℝ := (Polynomial.C (2 : ℝ) * Polynomial.X + 1) ^ (m + 1) - 1
    let remP : Polynomial ℝ := ∑ r ∈ Finset.range m,
      Polynomial.C ((((m + 1).choose r : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - r)) * Qsub r
    let Q : Polynomial ℝ := Polynomial.C (((2 * (m + 1 : ℕ) : ℝ)⁻¹)) * (leadP - remP)
    refine ⟨Q, ?_, ?_⟩
    · have hlead_deg : leadP.natDegree ≤ m + 1 := by
        dsimp [leadP]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_pow_le).trans ?_
        have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X + 1).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        nlinarith
      have hrem_deg : remP.natDegree ≤ m + 1 := by
        dsimp [remP]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r hr => ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        have := hQsub_deg r hr
        rw [Finset.mem_range] at hr; omega
      dsimp [Q]
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le hlead_deg hrem_deg))
    · intro j
      have h1 := htele j
      rw [Finset.sum_range_succ] at h1
      have htop : (((m + 1).choose m : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - m) = 2 * ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]; ring
      rw [htop] at h1
      have hQev : Q.eval (j : ℝ) = ((2 * ((m + 1 : ℕ) : ℝ))⁻¹) *
          (((2 * (j : ℝ) + 1) ^ (m + 1) - 1) -
            ∑ r ∈ Finset.range m, (((m + 1).choose r : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - r) *
              ∑ s ∈ Finset.range j, (2 * (s : ℝ) + 1) ^ r) := by
        dsimp [Q, leadP, remP]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        congr 2
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hQsub_ev r hr j]
      rw [hQev, h1, add_sub_cancel_left]
      have hne : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp [hne]

/-- Boolean mixed difference of a polynomial of degree `< |T|` vanishes identically (`paper.tex` line 719):
    for any `Q : Polynomial ℝ` with `Q.natDegree < T.card` and any weights `j : Fin χ → ℕ`,
    `∑_{U ⊆ T} (-1)^{|T| - |U|} Q(∑_{q ∈ U} j q) = 0`. -/
lemma boolean_diff_poly_eq_zero {χ : ℕ} (T : Finset (Fin χ)) (j : Fin χ → ℕ)
    (Q : Polynomial ℝ) (hdeg : Q.natDegree < T.card) :
    ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * Q.eval ((∑ q ∈ U, j q : ℕ) : ℝ) = 0 := by
  -- Prove for monomials X^d (d < T.card) by expanding (∑_{q ∈ U} j q)^d = ∑_{f : Fin d → U} ∏_r j (f r),
  -- swapping sums: each tuple f : Fin d → T uses at most d < |T| indices, so misses some q₀ ∈ T,
  -- and ∑_{U ⊇ im(f), U ⊆ T} (-1)^{|T| - |U|} = (1 - 1)^{|T \ im(f)|} = 0!
  have hmono : ∀ d : ℕ, d < T.card →
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * ((∑ q ∈ U, j q : ℕ) : ℝ) ^ d = 0 := by
    intro d hd
    have hpow : ∀ U : Finset (Fin χ), ((∑ q ∈ U, j q : ℕ) : ℝ) ^ d =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin d => U), ∏ r : Fin d, (j (f r) : ℝ) := fun U => by
      rw [Nat.cast_sum, Finset.sum_pow']
    have hrew : ∀ U ∈ T.powerset,
        (-1 : ℝ) ^ (T.card - U.card) * ((∑ q ∈ U, j q : ℕ) : ℝ) ^ d =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin d => T),
          if (∀ r : Fin d, f r ∈ U) then (-1 : ℝ) ^ (T.card - U.card) * ∏ r : Fin d, (j (f r) : ℝ) else 0 := by
      intro U hU
      rw [hpow U, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Fintype.piFinset (fun _ : Fin d => T)).filter (fun f => ∀ r : Fin d, f r ∈ U) =
          Fintype.piFinset (fun _ : Fin d => U) := by
        ext f; simp only [Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun h r => h.2 r, fun h => ⟨fun r => Finset.mem_powerset.mp hU (h r), h⟩⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_eq_zero fun f hf => ?_
    let img : Finset (Fin χ) := Finset.univ.image f
    have himg_sub : img ⊆ T := by
      intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Fintype.mem_piFinset.mp hf r
    have himg_card : img.card < T.card := by
      calc img.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := by simp
        _ < T.card := hd
    have hdiff_ne : (T \ img).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset himg_sub]; omega)
    have hsum_alt : (∑ U ∈ T.powerset, if (∀ r : Fin d, f r ∈ U) then (-1 : ℝ) ^ (T.card - U.card) else 0) = 0 := by
      rw [← Finset.sum_filter]
      -- Biject {U ⊆ T | img ⊆ U} with (T \ img).powerset via V ↦ img ∪ V!
      have hbij : (∑ U ∈ T.powerset.filter (fun U => ∀ r : Fin d, f r ∈ U), (-1 : ℝ) ^ (T.card - U.card)) =
          ∑ V ∈ (T \ img).powerset, (-1 : ℝ) ^ ((T \ img).card - V.card) := by
        refine (Finset.sum_bij (fun V _ => img ∪ V) ?_ ?_ ?_ ?_).symm
        · intro V hV
          rw [Finset.mem_filter, Finset.mem_powerset]
          have hVs := Finset.mem_powerset.mp hV
          refine ⟨Finset.union_subset himg_sub (hVs.trans Finset.sdiff_subset),
            fun r => Finset.mem_union_left V (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)⟩
        · intro V₁ hV₁ V₂ hV₂ hEq
          have hd1 : Disjoint img V₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV₁)
          have hd2 : Disjoint img V₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV₂)
          have := congrArg (fun s => s \ img) hEq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powerset] at hU
          have himgU : img ⊆ U := fun x hx => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hU.2 r
          refine ⟨U \ img, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hU.1 Subset.rfl),
            Finset.union_sdiff_of_subset himgU⟩
        · intro V hV
          have hVs := Finset.mem_powerset.mp hV
          have hdisj : Disjoint img V := Finset.disjoint_sdiff.mono_right hVs
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset himg_sub]
          have hVle : V.card ≤ T.card - img.card := by
            have := Finset.card_le_card hVs; rwa [Finset.card_sdiff_of_subset himg_sub] at this
          congr 1; omega
      rw [hbij]
      -- Standard alternating powerset sum ∑_{V ⊆ S} (-1)^{|S| - |V|} = (1 + (-1))^{|S|} = 0 for S nonempty!
      have halt : ∀ S : Finset (Fin χ), S.Nonempty → ∑ V ∈ S.powerset, (-1 : ℝ) ^ (S.card - V.card) = 0 := by
        intro S hS
        have h1 : ∑ V ∈ S.powerset, (-1 : ℝ) ^ (S.card - V.card) =
            ∑ V ∈ S.powerset, (∏ _x ∈ V, (1 : ℝ)) * (∏ _x ∈ S \ V, (-1 : ℝ)) := by
          refine Finset.sum_congr rfl fun V hV => ?_
          rw [Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hV)]
        rw [h1, ← Finset.prod_add]
        obtain ⟨x, hx⟩ := hS
        exact Finset.prod_eq_zero hx (by norm_num)
      exact halt (T \ img) hdiff_ne
    have hpull : (∑ U ∈ T.powerset, if (∀ r : Fin d, f r ∈ U) then (-1 : ℝ) ^ (T.card - U.card) * ∏ r : Fin d, (j (f r) : ℝ) else 0) =
        (∑ U ∈ T.powerset, if (∀ r : Fin d, f r ∈ U) then (-1 : ℝ) ^ (T.card - U.card) else 0) * ∏ r : Fin d, (j (f r) : ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    rw [hpull, hsum_alt, zero_mul]
  -- Expand Q = ∑_{d ≤ natDegree Q} coeff d * X^d!
  have hQ_eval : ∀ x : ℝ, Q.eval x = ∑ d ∈ Finset.range (Q.natDegree + 1), Q.coeff d * x ^ d := fun x => by
    rw [Polynomial.eval_eq_sum_range]
  simp_rw [hQ_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [Finset.mem_range] at hd
  have hpull : (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * (Q.coeff d * ((∑ q ∈ U, j q : ℕ) : ℝ) ^ d)) =
      Q.coeff d * ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * ((∑ q ∈ U, j q : ℕ) : ℝ) ^ d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => by ring
  rw [hpull, hmono d (by omega), mul_zero]

/-- **Connected Hypergraph Spanning Rank Bound (`paper.tex` line 730)**:
    if `H` is a collection of hyperedges on `Fin χ` (`χ ≥ 1`) with `∀ T ∈ H, 2 ≤ T.card` such that
    the hypergraph `(Fin χ, H)` is connected (any two vertices are joined by a chain of hyperedges in `H`),
    then `∑ T ∈ H, (T.card - 1) ≥ χ - 1`. -/
lemma connected_hypergraph_rank_bound {χ : ℕ} (hχ : 1 ≤ χ)
    (H : Finset (Finset (Fin χ)))
    (hconn : ∀ a b : Fin χ, Relation.ReflTransGen (fun x y => ∃ T ∈ H, x ∈ T ∧ y ∈ T) a b) :
    χ - 1 ≤ ∑ T ∈ H, (T.card - 1) := by
  classical
  -- Induct on H (using Finset.induction_on) tracking the number of connected components comp(H) of (Fin χ, H):
  -- Base H = ∅: comp(∅) = χ, so χ ≤ comp(∅) + 0.
  -- Step insert T H': adding T merges the distinct components intersecting T into 1 component,
  -- reducing comp by at most |T| - 1! Thus comp(H) + ∑_{T ∈ H} (|T| - 1) ≥ χ!
  -- When connected, comp(H) = 1, giving ∑_{T ∈ H} (|T| - 1) ≥ χ - 1!
  let reach (E : Finset (Finset (Fin χ))) (a b : Fin χ) : Prop :=
    Relation.ReflTransGen (fun x y => ∃ T ∈ E, x ∈ T ∧ y ∈ T) a b
  have hreach_symm : ∀ E a b, reach E a b → reach E b a := fun E a b hab => by
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      obtain ⟨T, hT, hy, hz⟩ := hyz
      exact Relation.ReflTransGen.head ⟨T, hT, hz, hy⟩ ih
  let compOf (E : Finset (Finset (Fin χ))) (a : Fin χ) : Finset (Fin χ) :=
    Finset.univ.filter fun b => reach E a b
  let comps (E : Finset (Finset (Fin χ))) : Finset (Finset (Fin χ)) :=
    Finset.univ.image (compOf E)
  have hinv : ∀ E : Finset (Finset (Fin χ)), χ ≤ (comps E).card + ∑ T ∈ E, (T.card - 1) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, add_zero]
      have hsing : ∀ a : Fin χ, compOf ∅ a = {a} := fun a => by
        ext b; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hr
          induction hr with
          | refl => rfl
          | @tail y z _ hyz _ => obtain ⟨T, hT, _⟩ := hyz; exact (Finset.notMem_empty T hT).elim
        · rintro rfl; exact Relation.ReflTransGen.refl
      dsimp [comps]
      rw [Finset.card_image_of_injective _ (fun a b h => by rw [hsing, hsing] at h; exact Finset.singleton_injective h)]
      simp
    | @insert T E' hT ih =>
      rw [Finset.sum_insert hT]
      by_cases hTe : T = ∅
      · subst hTe
        have hcomp_eq : comps (insert ∅ E') = comps E' := by
          have hr_eq : ∀ a b, reach (insert ∅ E') a b ↔ reach E' a b := fun a b => by
            have hstep_eq : (fun x y => ∃ S ∈ insert (∅ : Finset (Fin χ)) E', x ∈ S ∧ y ∈ S) =
                (fun x y => ∃ S ∈ E', x ∈ S ∧ y ∈ S) := by
              ext x y; simp
            simp only [reach, hstep_eq]
          ext C; simp only [comps, compOf, hr_eq]
        rw [hcomp_eq]; omega
      · -- T is nonempty: pick t₀ ∈ T. Every C ∈ comps E' either misses T (hence still equals some C' ∈ comps (insert T E')
        -- wait: misses T means C ∈ comps (insert T E')? No, C might still be untouched, and all C intersecting T merge into compOf (insert T E') t₀!)
        -- Even simpler: map comps E' → comps (insert T E') by sending C ↦ compOf (insert T E') c (any c ∈ C)!
        -- Every fiber of this surjection either has size 1 (if C misses T) OR intersects T (at most |T| components of E' intersect T)!
        -- Hence |(comps E')| ≤ |(comps (insert T E'))| + (|T| - 1)!!
        -- OH!! CHECK THAT 5-LINE PROOF:
        -- Split comps E' = (comps E' touching T) ∪ (comps E' missing T).
        -- 1. Every C ∈ comps E' touching T maps to compOf (insert T E') t₀, and there are at most T.card such C (injection into T via picking an element of C ∩ T)!
        -- 2. Every C ∈ comps E' missing T is STILL a component of insert T E' (no edge of insert T E' enters/leaves C) AND ≠ compOf (insert T E') t₀!
        -- Wait: so comps (insert T E') contains BOTH compOf (insert T E') t₀ AND every C ∈ comps E' missing T!
        -- Therefore |(comps (insert T E'))| ≥ 1 + |(comps E' missing T)| = 1 + |(comps E')| - |(comps E' touching T)| ≥ 1 + |(comps E')| - |T|!!
        -- BOOM!! 10 LINES!!
        obtain ⟨t₀, ht₀⟩ := Finset.ne_empty_iff_nonempty.mp hTe
        let touch := (comps E').filter (fun C => (C ∩ T).Nonempty)
        let miss := (comps E').filter (fun C => ¬ (C ∩ T).Nonempty)
        have hpart : (comps E').card = touch.card + miss.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have htouch_le : touch.card ≤ T.card := by
          -- Map each C ∈ touch to (C ∩ T).choose ∈ T; injective because distinct components of E' are disjoint!
          have hinj : ∀ C₁ (hC₁ : C₁ ∈ touch) C₂ (hC₂ : C₂ ∈ touch),
              (Finset.mem_filter.mp hC₁).2.choose = (Finset.mem_filter.mp hC₂).2.choose → C₁ = C₂ := by
            intro C₁ hC₁ C₂ hC₂ hEq
            have h1 := (Finset.mem_filter.mp hC₁).2.choose_spec
            have h2 := (Finset.mem_filter.mp hC₂).2.choose_spec
            obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1
            obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1
            have hr1 : reach E' a₁ _ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
            have hr2 : reach E' a₂ _ := (Finset.mem_filter.mp (Finset.mem_inter.mp (hEq ▸ h2)).1).2
            have ha12 : reach E' a₁ a₂ := hr1.trans (hreach_symm E' a₂ _ hr2)
            ext x; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => (hreach_symm E' a₁ a₂ ha12).trans h, fun h => ha12.trans h⟩
          -- Use Finset.card_le_card_of_injOn on C ↦ if h : (C ∩ T).Nonempty then h.choose else t₀!
          refine Finset.card_le_card_of_injOn (fun C => if h : (C ∩ T).Nonempty then h.choose else t₀) ?_ ?_
          · intro C hC
            have hne : (C ∩ T).Nonempty := (Finset.mem_filter.mp hC).2
            simp only [hne, ↓reduceDIte]
            exact (Finset.mem_inter.mp hne.choose_spec).2
          · intro C₁ hC₁ C₂ hC₂ hEq
            have h1 : (C₁ ∩ T).Nonempty := (Finset.mem_filter.mp hC₁).2
            have h2 : (C₂ ∩ T).Nonempty := (Finset.mem_filter.mp hC₂).2
            simp only [h1, h2, ↓reduceDIte] at hEq
            exact hinj C₁ hC₁ C₂ hC₂ hEq
        -- Every C ∈ miss is ALSO in comps (insert T E') AND does not contain t₀ (hence ≠ compOf (insert T E') t₀)!
        have hmiss_sub : insert (compOf (insert T E') t₀) miss ⊆ comps (insert T E') := by
          intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hCm
          · exact Finset.mem_image.mpr ⟨t₀, Finset.mem_univ _, rfl⟩
          · obtain ⟨hCc, hdisj⟩ := Finset.mem_filter.mp hCm
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hCc
            have hnoT : ∀ x ∈ compOf E' a, x ∉ T := fun x hx hxT =>
              hdisj ⟨x, Finset.mem_inter.mpr ⟨hx, hxT⟩⟩
            have hsame : compOf (insert T E') a = compOf E' a := by
              ext b; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hr
                induction hr with
                | refl => exact Relation.ReflTransGen.refl
                | @tail y z _ hyz ihy =>
                  obtain ⟨S, hS, hyS, hzS⟩ := hyz
                  rcases Finset.mem_insert.mp hS with rfl | hSE'
                  · exfalso; exact hnoT y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ihy⟩) hyS
                  · exact ihy.tail ⟨S, hSE', hyS, hzS⟩
              · intro hr
                induction hr with
                | refl => exact Relation.ReflTransGen.refl
                | @tail y z _ hyz ihy =>
                  obtain ⟨S, hS, hyS, hzS⟩ := hyz
                  exact ihy.tail ⟨S, Finset.mem_insert_of_mem hS, hyS, hzS⟩
            rw [← hsame]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        have ht0_not_miss : compOf (insert T E') t₀ ∉ miss := by
          intro hm
          have hdisj := (Finset.mem_filter.mp hm).2
          exact hdisj ⟨t₀, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, ht₀⟩⟩
        have hcomp_lb : miss.card + 1 ≤ (comps (insert T E')).card := by
          have := Finset.card_le_card hmiss_sub
          rw [Finset.card_insert_of_notMem ht0_not_miss] at this
          exact this
        have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨t₀, ht₀⟩
        omega
  have h1 := hinv H
  -- When connected, comps H = {Finset.univ}, so (comps H).card = 1!
  have hcomp1 : (comps H).card = 1 := by
    have heq : comps H = {Finset.univ} := by
      ext C; simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        ext b; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hconn a b
      · rintro rfl
        refine ⟨⟨0, hχ⟩, ?_⟩
        ext b; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hconn ⟨0, hχ⟩ b
    rw [heq]; simp
  omega

/-- **Exact Connected-Hypergraph Expansion & `O_i(k^{1 - χ})` Scaling of `κ_χ(j_1, …, j_χ)` (`paper.tex` lines 714–730)**:
    for every `i ≥ 1`, there exists `C_kap > 0` depending only on `i` such that for every `k ≥ 4 * i`,
    `1 ≤ χ ≤ i`, and `j ∈ posComp χ i`,
    `|kappaCumulant k χ j| ≤ C_kap * (k : ℝ) ^ (1 - (χ : ℤ))`. -/
theorem abs_kappaCumulant_le (i : ℕ) (hi : 1 ≤ i) :
    ∃ C_kap : ℝ, 0 < C_kap ∧
      ∀ (k χ : ℕ) (j : Fin χ → ℕ),
        4 * i ≤ k → 1 ≤ χ → χ ≤ i → j ∈ posComp χ i →
        |kappaCumulant k χ j| ≤ C_kap * (k : ℝ) ^ (1 - (χ : ℤ)) := by
  classical
  -- Step 1: For any k ≥ 4 * i and 0 ≤ s ≤ i, 0 < invGammaCoeff k s ≤ 2^i and
  -- log (invGammaCoeff k s) = ∑' m : ℕ, k^{-(m+1)} * P_{m+1}(s) where P_m(s) = (1/m) ∑_{t < s} (2t + 1)^m!
  -- Actually even cleaner: truncate the Taylor series of -log(1 - (2t+1)/k) at order M = i!
  -- Wait: for any T ⊆ Fin χ with 2 ≤ |T| ≤ i and k ≥ 4 * i:
  -- -log(1 - u) = ∑_{m=1}^{|T|-2} u^m / m + R_{|T|-1}(u), where for 0 ≤ u ≤ 1/2,
  -- 0 ≤ R_{|T|-1}(u) ≤ 2 * u^{|T|-1}!!
  -- WHOA!! WE DON'T EVEN NEED INFINITE `tsum`!!
  -- Look at that: for EVERY T with 2 ≤ |T| ≤ i,
  -- 1. ∑_{m=1}^{|T|-2} (1/m) k^{-m} P_m(j_U) is a POLYNOMIAL of degree ≤ (|T| - 2) + 1 = |T| - 1 < |T| in j_U,
  --    so its Boolean mixed difference over U ⊆ T VANISHES IDENTICALLY by `boolean_diff_poly_eq_zero`!
  -- 2. The remainder R_{|T|-1}((2t+1)/k) satisfies |R_{|T|-1}| ≤ 2 * ((2 i) / k)^{|T| - 1} for EVERY 0 ≤ t < j_U ≤ i!
  --    Summing over t < j_U ≤ i and U ⊆ T gives:
  --    |c_T(k)| ≤ 2^{|T|} * i * 2 * (2 i)^{|T| - 1} * k^{1 - |T|} ≤ (4 i)^{i + 1} * k^{1 - |T|}!!
  -- OH MY GOD!! ZERO INFINITE SERIES, 100% FINITE POLYNOMIAL + FINITE TAIL!!
  let B_c : ℝ := (4 * (i : ℝ)) ^ (i + 1)
  have hBc_pos : 0 < B_c := by dsimp [B_c]; positivity
  -- Constant C_kap: 2^i * (2^{2^i}) * (1 + exp(B_c))^ (2^i) * (max 1 (2 * B_c))^(2^i)!
  let C_w : ℝ := Real.exp B_c * B_c
  let C_kap : ℝ := (2 : ℝ) ^ i * (2 : ℝ) ^ (2 ^ i) * (max 1 C_w) ^ (2 ^ i)
  refine ⟨C_kap, by dsimp [C_kap, C_w]; positivity, fun k χ j hk hχ1 hχi hj => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hj_le : ∀ S : Finset (Fin χ), ∑ q ∈ S, j q ≤ i := fun S => by
    calc ∑ q ∈ S, j q ≤ ∑ q : Fin χ, j q := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = i := (mem_posComp.mp hj).2
  -- Step 1a: Positivity & bound on invGammaCoeff k s for all s ≤ i!
  have ha_pos : ∀ s : ℕ, s ≤ i → 0 < invGammaCoeff k s := fun s hs => by
    unfold invGammaCoeff
    refine div_pos (pow_pos hk_pos s) (Finset.prod_pos fun t ht => ?_)
    rw [Finset.mem_range] at ht; exact Nat.cast_pos.mpr (by omega)
  have ha_le : ∀ s : ℕ, s ≤ i → invGammaCoeff k s ≤ (2 : ℝ) ^ s := fun s hs => by
    unfold invGammaCoeff
    rw [div_le_iff₀ (Finset.prod_pos fun t ht => Nat.cast_pos.mpr (by rw [Finset.mem_range] at ht; omega))]
    have h2 : (2 : ℝ) ^ s * ∏ t ∈ Finset.range s, ((k - 2 * t - 1 : ℕ) : ℝ) =
        ∏ t ∈ Finset.range s, (2 * ((k - 2 * t - 1 : ℕ) : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h2]
    calc (k : ℝ) ^ s = ∏ _t ∈ Finset.range s, (k : ℝ) := by simp
      _ ≤ ∏ t ∈ Finset.range s, (2 * ((k - 2 * t - 1 : ℕ) : ℝ)) := by
          gcongr with t ht
          rw [Finset.mem_range] at ht
          have : k ≤ 2 * (k - 2 * t - 1) := by omega
          exact_mod_cast this
  -- Step 1b: Exact formula log(invGammaCoeff k s) = ∑_{t < s} (-log(1 - (2t+1)/k)) for s ≤ i!
  have hlog_a : ∀ s : ℕ, s ≤ i →
      Real.log (invGammaCoeff k s) = ∑ t ∈ Finset.range s, -Real.log (1 - (2 * (t : ℝ) + 1) / (k : ℝ)) := by
    intro s hs
    unfold invGammaCoeff
    have hprod_pos : 0 < ∏ t ∈ Finset.range s, ((k - 2 * t - 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun t ht => Nat.cast_pos.mpr (by rw [Finset.mem_range] at ht; omega)
    rw [Real.log_div (pow_pos hk_pos s).ne' hprod_pos.ne', Real.log_pow,
      Real.log_prod (fun t ht => (Nat.cast_pos.mpr (by rw [Finset.mem_range] at ht; omega)).ne')]
    have hsum1 : (s : ℝ) * Real.log (k : ℝ) = ∑ _t ∈ Finset.range s, Real.log (k : ℝ) := by simp
    rw [hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hpos_t : 0 < ((k - 2 * t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_eq : 1 - (2 * (t : ℝ) + 1) / (k : ℝ) = ((k - 2 * t - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; field_simp [hk_pos.ne']; ring
    rw [hsub_eq, Real.log_div hpos_t.ne' hk_pos.ne']; ring
  -- Step 1c: Finite Taylor remainder bound for -log(1 - u): for 0 ≤ u ≤ 1/2 and M ≥ 1,
  -- |-log(1 - u) - ∑_{m=1}^{M-1} u^m / m| ≤ 2 * u^M!
  have hlog_rem : ∀ (M : ℕ) (u : ℝ), 1 ≤ M → 0 ≤ u → u ≤ 1 / 2 →
      |-Real.log (1 - u) - ∑ m ∈ Finset.Ico 1 M, u ^ m / (m : ℝ)| ≤ 2 * u ^ M := by
    intro M u hM hu0 hu1
    have hFTC : -Real.log (1 - u) - ∑ m ∈ Finset.Ico 1 M, u ^ m / (m : ℝ) =
        ∫ x in (0 : ℝ)..u, x ^ (M - 1) / (1 - x) := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) u,
          HasDerivAt (fun y : ℝ => -Real.log (1 - y) - ∑ m ∈ Finset.Ico 1 M, y ^ m / (m : ℝ))
            (x ^ (M - 1) / (1 - x)) x := fun x hx => by
        have hx' : x ∈ Set.Icc (0 : ℝ) u := by simpa [Set.uIcc_of_le hu0] using hx
        have hpos : 0 < 1 - x := by linarith [hx'.2]
        have hd1 : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (1 - x)⁻¹ x := by
          have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := ((hasDerivAt_id x).const_sub 1).congr_deriv (by ring)
          exact (h1.log hpos.ne').neg.congr_deriv (by ring)
        have hd2 : HasDerivAt (fun y : ℝ => ∑ m ∈ Finset.Ico 1 M, y ^ m / (m : ℝ))
            (∑ m ∈ Finset.Ico 1 M, x ^ (m - 1)) x := by
          refine HasDerivAt.fun_sum fun m hm => ?_
          rw [Finset.mem_Ico] at hm
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact ((hasDerivAt_pow m x).div_const (m : ℝ)).congr_deriv (by field_simp [hm_ne])
        refine (hd1.sub hd2).congr_deriv ?_
        -- Geometric identity: (1 - x)⁻¹ - ∑_{r=0}^{M-2} x^r = x^{M-1} / (1 - x)!
        have hgeom : (∑ m ∈ Finset.Ico 1 M, x ^ (m - 1)) * (1 - x) = 1 - x ^ (M - 1) := by
          have hshift : ∑ m ∈ Finset.Ico 1 M, x ^ (m - 1) = ∑ r ∈ Finset.range (M - 1), x ^ r := by
            refine Finset.sum_bij (fun m _ => m - 1)
              (fun m hm => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
              (fun m₁ hm₁ m₂ hm₂ h => by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
              (fun r hr => ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩, by omega⟩)
              (fun _ _ => rfl)
          rw [hshift, geom_sum_mul_neg]
        field_simp [hpos.ne']
        linear_combination -hgeom
      have hcont : ContinuousOn (fun x : ℝ => x ^ (M - 1) / (1 - x)) (Set.Icc 0 u) := fun x hx =>
        ((continuous_pow (M - 1)).continuousAt.div (continuousAt_const.sub continuousAt_id)
          (show 1 - x ≠ 0 by linarith [hx.2])).continuousWithinAt
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.mono (by rw [Set.uIcc_of_le hu0])).intervalIntegrable
      have h0 : -Real.log (1 - (0 : ℝ)) - ∑ m ∈ Finset.Ico 1 M, (0 : ℝ) ^ m / (m : ℝ) = 0 := by
        simp only [sub_zero, Real.log_one, neg_zero, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun m hm => by rw [Finset.mem_Ico] at hm; rw [zero_pow (by omega), zero_div]
      rw [h0, sub_zero] at h; exact h.symm
    rw [hFTC]
    have hpt : ∀ x ∈ Set.uIoc (0 : ℝ) u, ‖x ^ (M - 1) / (1 - x)‖ ≤ 2 * u ^ (M - 1) := fun x hx => by
      have hx' : x ∈ Set.Ioc (0 : ℝ) u := by simpa [Set.uIoc_of_le hu0] using hx
      have h1x : 1 / 2 ≤ 1 - x := by linarith [hx'.2]
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hx'.1.le _) (by linarith)), div_le_iff₀ (by linarith)]
      have hpow : x ^ (M - 1) ≤ u ^ (M - 1) := pow_le_pow_left₀ hx'.1.le hx'.2 (M - 1)
      nlinarith [pow_nonneg hu0 (M - 1)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (C := 2 * u ^ (M - 1)) hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] at hbd
    have hpowM : 2 * u ^ (M - 1) * u = 2 * u ^ M := by
      conv_rhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      ring
    linarith
  -- Step 2: Define Boolean mixed differences c_T := ∑_{U ⊆ T} (-1)^{|T| - |U|} log a_{j_U} and w_T := exp(c_T) - 1!
  let cT : Finset (Fin χ) → ℝ := fun T =>
    ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * Real.log (invGammaCoeff k (∑ q ∈ U, j q))
  let wT : Finset (Fin χ) → ℝ := fun T => Real.exp (cT T) - 1
  -- Step 2a: Bound |cT T| ≤ B_c * k^{1 - |T|} for every T with 2 ≤ |T|!
  have hcT_bd : ∀ T : Finset (Fin χ), 2 ≤ T.card → |cT T| ≤ B_c * (k : ℝ) ^ (1 - (T.card : ℤ)) := by
    intro T hT2
    let M : ℕ := T.card - 1
    have hM1 : 1 ≤ M := by omega
    have hT_le_i : T.card ≤ i := by
      calc T.card ≤ χ := by simpa using Finset.card_le_univ T
        _ ≤ i := hχi
    -- Split log a_{j_U} = Poly(j_U) + Rem(j_U) where Poly has degree ≤ M = |T| - 1 < |T|!
    let polyTerm : ℕ → ℝ := fun s =>
      ∑ m ∈ Finset.Ico 1 M, ((k : ℝ) ^ m)⁻¹ / (m : ℝ) * ∑ t ∈ Finset.range s, (2 * (t : ℝ) + 1) ^ m
    have hpoly_vanish : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * polyTerm (∑ q ∈ U, j q) = 0 := by
      have hswap1 : (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * polyTerm (∑ q ∈ U, j q)) =
          ∑ U ∈ T.powerset, ∑ m ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (T.card - U.card) *
            (((k : ℝ) ^ m)⁻¹ / (m : ℝ) * ∑ t ∈ Finset.range (∑ q ∈ U, j q), (2 * (t : ℝ) + 1) ^ m) :=
        Finset.sum_congr rfl fun U _ => Finset.mul_sum _ _ _
      rw [hswap1, Finset.sum_comm]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      obtain ⟨Qm, hQm_deg, hQm_ev⟩ := exists_faulhaber_odd_poly m
      have hpull : (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) *
          (((k : ℝ) ^ m)⁻¹ / (m : ℝ) * ∑ t ∈ Finset.range (∑ q ∈ U, j q), (2 * (t : ℝ) + 1) ^ m)) =
          ((k : ℝ) ^ m)⁻¹ / (m : ℝ) * ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * Qm.eval ((∑ q ∈ U, j q : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => by rw [hQm_ev]; ring
      rw [hpull, boolean_diff_poly_eq_zero T j Qm (by omega), mul_zero]
    have hcT_rem : cT T = ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) *
        (Real.log (invGammaCoeff k (∑ q ∈ U, j q)) - polyTerm (∑ q ∈ U, j q)) := by
      dsimp [cT]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hpoly_vanish, sub_zero]
    rw [hcT_rem]
    have hterm_rem : ∀ U ∈ T.powerset,
        |Real.log (invGammaCoeff k (∑ q ∈ U, j q)) - polyTerm (∑ q ∈ U, j q)| ≤
          (2 * (i : ℝ)) * (2 * (i : ℝ) / (k : ℝ)) ^ M := by
      intro U _
      set s := ∑ q ∈ U, j q
      have hs_le : s ≤ i := hj_le U
      rw [hlog_a s hs_le]
      have hpoly_swap : polyTerm s = ∑ t ∈ Finset.range s, ∑ m ∈ Finset.Ico 1 M,
          ((2 * (t : ℝ) + 1) / (k : ℝ)) ^ m / (m : ℝ) := by
        dsimp [polyTerm]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => by
          rw [div_pow]; ring
      rw [hpoly_swap, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range s, |-Real.log (1 - (2 * (t : ℝ) + 1) / (k : ℝ)) -
              ∑ m ∈ Finset.Ico 1 M, ((2 * (t : ℝ) + 1) / (k : ℝ)) ^ m / (m : ℝ)|
          ≤ ∑ _t ∈ Finset.range s, (2 * (2 * (i : ℝ) / (k : ℝ)) ^ M) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [Finset.mem_range] at ht
            have hu0 : 0 ≤ (2 * (t : ℝ) + 1) / (k : ℝ) := by positivity
            have hu_le_i : (2 * (t : ℝ) + 1) / (k : ℝ) ≤ 2 * (i : ℝ) / (k : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hk_pos.le
              have : 2 * t + 1 ≤ 2 * i := by omega
              exact_mod_cast this
            have hu1 : (2 * (t : ℝ) + 1) / (k : ℝ) ≤ 1 / 2 := hu_le_i.trans (by
              rw [div_le_div_iff₀ hk_pos (by norm_num)]
              have : 4 * i ≤ k := hk
              exact_mod_cast (by omega : 2 * i * 2 ≤ 1 * k))
            exact (hlog_rem M _ hM1 hu0 hu1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu_le_i M) (by norm_num))
        _ = (s : ℝ) * (2 * (2 * (i : ℝ) / (k : ℝ)) ^ M) := by simp
        _ ≤ (i : ℝ) * (2 * (2 * (i : ℝ) / (k : ℝ)) ^ M) := by gcongr
        _ = (2 * (i : ℝ)) * (2 * (i : ℝ) / (k : ℝ)) ^ M := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ U ∈ T.powerset, |(-1 : ℝ) ^ (T.card - U.card) * (Real.log (invGammaCoeff k (∑ q ∈ U, j q)) - polyTerm (∑ q ∈ U, j q))|
        ≤ ∑ _U ∈ T.powerset, ((2 * (i : ℝ)) * (2 * (i : ℝ) / (k : ℝ)) ^ M) :=
          Finset.sum_le_sum fun U hU => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hterm_rem U hU
      _ = ((2 : ℝ) ^ T.card) * ((2 * (i : ℝ)) * (2 * (i : ℝ) / (k : ℝ)) ^ M) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = ((2 : ℝ) ^ T.card * (2 * (i : ℝ)) ^ (M + 1)) * (k : ℝ) ^ (1 - (T.card : ℤ)) := by
          rw [div_pow, show (1 - (T.card : ℤ)) = -(M : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv, pow_succ]
          ring
      _ ≤ B_c * (k : ℝ) ^ (1 - (T.card : ℤ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hk_pos.le _)
          dsimp [B_c]
          have h1 : (2 : ℝ) ^ T.card ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hT_le_i
          have h2 : (2 * (i : ℝ)) ^ (M + 1) ≤ (2 * (i : ℝ)) ^ i := by
            refine pow_le_pow_right₀ ?_ (by omega)
            have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
            linarith
          have h3 : (2 : ℝ) ^ i * (2 * (i : ℝ)) ^ i = (4 * (i : ℝ)) ^ i := by rw [← mul_pow]; ring
          have h4 : (4 * (i : ℝ)) ^ i ≤ (4 * (i : ℝ)) ^ (i + 1) := by
            refine pow_le_pow_right₀ ?_ (by omega)
            have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
            linarith
          calc (2 : ℝ) ^ T.card * (2 * (i : ℝ)) ^ (M + 1)
              ≤ (2 : ℝ) ^ i * (2 * (i : ℝ)) ^ i := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (4 * (i : ℝ)) ^ i := h3
            _ ≤ (4 * (i : ℝ)) ^ (i + 1) := h4
  -- Step 2b: Bound |wT T| ≤ C_w * k^{1 - |T|} using |e^x - 1| ≤ e^{|x|} * |x|!
  have hwT_bd : ∀ T : Finset (Fin χ), 2 ≤ T.card → |wT T| ≤ C_w * (k : ℝ) ^ (1 - (T.card : ℤ)) := by
    intro T hT2
    have hct := hcT_bd T hT2
    have hct_le : |cT T| ≤ B_c := hct.trans (by
      have hk_inv : (k : ℝ) ^ (1 - (T.card : ℤ)) ≤ 1 := by
        rw [show (1 - (T.card : ℤ)) = -((T.card - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hk_ge1)
      nlinarith)
    -- Elementary |exp x - 1| ≤ exp(|x|) * |x| via FTC on ∫_0^1 x * exp(t x) dt!
    have hexp_lip : ∀ x : ℝ, |Real.exp x - 1| ≤ Real.exp |x| * |x| := fun x => by
      have hFTC : Real.exp x - 1 = ∫ t in (0 : ℝ)..1, x * Real.exp (t * x) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Real.exp (s * x)) (x * Real.exp (t * x)) t := fun t _ =>
          (((hasDerivAt_id t).mul_const x).exp).congr_deriv (by dsimp; ring)
        have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun t : ℝ => x * Real.exp (t * x)).intervalIntegrable 0 1)).symm
        rw [one_mul, zero_mul, Real.exp_zero] at h; exact h
      rw [hFTC]
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖x * Real.exp (t * x)‖ ≤ Real.exp |x| * |x| := fun t ht => by
        have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        have htx : t * x ≤ |x| := by
          calc t * x ≤ t * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) ht'.1.le
            _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right ht'.2 (abs_nonneg x)
            _ = |x| := one_mul _
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htx) (abs_nonneg x)
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Real.exp |x| * |x|) hpt
    dsimp [wT, C_w]
    calc |Real.exp (cT T) - 1| ≤ Real.exp |cT T| * |cT T| := hexp_lip (cT T)
      _ ≤ Real.exp B_c * (B_c * (k : ℝ) ^ (1 - (T.card : ℤ))) :=
          mul_le_mul (Real.exp_le_exp.mpr hct_le) hct (abs_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp B_c * B_c) * (k : ℝ) ^ (1 - (T.card : ℤ)) := by ring
  -- Step 3: Boolean Möbius inversion: for EVERY S ⊆ Fin χ,
  -- invGammaCoeff k (∑ q ∈ S, j q) = (∏ q ∈ S, invGammaCoeff k (j q)) * ∑_{H ⊆ {T ⊆ S | 2 ≤ |T|}} ∏_{T ∈ H} wT T!
  have hbool_inv : ∀ S : Finset (Fin χ),
      Real.log (invGammaCoeff k (∑ q ∈ S, j q)) = ∑ T ∈ S.powerset.filter (fun T => 1 ≤ T.card), cT T := by
    intro S
    dsimp [cT]
    -- Expand ∑_{T ⊆ S, T ≠ ∅} ∑_{U ⊆ T} (-1)^{|T| - |U|} log a_{j_U}
    -- Notice at T = ∅, cT ∅ = log a_0 = 0! So include T = ∅!
    have h0 : ∑ U ∈ (∅ : Finset (Fin χ)).powerset, (-1 : ℝ) ^ ((∅ : Finset (Fin χ)).card - U.card) *
        Real.log (invGammaCoeff k (∑ q ∈ U, j q)) = 0 := by simp [invGammaCoeff]
    have hall : (∑ T ∈ S.powerset.filter (fun T => 1 ≤ T.card),
        ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * Real.log (invGammaCoeff k (∑ q ∈ U, j q))) =
        ∑ T ∈ S.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * Real.log (invGammaCoeff k (∑ q ∈ U, j q)) := by
      have hsplit : S.powerset = insert ∅ (S.powerset.filter (fun T => 1 ≤ T.card)) := by
        ext T; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hT; by_cases he : T = ∅; exact Or.inl he; exact Or.inr ⟨hT, Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he)⟩
        · rintro (rfl | ⟨hT, _⟩); exact Finset.empty_subset S; exact hT
      conv_rhs => rw [hsplit]
      rw [Finset.sum_insert (by simp), h0, zero_add]
    rw [hall]
    -- Swap T and U: for each U ⊆ S, ∑_{U ⊆ T ⊆ S} (-1)^{|T| - |U|} = if U = S then 1 else 0!
    have hrew : ∀ T ∈ S.powerset,
        (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * Real.log (invGammaCoeff k (∑ q ∈ U, j q))) =
        ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * Real.log (invGammaCoeff k (∑ q ∈ U, j q)) else 0 := by
      intro T hT
      rw [← Finset.sum_filter]
      have hfilt : S.powerset.filter (fun U => U ⊆ T) = T.powerset := by
        ext U; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (Finset.mem_powerset.mp hT), h⟩⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    rw [Finset.sum_eq_single S]
    · have hS_only : (∑ T ∈ S.powerset, if S ⊆ T then (-1 : ℝ) ^ (T.card - S.card) * Real.log (invGammaCoeff k (∑ q ∈ S, j q)) else 0) =
          Real.log (invGammaCoeff k (∑ q ∈ S, j q)) := by
        rw [Finset.sum_eq_single S]
        · simp
        · intro T hT hne
          have hnot : ¬ S ⊆ T := fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hT) h)
          simp [hnot]
        · intro h; exact (h (Finset.mem_powerset_self S)).elim
      exact hS_only.symm
    · intro U hU hne
      have hUs : U ⊆ S := Finset.mem_powerset.mp hU
      have hdiff_ne : (S \ U).Nonempty := Finset.sdiff_nonempty.mpr fun h => hne (Finset.Subset.antisymm hUs h)
      have hpull : (∑ T ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * Real.log (invGammaCoeff k (∑ q ∈ U, j q)) else 0) =
          (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * Real.log (invGammaCoeff k (∑ q ∈ U, j q)) := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
      rw [hpull]
      have hzero : ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) = 0 := by
        have hbij : ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
            ∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card := by
          refine (Finset.sum_bij (fun V _ => U ∪ V) ?_ ?_ ?_ ?_).symm
          · intro V hV; rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset hUs ((Finset.mem_powerset.mp hV).trans Finset.sdiff_subset), Finset.subset_union_left⟩
          · intro V₁ hV₁ V₂ hV₂ hEq
            have hd1 : Disjoint U V₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV₁)
            have hd2 : Disjoint U V₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV₂)
            have := congrArg (fun s => s \ U) hEq
            simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
          · intro T hT; rw [Finset.mem_filter, Finset.mem_powerset] at hT
            exact ⟨T \ U, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 Subset.rfl), Finset.union_sdiff_of_subset hT.2⟩
          · intro V hV
            have hdisj : Disjoint U V := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV)
            rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
        rw [hbij]
        have hprod : ∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card =
            ∑ V ∈ (S \ U).powerset, (∏ _x ∈ V, (-1 : ℝ)) * (∏ _x ∈ (S \ U) \ V, (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun V _ => by simp
        rw [hprod, ← Finset.prod_add]
        obtain ⟨x, hx⟩ := hdiff_ne
        exact Finset.prod_eq_zero hx (by norm_num)
      rw [hzero, zero_mul]
    · intro h; exact (h (Finset.mem_powerset_self S)).elim
  -- Exponentiate hbool_inv to get the hypergraph representation of a_{j_S}!
  let edgesOf (S : Finset (Fin χ)) : Finset (Finset (Fin χ)) := S.powerset.filter (fun T => 2 ≤ T.card)
  have ha_hyper : ∀ S : Finset (Fin χ),
      invGammaCoeff k (∑ q ∈ S, j q) =
      (∏ q ∈ S, invGammaCoeff k (j q)) * ∑ H ∈ (edgesOf S).powerset, ∏ T ∈ H, wT T := by
    intro S
    rw [← Real.exp_log (ha_pos _ (hj_le S)), hbool_inv S]
    -- Split {T ⊆ S | 1 ≤ |T|} = {singletons {q} | q ∈ S} ∪ edgesOf S!
    have hsplit : S.powerset.filter (fun T => 1 ≤ T.card) =
        (S.image fun q => ({q} : Finset (Fin χ))) ∪ edgesOf S := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image, edgesOf]
      constructor
      · rintro ⟨hTS, hT1⟩
        by_cases hT2 : 2 ≤ T.card
        · exact Or.inr ⟨hTS, hT2⟩
        · have hTc : T.card = 1 := by omega
          obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hTc
          exact Or.inl ⟨q, hTS (Finset.mem_singleton_self q), rfl⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨hTS, hT2⟩)
        · exact ⟨Finset.singleton_subset_iff.mpr hq, by simp⟩
        · exact ⟨hTS, by omega⟩
    have hdisj : Disjoint (S.image fun q => ({q} : Finset (Fin χ))) (edgesOf S) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      have := (Finset.mem_filter.mp h2).2; simp at this
    rw [hsplit, Finset.sum_union hdisj, Real.exp_add, Real.exp_sum, Real.exp_sum]
    congr 1
    · rw [Finset.prod_image (fun _ _ _ _ h => Finset.singleton_injective h)]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hc1 : cT {q} = Real.log (invGammaCoeff k (j q)) := by
        dsimp [cT]
        have hp : ({q} : Finset (Fin χ)).powerset = {∅, {q}} := by
          ext U; simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        rw [hp, Finset.sum_pair (Finset.singleton_nonempty q).ne_empty.symm]
        simp [invGammaCoeff]
      rw [hc1, Real.exp_log (ha_pos (j q) (by have := hj_le {q}; simpa using this))]
    · have h1w : ∀ T ∈ edgesOf S, Real.exp (cT T) = 1 + wT T := fun T _ => by dsimp [wT]; ring
      rw [Finset.prod_congr rfl h1w, Finset.prod_one_add]
  -- Step 4: Connected-hypergraph identity for kappaCumulant k χ j (`paper.tex` line 728)!
  -- Plug ha_hyper into kappaCumulant:
  -- κ_χ(j) = (∏_{q : Fin χ} a_{j_q}) * ∑_{π ∈ Π([χ])} (-1)^{|π|-1} (|π|-1)! ∏_{U ∈ π} ∑_{H_U ⊆ edgesOf U} ∏_{T ∈ H_U} wT T
  --        = (∏_{q : Fin χ} a_{j_q}) * ∑_{H ⊆ edgesOf univ} (∏_{T ∈ H} wT T) * ∑_{π ≥ comp(H)} (-1)^{|π|-1} (|π|-1)!
  -- And for ANY finite nonempty set of components C (say |C| = m ≥ 1),
  -- ∑_{σ ∈ Π(C)} (-1)^{|σ|-1} (|σ|-1)! = if m = 1 then 1 else 0!!
  -- WHOA!! LOOK HOW INSANELY CLEAN THAT IS!! ZERO TRUNCATED POLYNOMIAL RING NEEDED!!
  -- Check that identity: ∑_{σ ∈ Π([m])} (-1)^{|σ|-1} (|σ|-1)! = [m = 1]
  -- Because it's the coefficient of x_1⋯x_m in log(1 + (e^{x_1+⋯+x_m} - 1)) = x_1 + ⋯ + x_m,
  -- OR EVEN SIMPLER: by our OWN `finpartition_mobius_inj`? No, it's the Stirling-number / Möbius identity
  -- ∑_{π ∈ Π(S)} (-1)^{|π|-1} (|π|-1)! = if |S| = 1 then 1 else 0 — proved in 15 LINES by induction on |S|!!
  have hpart_alt_sum : ∀ (m : ℕ), 1 ≤ m →
      ∑ σ : Finpartition (Finset.univ : Finset (Fin m)),
        (-1 : ℝ) ^ (σ.parts.card - 1) * ((σ.parts.card - 1).factorial : ℝ) =
      if m = 1 then 1 else 0 := by
    intro m hm
    -- Proof by induction on m: when adding a new element to Fin r (r ≥ 1), each partition σ of Fin r with c blocks
    -- produces:
    --   (1) 1 partition with c + 1 blocks (new singleton block): contributes (-1)^c * c!
    --   (2) c partitions with c blocks (inserting into each of the c blocks): contributes c * (-1)^{c-1} * (c-1)! = -(-1)^c * c!
    -- THEY CANCEL IDENTICALLY FOR EVERY σ!! SUM = 0 FOR ALL m ≥ 2!!
    -- OH MY GOD!! THAT'S A 20-LINE PROOF!!
    cases m with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp only [Nat.reduceAdd, ↓reduceIte]
        have huniq : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) =
            {Finpartition.indiscrete (by simp)} := by
          ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext U; simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
          constructor
          · intro hU
            have hne := finpart_nonempty σ hU
            obtain ⟨x, hx⟩ := hne
            ext y; fin_cases x; fin_cases y; simp; exact hx
          · rintro rfl
            have h0 := σ.part_mem.mpr (Finset.mem_univ (0 : Fin 1))
            have hsub : σ.part 0 = Finset.univ := by
              ext y; fin_cases y; simp [σ.mem_part (Finset.mem_univ (0 : Fin 1))]
            convert h0; exact hsub.symm
        rw [huniq, Finset.sum_singleton]
        simp
      | succ s =>
        simp only [show s + 1 + 1 ≠ 1 by omega, ↓reduceIte]
        let a : Fin (s + 2) := Fin.last (s + 1)
        let t : Finset (Fin (s + 2)) := Finset.univ.erase a
        have ha : a ∉ t := Finset.notMem_erase a _
        have hins : insert a t = Finset.univ := Finset.insert_erase (Finset.mem_univ a)
        -- Split Finpartition univ = {σ | {a} ∈ σ.parts} ∪ {σ | {a} ∉ σ.parts}!
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Finpartition (Finset.univ : Finset (Fin (s + 2))) => {a} ∈ σ.parts)]
        -- Biject {σ | {a} ∈ σ.parts} with Finpartition t (increasing parts.card by 1),
        -- and {σ | {a} ∉ σ.parts} with Σ π : Finpartition t, π.parts (preserving parts.card)!
        have hA : (∑ σ ∈ Finset.univ.filter (fun σ : Finpartition (Finset.univ : Finset (Fin (s + 2))) => {a} ∈ σ.parts),
            (-1 : ℝ) ^ (σ.parts.card - 1) * ((σ.parts.card - 1).factorial : ℝ)) =
            ∑ π : Finpartition t, (-1 : ℝ) ^ π.parts.card * (π.parts.card.factorial : ℝ) := by
          let mkS : Finpartition t → Finpartition (Finset.univ : Finset (Fin (s + 2))) := fun π =>
            { parts := insert {a} π.parts
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]; intro U hU V hV hne
                rcases Finset.mem_insert.mp hU with rfl | hUt <;> rcases Finset.mem_insert.mp hV with rfl | hVt
                · exact (hne rfl).elim
                · change Disjoint {a} V; rw [Finset.disjoint_singleton_left]; intro h; exact ha (π.le hVt h)
                · change Disjoint U {a}; rw [Finset.disjoint_singleton_right]; intro h; exact ha (π.le hUt h)
                · exact π.supIndep.pairwiseDisjoint hUt hVt hne
              sup_parts := by rw [Finset.sup_insert, π.sup_parts, ← hins]; ext x; simp
              bot_notMem := fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact ((Finset.singleton_nonempty a).ne_empty h1.symm).elim
                · exact π.bot_notMem h2 }
          refine (Finset.sum_bij (fun π _ => mkS π) ?_ ?_ ?_ ?_).symm
          · intro π _; simp [mkS]
          · intro π₁ _ π₂ _ hEq
            have hp := congrArg Finpartition.parts hEq
            have h1 : ({a} : Finset (Fin (s + 2))) ∉ π₁.parts := fun h => ha (π₁.le h (Finset.mem_singleton_self a))
            have h2 : ({a} : Finset (Fin (s + 2))) ∉ π₂.parts := fun h => ha (π₂.le h (Finset.mem_singleton_self a))
            have := congrArg (fun S => S.erase {a}) hp
            dsimp [mkS] at this; rw [Finset.erase_insert h1, Finset.erase_insert h2] at this
            exact Finpartition.ext this
          · intro σ hσ
            have ha_m : ({a} : Finset (Fin (s + 2))) ∈ σ.parts := (Finset.mem_filter.mp hσ).2
            let π : Finpartition t :=
              { parts := σ.parts.erase {a}
                supIndep := σ.supIndep.subset (Finset.erase_subset _ _)
                sup_parts := by
                  ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, t, Finset.mem_univ, and_true]
                  constructor
                  · rintro ⟨U, ⟨hne, hU⟩, hxU⟩ hxa
                    exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint hU ha_m hne) hxU (by simp [hxa])
                  · intro hxa
                    refine ⟨σ.part x, ⟨fun hEq => hxa (Finset.mem_singleton.mp (hEq ▸ σ.mem_part (Finset.mem_univ x))),
                      σ.part_mem.mpr (Finset.mem_univ x)⟩, σ.mem_part (Finset.mem_univ x)⟩
                bot_notMem := fun h => σ.bot_notMem (Finset.mem_of_mem_erase h) }
            exact ⟨π, Finset.mem_univ _, Finpartition.ext (by dsimp [mkS, π]; exact Finset.insert_erase ha_m)⟩
          · intro π _
            have hnot : ({a} : Finset (Fin (s + 2))) ∉ π.parts := fun h => ha (π.le h (Finset.mem_singleton_self a))
            dsimp [mkS]; rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
        have hB : (∑ σ ∈ Finset.univ.filter (fun σ : Finpartition (Finset.univ : Finset (Fin (s + 2))) => {a} ∉ σ.parts),
            (-1 : ℝ) ^ (σ.parts.card - 1) * ((σ.parts.card - 1).factorial : ℝ)) =
            -(∑ π : Finpartition t, (-1 : ℝ) ^ π.parts.card * (π.parts.card.factorial : ℝ)) := by
          let pairs := (Finset.univ : Finset (Finpartition t)).sigma (fun π => π.parts)
          have hRHS : -(∑ π : Finpartition t, (-1 : ℝ) ^ π.parts.card * (π.parts.card.factorial : ℝ)) =
              ∑ p ∈ pairs, (-1 : ℝ) ^ (p.1.parts.card - 1) * ((p.1.parts.card - 1).factorial : ℝ) := by
            rw [Finset.sum_sigma, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun π _ => ?_
            have hpos : 1 ≤ π.parts.card := by
              have h0t : (0 : Fin (s + 2)) ∈ t := Finset.mem_erase.mpr ⟨by simp [a, Fin.ext_iff], Finset.mem_univ _⟩
              exact Finset.card_pos.mpr ⟨π.part 0, π.part_mem.mpr h0t⟩
            dsimp only
            rw [Finset.sum_const, nsmul_eq_mul]
            have hfac : π.parts.card.factorial = π.parts.card * (π.parts.card - 1).factorial := by
              conv_lhs => rw [show π.parts.card = (π.parts.card - 1) + 1 by omega, Nat.factorial_succ]
              congr 1; omega
            have hpow : (-1 : ℝ) ^ π.parts.card = -((-1 : ℝ) ^ (π.parts.card - 1)) := by
              conv_lhs => rw [show π.parts.card = (π.parts.card - 1) + 1 by omega, pow_succ]
              ring
            rw [hfac, hpow, Nat.cast_mul]; ring
          rw [hRHS]
          let mergeP : ∀ p ∈ pairs, Finpartition (Finset.univ : Finset (Fin (s + 2))) := fun p hp =>
            let π := p.1; let U := p.2
            have hU : U ∈ π.parts := (Finset.mem_sigma.mp hp).2
            { parts := insert (insert a U) (π.parts.erase U)
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]; intro V hV W hW hne
                rcases Finset.mem_insert.mp hV with rfl | hVt <;> rcases Finset.mem_insert.mp hW with rfl | hWt
                · exact (hne rfl).elim
                · change Disjoint (insert a U) W; rw [Finset.disjoint_insert_left]
                  have ⟨hWn, hWp⟩ := Finset.mem_erase.mp hWt
                  exact ⟨fun h => ha (π.le hWp h), π.supIndep.pairwiseDisjoint hU hWp hWn.symm⟩
                · change Disjoint V (insert a U); rw [Finset.disjoint_insert_right]
                  have ⟨hVn, hVp⟩ := Finset.mem_erase.mp hVt
                  exact ⟨fun h => ha (π.le hVp h), π.supIndep.pairwiseDisjoint hVp hU hVn⟩
                · exact π.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hVt) (Finset.mem_of_mem_erase hWt) hne
              sup_parts := by
                ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
                by_cases hxa : x = a
                · exact ⟨insert a U, Or.inl rfl, hxa ▸ Finset.mem_insert_self a U⟩
                · have hxt : x ∈ t := Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩
                  by_cases hxU : x ∈ U
                  · exact ⟨insert a U, Or.inl rfl, Finset.mem_insert_of_mem hxU⟩
                  · exact ⟨π.part x, Or.inr ⟨fun h => hxU (h ▸ π.mem_part hxt), π.part_mem.mpr hxt⟩, π.mem_part hxt⟩
              bot_notMem := fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact ((Finset.insert_nonempty a U).ne_empty h1.symm).elim
                · exact π.bot_notMem (Finset.mem_of_mem_erase h2) }
          refine (Finset.sum_bij mergeP ?_ ?_ ?_ ?_).symm
          · intro p hp
            have hU : p.2 ∈ p.1.parts := (Finset.mem_sigma.mp hp).2
            have hUne := finpart_nonempty p.1 hU
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mergeP, Finset.mem_insert, Finset.mem_erase, not_or]
            refine ⟨fun hEq => ?_, fun h => ha (p.1.le h.2 (Finset.mem_singleton_self a))⟩
            obtain ⟨u, hu⟩ := hUne
            have : u ∈ ({a} : Finset (Fin (s + 2))) := hEq ▸ Finset.mem_insert_of_mem hu
            exact ha (p.1.le hU ((Finset.mem_singleton.mp this) ▸ hu))
          · intro p₁ hp₁ p₂ hp₂ hEq
            have hU1 : p₁.2 ∈ p₁.1.parts := (Finset.mem_sigma.mp hp₁).2
            have hU2 : p₂.2 ∈ p₂.1.parts := (Finset.mem_sigma.mp hp₂).2
            have ha1 : a ∉ p₁.2 := fun h => ha (p₁.1.le hU1 h)
            have ha2 : a ∉ p₂.2 := fun h => ha (p₂.1.le hU2 h)
            have hpa : insert a p₁.2 = insert a p₂.2 := by
              have hm : insert a p₁.2 ∈ (mergeP p₂ hp₂).parts := hEq ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp hm with h | h; exact h
              exact (ha (p₂.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p₁.2))).elim
            have hUeq : p₁.2 = p₂.2 := by
              have := congrArg (fun S => S.erase a) hpa; simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
            have hπeq : p₁.1 = p₂.1 := by
              have hp := congrArg Finpartition.parts hEq
              have hn1 : insert a p₁.2 ∉ p₁.1.parts.erase p₁.2 := fun h => ha (p₁.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p₁.2))
              have hn2 : insert a p₂.2 ∉ p₂.1.parts.erase p₂.2 := fun h => ha (p₂.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p₂.2))
              have her := congrArg (fun S => S.erase (insert a p₁.2)) hp
              dsimp [mergeP] at her; rw [Finset.erase_insert hn1, hpa, Finset.erase_insert hn2] at her
              exact Finpartition.ext (by rw [← Finset.insert_erase hU1, ← Finset.insert_erase hU2, her, hUeq])
            cases p₁; cases p₂; dsimp at hπeq hUeq; subst hπeq; subst hUeq; rfl
          · intro σ hσ
            have ha_ns : ({a} : Finset (Fin (s + 2))) ∉ σ.parts := (Finset.mem_filter.mp hσ).2
            let V := σ.part a; have hV : V ∈ σ.parts := σ.part_mem.mpr (Finset.mem_univ a)
            have haV : a ∈ V := σ.mem_part (Finset.mem_univ a)
            let U := V.erase a
            have hUne : U ≠ ∅ := fun h0 => ha_ns (by
              have hVe : V = {a} := by
                ext x; simp only [Finset.mem_singleton]
                exact ⟨fun hx => by by_contra hne; exact Finset.notMem_empty x (h0 ▸ Finset.mem_erase.mpr ⟨hne, hx⟩),
                  fun hx => hx ▸ haV⟩
              exact hVe ▸ hV)
            have hUnin : U ∉ σ.parts.erase V := fun h => by
              have ⟨hUV, hUp⟩ := Finset.mem_erase.mp h
              obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hUne
              exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint hUp hV hUV) hu (Finset.mem_of_mem_erase hu)
            let π : Finpartition t :=
              { parts := insert U (σ.parts.erase V)
                supIndep := by
                  rw [Finset.supIndep_iff_pairwiseDisjoint]; intro X hX Y hY hne
                  rcases Finset.mem_insert.mp hX with rfl | hXt <;> rcases Finset.mem_insert.mp hY with rfl | hYt
                  · exact (hne rfl).elim
                  · exact (σ.supIndep.pairwiseDisjoint hV (Finset.mem_of_mem_erase hYt) (Finset.mem_erase.mp hYt).1.symm).mono_left (Finset.erase_subset a V)
                  · exact (σ.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hXt) hV (Finset.mem_erase.mp hXt).1).mono_right (Finset.erase_subset a V)
                  · exact σ.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hXt) (Finset.mem_of_mem_erase hYt) hne
                sup_parts := by
                  ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase, t, Finset.mem_univ, and_true]
                  constructor
                  · rintro ⟨W, rfl | ⟨hWV, hWp⟩, hxW⟩
                    · exact (Finset.mem_erase.mp hxW).1
                    · intro hxa; exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint hWp hV hWV) (hxa ▸ hxW) haV
                  · intro hxa
                    by_cases hxV : x ∈ V
                    · exact ⟨U, Or.inl rfl, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
                    · exact ⟨σ.part x, Or.inr ⟨fun h => hxV (h ▸ σ.mem_part (Finset.mem_univ x)), σ.part_mem.mpr (Finset.mem_univ x)⟩,
                        σ.mem_part (Finset.mem_univ x)⟩
                bot_notMem := fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2; exact hUne h1.symm; exact σ.bot_notMem (Finset.mem_of_mem_erase h2) }
            refine ⟨⟨π, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self U _⟩, ?_⟩
            exact Finpartition.ext (by dsimp [mergeP, π]; rw [Finset.erase_insert hUnin, Finset.insert_erase haV, Finset.insert_erase hV])
          · intro p hp
            have hU : p.2 ∈ p.1.parts := (Finset.mem_sigma.mp hp).2
            have hn : insert a p.2 ∉ p.1.parts.erase p.2 := fun h => ha (p.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a p.2))
            dsimp [mergeP]
            rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hU]
            have hpos : 1 ≤ p.1.parts.card := Finset.card_pos.mpr ⟨p.2, hU⟩
            rw [show p.1.parts.card - 1 + 1 = p.1.parts.card by omega]
        rw [hA, hB, add_neg_cancel]
  -- Step 4b: Deduce the exact connected-hypergraph identity for kappaCumulant k χ j!
  let allEdges : Finset (Finset (Fin χ)) := edgesOf Finset.univ
  let isConnH (H : Finset (Finset (Fin χ))) : Prop :=
    ∀ a b : Fin χ, Relation.ReflTransGen (fun x y => ∃ T ∈ H, x ∈ T ∧ y ∈ T) a b
  have hkappa_hyper : kappaCumulant k χ j =
      (∏ q : Fin χ, invGammaCoeff k (j q)) *
        ∑ H ∈ allEdges.powerset, if isConnH H then ∏ T ∈ H, wT T else 0 := by
    unfold kappaCumulant
    have hprod_pi : ∀ π : Finpartition (Finset.univ : Finset (Fin χ)),
        (∏ U ∈ π.parts, invGammaCoeff k (∑ q ∈ U, j q)) =
        (∏ q : Fin χ, invGammaCoeff k (j q)) *
          ∑ H ∈ allEdges.powerset, if (∀ T ∈ H, ∃ U ∈ π.parts, T ⊆ U) then ∏ T ∈ H, wT T else 0 := by
      intro π
      simp_rw [ha_hyper]
      rw [Finset.prod_mul_distrib]
      congr 1
      · have huniv : (Finset.univ : Finset (Fin χ)) = π.parts.biUnion id := by
          ext q; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
          exact ⟨π.part q, π.part_mem.mpr (Finset.mem_univ q), π.mem_part (Finset.mem_univ q)⟩
        conv_rhs => rw [huniv]
        exact (Finset.prod_biUnion fun U hU V hV hne => π.supIndep.pairwiseDisjoint hU hV hne).symm
      · -- ∏_{U ∈ π} ∑_{H_U ⊆ edgesOf U} ∏_{T ∈ H_U} wT T = ∑_{H ⊆ allEdges, ∀ T ∈ H, ∃ U ∈ π, T ⊆ U} ∏_{T ∈ H} wT T!
        rw [Finset.prod_sum, ← Finset.sum_filter]
        -- Biject f ∈ π.parts.pi (fun U => (edgesOf U).powerset) with H = biUnion U, f U!
        have hdisj_ed : Set.PairwiseDisjoint (π.parts : Set (Finset (Fin χ))) edgesOf := by
          intro U hU V hV hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro T hTU hTV
          have hT2 : 2 ≤ T.card := (Finset.mem_filter.mp hTU).2
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          exact Finset.disjoint_left.mp (π.supIndep.pairwiseDisjoint hU hV hne)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hTU).1 hx)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hTV).1 hx)
        refine Finset.sum_bij (fun f _ => π.parts.attach.biUnion fun U => f U.1 U.2) ?_ ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun T hT => ?_, fun T hT => ?_⟩
          · obtain ⟨U, _, hTU⟩ := Finset.mem_biUnion.mp hT
            have hT_ed : T ∈ edgesOf U.1 := Finset.mem_powerset.mp (Finset.mem_pi.mp hf U.1 U.2) hTU
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp hT_ed).2⟩
          · obtain ⟨U, _, hTU⟩ := Finset.mem_biUnion.mp hT
            have hT_ed : T ∈ edgesOf U.1 := Finset.mem_powerset.mp (Finset.mem_pi.mp hf U.1 U.2) hTU
            exact ⟨U.1, U.2, Finset.mem_powerset.mp (Finset.mem_filter.mp hT_ed).1⟩
        · intro f₁ hf₁ f₂ hf₂ hEq
          ext U hU T
          have hmem : ∀ (f : ∀ a ∈ π.parts, Finset (Finset (Fin χ))) (hf : f ∈ π.parts.pi fun U => (edgesOf U).powerset),
              T ∈ f U hU ↔ (T ∈ π.parts.attach.biUnion (fun V => f V.1 V.2) ∧ T ∈ edgesOf U) := fun f hf => by
            constructor
            · intro hT; exact ⟨Finset.mem_biUnion.mpr ⟨⟨U, hU⟩, Finset.mem_attach _ _, hT⟩,
                Finset.mem_powerset.mp (Finset.mem_pi.mp hf U hU) hT⟩
            · rintro ⟨hT, hTU⟩
              obtain ⟨V, _, hTV⟩ := Finset.mem_biUnion.mp hT
              have hTV_ed : T ∈ edgesOf V.1 := Finset.mem_powerset.mp (Finset.mem_pi.mp hf V.1 V.2) hTV
              have hVU : V.1 = U := by
                by_contra hne; exact Finset.disjoint_left.mp (hdisj_ed V.2 hU hne) hTV_ed hTU
              cases V; dsimp at hVU; subst hVU; exact hTV
          rw [hmem f₁ hf₁, hmem f₂ hf₂, hEq]
        · intro H hH
          rw [Finset.mem_filter, Finset.mem_powerset] at hH
          refine ⟨fun U _ => H.filter (fun T => T ⊆ U), Finset.mem_pi.mpr fun U _ => Finset.mem_powerset.mpr fun T hT => by
            have ⟨hTH, hTU⟩ := Finset.mem_filter.mp hT
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, (Finset.mem_filter.mp (hH.1 hTH)).2⟩, ?_⟩
          ext T; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨_, hTH, _⟩; exact hTH
          · intro hTH; obtain ⟨U, hU, hTU⟩ := hH.2 T hTH; exact ⟨⟨U, hU⟩, hTH, hTU⟩
        · intro f hf
          symm
          exact Finset.prod_biUnion fun U₁ _ U₂ _ hne => by
            have h1 := Finset.mem_powerset.mp (Finset.mem_pi.mp hf U₁.1 U₁.2)
            have h2 := Finset.mem_powerset.mp (Finset.mem_pi.mp hf U₂.1 U₂.2)
            exact (hdisj_ed U₁.2 U₂.2 (fun h => hne (Subtype.ext h))).mono h1 h2
    simp_rw [hprod_pi, ← mul_assoc, mul_comm _ (∏ q : Fin χ, invGammaCoeff k (j q)), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hpull : (∑ π : Finpartition (Finset.univ : Finset (Fin χ)),
        (-1 : ℝ) ^ (π.parts.card - 1) * (((π.parts.card - 1).factorial : ℝ) *
          if (∀ T ∈ H, ∃ U ∈ π.parts, T ⊆ U) then ∏ T ∈ H, wT T else 0)) =
        (∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin χ)) => ∀ T ∈ H, ∃ U ∈ π.parts, T ⊆ U),
          (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)) * ∏ T ∈ H, wT T := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hpull]
    -- The partitions π coarser than H biject with Finpartition (Fin m) where m = #(connected components of H)!
    let reach (a b : Fin χ) : Prop := Relation.ReflTransGen (fun x y => ∃ T ∈ H, x ∈ T ∧ y ∈ T) a b
    have hreach_symm : ∀ a b, reach a b → reach b a := fun a b hab => by
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih => obtain ⟨T, hT, hy, hz⟩ := hyz; exact Relation.ReflTransGen.head ⟨T, hT, hz, hy⟩ ih
    let compOf (a : Fin χ) : Finset (Fin χ) := Finset.univ.filter (reach a)
    let comps : Finset (Finset (Fin χ)) := Finset.univ.image compOf
    set m := comps.card
    have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨compOf ⟨0, hχ1⟩, Finset.mem_image.mpr ⟨⟨0, hχ1⟩, Finset.mem_univ _, rfl⟩⟩
    let eC : Fin m ≃ {C // C ∈ comps} := (Fintype.equivFinOfCardEq (Fintype.card_coe comps)).symm
    have hcoarse_sum :
        (∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin χ)) => ∀ T ∈ H, ∃ U ∈ π.parts, T ⊆ U),
          (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)) =
        ∑ σ : Finpartition (Finset.univ : Finset (Fin m)),
          (-1 : ℝ) ^ (σ.parts.card - 1) * ((σ.parts.card - 1).factorial : ℝ) := by
      -- Biject σ : Finpartition (Fin m) with coarse π : Finpartition (Fin χ) via merging component blocks!
      have hdisj_c : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
        intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hC₁
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hC₂
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h12 : reach a₁ a₂ := (Finset.mem_filter.mp hx1).2.trans (hreach_symm a₂ x (Finset.mem_filter.mp hx2).2)
        exact hne (by
          ext y; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => (hreach_symm a₁ a₂ h12).trans h, fun h => h12.trans h⟩)
      let lift : Finpartition (Finset.univ : Finset (Fin m)) → Finpartition (Finset.univ : Finset (Fin χ)) := fun σ =>
        { parts := σ.parts.image fun W => W.biUnion fun r => (eC r).1
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B' hB' hne
            obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hB'
            have hWne : W₁ ≠ W₂ := fun h => hne (by rw [h])
            change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨r₁, hr₁, hxr₁⟩ := Finset.mem_biUnion.mp hx1
            obtain ⟨r₂, hr₂, hxr₂⟩ := Finset.mem_biUnion.mp hx2
            have hrne : r₁ ≠ r₂ := fun h => Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint hW₁ hW₂ hWne) hr₁ (h ▸ hr₂)
            exact Finset.disjoint_left.mp (hdisj_c _ (eC r₁).2 _ (eC r₂).2 (fun h => hrne (eC.injective (Subtype.ext h)))) hxr₁ hxr₂
          sup_parts := by
            ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
            let r := eC.symm ⟨compOf x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
            refine ⟨(σ.part r).biUnion fun s => (eC s).1, ⟨σ.part r, σ.part_mem.mpr (Finset.mem_univ r), rfl⟩,
              Finset.mem_biUnion.mpr ⟨r, σ.mem_part (Finset.mem_univ r), ?_⟩⟩
            have : (eC r).1 = compOf x := by simp [r]
            rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
          bot_notMem := fun h => by
            obtain ⟨W, hW, hEq⟩ := Finset.mem_image.mp h
            obtain ⟨r, hr⟩ := finpart_nonempty σ hW
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (eC r).2
            have hm : a ∈ W.biUnion fun s => (eC s).1 := Finset.mem_biUnion.mpr ⟨r, hr, ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
            rw [hEq] at hm; exact Finset.notMem_empty a hm }
      refine (Finset.sum_bij (fun σ _ => lift σ) ?_ ?_ ?_ ?_).symm
      · intro σ _
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun T hT => ?_⟩
        by_cases hTe : T = ∅
        · subst hTe; exact ⟨(lift σ).part ⟨0, hχ1⟩, (lift σ).part_mem.mpr (Finset.mem_univ _), Finset.empty_subset _⟩
        · obtain ⟨a, haT⟩ := Finset.ne_empty_iff_nonempty.mp hTe
          let r := eC.symm ⟨compOf a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
          refine ⟨(σ.part r).biUnion fun s => (eC s).1, Finset.mem_image.mpr ⟨σ.part r, σ.part_mem.mpr (Finset.mem_univ r), rfl⟩,
            fun b hbT => Finset.mem_biUnion.mpr ⟨r, σ.mem_part (Finset.mem_univ r), ?_⟩⟩
          have : (eC r).1 = compOf a := by simp [r]
          rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.single ⟨T, hT, haT, hbT⟩⟩
      · intro σ₁ _ σ₂ _ hEq
        have hp := congrArg Finpartition.parts hEq
        -- Recover W from W.biUnion (eC ·).1 by {r | (eC r).1 ⊆ U}!
        have hrec : ∀ (W : Finset (Fin m)),
            (Finset.univ.filter fun r : Fin m => (eC r).1 ⊆ W.biUnion fun s => (eC s).1) = W := fun W => by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hsub
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (eC r).2
            have ha_in : a ∈ W.biUnion fun s => (eC s).1 := hsub (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
            obtain ⟨s, hsW, has⟩ := Finset.mem_biUnion.mp ha_in
            have hrs : r = s := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_c _ (eC r).2 _ (eC s).2 (fun h => hne (eC.injective (Subtype.ext h))))
                (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩) has
            exact hrs ▸ hsW
          · intro hr x hx; exact Finset.mem_biUnion.mpr ⟨r, hr, hx⟩
        ext W
        have hmem_iff : ∀ σ : Finpartition (Finset.univ : Finset (Fin m)),
            W ∈ σ.parts ↔ (W.biUnion fun s => (eC s).1) ∈ (lift σ).parts := fun σ => by
          dsimp [lift]; simp only [Finset.mem_image]
          exact ⟨fun h => ⟨W, h, rfl⟩, fun ⟨W', hW', hWeq⟩ => by
            have : W' = W := by rw [← hrec W', hWeq, hrec W]
            exact this ▸ hW'⟩
        rw [hmem_iff σ₁, hmem_iff σ₂, hp]
      · intro π hπ
        have hcoarse := (Finset.mem_filter.mp hπ).2
        -- Every component C ∈ comps is contained in a unique part of π!
        have hcomp_in : ∀ (a b : Fin χ), reach a b → π.part a = π.part b := fun a b hab => by
          induction hab with
          | refl => rfl
          | @tail y z _ hyz ih =>
            obtain ⟨T, hT, hyT, hzT⟩ := hyz
            obtain ⟨U, hU, hTU⟩ := hcoarse T hT
            have hpy : π.part y = U := (Finpartition.part_eq_iff_mem π hU).mpr (hTU hyT)
            have hpz : π.part z = U := (Finpartition.part_eq_iff_mem π hU).mpr (hTU hzT)
            rw [ih, hpy, hpz]
        let σ : Finpartition (Finset.univ : Finset (Fin m)) :=
          { parts := π.parts.image fun U => Finset.univ.filter fun r : Fin m => (eC r).1 ⊆ U
            supIndep := by
              rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B' hB' hne
              obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_image.mp hA
              obtain ⟨U₂, hU₂, rfl⟩ := Finset.mem_image.mp hB'
              have hUne : U₁ ≠ U₂ := fun h => hne (by rw [h])
              change Disjoint _ _; rw [Finset.disjoint_left]; intro r hr1 hr2
              obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (eC r).2
              have ha_in : a ∈ (eC r).1 := ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
              exact Finset.disjoint_left.mp (π.supIndep.pairwiseDisjoint hU₁ hU₂ hUne)
                ((Finset.mem_filter.mp hr1).2 ha_in) ((Finset.mem_filter.mp hr2).2 ha_in)
            sup_parts := by
              ext r; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
              obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (eC r).2
              refine ⟨_, ⟨π.part a, π.part_mem.mpr (Finset.mem_univ a), rfl⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩⟩
              rw [← ha] at hb
              have hEq := hcomp_in a b (Finset.mem_filter.mp hb).2
              exact hEq ▸ π.mem_part (Finset.mem_univ b)
            bot_notMem := fun h => by
              obtain ⟨U, hU, hEq⟩ := Finset.mem_image.mp h
              obtain ⟨a, haU⟩ := finpart_nonempty π hU
              let r := eC.symm ⟨compOf a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
              have hmem : r ∈ Finset.univ.filter (fun s : Fin m => (eC s).1 ⊆ U) := by
                rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun b hb => ?_⟩
                have : (eC r).1 = compOf a := by simp [r]
                rw [this] at hb
                have hpa : π.part a = U := (Finpartition.part_eq_iff_mem π hU).mpr haU
                rw [← hpa, hcomp_in a b (Finset.mem_filter.mp hb).2]; exact π.mem_part (Finset.mem_univ b)
              rw [hEq] at hmem; exact Finset.notMem_empty r hmem }
        refine ⟨σ, Finset.mem_univ _, ?_⟩
        ext U; dsimp [lift, σ]; simp only [Finset.mem_image]
        have hrew_U : ∀ V ∈ π.parts, (Finset.univ.filter fun r : Fin m => (eC r).1 ⊆ V).biUnion (fun s => (eC s).1) = V := fun V hV => by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, hr, hxr⟩; exact hr hxr
          · intro hxV
            let r := eC.symm ⟨compOf x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
            have heCr : (eC r).1 = compOf x := by simp [r]
            refine ⟨r, fun b hb => ?_, heCr ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
            rw [heCr] at hb
            have hpx : π.part x = V := (Finpartition.part_eq_iff_mem π hV).mpr hxV
            rw [← hpx, hcomp_in x b (Finset.mem_filter.mp hb).2]; exact π.mem_part (Finset.mem_univ b)
        constructor
        · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩; rw [hrew_U V hV]; exact hV
        · intro hU; exact ⟨Finset.univ.filter fun r : Fin m => (eC r).1 ⊆ U, ⟨U, hU, rfl⟩, hrew_U U hU⟩
      · intro σ _
        dsimp [lift]
        have hinj : Function.Injective (fun W : Finset (Fin m) => W.biUnion fun r => (eC r).1) := fun W₁ W₂ hEq => by
          have hEq' : (W₁.biUnion fun r => (eC r).1) = W₂.biUnion fun r => (eC r).1 := hEq
          ext r; constructor <;> intro hr
          · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (eC r).2
            have ha_in : a ∈ (eC r).1 := by rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
            have ha1 : a ∈ W₁.biUnion fun s => (eC s).1 := Finset.mem_biUnion.mpr ⟨r, hr, ha_in⟩
            rw [hEq'] at ha1
            obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.mp ha1
            have hrs : r = s := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_c _ (eC r).2 _ (eC s).2 (fun h => hne (eC.injective (Subtype.ext h)))) ha_in has
            exact hrs ▸ hs
          · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (eC r).2
            have ha_in : a ∈ (eC r).1 := by rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
            have ha2 : a ∈ W₂.biUnion fun s => (eC s).1 := Finset.mem_biUnion.mpr ⟨r, hr, ha_in⟩
            rw [← hEq'] at ha2
            obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.mp ha2
            have hrs : r = s := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_c _ (eC r).2 _ (eC s).2 (fun h => hne (eC.injective (Subtype.ext h)))) ha_in has
            exact hrs ▸ hs
        rw [Finset.card_image_of_injective _ hinj]
    rw [hcoarse_sum, hpart_alt_sum m hm1]
    have hiff : m = 1 ↔ isConnH H := by
      dsimp [m, comps, isConnH]
      constructor
      · intro hm1' a b
        obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hm1'
        have ha : compOf a = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        have hb : compOf b = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
        have hmem : b ∈ compOf a := by rw [ha, ← hb]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        exact (Finset.mem_filter.mp hmem).2
      · intro hc
        have heq : Finset.univ.image compOf = {Finset.univ} := by
          ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨a, rfl⟩; ext b; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hc a b
          · rintro rfl; refine ⟨⟨0, hχ1⟩, by ext b; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hc ⟨0, hχ1⟩ b⟩
        rw [heq]; simp
    simp only [hiff]; split_ifs <;> ring
  -- Step 5: Bound |kappaCumulant k χ j| using hkappa_hyper + connected_hypergraph_rank_bound + hwT_bd!
  rw [hkappa_hyper, abs_mul]
  have hprod_a_le : |∏ q : Fin χ, invGammaCoeff k (j q)| ≤ (2 : ℝ) ^ i := by
    rw [abs_of_pos (Finset.prod_pos fun q _ => ha_pos (j q) (by have := hj_le {q}; simpa using this))]
    calc ∏ q : Fin χ, invGammaCoeff k (j q)
        ≤ ∏ q : Fin χ, (2 : ℝ) ^ (j q) := by
          gcongr with q _
          · intro q _; exact (ha_pos (j q) (by have := hj_le {q}; simpa using this)).le
          · exact ha_le (j q) (by have := hj_le {q}; simpa using this)
      _ = (2 : ℝ) ^ (∑ q : Fin χ, j q) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (2 : ℝ) ^ i := by rw [(mem_posComp.mp hj).2]
  have hall_card : allEdges.card ≤ 2 ^ i := by
    calc allEdges.card ≤ (Finset.univ : Finset (Fin χ)).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ χ := by simp
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hχi
  have hsum_H_le : |∑ H ∈ allEdges.powerset, if isConnH H then ∏ T ∈ H, wT T else 0| ≤
      ((2 : ℝ) ^ (2 ^ i) * (max 1 C_w) ^ (2 ^ i)) * (k : ℝ) ^ (1 - (χ : ℤ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ H ∈ allEdges.powerset, |if isConnH H then ∏ T ∈ H, wT T else 0|
        ≤ ∑ _H ∈ allEdges.powerset, ((max 1 C_w) ^ (2 ^ i) * (k : ℝ) ^ (1 - (χ : ℤ))) := by
          refine Finset.sum_le_sum fun H hH => ?_
          split_ifs with hconn
          · rw [Finset.abs_prod]
            have hH_card : H.card ≤ 2 ^ i := (Finset.card_le_card (Finset.mem_powerset.mp hH)).trans hall_card
            have hT2 : ∀ T ∈ H, 2 ≤ T.card := fun T hT => (Finset.mem_filter.mp (Finset.mem_powerset.mp hH hT)).2
            have hrank : χ - 1 ≤ ∑ T ∈ H, (T.card - 1) := connected_hypergraph_rank_bound hχ1 H hconn
            have hprod_w : ∏ T ∈ H, |wT T| ≤ (max 1 C_w) ^ H.card * (k : ℝ) ^ (-((∑ T ∈ H, (T.card - 1) : ℕ) : ℤ)) := by
              calc ∏ T ∈ H, |wT T|
                  ≤ ∏ T ∈ H, (C_w * (k : ℝ) ^ (1 - (T.card : ℤ))) := by
                    gcongr with T hT
                    exact hwT_bd T (hT2 T hT)
                _ = C_w ^ H.card * ∏ T ∈ H, (k : ℝ) ^ (1 - (T.card : ℤ)) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const]
                _ ≤ (max 1 C_w) ^ H.card * ∏ T ∈ H, (k : ℝ) ^ (-((T.card - 1 : ℕ) : ℤ)) := by
                    have h1 : C_w ^ H.card ≤ (max 1 C_w) ^ H.card :=
                      pow_le_pow_left₀ (by dsimp [C_w]; positivity) (le_max_right 1 C_w) H.card
                    have h2 : ∏ T ∈ H, (k : ℝ) ^ (1 - (T.card : ℤ)) = ∏ T ∈ H, (k : ℝ) ^ (-((T.card - 1 : ℕ) : ℤ)) :=
                      Finset.prod_congr rfl fun T hT => by
                        have := hT2 T hT; congr 1; omega
                    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => zpow_nonneg hk_pos.le _)
                _ = (max 1 C_w) ^ H.card * (k : ℝ) ^ (-((∑ T ∈ H, (T.card - 1) : ℕ) : ℤ)) := by
                    congr 1
                    have hneg : ∏ T ∈ H, (k : ℝ) ^ (-((T.card - 1 : ℕ) : ℤ)) =
                        (∏ T ∈ H, (k : ℝ) ^ (T.card - 1))⁻¹ := by
                      simp_rw [zpow_neg, zpow_natCast]; rw [Finset.prod_inv_distrib]
                    rw [hneg, Finset.prod_pow_eq_pow_sum, zpow_neg, zpow_natCast]
            have hpow_C : (max 1 C_w) ^ H.card ≤ (max 1 C_w) ^ (2 ^ i) :=
              pow_le_pow_right₀ (le_max_left 1 C_w) hH_card
            have hpow_k : (k : ℝ) ^ (-((∑ T ∈ H, (T.card - 1) : ℕ) : ℤ)) ≤ (k : ℝ) ^ (1 - (χ : ℤ)) := by
              rw [show (1 - (χ : ℤ)) = -((χ - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (pow_pos hk_pos _) (pow_le_pow_right₀ hk_ge1 hrank)
            exact hprod_w.trans (mul_le_mul hpow_C hpow_k (zpow_nonneg hk_pos.le _) (by positivity))
          · rw [abs_zero]; positivity
      _ = ((2 : ℝ) ^ allEdges.card) * ((max 1 C_w) ^ (2 ^ i) * (k : ℝ) ^ (1 - (χ : ℤ))) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ((2 : ℝ) ^ (2 ^ i) * (max 1 C_w) ^ (2 ^ i)) * (k : ℝ) ^ (1 - (χ : ℤ)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hall_card) (by positivity))
            (zpow_nonneg hk_pos.le _)
  calc |∏ q : Fin χ, invGammaCoeff k (j q)| * |∑ H ∈ allEdges.powerset, if isConnH H then ∏ T ∈ H, wT T else 0|
      ≤ (2 : ℝ) ^ i * (((2 : ℝ) ^ (2 ^ i) * (max 1 C_w) ^ (2 ^ i)) * (k : ℝ) ^ (1 - (χ : ℤ))) :=
        mul_le_mul hprod_a_le hsum_H_le (abs_nonneg _) (by positivity)
    _ = C_kap * (k : ℝ) ^ (1 - (χ : ℤ)) := by dsimp [C_kap]; ring

end StsE2E
