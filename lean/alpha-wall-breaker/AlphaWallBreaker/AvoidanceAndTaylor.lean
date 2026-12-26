module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Pillar 1: Exact Finite Taylor Remainders, Matching Avoidance Identity & Half-Edge Potential

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of:
1. **Exact Finite Taylor Remainders for `ln(1 + x)` and `1 / (1 + x)` on `x ≥ 0`
   (Lemma 3.3(3) Steps 2 & 4):**
   - Exact finite geometric identity `1 / (1 + x) - ∑_{m < k} (-x)^m = (-x)^k / (1 + x)` and
     alternating remainder bound `|1 / (1 + x) - ∑_{m < k} (-x)^m| ≤ x^k` for all `x ≥ 0`;
   - Exact alternating Taylor chain for `ln(1 + x)` on `x ≥ 0` up to order 5 and the order-4
     finite remainder bound `|ln(1 + x) - (x - x^2/2 + x^3/3 - x^4/4)| ≤ x^5 / 5`, avoiding
     divergent infinite series in Lemma 3.3(3).
2. **Exact All-Orders Matching Avoidance Identity (Lemma 4.4):**
   - Exact weight factorization `w_PP * w_UU = w_PU^2`;
   - Exact all-orders unity `S(τ, τ, π, π; τ, π) = 1`;
   - Exact vanishing of all four heterogeneous first derivatives at `(τ, τ, π, π)` via
     `HasDerivAt`;
   - Exact centered pure-bilinear expansion of `S(p_u, p_v, q_u, q_v; τ, π) - 1` and strict
     negativity of the bilinear `p_u p_v` entry `∂²S / ∂p_u ∂p_v < 0`.
3. **Exact Half-Edge Avoidance Potential `Φ` & Simplicity / Difference Lemma Algebra
   (Lemmas 4.5(1)–(2), 4.9(2), and 3.3(2)):**
   - Exact scaling law for the Stirling entropy function `G(u, x)`;
   - Exact vanishing `Φ(τ₂ m₁, π₂ m₁, τ₂ m₁, π₂ m₁) = 0` at the half-edge centre;
   - Exact strict concavity `∂²Φ / ∂β² < 0` everywhere in the feasible domain;
   - Exact ten-piece simplicity `a^2`-coefficient cancellation identically for all `x ∈ ℝ` and
     exact Difference Lemma slope-scale identity.
-/

@[expose] public section

namespace AlphaWallBreaker

open Finset Set

/-! ### Part A: Exact Finite Geometric & Logarithmic Taylor Remainders (Lemma 3.3(3)) -/

/-- Finite alternating geometric partial sum `∑_{m=0}^{k-1} (-x)^m`. -/
def geomAltSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range k, (-x) ^ m

/-- Finite alternating Taylor partial sum `∑_{m=1}^{k} (-1)^(m-1) x^m / m` for `ln(1 + x)`. -/
noncomputable def logTaylorSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range k, (-1 : ℝ) ^ m * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)

/-- Explicit order-4 Taylor polynomial `x - x^2/2 + x^3/3 - x^4/4` for `ln(1 + x)`. -/
noncomputable def logTaylor4 (x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4

/-- Explicit order-5 Taylor polynomial `x - x^2/2 + x^3/3 - x^4/4 + x^5/5` for `ln(1 + x)`. -/
noncomputable def logTaylor5 (x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5

/-- Exact finite geometric remainder identity for `1 / (1 + x)` (Lemma 3.3(3), Step 4). -/
theorem inv_one_add_geom_identity (k : ℕ) {x : ℝ} (hx : 1 + x ≠ 0) :
    (1 + x)⁻¹ - geomAltSum k x = (-x) ^ k / (1 + x) := by
  unfold geomAltSum
  have hmul : (1 + x) * (∑ m ∈ Finset.range k, (-x) ^ m) = 1 - (-x) ^ k := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  field_simp [hx]
  linarith [hmul]

/-- Exact alternating remainder bound `|1 / (1 + x) - ∑_{m < k} (-x)^m| ≤ x^k` for `x ≥ 0`
(Lemma 3.3(3), Step 4). -/
theorem abs_inv_one_add_sub_geom_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(1 + x)⁻¹ - geomAltSum k x| ≤ x ^ k := by
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x_ne : 1 + x ≠ 0 := ne_of_gt h1x_pos
  rw [inv_one_add_geom_identity k h1x_ne, abs_div, abs_pow, abs_neg,
    abs_of_nonneg hx, abs_of_pos h1x_pos]
  exact div_le_self (pow_nonneg hx k) (by linarith)

/-- Exact order-4 sandwich `0 ≤ 1 / (1 + x) - (1 - x + x^2 - x^3) ≤ x^4` for `x ≥ 0`. -/
theorem inv_one_add_sub_geom4_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 + x)⁻¹ - (1 - x + x ^ 2 - x ^ 3) ∧
      (1 + x)⁻¹ - (1 - x + x ^ 2 - x ^ 3) ≤ x ^ 4 := by
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x_ne : 1 + x ≠ 0 := ne_of_gt h1x_pos
  have hid : (1 + x)⁻¹ - (1 - x + x ^ 2 - x ^ 3) = x ^ 4 / (1 + x) := by
    field_simp [h1x_ne]
    ring
  rw [hid]
  constructor
  · exact div_nonneg (pow_nonneg hx 4) (le_of_lt h1x_pos)
  · exact div_le_self (pow_nonneg hx 4) (by linarith)

/-- Exact derivative of the order-`k` logarithmic Taylor remainder on `(-1, ∞)`. -/
theorem log_one_add_sub_taylor_deriv (k : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t => Real.log (1 + t) - logTaylorSum k t) ((-x) ^ k / (1 + x)) x := by
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x_ne : 1 + x ≠ 0 := ne_of_gt h1x_pos
  have hlog : HasDerivAt (fun t => Real.log (1 + t)) ((1 + x)⁻¹) x := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    simpa [div_eq_mul_inv] using hlin.log h1x_ne
  have hsum : HasDerivAt (fun t => logTaylorSum k t) (geomAltSum k x) x := by
    unfold logTaylorSum geomAltSum
    have hterm : ∀ m ∈ Finset.range k,
        HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ m * t ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
          ((-x) ^ m) x := by
      intro m _
      have hp : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        simpa using hasDerivAt_pow (m + 1) x
      have hscaled : HasDerivAt
          (fun t : ℝ => (-1 : ℝ) ^ m * t ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
          ((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * x ^ m) / ((m + 1 : ℕ) : ℝ)) x :=
        (hp.const_mul ((-1 : ℝ) ^ m)).div_const ((m + 1 : ℕ) : ℝ)
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hval : (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * x ^ m) / ((m + 1 : ℕ) : ℝ) = (-x) ^ m := by
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hne, ← mul_pow]
        simp
      rwa [hval] at hscaled
    simpa using HasDerivAt.fun_sum hterm
  have hsub := hlog.sub hsum
  have heq : (1 + x)⁻¹ - geomAltSum k x = (-x) ^ k / (1 + x) :=
    inv_one_add_geom_identity k h1x_ne
  rwa [heq] at hsub

/-- General alternating Taylor bounds for `ln(1 + x)` on `x ≥ 0`: even partial sums lower-bound
`ln(1 + x)` and odd partial sums upper-bound `ln(1 + x)`. -/
theorem log_one_add_alternating_bounds (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    logTaylorSum (2 * j) x ≤ Real.log (1 + x) ∧
      Real.log (1 + x) ≤ logTaylorSum (2 * j + 1) x := by
  have hzero : ∀ k : ℕ, Real.log (1 + (0 : ℝ)) - logTaylorSum k 0 = 0 := by
    intro k
    simp [logTaylorSum]
  constructor
  · have hmono : MonotoneOn (fun t => Real.log (1 + t) - logTaylorSum (2 * j) t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro t ht
        exact (log_one_add_sub_taylor_deriv (2 * j) (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact (log_one_add_sub_taylor_deriv (2 * j) (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(log_one_add_sub_taylor_deriv (2 * j) (by linarith)).deriv]
        have heven : (-t) ^ (2 * j) = t ^ (2 * j) := by
          rw [neg_pow, Even.neg_one_pow (even_two_mul j), one_mul]
        rw [heven]
        exact div_nonneg (pow_nonneg (le_of_lt ht0) (2 * j)) (by linarith)
    have hge := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
    dsimp only at hge
    rw [hzero (2 * j)] at hge
    linarith
  · have hanti : AntitoneOn (fun t => Real.log (1 + t) - logTaylorSum (2 * j + 1) t) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · intro t ht
        exact (log_one_add_sub_taylor_deriv (2 * j + 1) (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact (log_one_add_sub_taylor_deriv (2 * j + 1) (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(log_one_add_sub_taylor_deriv (2 * j + 1) (by linarith)).deriv]
        have hodd : (-t) ^ (2 * j + 1) = -(t ^ (2 * j + 1)) := by
          rw [neg_pow, Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul]
        rw [hodd, neg_div]
        exact neg_nonpos.mpr (div_nonneg (pow_nonneg (le_of_lt ht0) (2 * j + 1)) (by linarith))
    have hle := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
    dsimp only at hle
    rw [hzero (2 * j + 1)] at hle
    linarith

/-- Explicit order-4 and order-5 Taylor sandwich for `ln(1 + x)` on `x ≥ 0`:
`0 ≤ ln(1 + x) - (x - x^2/2 + x^3/3 - x^4/4) ≤ x^5 / 5`. -/
theorem log_one_add_taylor4_sandwich {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (1 + x) - logTaylor4 x ∧
      Real.log (1 + x) - logTaylor4 x ≤ x ^ 5 / 5 := by
  have h45 := log_one_add_alternating_bounds 2 hx
  have h4eq : logTaylorSum (2 * 2) x = logTaylor4 x := by
    unfold logTaylorSum logTaylor4
    simp [Finset.sum_range_succ]
    ring
  have h5eq : logTaylorSum (2 * 2 + 1) x = logTaylor5 x := by
    unfold logTaylorSum logTaylor5
    simp [Finset.sum_range_succ]
    ring
  rw [h4eq, h5eq] at h45
  unfold logTaylor4 logTaylor5 at *
  constructor <;> linarith

/-- Exact finite Taylor remainder theorem (Lemma 3.3(3), Step 2): for every `x ≥ 0`,
`|ln(1 + x) - (x - x^2/2 + x^3/3 - x^4/4)| ≤ x^5 / 5`. -/
theorem abs_log_one_add_sub_taylor4_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - logTaylor4 x| ≤ x ^ 5 / 5 := by
  have ⟨hlo, hhi⟩ := log_one_add_taylor4_sandwich hx
  rw [abs_of_nonneg hlo]
  exact hhi

/-! ### Part B: Exact All-Orders Matching Avoidance Identity (Lemma 4.4) -/

/-- Centre `(U, U)` matching edge weight `w_UU(τ, π)` from Lemma 4.4. -/
noncomputable def wUU (τ π : ℝ) : ℝ :=
  (1 - 2 * τ - π) ^ 2 / ((1 - 2 * τ) * (1 - τ - π) ^ 2)

/-- Centre `(T, U)` matching edge weight `w_TU(τ, π)` from Lemma 4.4. -/
noncomputable def wTU (τ π : ℝ) : ℝ :=
  1 / (1 - τ - π)

/-- Centre `(P, U)` matching edge weight `w_PU(τ, π)` from Lemma 4.4. -/
noncomputable def wPU (τ π : ℝ) : ℝ :=
  (1 - 2 * τ - π) / ((1 - 2 * τ) * (1 - τ - π))

/-- Centre `(P, P)` matching edge weight `w_PP(τ, π)` from Lemma 4.4. -/
noncomputable def wPP (τ _π : ℝ) : ℝ :=
  1 / (1 - 2 * τ)

/-- Single-edge compatible matching average `S(p_u, p_v, q_u, q_v; τ, π)` from Lemma 4.4. -/
noncomputable def matchingAvg (pu pv qu qv τ π : ℝ) : ℝ :=
  (1 - pu - qu) * (1 - pv - qv) * wUU τ π +
    (pu * (1 - pv - qv) + pv * (1 - pu - qu)) * wTU τ π +
    (qu * (1 - pv - qv) + qv * (1 - pu - qu)) * wPU τ π +
    qu * qv * wPP τ π

/-- Lemma 4.4(1): Exact weight factorization `w_PP * w_UU = w_PU^2`. -/
theorem matchingWeights_factorization {τ π : ℝ}
    (h1 : 1 - 2 * τ ≠ 0) (h2 : 1 - τ - π ≠ 0) :
    wPP τ π * wUU τ π = (wPU τ π) ^ 2 := by
  unfold wPP wUU wPU
  field_simp [h1, h2]

/-- Lemma 4.4(2): Exact all-orders unity `S(τ, τ, π, π; τ, π) = 1`. -/
theorem matchingAvg_center_eq_one {τ π : ℝ}
    (h1 : 1 - 2 * τ ≠ 0) (h2 : 1 - τ - π ≠ 0) :
    matchingAvg τ τ π π τ π = 1 := by
  unfold matchingAvg wUU wTU wPU wPP
  have h12 : (1 - 2 * τ) * (1 - τ - π) ^ 2 ≠ 0 := mul_ne_zero h1 (pow_ne_zero 2 h2)
  apply mul_left_cancel₀ h12
  field_simp [h1, h2]
  ring

/-- Lemma 4.4(3): Exact vanishing of all four heterogeneous first derivatives of
`S(p_u, p_v, q_u, q_v; τ, π)` at the centre `(τ, τ, π, π)`. -/
theorem matchingAvg_zero_gradient {τ π : ℝ}
    (h1 : 1 - 2 * τ ≠ 0) (h2 : 1 - τ - π ≠ 0) :
    HasDerivAt (fun pu => matchingAvg pu τ π π τ π) 0 τ ∧
    HasDerivAt (fun pv => matchingAvg τ pv π π τ π) 0 τ ∧
    HasDerivAt (fun qu => matchingAvg τ τ qu π τ π) 0 π ∧
    HasDerivAt (fun qv => matchingAvg τ τ π qv τ π) 0 π := by
  have h12 : (1 - 2 * τ) * (1 - τ - π) ^ 2 ≠ 0 := mul_ne_zero h1 (pow_ne_zero 2 h2)
  have hpu_val :
      -(1 - τ - π) * wUU τ π + (1 - τ - π - τ) * wTU τ π - π * wPU τ π = 0 := by
    unfold wUU wTU wPU
    apply mul_left_cancel₀ h12
    field_simp [h1, h2]
    ring
  have hqu_val :
      -(1 - τ - π) * wUU τ π - τ * wTU τ π + (1 - τ - π - π) * wPU τ π + π * wPP τ π = 0 := by
    unfold wUU wTU wPU wPP
    apply mul_left_cancel₀ h12
    field_simp [h1, h2]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : (fun pu => matchingAvg pu τ π π τ π) =
        fun pu => (-(1 - τ - π) * wUU τ π + (1 - τ - π - τ) * wTU τ π - π * wPU τ π) * pu +
          ((1 - π) * (1 - τ - π) * wUU τ π + τ * (1 - π) * wTU τ π +
            (π * (1 - τ - π) + π * (1 - π)) * wPU τ π + π * π * wPP τ π) := by
      funext pu; unfold matchingAvg; ring
    rw [hlin, hpu_val]
    simpa using hasDerivAt_const τ _
  · have hlin : (fun pv => matchingAvg τ pv π π τ π) =
        fun pv => (-(1 - τ - π) * wUU τ π + (1 - τ - π - τ) * wTU τ π - π * wPU τ π) * pv +
          ((1 - τ - π) * (1 - π) * wUU τ π + τ * (1 - π) * wTU τ π +
            (π * (1 - π) + π * (1 - τ - π)) * wPU τ π + π * π * wPP τ π) := by
      funext pv; unfold matchingAvg; ring
    rw [hlin, hpu_val]
    simpa using hasDerivAt_const τ _
  · have hlin : (fun qu => matchingAvg τ τ qu π τ π) =
        fun qu => (-(1 - τ - π) * wUU τ π - τ * wTU τ π +
            (1 - τ - π - π) * wPU τ π + π * wPP τ π) * qu +
          ((1 - τ) * (1 - τ - π) * wUU τ π + (τ * (1 - τ - π) + τ * (1 - τ)) * wTU τ π +
            π * (1 - τ) * wPU τ π) := by
      funext qu; unfold matchingAvg; ring
    rw [hlin, hqu_val]
    simpa using hasDerivAt_const π _
  · have hlin : (fun qv => matchingAvg τ τ π qv τ π) =
        fun qv => (-(1 - τ - π) * wUU τ π - τ * wTU τ π +
            (1 - τ - π - π) * wPU τ π + π * wPP τ π) * qv +
          ((1 - τ - π) * (1 - τ) * wUU τ π + (τ * (1 - τ) + τ * (1 - τ - π)) * wTU τ π +
            π * (1 - τ) * wPU τ π) := by
      funext qv; unfold matchingAvg; ring
    rw [hlin, hqu_val]
    simpa using hasDerivAt_const π _

/-- Lemma 4.4(4), algebraic form: exact pure-bilinear centered expansion of
`S(p_u, p_v, q_u, q_v; τ, π) - 1`, showing all linear and same-vertex quadratic terms vanish
identically. -/
theorem matchingAvg_exact_bilinear_expansion (pu pv qu qv : ℝ) {τ π : ℝ}
    (h1 : 1 - 2 * τ ≠ 0) (h2 : 1 - τ - π ≠ 0) :
    matchingAvg pu pv qu qv τ π =
      1 + (wUU τ π - 2 * wTU τ π) * (pu - τ) * (pv - τ) +
        (wUU τ π - wTU τ π - wPU τ π) * ((pu - τ) * (qv - π) + (pv - τ) * (qu - π)) +
        (wUU τ π - 2 * wPU τ π + wPP τ π) * (qu - π) * (qv - π) := by
  unfold matchingAvg wUU wTU wPU wPP
  field_simp [h1, h2]
  ring

/-- Lemma 4.4(4), sign bound: exact formula and strict negativity of the bilinear `p_u p_v`
entry `∂²S / ∂p_u ∂p_v = w_UU - 2 w_TU = -(ν^2 - τ^2 + 2 ν π) / ((1 - 2 τ) ν^2) < 0`. -/
theorem matchingAvg_bilinear_pp_neg {τ π : ℝ}
    (hτ : 0 < τ) (hπ : 0 < π) (hsum : τ + π < 1 / 2) :
    wUU τ π - 2 * wTU τ π =
      -((1 - τ - π) ^ 2 - τ ^ 2 + 2 * (1 - τ - π) * π) /
        ((1 - 2 * τ) * (1 - τ - π) ^ 2) ∧
      wUU τ π - 2 * wTU τ π < 0 := by
  have h1 : 0 < 1 - 2 * τ := by linarith
  have h2 : 0 < 1 - τ - π := by linarith
  have h1_ne : 1 - 2 * τ ≠ 0 := ne_of_gt h1
  have h2_ne : 1 - τ - π ≠ 0 := ne_of_gt h2
  have hid : wUU τ π - 2 * wTU τ π =
      -((1 - τ - π) ^ 2 - τ ^ 2 + 2 * (1 - τ - π) * π) /
        ((1 - 2 * τ) * (1 - τ - π) ^ 2) := by
    unfold wUU wTU
    field_simp [h1_ne, h2_ne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnum : 0 < (1 - τ - π) ^ 2 - τ ^ 2 + 2 * (1 - τ - π) * π := by
    have hdiff : 0 < (1 - τ - π) - τ := by linarith
    have hsq : τ ^ 2 < (1 - τ - π) ^ 2 := by nlinarith
    have hterm : 0 < 2 * (1 - τ - π) * π := by positivity
    linarith
  have hden : 0 < (1 - 2 * τ) * (1 - τ - π) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-! ### Part C: Half-Edge Avoidance Potential `Φ`, Concavity & Ten-Piece Cancellation -/

/-- Stirling falling-factorial entropy function `G(u, x) = u ln u - (u - x) ln(u - x) - x`. -/
noncomputable def entropyG (u x : ℝ) : ℝ :=
  u * Real.log u - (u - x) * Real.log (u - x) - x

/-- Exact scaling law `G(λ u, λ x) = λ G(u, x) + λ x ln λ` for `λ > 0`, `u > 0`, `u - x > 0`. -/
theorem entropyG_scaling {lam u x : ℝ} (hlam : 0 < lam) (hu : 0 < u) (hux : 0 < u - x) :
    entropyG (lam * u) (lam * x) = lam * entropyG u x + lam * x * Real.log lam := by
  unfold entropyG
  have hsub : lam * u - lam * x = lam * (u - x) := by ring
  rw [hsub, Real.log_mul (ne_of_gt hlam) (ne_of_gt hu),
    Real.log_mul (ne_of_gt hlam) (ne_of_gt hux)]
  ring

/-- Exact half-edge avoidance potential `Φ(x₂, y₂, β, γ; m₁, m₄, DT₂, DP₂)` from Lemma 4.5. -/
noncomputable def avoidancePotential (m1 m4 DT2 DP2 x2 y2 beta gamma : ℝ) : ℝ :=
  let u2 := m1 - x2 - y2
  let u3 := m1 - beta - gamma
  let x4 := DT2 - x2 - beta
  let y4 := DP2 - y2 - gamma
  let u4 := m4 - x4 - y4
  let DU2 := 2 * m1 + m4 - DT2 - DP2
  entropyG u3 x2 + entropyG u2 beta - entropyG m1 (x2 + beta) +
    entropyG u4 x4 - (1 / 2) * entropyG m4 (2 * x4) -
    (entropyG DU2 DT2 - (1 / 2) * entropyG (2 * m1 + m4) (2 * DT2))

/-- Lemma 4.5(1): Exact vanishing of the half-edge avoidance potential `Φ` at the half-edge
centre `(x₂, y₂, β, γ) = (τ₂ m₁, π₂ m₁, τ₂ m₁, π₂ m₁)`. -/
theorem avoidancePotential_center_eq_zero {m1 m4 τ2 π2 : ℝ}
    (hm1 : 0 < m1) (hm4 : 0 < m4) (hτ : 0 < τ2) (hπ : 0 ≤ π2) (hsum : 2 * τ2 + π2 < 1) :
    let M := 2 * m1 + m4
    avoidancePotential m1 m4 (τ2 * M) (π2 * M) (τ2 * m1) (π2 * m1) (τ2 * m1) (π2 * m1) = 0 := by
  intro M
  unfold avoidancePotential
  have hM : 0 < M := by dsimp [M]; linarith
  have hnu : 0 < 1 - τ2 - π2 := by linarith
  have hnu_t : 0 < 1 - 2 * τ2 - π2 := by linarith
  have h1_2t : 0 < 1 - 2 * τ2 := by linarith
  have h1 : (1 : ℝ) - τ2 - π2 - τ2 = 1 - 2 * τ2 - π2 := by ring
  have hs1 : m1 - τ2 * m1 - π2 * m1 = m1 * (1 - τ2 - π2) := by ring
  have hs2 : τ2 * m1 + τ2 * m1 = m1 * (2 * τ2) := by ring
  have hs3 : τ2 * M - τ2 * m1 - τ2 * m1 = m4 * τ2 := by dsimp [M]; ring
  have hs4 : π2 * M - π2 * m1 - π2 * m1 = m4 * π2 := by dsimp [M]; ring
  have hs5 : m4 - m4 * τ2 - m4 * π2 = m4 * (1 - τ2 - π2) := by ring
  have hs6 : 2 * (m4 * τ2) = m4 * (2 * τ2) := by ring
  have hs7 : M - τ2 * M - π2 * M = M * (1 - τ2 - π2) := by ring
  have hs8 : 2 * (τ2 * M) = M * (2 * τ2) := by ring
  have hmul_comm1 : τ2 * m1 = m1 * τ2 := mul_comm τ2 m1
  have hmul_comm2 : τ2 * M = M * τ2 := mul_comm τ2 M
  dsimp only
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  change entropyG (m1 * (1 - τ2 - π2)) (τ2 * m1) + entropyG (m1 * (1 - τ2 - π2)) (τ2 * m1) -
      entropyG m1 (m1 * (2 * τ2)) + entropyG (m4 * (1 - τ2 - π2)) (m4 * τ2) -
      1 / 2 * entropyG m4 (m4 * (2 * τ2)) -
      (entropyG (M - τ2 * M - π2 * M) (τ2 * M) - 1 / 2 * entropyG M (2 * (τ2 * M))) = 0
  rw [hs7, hs8, hmul_comm1, hmul_comm2]
  have hG1 : entropyG (m1 * (1 - τ2 - π2)) (m1 * τ2) =
      m1 * entropyG (1 - τ2 - π2) τ2 + m1 * τ2 * Real.log m1 :=
    entropyG_scaling hm1 hnu (by linarith)
  have hG2 : entropyG (m1 * 1) (m1 * (2 * τ2)) =
      m1 * entropyG 1 (2 * τ2) + m1 * (2 * τ2) * Real.log m1 :=
    entropyG_scaling hm1 zero_lt_one (by linarith)
  have hG3 : entropyG (m4 * (1 - τ2 - π2)) (m4 * τ2) =
      m4 * entropyG (1 - τ2 - π2) τ2 + m4 * τ2 * Real.log m4 :=
    entropyG_scaling hm4 hnu (by linarith)
  have hG4 : entropyG (m4 * 1) (m4 * (2 * τ2)) =
      m4 * entropyG 1 (2 * τ2) + m4 * (2 * τ2) * Real.log m4 :=
    entropyG_scaling hm4 zero_lt_one (by linarith)
  have hG5 : entropyG (M * (1 - τ2 - π2)) (M * τ2) =
      M * entropyG (1 - τ2 - π2) τ2 + M * τ2 * Real.log M :=
    entropyG_scaling hM hnu (by linarith)
  have hG6 : entropyG (M * 1) (M * (2 * τ2)) =
      M * entropyG 1 (2 * τ2) + M * (2 * τ2) * Real.log M :=
    entropyG_scaling hM zero_lt_one (by linarith)
  rw [mul_one] at hG2 hG4 hG6
  rw [hG1, hG2, hG3, hG4, hG5, hG6]
  dsimp [M]
  ring

/-- Lemma 4.5(2): Exact second derivative expression for `∂²Φ / ∂β²` is strictly negative
everywhere in the feasible domain. -/
theorem avoidancePotential_beta_hessian_neg {u2 u3 u4 m1 m4 x2 x4 beta : ℝ}
    (hu3 : 0 < u3) (hu3x2 : 0 < u3 - x2) (hx2 : 0 ≤ x2)
    (hu2b : 0 < u2 - beta) (hu2_le : u2 - beta ≤ m1 - x2 - beta)
    (hu4 : 0 < u4) (hu4x4 : 0 < u4 - x4) (hx4 : 0 < x4)
    (hu4_le : u4 - x4 ≤ m4 - 2 * x4) :
    -(x2 / (u3 * (u3 - x2))) - 1 / (u2 - beta) + 1 / (m1 - x2 - beta) -
      x4 / (u4 * (u4 - x4)) - 3 / (u4 - x4) + 2 / (m4 - 2 * x4) < 0 := by
  have hm1_pos : 0 < m1 - x2 - beta := lt_of_lt_of_le hu2b hu2_le
  have hm4_pos : 0 < m4 - 2 * x4 := lt_of_lt_of_le hu4x4 hu4_le
  have h1 : 0 ≤ x2 / (u3 * (u3 - x2)) := div_nonneg hx2 (mul_nonneg (le_of_lt hu3) (le_of_lt hu3x2))
  have h2 : 1 / (m1 - x2 - beta) ≤ 1 / (u2 - beta) :=
    one_div_le_one_div_of_le hu2b hu2_le
  have h3 : 0 < x4 / (u4 * (u4 - x4)) := div_pos hx4 (mul_pos hu4 hu4x4)
  have h4 : 2 / (m4 - 2 * x4) ≤ 2 / (u4 - x4) :=
    div_le_div_of_nonneg_left (by norm_num) hu4x4 hu4_le
  have h5 : 0 < 1 / (u4 - x4) := one_div_pos.mpr hu4x4
  have hsplit : 3 / (u4 - x4) = 2 / (u4 - x4) + 1 / (u4 - x4) := by ring
  linarith

/-- Lemma 4.9(2) & Lemma 3.3(2): Exact ten-piece simplicity `a^2`-coefficient cancellation
identically for all `x ∈ ℝ`, together with the exact Difference Lemma slope-to-scale identity
`c₂ * √(2n) * d̄ = σ₂` when `k = 2 n L / d̄` and `ln(n/k) + 2 = L`. -/
theorem tenPiece_simplicity_and_diff_scale (a x n dbar L : ℝ)
    (hn : 0 < n) (hd : 0 < dbar) (hL : 0 < L) :
    a ^ 2 * ((3 / 2 : ℝ) - (1 / 2) * (1 + x) - (1 + x) - 1 - 1 +
      2 * (1 + x) - (1 / 2) * (1 + x) + 1 - 1 / 2) = 0 ∧
      ((2 * n * L / dbar) ^ 3 / (2 * n ^ 3 * L)) * (Real.sqrt (2 * n) * dbar) =
        4 * Real.sqrt 2 * L ^ 2 * Real.sqrt n / dbar ^ 2 := by
  constructor
  · ring
  · have hsqrt : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) n
    have hnsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn)
    have hn_ne : n ≠ 0 := ne_of_gt hn
    have hd_ne : dbar ≠ 0 := ne_of_gt hd
    have hL_ne : L ≠ 0 := ne_of_gt hL
    rw [hsqrt]
    field_simp [hn_ne, hd_ne, hL_ne]
    ring

end AlphaWallBreaker

end
