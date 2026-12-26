module

public import AlphaWallBreaker.AvoidanceAndTaylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Pillar 3: Annealed-vs-Quenched Cancellation, `S_4 - 3 S_2^2 / n` Cumulant & Poisson LD Profile

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of the algebraic cancellations and Poisson
large-deviation bounds underlying Lemma 3.3(3) and Section 3.1 (the probabilistic Steps 3–4
comparison argument itself remains proved on paper):
1. **Trial-Point Algebra & Exact Fifth-Order Cancellation (Lemma 3.3(3), Step 2):**
   - Exact stationarity `-g'(α₀) = θ₀ = -ln(1 - ρ)` at `α₀ = ρ / (1 + ρ)`;
   - Exact closed-form evaluation of `g(α₀) + θ₀(α₀ - ρ)`, the `y₀` entropy term, and the
     `m`-th Poisson moment factor `y₀^m M_m(θ₀) = (ρ/(1-ρ))^m exp(d̄((1-ρ)^m - 1 + mρ))`;
   - Exact fourth-order and fifth-order algebraic cancellation (`-d̄ρ^5 + d̄ρ^5 = 0`), leaving the
     exact leading annealed-vs-quenched shift `(1/4) ρ^6 d̄^2`;
   - Exact conversion identity `(1/4) ρ^6 n d̄^2 = (1/2) (ln(n/k) + 2)^2 σ₂^2`.
2. **Exact Fourth-Cumulant Algebraic Identity `S_4 - 3 S_2^2 / n` (Section 3.1):**
   - Exact derivation of the cubic shift in `Δ̄_T = ∑_v p_v δ_v` from the logistic expansion and
     exact mean-zero constraint `∑_v δ_v = 0`, showing both the leading-order
     `-(ρ/6) θ^3 (S_4 - 3 S_2^2 / n)` cumulant and the exact all-orders-in-`ρ` identity;
   - Exact cancellation `S_4 - 3 S_2^2 / n = n d̄` for Poisson-like central moments.
3. **Poisson-Hit Large-Deviation Profile & Joint `(κ̄, r)` Algebraic Cancellation (Lemma 3.3(3), Steps 3–4):**
   - Exact cancellation of `± (1/2) n a κ̄^2`, `± 2 r^2 a / n`, and the coverage–`r` coupling
     `± 2 r a κ̄` via unified completion of squares;
   - Exact finite-deviation quadratic profile bounds for the Poisson KL divergence
     `(M + y) ln(1 + y/M) - y` on `y ≥ 0` and on `|y| ≤ M / 2`.
-/

@[expose] public section

namespace AlphaWallBreaker

open Finset Set

/-! ### Part A: Trial-Point Algebra & Fifth-Order Cancellation (Lemma 3.3(3), Step 2) -/

/-- Per-edge avoidance free energy `g(α) = (1 - α) ln(1 - α) - (1/2)(1 - 2α) ln(1 - 2α)`. -/
noncomputable def gAvoid (α : ℝ) : ℝ :=
  (1 - α) * Real.log (1 - α) - (1 / 2) * (1 - 2 * α) * Real.log (1 - 2 * α)

/-- Trial point `α₀(ρ) = ρ / (1 + ρ)` from Lemma 3.3(3), Step 2. -/
noncomputable def alphaTrial (ρ : ℝ) : ℝ :=
  ρ / (1 + ρ)

/-- Trial tilt `θ₀(ρ) = -ln(1 - ρ)` from Lemma 3.3(3), Step 2. -/
noncomputable def thetaTrial (ρ : ℝ) : ℝ :=
  -Real.log (1 - ρ)

/-- Trial fugacity `y₀(ρ, d̄) = (ρ / (1 - ρ)) exp(d̄ (ρ + ln(1 - ρ)))`. -/
noncomputable def yTrial (ρ dbar : ℝ) : ℝ :=
  (ρ / (1 - ρ)) * Real.exp (dbar * (ρ + Real.log (1 - ρ)))

/-- Centered Poisson MGF `M_m(θ; d̄) = exp(d̄ (exp(-m θ) - 1 + m θ))`. -/
noncomputable def poissonCenteredMGF (dbar θ : ℝ) (m : ℕ) : ℝ :=
  Real.exp (dbar * (Real.exp (-(m : ℝ) * θ) - 1 + (m : ℝ) * θ))

/-- Exact stationarity `-g'(α₀) = θ₀ = -ln(1 - ρ)` at the trial point `α₀ = ρ / (1 + ρ)`. -/
theorem gAvoid_deriv_at_alphaTrial {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasDerivAt gAvoid (-thetaTrial ρ) (alphaTrial ρ) := by
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := by linarith
  have h1a : 1 - alphaTrial ρ = 1 / (1 + ρ) := by
    unfold alphaTrial; field_simp [ne_of_gt h1p]; ring
  have h2a : 1 - 2 * alphaTrial ρ = (1 - ρ) / (1 + ρ) := by
    unfold alphaTrial; field_simp [ne_of_gt h1p]; ring
  have h1a_ne : 1 - alphaTrial ρ ≠ 0 := by rw [h1a]; positivity
  have h2a_ne : 1 - 2 * alphaTrial ρ ≠ 0 := by rw [h2a]; positivity
  have ha1 : HasDerivAt (fun α : ℝ => 1 - α) (-1) (alphaTrial ρ) := by
    simpa using (hasDerivAt_id (alphaTrial ρ)).const_sub 1
  have ha2 : HasDerivAt (fun α : ℝ => 1 - 2 * α) (-2) (alphaTrial ρ) := by
    simpa using ((hasDerivAt_id (alphaTrial ρ)).const_mul 2).const_sub 1
  have ht1 : HasDerivAt (fun α : ℝ => (1 - α) * Real.log (1 - α))
      ((-1) * Real.log (1 - alphaTrial ρ) + (1 - alphaTrial ρ) * ((-1) / (1 - alphaTrial ρ)))
      (alphaTrial ρ) :=
    ha1.mul (ha1.log h1a_ne)
  have ht2 : HasDerivAt (fun α : ℝ => (1 - 2 * α) * Real.log (1 - 2 * α))
      ((-2) * Real.log (1 - 2 * alphaTrial ρ) +
        (1 - 2 * alphaTrial ρ) * ((-2) / (1 - 2 * alphaTrial ρ)))
      (alphaTrial ρ) :=
    ha2.mul (ha2.log h2a_ne)
  have heq_f : gAvoid = fun α => (1 - α) * Real.log (1 - α) -
      (1 / 2) * ((1 - 2 * α) * Real.log (1 - 2 * α)) := by
    funext α; unfold gAvoid; ring
  rw [heq_f]
  have hcomb := ht1.sub (ht2.const_mul (1 / 2))
  have hval :
      ((-1) * Real.log (1 - alphaTrial ρ) + (1 - alphaTrial ρ) * ((-1) / (1 - alphaTrial ρ))) -
        1 / 2 * ((-2) * Real.log (1 - 2 * alphaTrial ρ) +
          (1 - 2 * alphaTrial ρ) * ((-2) / (1 - 2 * alphaTrial ρ))) =
      -thetaTrial ρ := by
    have c1 : (1 - alphaTrial ρ) * ((-1) / (1 - alphaTrial ρ)) = -1 := by field_simp [h1a_ne]
    have c2 : (1 - 2 * alphaTrial ρ) * ((-2) / (1 - 2 * alphaTrial ρ)) = -2 := by field_simp [h2a_ne]
    rw [c1, c2, h1a, h2a,
      Real.log_div one_ne_zero (ne_of_gt h1p), Real.log_one,
      Real.log_div (ne_of_gt h1m) (ne_of_gt h1p)]
    unfold thetaTrial
    ring
  rwa [hval] at hcomb

/-- Exact closed-form evaluation of `d̄ [g(α₀) + θ₀(α₀ - ρ)]` at the trial point
(Lemma 3.3(3), Step 2). -/
theorem trial_point_base_identity {ρ dbar : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    dbar * (gAvoid (alphaTrial ρ) + thetaTrial ρ * (alphaTrial ρ - ρ)) =
      dbar * (-(1 / 2) * Real.log (1 - ρ ^ 2) + ρ * Real.log (1 - ρ)) := by
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := by linarith
  have h1p_ne : 1 + ρ ≠ 0 := ne_of_gt h1p
  have h1m_ne : 1 - ρ ≠ 0 := ne_of_gt h1m
  have h1a : 1 - alphaTrial ρ = 1 / (1 + ρ) := by
    unfold alphaTrial; field_simp [h1p_ne]; ring
  have h2a : 1 - 2 * alphaTrial ρ = (1 - ρ) / (1 + ρ) := by
    unfold alphaTrial; field_simp [h1p_ne]; ring
  have hdiff : alphaTrial ρ - ρ = -(ρ ^ 2 / (1 + ρ)) := by
    unfold alphaTrial; field_simp [h1p_ne]; ring
  have hprod : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
  unfold gAvoid thetaTrial
  rw [h1a, h2a, hdiff, hprod,
    Real.log_div one_ne_zero h1p_ne, Real.log_one,
    Real.log_div h1m_ne h1p_ne,
    Real.log_mul h1m_ne h1p_ne]
  field_simp [h1p_ne]
  ring

/-- Exact closed-form evaluation of the trial fugacity entropy term and its cancellation against
`trial_point_base_identity` (Lemma 3.3(3), Step 2). -/
theorem trial_point_combined_base {ρ dbar : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    -ρ * Real.log (yTrial ρ dbar / ρ) + (1 - ρ) * Real.log (1 - ρ) =
      -ρ * dbar * (ρ + Real.log (1 - ρ)) + Real.log (1 - ρ) ∧
    dbar * (gAvoid (alphaTrial ρ) + thetaTrial ρ * (alphaTrial ρ - ρ)) +
      (-ρ * Real.log (yTrial ρ dbar / ρ) + (1 - ρ) * Real.log (1 - ρ)) =
      -(dbar / 2) * Real.log (1 - ρ ^ 2) - dbar * ρ ^ 2 + Real.log (1 - ρ) := by
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
  have h1m : 0 < 1 - ρ := by linarith
  have h1m_ne : 1 - ρ ≠ 0 := ne_of_gt h1m
  have hy_div : yTrial ρ dbar / ρ = (1 - ρ)⁻¹ * Real.exp (dbar * (ρ + Real.log (1 - ρ))) := by
    unfold yTrial
    field_simp [hρ_ne, h1m_ne]
  have hfirst : -ρ * Real.log (yTrial ρ dbar / ρ) + (1 - ρ) * Real.log (1 - ρ) =
      -ρ * dbar * (ρ + Real.log (1 - ρ)) + Real.log (1 - ρ) := by
    rw [hy_div, Real.log_mul (inv_ne_zero h1m_ne) (ne_of_gt (Real.exp_pos _)),
      Real.log_inv, Real.log_exp]
    ring
  refine ⟨hfirst, ?_⟩
  rw [trial_point_base_identity (le_of_lt hρ0) hρ1, hfirst]
  ring

/-- Exact Poisson moment identity at the trial point: for every `m : ℕ`,
`y₀^m M_m(θ₀) = (ρ/(1-ρ))^m exp(d̄ ((1-ρ)^m - 1 + mρ))`, with `m = 1` exponent identically `0`. -/
theorem trial_point_poisson_moment (m : ℕ) {ρ dbar : ℝ} (hρ1 : ρ < 1) :
    (yTrial ρ dbar) ^ m * poissonCenteredMGF dbar (thetaTrial ρ) m =
      (ρ / (1 - ρ)) ^ m * Real.exp (dbar * ((1 - ρ) ^ m - 1 + (m : ℝ) * ρ)) ∧
    ((1 - ρ) ^ 1 - 1 + (1 : ℝ) * ρ = 0) ∧
    ((1 - ρ) ^ 2 - 1 + (2 : ℝ) * ρ = ρ ^ 2) ∧
    ((1 - ρ) ^ 3 - 1 + (3 : ℝ) * ρ = 3 * ρ ^ 2 - ρ ^ 3) := by
  have h1m : 0 < 1 - ρ := by linarith
  have hexp_m : Real.exp (-(m : ℝ) * thetaTrial ρ) = (1 - ρ) ^ m := by
    unfold thetaTrial
    have : -(m : ℝ) * -Real.log (1 - ρ) = (m : ℝ) * Real.log (1 - ρ) := by ring
    rw [this, ← Real.log_pow, Real.exp_log (pow_pos h1m m)]
  refine ⟨?_, by ring, by ring, by ring⟩
  unfold yTrial poissonCenteredMGF
  rw [mul_pow, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add, hexp_m]
  congr 2
  unfold thetaTrial
  ring

/-- Exact fourth- and fifth-order algebraic cancellation in Lemma 3.3(3), Step 2:
combining the base residual `+(1/2) d̄ ρ^4`, the `m = 2` expansion
`-(1/2) ρ^2 (1 + 2ρ)(d̄ ρ^2 + (1/2) d̄^2 ρ^4)`, and the `m = 3` expansion `+(1/3) ρ^3 (3 d̄ ρ^2)`
cancels BOTH `±(1/2) d̄ ρ^4` and `∓ d̄ ρ^5` identically, leaving `-(1/4) d̄^2 ρ^6 - (1/2) d̄^2 ρ^7`
(giving annealed-minus-quenched leading shift `+(1/4) ρ^6 d̄^2`). -/
theorem trial_point_fifth_order_cancellation (ρ dbar : ℝ) :
    (1 / 2) * dbar * ρ ^ 4 +
      (-(1 / 2) * ρ ^ 2 * (1 + 2 * ρ) * (dbar * ρ ^ 2 + (1 / 2) * dbar ^ 2 * ρ ^ 4)) +
      (1 / 3) * ρ ^ 3 * (3 * dbar * ρ ^ 2) =
      -(1 / 4) * ρ ^ 6 * dbar ^ 2 - (1 / 2) * ρ ^ 7 * dbar ^ 2 := by
  ring

/-- Exact `d̄ = 0` identity `ln(1 + ρ / (1 - ρ)) + ln(1 - ρ) = 0`, matching the cancellation of
`+ln(1 - ρ)` in Lemma 3.3(3), Step 2. -/
theorem trial_point_dbar_zero_cancellation {ρ : ℝ} (hρ1 : ρ < 1) :
    Real.log (1 + ρ / (1 - ρ)) + Real.log (1 - ρ) = 0 := by
  have h1m : 0 < 1 - ρ := by linarith
  have h1m_ne : 1 - ρ ≠ 0 := ne_of_gt h1m
  have h1 : 1 + ρ / (1 - ρ) = (1 - ρ)⁻¹ := by field_simp [h1m_ne]; ring
  rw [h1, Real.log_inv]
  ring

/-- Exact conversion identity from Lemma 3.3(3):
`(1/4) ρ^6 n d̄^2 = (1/2) (L_k)^2 σ₂^2`, and dividing by `L_k` yields the exact annealed-vs-quenched
threshold shift `(1/2) L_k σ₂^2`, where `c₂ = k^3 / (2 n^3 L_k)` and `σ₂ = c₂ √(2n) d̄`. -/
theorem annealed_shift_conversion_identity {n k dbar Lk : ℝ}
    (hn : 0 < n) (hLk : Lk ≠ 0) :
    let ρ := k / n
    let c2 := k ^ 3 / (2 * n ^ 3 * Lk)
    let σ2 := c2 * (Real.sqrt (2 * n) * dbar)
    (1 / 4) * ρ ^ 6 * n * dbar ^ 2 = (1 / 2) * Lk ^ 2 * σ2 ^ 2 ∧
    ((1 / 4) * ρ ^ 6 * n * dbar ^ 2) / Lk = (1 / 2) * Lk * σ2 ^ 2 := by
  intro ρ c2 σ2
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hsq : Real.sqrt (2 * n) ^ 2 = 2 * n := Real.sq_sqrt (by linarith)
  have hfirst : (1 / 4) * ρ ^ 6 * n * dbar ^ 2 = (1 / 2) * Lk ^ 2 * σ2 ^ 2 := by
    dsimp [ρ, c2, σ2]
    have hexp : (k ^ 3 / (2 * n ^ 3 * Lk) * (Real.sqrt (2 * n) * dbar)) ^ 2 =
        (k ^ 3 / (2 * n ^ 3 * Lk)) ^ 2 * (Real.sqrt (2 * n) ^ 2 * dbar ^ 2) := by ring
    rw [hexp, hsq]
    field_simp [hn_ne, hLk]
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  field_simp [hLk]

/-! ### Part B: Exact Fourth-Cumulant Identity `S_4 - 3 S_2^2 / n` (Section 3.1) -/

/-- Exact finite-sum fourth-cumulant identity for `Δ̄_T = ∑_{v ∈ V} p_v δ_v` (Section 3.1):
for any finite set `V` with centered deviations `∑_{v ∈ V} δ_v = 0` and `S_j = ∑_{v ∈ V} δ_v^j`,
substituting the exact mean-constraint shift `η = -((1 - 2ρ)/2) θ^2 (S_2 / n)` into the cubic
logistic expansion yields:
- Leading order in `ρ`: `-(ρ/6) θ^3 S_4 + (ρ/2) θ^3 (S_2^2 / n) = -(ρ/6) θ^3 (S_4 - 3 S_2^2 / n)`;
- All orders in `ρ`: exact cumulant decomposition isolating `S_4 - 3 S_2^2 / n` plus the
  `O(ρ^2 θ^3 S_2^2 / n)` finite-`ρ` remainder. -/
theorem deltaT_cubic_cumulant_identity {ι : Type*} (V : Finset ι) (δ : ι → ℝ)
    {ρ θ n : ℝ} (hn : n ≠ 0) (hzero : ∑ v ∈ V, δ v = 0) :
    let S2 := ∑ v ∈ V, δ v ^ 2
    let S3 := ∑ v ∈ V, δ v ^ 3
    let S4 := ∑ v ∈ V, δ v ^ 4
    let η := -((1 - 2 * ρ) / 2) * θ ^ 2 * (S2 / n)
    (∑ v ∈ V,
      ((ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * (θ * δ v - η) ^ 2 * δ v -
        (ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * (θ * δ v) ^ 3 * δ v)) =
      (ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * θ ^ 2 * S3 -
      (ρ * (1 - ρ) / 6) * θ ^ 3 *
        ((1 - 6 * ρ + 6 * ρ ^ 2) * (S4 - 3 * S2 ^ 2 / n) - 6 * ρ * (1 - ρ) * (S2 ^ 2 / n)) ∧
    (-(ρ / 6) * θ ^ 3 * S4 + (ρ / 2) * θ ^ 3 * (S2 ^ 2 / n) =
      -(ρ / 6) * θ ^ 3 * (S4 - 3 * S2 ^ 2 / n)) := by
  intro S2 S3 S4 η
  have hsum_expand :
      (∑ v ∈ V,
        ((ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * (θ * δ v - η) ^ 2 * δ v -
          (ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * (θ * δ v) ^ 3 * δ v)) =
      (ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * (θ ^ 2 * S3 - 2 * θ * η * S2 + η ^ 2 * (∑ v ∈ V, δ v)) -
      (ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * θ ^ 3 * S4 := by
    rw [Finset.sum_sub_distrib]
    have hA : (∑ v ∈ V, (ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * (θ * δ v - η) ^ 2 * δ v) =
        (ρ * (1 - ρ) * (1 - 2 * ρ) / 2) *
          (θ ^ 2 * S3 - 2 * θ * η * S2 + η ^ 2 * (∑ v ∈ V, δ v)) := by
      have hterm : ∀ v ∈ V,
          (ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * (θ * δ v - η) ^ 2 * δ v =
          (ρ * (1 - ρ) * (1 - 2 * ρ) / 2) *
            (θ ^ 2 * δ v ^ 3 - 2 * θ * η * δ v ^ 2 + η ^ 2 * δ v) := fun v _ => by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hB : (∑ v ∈ V, (ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * (θ * δ v) ^ 3 * δ v) =
        (ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * θ ^ 3 * S4 := by
      have hterm : ∀ v ∈ V,
          (ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * (θ * δ v) ^ 3 * δ v =
          ((ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * θ ^ 3) * δ v ^ 4 := fun v _ => by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hA, hB]
  constructor
  · rw [hsum_expand, hzero]
    dsimp [η]
    field_simp [hn]
    ring
  · field_simp [hn]
    ring

/-- Exact Poisson fourth-cumulant cancellation (Section 3.1): for Poisson central moments
`S_2 = n d̄` and `S_4 = 3 n d̄^2 + n d̄`, the `3 n d̄^2` Gaussian part cancels identically in
`S_4 - 3 S_2^2 / n = n d̄`. -/
theorem poisson_fourth_cumulant_cancellation {n dbar : ℝ} (hn : n ≠ 0) :
    (3 * n * dbar ^ 2 + n * dbar) - 3 * (n * dbar) ^ 2 / n = n * dbar := by
  field_simp [hn]
  ring

/-! ### Part C: Joint `(κ̄, r)` Algebraic Cancellation & Poisson LD Profile (Lemma 3.3(3), Steps 3–4) -/

/-- Exact cancellation of `± (1/2) n a κ̄^2` in Lemma 3.3(3), Step 3. -/
theorem coverage_coupling_cancellation {n a kbar y : ℝ} (hna : 0 < n * a) :
    -(y ^ 2 / (2 * (n * a))) + kbar * y - (1 / 2) * (n * a) * kbar ^ 2 =
      -((y - kbar * (n * a)) ^ 2 / (2 * (n * a))) ∧
    -(y ^ 2 / (2 * (n * a))) + kbar * y - (1 / 2) * (n * a) * kbar ^ 2 ≤ 0 := by
  have hna_ne : n * a ≠ 0 := ne_of_gt hna
  have hn_ne : n ≠ 0 := left_ne_zero_of_mul hna_ne
  have ha_ne : a ≠ 0 := right_ne_zero_of_mul hna_ne
  have hid : -(y ^ 2 / (2 * (n * a))) + kbar * y - (1 / 2) * (n * a) * kbar ^ 2 =
      -((y - kbar * (n * a)) ^ 2 / (2 * (n * a))) := by
    field_simp [hn_ne, ha_ne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by linarith))

/-- Unified algebraic cancellation of all three large-scale groups in Lemma 3.3(3), Steps 3–4:
`± (1/2) n a κ̄^2` (coverage KL), `± 2 r^2 a / n` (`P`-induced shift of `D_T`), and `± 2 r a κ̄`
(coverage–`r` coupling), via exact completion of squares with maximum `0` at `y = n a (κ̄ + 2r/n)`.
Sign convention: the identity holds for all real `r`, so substituting `-r` matches the downward
`P`-induced shift `ΔD_T^{(P)} = -2 r a` in Step 4 of Lemma 3.3(3). -/
theorem coupled_r_coverage_cancellation {n a kbar r y : ℝ} (hn : 0 < n) (ha : 0 < a) :
    -(y ^ 2 / (2 * n * a)) + (kbar + 2 * r / n) * y -
      ((1 / 2) * n * a * kbar ^ 2 + 2 * r * a * kbar + 2 * r ^ 2 * a / n) =
      -((y - (kbar * n * a + 2 * r * a)) ^ 2 / (2 * n * a)) ∧
    -(y ^ 2 / (2 * n * a)) + (kbar + 2 * r / n) * y -
      ((1 / 2) * n * a * kbar ^ 2 + 2 * r * a * kbar + 2 * r ^ 2 * a / n) ≤ 0 := by
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hid : -(y ^ 2 / (2 * n * a)) + (kbar + 2 * r / n) * y -
      ((1 / 2) * n * a * kbar ^ 2 + 2 * r * a * kbar + 2 * r ^ 2 * a / n) =
      -((y - (kbar * n * a + 2 * r * a)) ^ 2 / (2 * n * a)) := by
    field_simp [hn_ne, ha_ne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))

/-- Poisson large-deviation KL divergence `D_Pois(M + y || M) = (M + y) ln(1 + y/M) - y`. -/
noncomputable def poissonKL (M y : ℝ) : ℝ :=
  (M + y) * Real.log (1 + y / M) - y

/-- Exact derivative of the Poisson KL residual `(M + y) ln(1 + y/M) - y - y^2 / (2M)` on `y > -M`. -/
theorem poissonKL_sub_quad_deriv {M y : ℝ} (hM : 0 < M) (hy : -M < y) :
    HasDerivAt (fun t => poissonKL M t - t ^ 2 / (2 * M))
      (Real.log (1 + y / M) - y / M) y := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hpos : 0 < 1 + y / M := by
    have : 1 + y / M = (M + y) / M := by field_simp [hM_ne]
    rw [this]; exact div_pos (by linarith) hM
  have h1 : HasDerivAt (fun t : ℝ => M + t) 1 y := by
    simpa using (hasDerivAt_id y).const_add M
  have hdiv : HasDerivAt (fun t : ℝ => 1 + t / M) (1 / M) y := by
    have : HasDerivAt (fun t : ℝ => 1 + t * M⁻¹) M⁻¹ y := by
      simpa using ((hasDerivAt_id y).mul_const M⁻¹).const_add 1
    simpa [div_eq_mul_inv] using this
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t / M)) ((1 / M) / (1 + y / M)) y :=
    hdiv.log (ne_of_gt hpos)
  have hprod := h1.mul hlog
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * M)) (2 * y ^ 1 / (2 * M)) y := by
    simpa using (hasDerivAt_pow 2 y).div_const (2 * M)
  have hcomb := (hprod.sub (hasDerivAt_id y)).sub hsq
  have hval : (1 * Real.log (1 + y / M) + (M + y) * (1 / M / (1 + y / M))) - 1 -
      2 * y ^ 1 / (2 * M) = Real.log (1 + y / M) - y / M := by
    have hcancel : (M + y) * (1 / M / (1 + y / M)) = 1 := by
      have hMy_ne : M + y ≠ 0 := ne_of_gt (by linarith)
      field_simp [hM_ne, hMy_ne]
    rw [hcancel]
    field_simp [hM_ne]
    ring
  unfold poissonKL
  rwa [hval] at hcomb

/-- Lemma 3.3(3), Steps 3–4 exact Poisson-hit large-deviation quadratic profile bound on `y ≥ 0`:
`y^2 / (2M) - y^3 / (6 M^2) ≤ (M + y) ln(1 + y/M) - y ≤ y^2 / (2M)`,
hence `|D_Pois(M + y || M) - y^2 / (2M)| ≤ y^3 / (6 M^2)`. -/
theorem poisson_ld_quadratic_profile {M y : ℝ} (hM : 0 < M) (hy : 0 ≤ y) :
    y ^ 2 / (2 * M) - y ^ 3 / (6 * M ^ 2) ≤ poissonKL M y ∧
    poissonKL M y ≤ y ^ 2 / (2 * M) ∧
    |poissonKL M y - y ^ 2 / (2 * M)| ≤ y ^ 3 / (6 * M ^ 2) := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hzero1 : poissonKL M 0 - (0 : ℝ) ^ 2 / (2 * M) = 0 := by
    simp [poissonKL]
  have hzero2 : poissonKL M 0 - ((0 : ℝ) ^ 2 / (2 * M) - (0 : ℝ) ^ 3 / (6 * M ^ 2)) = 0 := by
    simp [poissonKL]
  have hupper : poissonKL M y ≤ y ^ 2 / (2 * M) := by
    have hanti : AntitoneOn (fun t => poissonKL M t - t ^ 2 / (2 * M)) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · intro t ht
        exact (poissonKL_sub_quad_deriv hM (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact (poissonKL_sub_quad_deriv hM (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(poissonKL_sub_quad_deriv hM (by linarith)).deriv]
        have hlog_le : Real.log (1 + t / M) ≤ t / M := by
          have := (log_one_add_alternating_bounds 0 (div_nonneg (le_of_lt ht0) (le_of_lt hM))).2
          simpa [logTaylorSum] using this
        linarith
    have hle := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hy hy
    dsimp only at hle
    rw [hzero1] at hle
    linarith
  have hlower : y ^ 2 / (2 * M) - y ^ 3 / (6 * M ^ 2) ≤ poissonKL M y := by
    have hderiv_low : ∀ t, -M < t →
        HasDerivAt (fun s => poissonKL M s - (s ^ 2 / (2 * M) - s ^ 3 / (6 * M ^ 2)))
          (Real.log (1 + t / M) - (t / M - (t / M) ^ 2 / 2)) t := by
      intro t ht
      have hA := poissonKL_sub_quad_deriv hM ht
      have hB : HasDerivAt (fun s : ℝ => s ^ 3 / (6 * M ^ 2)) (3 * t ^ 2 / (6 * M ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (6 * M ^ 2)
      have heq_f : (fun s => poissonKL M s - (s ^ 2 / (2 * M) - s ^ 3 / (6 * M ^ 2))) =
          fun s => (poissonKL M s - s ^ 2 / (2 * M)) + s ^ 3 / (6 * M ^ 2) := by
        funext s; ring
      rw [heq_f]
      have hcomb := hA.add hB
      have hval : (Real.log (1 + t / M) - t / M) + 3 * t ^ 2 / (6 * M ^ 2) =
          Real.log (1 + t / M) - (t / M - (t / M) ^ 2 / 2) := by
        field_simp [hM_ne]
        ring
      rwa [hval] at hcomb
    have hmono : MonotoneOn
        (fun s => poissonKL M s - (s ^ 2 / (2 * M) - s ^ 3 / (6 * M ^ 2))) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro t ht
        exact (hderiv_low t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact (hderiv_low t (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(hderiv_low t (by linarith)).deriv]
        have hlog_ge : t / M - (t / M) ^ 2 / 2 ≤ Real.log (1 + t / M) := by
          have := (log_one_add_alternating_bounds 1 (div_nonneg (le_of_lt ht0) (le_of_lt hM))).1
          have heq : logTaylorSum (2 * 1) (t / M) = t / M - (t / M) ^ 2 / 2 := by
            unfold logTaylorSum
            simp [Finset.sum_range_succ]
            ring
          rwa [heq] at this
        linarith
    have hge := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hy hy
    dsimp only at hge
    rw [hzero2] at hge
    linarith
  refine ⟨hlower, hupper, ?_⟩
  rw [abs_le]
  constructor
  · linarith
  · have hnn : 0 ≤ y ^ 3 / (6 * M ^ 2) := by positivity
    linarith

/-- Lemma 3.3(3), Steps 3–4 two-sided Poisson large-deviation quadratic profile bound on `|y| ≤ M / 2`:
`|D_Pois(M + y || M) - y^2 / (2M)| ≤ |y|^3 / M^2` (covering both positive and negative shifts). -/
theorem poisson_ld_quadratic_profile_two_sided {M y : ℝ}
    (hM : 0 < M) (hy_abs : |y| ≤ M / 2) :
    |poissonKL M y - y ^ 2 / (2 * M)| ≤ |y| ^ 3 / M ^ 2 := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  by_cases hy0 : 0 ≤ y
  · have h3 := (poisson_ld_quadratic_profile hM hy0).2.2
    rw [abs_of_nonneg hy0]
    have : y ^ 3 / (6 * M ^ 2) ≤ y ^ 3 / M ^ 2 := by
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hM]
    linarith
  · push Not at hy0
    set z := -y
    have hz0 : 0 < z := by dsimp [z]; linarith
    have hz_le : z ≤ M / 2 := by
      have : |y| = z := by rw [abs_of_neg hy0]
      linarith
    -- On `z ∈ [0, M/2]`, `D_Pois(M - z || M) = (M - z) ln(1 - z/M) + z` satisfies
    -- `z^2/(2M) ≤ D_Pois(M - z || M) ≤ z^2/(2M) + z^3 / M^2`.
    have hrew : poissonKL M y = (M - z) * Real.log (1 - z / M) + z := by
      unfold poissonKL; dsimp [z]; ring_nf
    have hrew_sq : y ^ 2 = z ^ 2 := by dsimp [z]; ring
    have hrew_abs : |y| = z := by rw [abs_of_neg hy0]
    rw [hrew, hrew_sq, hrew_abs]
    have hderiv_pos : ∀ t ∈ Set.Icc (0 : ℝ) (M / 2),
        HasDerivAt (fun s => (M - s) * Real.log (1 - s / M) + s - s ^ 2 / (2 * M))
          (-Real.log (1 - t / M) - t / M) t := by
      intro t ht
      have h1t : 0 < 1 - t / M := by
        have : t / M ≤ 1 / 2 := by rw [div_le_iff₀ hM]; linarith [ht.2]
        linarith
      have hMt : M - t ≠ 0 := by linarith [ht.2]
      have ha : HasDerivAt (fun s : ℝ => M - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub M
      have hb : HasDerivAt (fun s : ℝ => 1 - s / M) (-(1 / M)) t := by
        have : HasDerivAt (fun s : ℝ => 1 - s * M⁻¹) (-M⁻¹) t := by
          simpa using ((hasDerivAt_id t).mul_const M⁻¹).const_sub 1
        simpa [div_eq_mul_inv] using this
      have hc := ((ha.mul (hb.log (ne_of_gt h1t))).add (hasDerivAt_id t)).sub
        (by simpa using (hasDerivAt_pow 2 t).div_const (2 * M))
      have hv :
          ((-1) * Real.log (1 - t / M) + (M - t) * (-(1 / M) / (1 - t / M))) + 1 -
            2 * t / (2 * M) = -Real.log (1 - t / M) - t / M := by
        have hcan : (M - t) * (-(1 / M) / (1 - t / M)) = -1 := by
          field_simp [hM_ne, hMt]
        rw [hcan]
        field_simp [hM_ne]
        ring
      rwa [hv] at hc
    have hlow : z ^ 2 / (2 * M) ≤ (M - z) * Real.log (1 - z / M) + z := by
      have hmono : MonotoneOn (fun s => (M - s) * Real.log (1 - s / M) + s - s ^ 2 / (2 * M))
          (Set.Icc 0 (M / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (M / 2))
        · intro t ht; exact (hderiv_pos t ht).continuousAt.continuousWithinAt
        · intro t ht
          have hmem : t ∈ Set.Icc 0 (M / 2) := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
          exact (hderiv_pos t hmem).differentiableAt.differentiableWithinAt
        · intro t ht
          have hmem : t ∈ Set.Ioo 0 (M / 2) := by simpa [interior_Icc] using ht
          rw [(hderiv_pos t (Set.Ioo_subset_Icc_self hmem)).deriv]
          have h1t : 0 < 1 - t / M := by
            have : t / M < 1 / 2 := (div_lt_iff₀ hM).mpr (by linarith [hmem.2])
            linarith
          have hlog := Real.log_le_sub_one_of_pos h1t
          linarith
      have hge := hmono ⟨le_refl 0, by linarith⟩ ⟨le_of_lt hz0, hz_le⟩ (le_of_lt hz0)
      dsimp only at hge
      simp only [sub_zero, zero_div, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hge
      linarith
    have hhi : (M - z) * Real.log (1 - z / M) + z - z ^ 2 / (2 * M) ≤ z ^ 3 / M ^ 2 := by
      have hanti : AntitoneOn
          (fun s => (M - s) * Real.log (1 - s / M) + s - s ^ 2 / (2 * M) - s ^ 3 / M ^ 2)
          (Set.Icc 0 (M / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (M / 2))
        · intro t ht
          have h1 := hderiv_pos t ht
          have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / M ^ 2) (3 * t ^ 2 / M ^ 2) t := by
            simpa using (hasDerivAt_pow 3 t).div_const (M ^ 2)
          exact (h1.sub h2).continuousAt.continuousWithinAt
        · intro t ht
          have hmem : t ∈ Set.Icc 0 (M / 2) := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
          have h1 := hderiv_pos t hmem
          have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / M ^ 2) (3 * t ^ 2 / M ^ 2) t := by
            simpa using (hasDerivAt_pow 3 t).div_const (M ^ 2)
          exact (h1.sub h2).differentiableAt.differentiableWithinAt
        · intro t ht
          have hmem : t ∈ Set.Ioo 0 (M / 2) := by simpa [interior_Icc] using ht
          have h1 := hderiv_pos t (Set.Ioo_subset_Icc_self hmem)
          have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / M ^ 2) (3 * t ^ 2 / M ^ 2) t := by
            simpa using (hasDerivAt_pow 3 t).div_const (M ^ 2)
          have hsub : HasDerivAt
              (fun s => (M - s) * Real.log (1 - s / M) + s - s ^ 2 / (2 * M) - s ^ 3 / M ^ 2)
              ((-Real.log (1 - t / M) - t / M) - 3 * t ^ 2 / M ^ 2) t := h1.sub h2
          rw [hsub.deriv]
          -- Show `-ln(1 - u) - u ≤ 3 u^2` for `u = t / M ∈ (0, 1/2)`:
          -- Since `1 / (1 - u) = 1 + u / (1 - u)`, `-ln(1 - u) = ln(1 + u / (1 - u)) ≤ u / (1 - u)`,
          -- so `-ln(1 - u) - u ≤ u^2 / (1 - u) ≤ 2 u^2 ≤ 3 u^2`!
          set u := t / M
          have hu0 : 0 < u := div_pos hmem.1 hM
          have hu12 : u < 1 / 2 := (div_lt_iff₀ hM).mpr (by linarith [hmem.2])
          have h1u : 0 < 1 - u := by linarith
          have hinv : (1 - u)⁻¹ = 1 + u / (1 - u) := by
            field_simp [ne_of_gt h1u]; ring
          have hlog_inv : -Real.log (1 - u) = Real.log (1 + u / (1 - u)) := by
            rw [← Real.log_inv, hinv]
          have hlog_ub : Real.log (1 + u / (1 - u)) ≤ u / (1 - u) := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u / (1 - u))
            linarith
          have hquad : u / (1 - u) - u ≤ 2 * u ^ 2 := by
            have hstep : u / (1 - u) - u = u ^ 2 / (1 - u) := by
              field_simp [ne_of_gt h1u]; ring
            rw [hstep, div_le_iff₀ h1u]
            nlinarith [sq_nonneg u]
          have h3u : 3 * t ^ 2 / M ^ 2 = 3 * u ^ 2 := by
            dsimp [u]; rw [div_pow]; ring
          rw [h3u]
          nlinarith [sq_nonneg u]
      have hle := hanti ⟨le_refl 0, by linarith⟩ ⟨le_of_lt hz0, hz_le⟩ (le_of_lt hz0)
      dsimp only at hle
      simp only [sub_zero, zero_div, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hle
      linarith
    rw [abs_of_nonneg (by linarith)]
    exact hhi

/-- Lemma 3.3(3), Step 4 exact algebraic cancellation of the leading `r`-dependent exponent
`-2 r a ρ^2 + r ρ^2` between `G(n, m)` and `G(n, d_ref)`. -/
theorem step4_r_term_cancellation (r a ρ : ℝ) :
    (-2 * r * a * ρ ^ 2 + r * ρ ^ 2) -
      (2 * r * (-a * ρ ^ 2) + r * ρ ^ 2) = 0 := by
  ring

end AlphaWallBreaker

end
