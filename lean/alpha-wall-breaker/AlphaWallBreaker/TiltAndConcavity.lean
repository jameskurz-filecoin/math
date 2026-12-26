module

public import AlphaWallBreaker.AvoidanceAndTaylor
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Pillar 2: Tilt Stationarity, `1/(4m)` Quadratic Expansion, Bernstein Margins & `[1, r_C]` Strict Concavity

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Section 3.1, Lemma 3.2, and Lemma 2.4(1):
1. **Exact Avoidance Slopes & Variational Stationarity (Section 3.1, Lemma 3.2, Lemma 2.4(1)):**
   - Exact `HasDerivAt` derivatives of `entropyG` and of the avoidance exponent
     `f_av(M, D_T, D_P) = G(M - D_T - D_P, D_T) - (1/2) G(M, 2 D_T)` yielding `-θ_T*` and `-θ_P*`;
   - Exact trinomial variational stationarity at the self-consistent product marginals `(p_v, q_v)`;
   - Exact coverage-saddle stationarity at `f*` and positivity of `κ_T*, κ_P*`.
2. **Exact `1/(4m)` Quadratic Expansion & Young Absorption (Lemma 3.2(4)):**
   - Exact closed-form second partial derivatives `∂²_{D_T²} f_av`, `∂²_{D_T D_P} f_av`, and
     `∂²_{D_P²} f_av`, confirming the Taylor quadratic coefficients `1/(4m)` for `(δD_T)^2` and
     `α_T (δD_P)^2` and `1/(2m)` for `δD_T δD_P`;
   - Exact completion-of-squares Young absorption
     `-(1/(4m)) x^2 - (1/(2m)) x y - (α_T/(4m)) y^2 ≤ (1/(4m)) y^2` and Bernstein dominance ratio.
3. **Exact `(gD)` Bernstein Exponent Margins (`6.06 > 5`, `4.96 > 4.5`, `3.17 > 3`; Lemma 3.2(4)):**
   - Unconditional algebraic proofs for all four `(gD)` statistics (`Δ_T`, `Δ_P`, `Q_T`, `Q_P`),
     matching the exact infima `200/33 > 6.06`, `625/126 > 4.96`, `200/33 > 6.06`, `200/63 > 3.17`.
4. **Strict Concavity on `[1, r_C]` of the One-Variable Model `psiSmModel` (Lemma 3.2(5)):**
   - Exact first and second derivatives of the one-variable `r`-mode model `psiSmModel`
     (with `r_eff` held fixed);
   - Explicit curvature error bound `|ψ''(r) + 1/r| ≤ (1/r)(1/(2r) + (3a + 1)/L^3)`;
   - Proof of `StrictConcaveOn ℝ (Set.Icc 1 r_C)` and maximizer uniqueness on `[1, r_C]`,
     paired with proof of `+∞` blowup as `r → 0⁺` (explaining why `[1, r_C]` is required).
-/

@[expose] public section

namespace AlphaWallBreaker

open Finset Set

/-! ### Part A: Exact Avoidance Slopes & Variational Stationarity -/

/-- Avoidance log-exponent `f_av(M, D_T, D_P) = G(M - D_T - D_P, D_T) - (1/2) G(M, 2 D_T)`. -/
noncomputable def avoidanceExp (M DT DP : ℝ) : ℝ :=
  entropyG (M - DT - DP) DT - (1 / 2) * entropyG M (2 * DT)

/-- Exact avoidance linear slope `θ_T*(α_T, α_P)` from Section 3.1. -/
noncomputable def thetaTStar (αT αP : ℝ) : ℝ :=
  Real.log (((1 - αT - αP) * (1 - 2 * αT)) / (1 - 2 * αT - αP) ^ 2)

/-- Exact avoidance linear slope `θ_P*(α_T, α_P)` from Section 3.1. -/
noncomputable def thetaPStar (αT αP : ℝ) : ℝ :=
  Real.log ((1 - αT - αP) / (1 - 2 * αT - αP))

/-- Exact partial derivative `∂_u G(u, x) = -ln(1 - x / u)` for `u > 0`, `u - x > 0`. -/
theorem entropyG_hasDerivAt_u {u x : ℝ} (hu : 0 < u) (hux : 0 < u - x) :
    HasDerivAt (fun t => entropyG t x) (-Real.log (1 - x / u)) u := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hux_ne : u - x ≠ 0 := ne_of_gt hux
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id u).mul (Real.hasDerivAt_log hu_ne)
  have hsub : HasDerivAt (fun t : ℝ => t - x) 1 u := by
    simpa using (hasDerivAt_id u).sub_const x
  have hlogsub : HasDerivAt (fun t : ℝ => Real.log (t - x)) (1 / (u - x)) u :=
    hsub.log hux_ne
  have h2 : HasDerivAt (fun t : ℝ => (t - x) * Real.log (t - x))
      (1 * Real.log (u - x) + (u - x) * (1 / (u - x))) u :=
    hsub.mul hlogsub
  have hcomb : HasDerivAt (fun t : ℝ => t * Real.log t - (t - x) * Real.log (t - x) - x)
      ((1 * Real.log u + u * u⁻¹) - (1 * Real.log (u - x) + (u - x) * (1 / (u - x)))) u :=
    (h1.sub h2).sub_const x
  have hval : (1 * Real.log u + u * u⁻¹) - (1 * Real.log (u - x) + (u - x) * (1 / (u - x))) =
      -Real.log (1 - x / u) := by
    rw [mul_inv_cancel₀ hu_ne, mul_one_div_cancel hux_ne]
    have hdiv : 1 - x / u = (u - x) / u := by field_simp [hu_ne]
    rw [hdiv, Real.log_div hux_ne hu_ne]
    ring
  unfold entropyG
  rwa [hval] at hcomb

/-- Exact partial derivative `∂_x G(u, x) = ln(u - x)` for `u - x > 0`. -/
theorem entropyG_hasDerivAt_x {u x : ℝ} (hux : 0 < u - x) :
    HasDerivAt (fun s => entropyG u s) (Real.log (u - x)) x := by
  have hux_ne : u - x ≠ 0 := ne_of_gt hux
  have hsub : HasDerivAt (fun s : ℝ => u - s) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub u
  have hlogsub : HasDerivAt (fun s : ℝ => Real.log (u - s)) ((-1) / (u - x)) x :=
    hsub.log hux_ne
  have hprod : HasDerivAt (fun s : ℝ => (u - s) * Real.log (u - s))
      ((-1) * Real.log (u - x) + (u - x) * ((-1) / (u - x))) x :=
    hsub.mul hlogsub
  have hcomb : HasDerivAt (fun s : ℝ => u * Real.log u - (u - s) * Real.log (u - s) - s)
      (-((-1) * Real.log (u - x) + (u - x) * ((-1) / (u - x))) - 1) x :=
    (hprod.const_sub (u * Real.log u)).sub (hasDerivAt_id x)
  have hval : -((-1) * Real.log (u - x) + (u - x) * ((-1) / (u - x))) - 1 =
      Real.log (u - x) := by
    have hc : (u - x) * ((-1) / (u - x)) = -1 := by field_simp [hux_ne]
    rw [hc]
    ring
  unfold entropyG
  rwa [hval] at hcomb

/-- Section 3.1 exact avoidance slopes: `∂_{D_T} f_av = -θ_T*` and `∂_{D_P} f_av = -θ_P*`. -/
theorem avoidanceExp_deriv_DT_DP {M DT DP : ℝ}
    (hM : 0 < M) (h1 : 0 < M - DT - DP) (h2 : 0 < M - 2 * DT - DP) (h3 : 0 < M - 2 * DT) :
    HasDerivAt (fun t => avoidanceExp M t DP) (-thetaTStar (DT / M) (DP / M)) DT ∧
    HasDerivAt (fun p => avoidanceExp M DT p) (-thetaPStar (DT / M) (DP / M)) DP := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have h1_ne : M - DT - DP ≠ 0 := ne_of_gt h1
  have h2_ne : M - 2 * DT - DP ≠ 0 := ne_of_gt h2
  have h3_ne : M - 2 * DT ≠ 0 := ne_of_gt h3
  have ha1 : 0 < 1 - DT / M - DP / M := by
    have : 1 - DT / M - DP / M = (M - DT - DP) / M := by field_simp [hM_ne]
    rw [this]; exact div_pos h1 hM
  have ha2 : 0 < 1 - 2 * (DT / M) - DP / M := by
    have : 1 - 2 * (DT / M) - DP / M = (M - 2 * DT - DP) / M := by field_simp [hM_ne]
    rw [this]; exact div_pos h2 hM
  have ha3 : 0 < 1 - 2 * (DT / M) := by
    have : 1 - 2 * (DT / M) = (M - 2 * DT) / M := by field_simp [hM_ne]
    rw [this]; exact div_pos h3 hM
  constructor
  · have hA1 : HasDerivAt (fun t : ℝ => M - t - DP) (-1) DT := by
      have : HasDerivAt (fun t : ℝ => (M - DP) - t) (-1) DT := by
        simpa using (hasDerivAt_id DT).const_sub (M - DP)
      have heq : (fun t : ℝ => M - t - DP) = fun t => (M - DP) - t := by funext t; ring
      rwa [heq]
    have hA2 : HasDerivAt (fun t : ℝ => M - 2 * t - DP) (-2) DT := by
      have : HasDerivAt (fun t : ℝ => (M - DP) - 2 * t) (-2) DT := by
        simpa using ((hasDerivAt_id DT).const_mul 2).const_sub (M - DP)
      have heq : (fun t : ℝ => M - 2 * t - DP) = fun t => (M - DP) - 2 * t := by funext t; ring
      rwa [heq]
    have hA3 : HasDerivAt (fun t : ℝ => M - 2 * t) (-2) DT := by
      simpa using ((hasDerivAt_id DT).const_mul 2).const_sub M
    have hT1 : HasDerivAt (fun t : ℝ => (M - t - DP) * Real.log (M - t - DP))
        ((-1) * Real.log (M - DT - DP) + (M - DT - DP) * ((-1) / (M - DT - DP))) DT :=
      hA1.mul (hA1.log h1_ne)
    have hT2 : HasDerivAt (fun t : ℝ => (M - 2 * t - DP) * Real.log (M - 2 * t - DP))
        ((-2) * Real.log (M - 2 * DT - DP) + (M - 2 * DT - DP) * ((-2) / (M - 2 * DT - DP))) DT :=
      hA2.mul (hA2.log h2_ne)
    have hT3 : HasDerivAt (fun t : ℝ => (M - 2 * t) * Real.log (M - 2 * t))
        ((-2) * Real.log (M - 2 * DT) + (M - 2 * DT) * ((-2) / (M - 2 * DT))) DT :=
      hA3.mul (hA3.log h3_ne)
    have heq_f : (fun t : ℝ => avoidanceExp M t DP) =
        fun t => (M - t - DP) * Real.log (M - t - DP) -
          (M - 2 * t - DP) * Real.log (M - 2 * t - DP) +
          (1 / 2) * ((M - 2 * t) * Real.log (M - 2 * t)) -
          (1 / 2) * (M * Real.log M) := by
      funext t
      unfold avoidanceExp entropyG
      have : M - t - DP - t = M - 2 * t - DP := by ring
      rw [this]
      ring
    rw [heq_f]
    have hcomb := ((hT1.sub hT2).add (hT3.const_mul (1 / 2))).sub_const ((1 / 2) * (M * Real.log M))
    have hval :
        ((-1) * Real.log (M - DT - DP) + (M - DT - DP) * ((-1) / (M - DT - DP))) -
          ((-2) * Real.log (M - 2 * DT - DP) + (M - 2 * DT - DP) * ((-2) / (M - 2 * DT - DP))) +
          1 / 2 * ((-2) * Real.log (M - 2 * DT) + (M - 2 * DT) * ((-2) / (M - 2 * DT))) =
        -thetaTStar (DT / M) (DP / M) := by
      have c1 : (M - DT - DP) * ((-1) / (M - DT - DP)) = -1 := by field_simp [h1_ne]
      have c2 : (M - 2 * DT - DP) * ((-2) / (M - 2 * DT - DP)) = -2 := by field_simp [h2_ne]
      have c3 : (M - 2 * DT) * ((-2) / (M - 2 * DT)) = -2 := by field_simp [h3_ne]
      rw [c1, c2, c3]
      unfold thetaTStar
      have hratio :
          ((1 - DT / M - DP / M) * (1 - 2 * (DT / M))) / (1 - 2 * (DT / M) - DP / M) ^ 2 =
            ((M - DT - DP) * (M - 2 * DT)) / (M - 2 * DT - DP) ^ 2 := by
        field_simp [hM_ne, h2_ne]
      rw [hratio, Real.log_div (mul_ne_zero h1_ne h3_ne) (pow_ne_zero 2 h2_ne),
        Real.log_mul h1_ne h3_ne, Real.log_pow]
      push_cast
      ring
    rwa [hval] at hcomb
  · have hP1 : HasDerivAt (fun p : ℝ => M - DT - p) (-1) DP := by
      simpa using (hasDerivAt_id DP).const_sub (M - DT)
    have hP2 : HasDerivAt (fun p : ℝ => M - 2 * DT - p) (-1) DP := by
      simpa using (hasDerivAt_id DP).const_sub (M - 2 * DT)
    have hS1 : HasDerivAt (fun p : ℝ => (M - DT - p) * Real.log (M - DT - p))
        ((-1) * Real.log (M - DT - DP) + (M - DT - DP) * ((-1) / (M - DT - DP))) DP :=
      hP1.mul (hP1.log h1_ne)
    have hS2 : HasDerivAt (fun p : ℝ => (M - 2 * DT - p) * Real.log (M - 2 * DT - p))
        ((-1) * Real.log (M - 2 * DT - DP) + (M - 2 * DT - DP) * ((-1) / (M - 2 * DT - DP))) DP :=
      hP2.mul (hP2.log h2_ne)
    have heq_f : (fun p : ℝ => avoidanceExp M DT p) =
        fun p => (M - DT - p) * Real.log (M - DT - p) -
          (M - 2 * DT - p) * Real.log (M - 2 * DT - p) -
          (DT + (1 / 2) * entropyG M (2 * DT)) := by
      funext p
      unfold avoidanceExp entropyG
      have : M - DT - p - DT = M - 2 * DT - p := by ring
      rw [this]
      ring
    rw [heq_f]
    have hcomb := (hS1.sub hS2).sub_const (DT + (1 / 2) * entropyG M (2 * DT))
    have hval :
        ((-1) * Real.log (M - DT - DP) + (M - DT - DP) * ((-1) / (M - DT - DP))) -
          ((-1) * Real.log (M - 2 * DT - DP) + (M - 2 * DT - DP) * ((-1) / (M - 2 * DT - DP))) =
        -thetaPStar (DT / M) (DP / M) := by
      have c1 : (M - DT - DP) * ((-1) / (M - DT - DP)) = -1 := by field_simp [h1_ne]
      have c2 : (M - 2 * DT - DP) * ((-1) / (M - 2 * DT - DP)) = -1 := by field_simp [h2_ne]
      rw [c1, c2]
      unfold thetaPStar
      have hratio : (1 - DT / M - DP / M) / (1 - 2 * (DT / M) - DP / M) =
          (M - DT - DP) / (M - 2 * DT - DP) := by
        field_simp [hM_ne, h2_ne]
      rw [hratio, Real.log_div h1_ne h2_ne]
      ring
    rwa [hval] at hcomb

/-- Exact trinomial variational functional `H_3(p, q, 1 - p - q) + p ln(A) + q ln(B)`. -/
noncomputable def trinomialVar (A B p q : ℝ) : ℝ :=
  -p * Real.log p - q * Real.log q - (1 - p - q) * Real.log (1 - p - q) +
    p * Real.log A + q * Real.log B

/-- Section 3.1 exact trinomial stationarity: `(p*, q*) = (A/(1+A+B), B/(1+A+B))` is the exact
stationary point of `trinomialVar A B` (zero partial derivatives in both `p` and `q`). -/
theorem trinomial_variational_stationarity {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    let Z := 1 + A + B
    HasDerivAt (fun p => trinomialVar A B p (B / Z)) 0 (A / Z) ∧
    HasDerivAt (fun q => trinomialVar A B (A / Z) q) 0 (B / Z) := by
  intro Z
  have hZ : 0 < Z := by dsimp [Z]; linarith
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hp_pos : 0 < A / Z := div_pos hA hZ
  have hq_pos : 0 < B / Z := div_pos hB hZ
  have hu_eq : 1 - A / Z - B / Z = 1 / Z := by
    dsimp [Z]; field_simp [hZ_ne]; ring
  have hu_pos : 0 < 1 - A / Z - B / Z := by rw [hu_eq]; exact one_div_pos.mpr hZ
  have hu_ne : 1 - A / Z - B / Z ≠ 0 := ne_of_gt hu_pos
  constructor
  · have h1 : HasDerivAt (fun p : ℝ => -p * Real.log p)
        ((-1) * Real.log (A / Z) + -(A / Z) * (A / Z)⁻¹) (A / Z) :=
      ((hasDerivAt_id (A / Z)).neg).mul (Real.hasDerivAt_log (ne_of_gt hp_pos))
    have hlin : HasDerivAt (fun p : ℝ => 1 - p - B / Z) (-1) (A / Z) := by
      have : HasDerivAt (fun p : ℝ => (1 - B / Z) - p) (-1) (A / Z) := by
        simpa using (hasDerivAt_id (A / Z)).const_sub (1 - B / Z)
      have heq : (fun p : ℝ => 1 - p - B / Z) = fun p => (1 - B / Z) - p := by funext p; ring
      rwa [heq]
    have h2 : HasDerivAt (fun p : ℝ => (1 - p - B / Z) * Real.log (1 - p - B / Z))
        ((-1) * Real.log (1 - A / Z - B / Z) + (1 - A / Z - B / Z) * ((-1) / (1 - A / Z - B / Z)))
        (A / Z) :=
      hlin.mul (hlin.log hu_ne)
    have h3 : HasDerivAt (fun p : ℝ => p * Real.log A) (1 * Real.log A) (A / Z) :=
      (hasDerivAt_id (A / Z)).mul_const (Real.log A)
    have hcomb := (((h1.sub_const (B / Z * Real.log (B / Z))).sub h2).add h3).add_const
        (B / Z * Real.log B)
    have hval :
        ((-1) * Real.log (A / Z) + -(A / Z) * (A / Z)⁻¹) -
          ((-1) * Real.log (1 - A / Z - B / Z) +
            (1 - A / Z - B / Z) * ((-1) / (1 - A / Z - B / Z))) +
          1 * Real.log A = 0 := by
      have c1 : -(A / Z) * (A / Z)⁻¹ = -1 := by
        rw [neg_mul, mul_inv_cancel₀ (ne_of_gt hp_pos)]
      have c2 : (1 - A / Z - B / Z) * ((-1) / (1 - A / Z - B / Z)) = -1 :=
        mul_div_cancel₀ (-1) hu_ne
      rw [c1, c2, hu_eq, Real.log_div hA_ne hZ_ne, Real.log_div one_ne_zero hZ_ne, Real.log_one]
      ring
    unfold trinomialVar
    rwa [hval] at hcomb
  · have h1 : HasDerivAt (fun q : ℝ => q * Real.log q)
        (1 * Real.log (B / Z) + (B / Z) * (B / Z)⁻¹) (B / Z) :=
      (hasDerivAt_id (B / Z)).mul (Real.hasDerivAt_log (ne_of_gt hq_pos))
    have hlin : HasDerivAt (fun q : ℝ => 1 - A / Z - q) (-1) (B / Z) := by
      simpa using (hasDerivAt_id (B / Z)).const_sub (1 - A / Z)
    have h2 : HasDerivAt (fun q : ℝ => (1 - A / Z - q) * Real.log (1 - A / Z - q))
        ((-1) * Real.log (1 - A / Z - B / Z) + (1 - A / Z - B / Z) * ((-1) / (1 - A / Z - B / Z)))
        (B / Z) :=
      hlin.mul (hlin.log hu_ne)
    have h3 : HasDerivAt (fun q : ℝ => q * Real.log B) (1 * Real.log B) (B / Z) :=
      (hasDerivAt_id (B / Z)).mul_const (Real.log B)
    have hcomb := ((((h1.const_sub (-(A / Z) * Real.log (A / Z))).sub h2).add_const
        (A / Z * Real.log A)).add h3)
    have hval :
        -(1 * Real.log (B / Z) + B / Z * (B / Z)⁻¹) -
          ((-1) * Real.log (1 - A / Z - B / Z) +
            (1 - A / Z - B / Z) * ((-1) / (1 - A / Z - B / Z))) +
          1 * Real.log B = 0 := by
      have c1 : (B / Z) * (B / Z)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq_pos)
      have c2 : (1 - A / Z - B / Z) * ((-1) / (1 - A / Z - B / Z)) = -1 :=
        mul_div_cancel₀ (-1) hu_ne
      rw [c1, c2, hu_eq, Real.log_div hB_ne hZ_ne, Real.log_div one_ne_zero hZ_ne, Real.log_one]
      ring
    unfold trinomialVar
    rwa [hval] at hcomb

/-- Bernoulli KL divergence `D_KL(f || g) = f ln(f / g) + (1 - f) ln((1 - f) / (1 - g))`. -/
noncomputable def bernKL (f g : ℝ) : ℝ :=
  f * Real.log (f / g) + (1 - f) * Real.log ((1 - f) / (1 - g))

/-- Lemma 2.4(1) exact coverage-saddle stationarity: if `∑_w d_w g (1 + κ_w) = K` at `g = f*`
with `D_U f = K`, then `g ↦ ∑_w ln P_2^{(w)}(g) + D_U D_KL(f || g)` has derivative `0` at `f*`. -/
theorem coverage_saddle_stationarity {ι : Type*} (U : Finset ι)
    (P2 : ι → ℝ → ℝ) (d κ : ι → ℝ) {f fstar K DU : ℝ}
    (hf0 : 0 < f) (hf1 : f < 1) (hg0 : 0 < fstar) (hg1 : fstar < 1)
    (hDU : DU * f = K)
    (hP_pos : ∀ w ∈ U, 0 < P2 w fstar)
    (hP_deriv : ∀ w ∈ U, HasDerivAt (P2 w) (P2 w fstar * d w * κ w / (1 - fstar)) fstar)
    (hsaddle : ∑ w ∈ U, d w * fstar * (1 + κ w) = K)
    (hsum_d : ∑ w ∈ U, d w = DU) :
    HasDerivAt (fun g => (∑ w ∈ U, Real.log (P2 w g)) + DU * bernKL f g) 0 fstar := by
  have hg_ne : fstar ≠ 0 := ne_of_gt hg0
  have h1g_ne : 1 - fstar ≠ 0 := ne_of_gt (by linarith)
  have hf_ne : f ≠ 0 := ne_of_gt hf0
  have h1f_ne : 1 - f ≠ 0 := ne_of_gt (by linarith)
  have hsum : HasDerivAt (fun g => ∑ w ∈ U, Real.log (P2 w g))
      (∑ w ∈ U, d w * κ w / (1 - fstar)) fstar := by
    have hterm : ∀ w ∈ U,
        HasDerivAt (fun g => Real.log (P2 w g)) (d w * κ w / (1 - fstar)) fstar := by
      intro w hw
      have hlog := (hP_deriv w hw).log (ne_of_gt (hP_pos w hw))
      have hsimp : P2 w fstar * d w * κ w / (1 - fstar) / P2 w fstar = d w * κ w / (1 - fstar) := by
        have hne := ne_of_gt (hP_pos w hw)
        field_simp [hne, h1g_ne]
      rwa [hsimp] at hlog
    simpa using HasDerivAt.fun_sum hterm
  have hkl : HasDerivAt (fun g => bernKL f g) (-f / fstar + (1 - f) / (1 - fstar)) fstar := by
    have heq : ∀ g, 0 < g → g < 1 →
        bernKL f g = f * Real.log f - f * Real.log g +
          (1 - f) * Real.log (1 - f) - (1 - f) * Real.log (1 - g) := by
      intro g hg0' hg1'
      unfold bernKL
      rw [Real.log_div hf_ne (ne_of_gt hg0'), Real.log_div h1f_ne (ne_of_gt (by linarith))]
      ring
    have h1 : HasDerivAt (fun g => f * Real.log f - f * Real.log g +
        (1 - f) * Real.log (1 - f) - (1 - f) * Real.log (1 - g))
        (-f / fstar + (1 - f) / (1 - fstar)) fstar := by
      have ha : HasDerivAt (fun g : ℝ => f * Real.log g) (f * fstar⁻¹) fstar :=
        (Real.hasDerivAt_log hg_ne).const_mul f
      have hb1 : HasDerivAt (fun g : ℝ => 1 - g) (-1) fstar := by
        simpa using (hasDerivAt_id fstar).const_sub 1
      have hb : HasDerivAt (fun g : ℝ => (1 - f) * Real.log (1 - g))
          ((1 - f) * ((-1) / (1 - fstar))) fstar :=
        (hb1.log h1g_ne).const_mul (1 - f)
      have hc := ((ha.const_sub (f * Real.log f)).add_const ((1 - f) * Real.log (1 - f))).sub hb
      have hv : -(f * fstar⁻¹) - (1 - f) * ((-1) / (1 - fstar)) =
          -f / fstar + (1 - f) / (1 - fstar) := by
        field_simp [hg_ne, h1g_ne]
        ring
      rwa [hv] at hc
    have hloc : (fun g => bernKL f g) =ᶠ[nhds fstar]
        (fun g => f * Real.log f - f * Real.log g +
          (1 - f) * Real.log (1 - f) - (1 - f) * Real.log (1 - g)) := by
      filter_upwards [Ioo_mem_nhds hg0 hg1] with g hg
      exact heq g hg.1 hg.2
    exact h1.congr_of_eventuallyEq hloc
  have hcomb := hsum.add (hkl.const_mul DU)
  have hzero : (∑ w ∈ U, d w * κ w / (1 - fstar)) +
      DU * (-f / fstar + (1 - f) / (1 - fstar)) = 0 := by
    have hsum_dk : ∑ w ∈ U, d w * κ w = (K - DU * fstar) / fstar := by
      have hexp : ∑ w ∈ U, d w * fstar * (1 + κ w) =
          fstar * (∑ w ∈ U, d w) + fstar * (∑ w ∈ U, d w * κ w) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hsum_d] at hexp
      have h1 : fstar * (∑ w ∈ U, d w * κ w) = K - DU * fstar := by linarith
      field_simp [hg_ne]
      linarith
    rw [← Finset.sum_div, hsum_dk]
    have hDUf : DU * f = K := hDU
    field_simp [hg_ne, h1g_ne]
    nlinarith [hDUf]
  rwa [hzero] at hcomb

/-- Exact coverage linear slope identities for `κ_T*` and `κ_P*` (Section 3.1). -/
theorem coverage_slopes_pos {fstar fbar kbar : ℝ}
    (hfstar : 0 < fstar) (hkbar : 0 < kbar) (hfbar_lt : fbar < 1)
    (hrel : fbar = fstar * (1 + kbar)) :
    let κT := Real.log (((1 + kbar) * (1 - fstar)) / (1 - fbar)) -
      Real.log ((1 - fbar) / (1 - fstar))
    let κP := -Real.log ((1 - fbar) / (1 - fstar))
    κT = Real.log (1 + kbar) + 2 * Real.log ((1 - fstar) / (1 - fbar)) ∧
      Real.log (1 + kbar) < κT ∧ 0 < κP := by
  intro κT κP
  have hf_lt : fstar < fbar := by nlinarith
  have h1fstar : 0 < 1 - fstar := by linarith
  have h1fbar : 0 < 1 - fbar := by linarith
  have h1k : 0 < 1 + kbar := by linarith
  have hratio_gt : 1 < (1 - fstar) / (1 - fbar) := (one_lt_div h1fbar).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((1 - fstar) / (1 - fbar)) := Real.log_pos hratio_gt
  have hid : κT = Real.log (1 + kbar) + 2 * Real.log ((1 - fstar) / (1 - fbar)) := by
    dsimp [κT]
    rw [Real.log_div (mul_ne_zero (ne_of_gt h1k) (ne_of_gt h1fstar)) (ne_of_gt h1fbar),
      Real.log_mul (ne_of_gt h1k) (ne_of_gt h1fstar),
      Real.log_div (ne_of_gt h1fbar) (ne_of_gt h1fstar),
      Real.log_div (ne_of_gt h1fstar) (ne_of_gt h1fbar)]
    ring
  have hκP : κP = Real.log ((1 - fstar) / (1 - fbar)) := by
    dsimp [κP]
    rw [Real.log_div (ne_of_gt h1fbar) (ne_of_gt h1fstar),
      Real.log_div (ne_of_gt h1fstar) (ne_of_gt h1fbar)]
    ring
  refine ⟨hid, by linarith, by rw [hκP]; exact hlog_pos⟩

/-! ### Part B: Exact `1/(4m)` Hessian Expansion & Young Absorption (Lemma 3.2(4)) -/

/-- Exact closed-form Hessian of `f_av(2m, D_T, D_P)` via `HasDerivAt` on `-θ_T*` and `-θ_P*`,
confirming Lemma 3.2(4) (Taylor quadratic coefficients `1/(4m)` for `(δD_T)^2` and
`α_T (δD_P)^2`, and `1/(2m)` for `δD_T δD_P`). -/
theorem avoidanceExp_exact_hessian {m DT DP : ℝ}
    (hm : 0 < m)
    (h1 : 0 < 1 - DT / (2 * m) - DP / (2 * m))
    (h2 : 0 < 1 - 2 * (DT / (2 * m)) - DP / (2 * m))
    (h3 : 0 < 1 - 2 * (DT / (2 * m))) :
    let αT := DT / (2 * m)
    let αP := DP / (2 * m)
    HasDerivAt (fun t => -thetaTStar (t / (2 * m)) αP)
      ((1 / (2 * m)) * (1 / (1 - αT - αP) + 2 / (1 - 2 * αT) - 4 / (1 - 2 * αT - αP))) DT ∧
    HasDerivAt (fun t => -thetaPStar (t / (2 * m)) αP)
      ((1 / (2 * m)) * (1 / (1 - αT - αP) - 2 / (1 - 2 * αT - αP))) DT ∧
    HasDerivAt (fun p => -thetaPStar αT (p / (2 * m)))
      (-αT / (2 * m * (1 - αT - αP) * (1 - 2 * αT - αP))) DP := by
  intro αT αP
  have h2m : 0 < 2 * m := by linarith
  have h2m_ne : 2 * m ≠ 0 := ne_of_gt h2m
  have h1_ne : 1 - αT - αP ≠ 0 := ne_of_gt h1
  have h2_ne : 1 - 2 * αT - αP ≠ 0 := ne_of_gt h2
  have h3_ne : 1 - 2 * αT ≠ 0 := ne_of_gt h3
  refine ⟨?_, ?_, ?_⟩
  · have hloc : (fun t => -thetaTStar (t / (2 * m)) αP) =ᶠ[nhds DT]
        (fun t => -Real.log (1 - t / (2 * m) - αP) - Real.log (1 - 2 * (t / (2 * m))) +
          2 * Real.log (1 - 2 * (t / (2 * m)) - αP)) := by
      have hc1 : ContinuousAt (fun t : ℝ => 1 - t / (2 * m) - αP) DT := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ => 1 - 2 * (t / (2 * m)) - αP) DT := by fun_prop
      have hc3 : ContinuousAt (fun t : ℝ => 1 - 2 * (t / (2 * m))) DT := by fun_prop
      filter_upwards [hc1.eventually (lt_mem_nhds h1), hc2.eventually (lt_mem_nhds h2),
        hc3.eventually (lt_mem_nhds h3)] with t ht1 ht2 ht3
      unfold thetaTStar
      rw [Real.log_div (mul_ne_zero (ne_of_gt ht1) (ne_of_gt ht3)) (pow_ne_zero 2 (ne_of_gt ht2)),
        Real.log_mul (ne_of_gt ht1) (ne_of_gt ht3), Real.log_pow]
      push_cast
      ring
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t / (2 * m) - αP) (-(1 / (2 * m))) DT := by
      have : HasDerivAt (fun t : ℝ => (1 - αP) - t * (2 * m)⁻¹) (-(2 * m)⁻¹) DT := by
        simpa using ((hasDerivAt_id DT).mul_const (2 * m)⁻¹).const_sub (1 - αP)
      have heq : (fun t : ℝ => 1 - t / (2 * m) - αP) = fun t => (1 - αP) - t * (2 * m)⁻¹ := by
        funext t; ring
      rw [heq]; simpa [one_div] using this
    have hd2 : HasDerivAt (fun t : ℝ => 1 - 2 * (t / (2 * m))) (-(2 / (2 * m))) DT := by
      have : HasDerivAt (fun t : ℝ => 1 - t * (2 / (2 * m))) (-(2 / (2 * m))) DT := by
        simpa using ((hasDerivAt_id DT).mul_const (2 / (2 * m))).const_sub 1
      have heq : (fun t : ℝ => 1 - 2 * (t / (2 * m))) = fun t => 1 - t * (2 / (2 * m)) := by
        funext t; ring
      rwa [heq]
    have hd3 : HasDerivAt (fun t : ℝ => 1 - 2 * (t / (2 * m)) - αP) (-(2 / (2 * m))) DT := by
      have : HasDerivAt (fun t : ℝ => (1 - αP) - t * (2 / (2 * m))) (-(2 / (2 * m))) DT := by
        simpa using ((hasDerivAt_id DT).mul_const (2 / (2 * m))).const_sub (1 - αP)
      have heq : (fun t : ℝ => 1 - 2 * (t / (2 * m)) - αP) =
          fun t => (1 - αP) - t * (2 / (2 * m)) := by
        funext t; ring
      rwa [heq]
    have hcomb := (((hd1.log h1_ne).neg).sub (hd2.log h3_ne)).add
      ((hd3.log h2_ne).const_mul 2)
    have hval :
        -(-(1 / (2 * m)) / (1 - αT - αP)) - -(2 / (2 * m)) / (1 - 2 * αT) +
          2 * (-(2 / (2 * m)) / (1 - 2 * αT - αP)) =
        1 / (2 * m) * (1 / (1 - αT - αP) + 2 / (1 - 2 * αT) - 4 / (1 - 2 * αT - αP)) := by
      field_simp [h2m_ne, h1_ne, h2_ne, h3_ne]
      ring
    rw [hval] at hcomb
    exact hcomb.congr_of_eventuallyEq hloc
  · have hloc : (fun t => -thetaPStar (t / (2 * m)) αP) =ᶠ[nhds DT]
        (fun t => -Real.log (1 - t / (2 * m) - αP) +
          Real.log (1 - 2 * (t / (2 * m)) - αP)) := by
      have hc1 : ContinuousAt (fun t : ℝ => 1 - t / (2 * m) - αP) DT := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ => 1 - 2 * (t / (2 * m)) - αP) DT := by fun_prop
      filter_upwards [hc1.eventually (lt_mem_nhds h1), hc2.eventually (lt_mem_nhds h2)] with t ht1 ht2
      unfold thetaPStar
      rw [Real.log_div (ne_of_gt ht1) (ne_of_gt ht2)]
      ring
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t / (2 * m) - αP) (-(1 / (2 * m))) DT := by
      have : HasDerivAt (fun t : ℝ => (1 - αP) - t * (2 * m)⁻¹) (-(2 * m)⁻¹) DT := by
        simpa using ((hasDerivAt_id DT).mul_const (2 * m)⁻¹).const_sub (1 - αP)
      have heq : (fun t : ℝ => 1 - t / (2 * m) - αP) = fun t => (1 - αP) - t * (2 * m)⁻¹ := by
        funext t; ring
      rw [heq]; simpa [one_div] using this
    have hd3 : HasDerivAt (fun t : ℝ => 1 - 2 * (t / (2 * m)) - αP) (-(2 / (2 * m))) DT := by
      have : HasDerivAt (fun t : ℝ => (1 - αP) - t * (2 / (2 * m))) (-(2 / (2 * m))) DT := by
        simpa using ((hasDerivAt_id DT).mul_const (2 / (2 * m))).const_sub (1 - αP)
      have heq : (fun t : ℝ => 1 - 2 * (t / (2 * m)) - αP) =
          fun t => (1 - αP) - t * (2 / (2 * m)) := by
        funext t; ring
      rwa [heq]
    have hcomb := ((hd1.log h1_ne).neg).add (hd3.log h2_ne)
    have hval :
        -(-(1 / (2 * m)) / (1 - αT - αP)) + -(2 / (2 * m)) / (1 - 2 * αT - αP) =
        1 / (2 * m) * (1 / (1 - αT - αP) - 2 / (1 - 2 * αT - αP)) := by
      field_simp [h2m_ne, h1_ne, h2_ne]
      ring
    rw [hval] at hcomb
    exact hcomb.congr_of_eventuallyEq hloc
  · have hloc : (fun p => -thetaPStar αT (p / (2 * m))) =ᶠ[nhds DP]
        (fun p => -Real.log (1 - αT - p / (2 * m)) +
          Real.log (1 - 2 * αT - p / (2 * m))) := by
      have hc1 : ContinuousAt (fun p : ℝ => 1 - αT - p / (2 * m)) DP := by fun_prop
      have hc2 : ContinuousAt (fun p : ℝ => 1 - 2 * αT - p / (2 * m)) DP := by fun_prop
      filter_upwards [hc1.eventually (lt_mem_nhds h1), hc2.eventually (lt_mem_nhds h2)] with p hp1 hp2
      unfold thetaPStar
      rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp2)]
      ring
    have hd1 : HasDerivAt (fun p : ℝ => 1 - αT - p / (2 * m)) (-(1 / (2 * m))) DP := by
      have : HasDerivAt (fun p : ℝ => (1 - αT) - p * (2 * m)⁻¹) (-(2 * m)⁻¹) DP := by
        simpa using ((hasDerivAt_id DP).mul_const (2 * m)⁻¹).const_sub (1 - αT)
      have heq : (fun p : ℝ => 1 - αT - p / (2 * m)) = fun p => (1 - αT) - p * (2 * m)⁻¹ := by
        funext p; ring
      rw [heq]; simpa [one_div] using this
    have hd2 : HasDerivAt (fun p : ℝ => 1 - 2 * αT - p / (2 * m)) (-(1 / (2 * m))) DP := by
      have : HasDerivAt (fun p : ℝ => (1 - 2 * αT) - p * (2 * m)⁻¹) (-(2 * m)⁻¹) DP := by
        simpa using ((hasDerivAt_id DP).mul_const (2 * m)⁻¹).const_sub (1 - 2 * αT)
      have heq : (fun p : ℝ => 1 - 2 * αT - p / (2 * m)) =
          fun p => (1 - 2 * αT) - p * (2 * m)⁻¹ := by
        funext p; ring
      rw [heq]; simpa [one_div] using this
    have hcomb := ((hd1.log h1_ne).neg).add (hd2.log h2_ne)
    have hval :
        -(-(1 / (2 * m)) / (1 - αT - αP)) + -(1 / (2 * m)) / (1 - 2 * αT - αP) =
        -αT / (2 * m * (1 - αT - αP) * (1 - 2 * αT - αP)) := by
      field_simp [h2m_ne, h1_ne, h2_ne]
      ring
    rw [hval] at hcomb
    exact hcomb.congr_of_eventuallyEq hloc

/-- Lemma 3.2(4) exact quadratic expansion identity and Young's inequality absorption:
`-(1/(4m)) x^2 - (1/(2m)) x y - (α_T/(4m)) y^2 = -(1/(4m))(x + y)^2 + ((1 - α_T)/(4m)) y^2 ≤ (1/(4m)) y^2`,
leaving only the positive `y^2/(4m)` term absorbed by Bernstein's tail for `Δ_P` when `65 r < n`. -/
theorem avoidance_quad_young_absorption {m αT x y n r dbar : ℝ}
    (hm : 0 < m) (hαT : 0 ≤ αT) (hn : 0 < n) (hd : 0 < dbar) (hr : 0 < r)
    (h2m : 2 * m = n * dbar) (hrn : 65 * r < n) :
    -(x ^ 2 / (4 * m)) - x * y / (2 * m) - αT * y ^ 2 / (4 * m) =
      -((x + y) ^ 2) / (4 * m) + (1 - αT) * y ^ 2 / (4 * m) ∧
    -(x ^ 2 / (4 * m)) - x * y / (2 * m) - αT * y ^ 2 / (4 * m) ≤ y ^ 2 / (4 * m) ∧
    (1 / (4 * m)) / (1 / (130 * r * dbar)) = 65 * r / n ∧
    (1 / (4 * m)) / (1 / (130 * r * dbar)) < 1 := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hd_ne : dbar ≠ 0 := ne_of_gt hd
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h4m_pos : 0 < 4 * m := by linarith
  have hid : -(x ^ 2 / (4 * m)) - x * y / (2 * m) - αT * y ^ 2 / (4 * m) =
      -((x + y) ^ 2) / (4 * m) + (1 - αT) * y ^ 2 / (4 * m) := by
    field_simp [hm_ne]
    ring
  have hle : -(x ^ 2 / (4 * m)) - x * y / (2 * m) - αT * y ^ 2 / (4 * m) ≤ y ^ 2 / (4 * m) := by
    rw [hid]
    have hsq : 0 ≤ (x + y) ^ 2 / (4 * m) := div_nonneg (sq_nonneg _) (le_of_lt h4m_pos)
    have hα : 0 ≤ αT * y ^ 2 / (4 * m) := div_nonneg (mul_nonneg hαT (sq_nonneg y)) (le_of_lt h4m_pos)
    have hrew : (1 - αT) * y ^ 2 / (4 * m) = y ^ 2 / (4 * m) - αT * y ^ 2 / (4 * m) := by ring
    have hneg : -((x + y) ^ 2) / (4 * m) = -((x + y) ^ 2 / (4 * m)) := by ring
    linarith
  have hrat : (1 / (4 * m)) / (1 / (130 * r * dbar)) = 65 * r / n := by
    have h4m_eq : 4 * m = 2 * (n * dbar) := by linarith
    rw [h4m_eq]
    field_simp [hn_ne, hd_ne, hr_ne]
    ring
  refine ⟨hid, hle, hrat, ?_⟩
  rw [hrat]
  exact (div_lt_one hn).mpr hrn

/-! ### Part C: Exact `(gD)` Bernstein Exponent Margins (`6.06 > 5`, `4.96 > 4.5`, `3.17 > 3`) -/

/-- Exact Bernstein exponent `y^2 / (2 V + (2/3) A y)`. -/
noncomputable def bernsteinExp (V A y : ℝ) : ℝ :=
  y ^ 2 / (2 * V + (2 / 3) * A * y)

/-- Lemma 3.2(4) `(gD)` Bernstein margin for `Δ_T`: exact limit `200/33 > 6.06 > 5` and explicit
bound `≥ 5 L^2` whenever `64 L^3 ≤ t`. -/
theorem bernstein_deltaT_dominance {t dbar L : ℝ}
    (ht : 0 < t) (hd : 0 < dbar) (hL : 0 < L) (htL : 64 * L ^ 3 ≤ t) :
    (200 : ℝ) / 33 > 6.06 ∧
      bernsteinExp (33 * t * dbar) (4 * Real.sqrt (dbar * L)) (20 * L * Real.sqrt (t * dbar)) ≥
        5 * L ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  unfold bernsteinExp
  have htd : 0 < t * dbar := mul_pos ht hd
  have hdl : 0 < dbar * L := mul_pos hd hL
  have hnum : (20 * L * Real.sqrt (t * dbar)) ^ 2 = 400 * L ^ 2 * t * dbar := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt htd)]
    ring
  have hsqrt_prod : Real.sqrt (dbar * L) * Real.sqrt (t * dbar) = dbar * Real.sqrt (t * L) := by
    rw [← Real.sqrt_mul (le_of_lt hdl)]
    have : dbar * L * (t * dbar) = dbar ^ 2 * (t * L) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg dbar), Real.sqrt_sq (le_of_lt hd)]
  have h8 : 8 * Real.sqrt (L ^ 3) ≤ Real.sqrt t := by
    have h1 : (8 * Real.sqrt (L ^ 3)) ^ 2 = 64 * L ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    nlinarith [Real.sqrt_nonneg (L ^ 3), Real.sqrt_nonneg t]
  have hL3 : Real.sqrt (L ^ 3) = L * Real.sqrt L := by
    have : L ^ 3 = L ^ 2 * L := by ring
    rw [this, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (le_of_lt hL)]
  have hsqrt_tL : L * Real.sqrt (t * L) ≤ t / 8 := by
    rw [Real.sqrt_mul (le_of_lt ht)]
    have h3 : 8 * L * Real.sqrt L ≤ Real.sqrt t := by linarith
    have h4 : 8 * L * Real.sqrt L * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t :=
      mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg t)
    rw [Real.mul_self_sqrt (le_of_lt ht)] at h4
    linarith
  have hden_pos : 0 < 2 * (33 * t * dbar) + 2 / 3 * (4 * Real.sqrt (dbar * L)) *
      (20 * L * Real.sqrt (t * dbar)) := by positivity
  rw [ge_iff_le, le_div_iff₀ hden_pos, hnum]
  have hAy : 2 / 3 * (4 * Real.sqrt (dbar * L)) * (20 * L * Real.sqrt (t * dbar)) =
      (160 / 3) * dbar * (L * Real.sqrt (t * L)) := by
    have : 2 / 3 * (4 * Real.sqrt (dbar * L)) * (20 * L * Real.sqrt (t * dbar)) =
        (160 / 3) * L * (Real.sqrt (dbar * L) * Real.sqrt (t * dbar)) := by ring
    rw [this, hsqrt_prod]
    ring
  rw [hAy]
  have hbound : (160 / 3) * dbar * (L * Real.sqrt (t * L)) ≤ (160 / 3) * dbar * (t / 8) :=
    mul_le_mul_of_nonneg_left hsqrt_tL (by positivity)
  nlinarith [sq_nonneg L]

/-- Lemma 3.2(4) `(gD)` Bernstein margin for `Δ_P`: unconditionally for ALL `r ≥ 0, d̄ > 0, L > 0`,
the exponent strictly exceeds `(625/126) L^2 > 4.96 L^2 > 4.5 L^2`. -/
theorem bernstein_deltaP_dominance {r dbar L : ℝ}
    (hr : 0 ≤ r) (hd : 0 < dbar) (hL : 0 < L) :
    (625 : ℝ) / 126 > 4.96 ∧
      bernsteinExp (63 * r * dbar) (4 * Real.sqrt (dbar * L))
        (25 * L * Real.sqrt (r * dbar) + 60 * L ^ 2 * Real.sqrt (dbar * L)) >
        (625 / 126) * L ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  unfold bernsteinExp
  set s := Real.sqrt (r * dbar)
  set w := Real.sqrt (dbar * L)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hw : 0 < w := Real.sqrt_pos.mpr (mul_pos hd hL)
  have hs2 : s ^ 2 = r * dbar := Real.sq_sqrt (mul_nonneg hr (le_of_lt hd))
  have hw2 : w ^ 2 = dbar * L := Real.sq_sqrt (mul_pos hd hL).le
  have hden_pos : 0 < 2 * (63 * r * dbar) +
      2 / 3 * (4 * w) * (25 * L * s + 60 * L ^ 2 * w) := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden_pos]
  have h1 : 63 * r * dbar = 63 * s ^ 2 := by rw [hs2]; ring
  rw [h1]
  have h2 : (625 / 126) * L ^ 2 * (2 * (63 * s ^ 2) + 2 / 3 * (4 * w) * (25 * L * s + 60 * L ^ 2 * w)) <
      (25 * L * s + 60 * L ^ 2 * w) ^ 2 := by
    have hdiff :
        (25 * L * s + 60 * L ^ 2 * w) ^ 2 -
          (625 / 126) * L ^ 2 * (2 * (63 * s ^ 2) + 2 / 3 * (4 * w) * (25 * L * s + 60 * L ^ 2 * w)) =
        (3000 - 62500 / 189) * L ^ 3 * s * w + (3600 - 50000 / 63) * L ^ 4 * w ^ 2 := by
      ring
    have ht1 : 0 ≤ (3000 - 62500 / 189 : ℝ) * L ^ 3 * s * w := by positivity
    have ht2 : 0 < (3600 - 50000 / 63 : ℝ) * L ^ 4 * w ^ 2 := by positivity
    linarith
  exact h2

/-- Lemma 3.2(4) `(gD)` Bernstein margin for `Q_P`: unconditionally for ALL `r ≥ 0, d̄ > 0, L > 0`,
the exponent strictly exceeds `(200/63) L^2 > 3.17 L^2 > 3 L^2`. -/
theorem bernstein_QP_dominance {r dbar L : ℝ}
    (hr : 0 ≤ r) (hd : 0 < dbar) (hL : 0 < L) :
    (200 : ℝ) / 63 > 3.17 ∧
      bernsteinExp (63 * r * dbar ^ 2) (16 * dbar * L)
        (20 * L * Real.sqrt r * dbar + 60 * L ^ 3 * dbar) >
        (200 / 63) * L ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  unfold bernsteinExp
  set s := Real.sqrt r
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr
  have hden_pos : 0 < 2 * (63 * r * dbar ^ 2) +
      2 / 3 * (16 * dbar * L) * (20 * L * s * dbar + 60 * L ^ 3 * dbar) := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden_pos]
  have h1 : 63 * r * dbar ^ 2 = 63 * s ^ 2 * dbar ^ 2 := by rw [hs2]
  rw [h1]
  have hdiff :
      (20 * L * s * dbar + 60 * L ^ 3 * dbar) ^ 2 -
        (200 / 63) * L ^ 2 *
          (2 * (63 * s ^ 2 * dbar ^ 2) + 2 / 3 * (16 * dbar * L) *
            (20 * L * s * dbar + 60 * L ^ 3 * dbar)) =
      (2400 - 128000 / 189) * L ^ 4 * s * dbar ^ 2 +
        (3600 - 128000 / 63) * L ^ 6 * dbar ^ 2 := by
    ring
  have ht1 : 0 ≤ (2400 - 128000 / 189 : ℝ) * L ^ 4 * s * dbar ^ 2 := by positivity
  have ht2 : 0 < (3600 - 128000 / 63 : ℝ) * L ^ 6 * dbar ^ 2 := by positivity
  linarith

/-- Lemma 3.2(4) `(gD)` Bernstein margin for `Q_T`: exact limit `200/33 > 6.06 > 5` and explicit
bound `≥ 5 L^2` whenever `400 L^4 ≤ t`. -/
theorem bernstein_QT_dominance {t dbar L : ℝ}
    (ht : 0 < t) (hd : 0 < dbar) (hL : 0 < L) (htL : 400 * L ^ 4 ≤ t) :
    bernsteinExp (33 * t * dbar ^ 2) (16 * dbar * L) (20 * L * Real.sqrt t * dbar) ≥
      5 * L ^ 2 := by
  unfold bernsteinExp
  have hnum : (20 * L * Real.sqrt t * dbar) ^ 2 = 400 * L ^ 2 * t * dbar ^ 2 := by
    have : (20 * L * Real.sqrt t * dbar) ^ 2 = 400 * L ^ 2 * (Real.sqrt t) ^ 2 * dbar ^ 2 := by ring
    rw [this, Real.sq_sqrt (le_of_lt ht)]
  have h20 : 20 * L ^ 2 ≤ Real.sqrt t := by
    have h1 : (20 * L ^ 2) ^ 2 = 400 * L ^ 4 := by ring
    have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    nlinarith [Real.sqrt_nonneg t, sq_nonneg L]
  have hLt : L ^ 2 * Real.sqrt t ≤ t / 20 := by
    have h3 : 20 * L ^ 2 * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t :=
      mul_le_mul_of_nonneg_right h20 (Real.sqrt_nonneg t)
    rw [Real.mul_self_sqrt (le_of_lt ht)] at h3
    linarith
  have hden_pos : 0 < 2 * (33 * t * dbar ^ 2) +
      2 / 3 * (16 * dbar * L) * (20 * L * Real.sqrt t * dbar) := by positivity
  rw [ge_iff_le, le_div_iff₀ hden_pos, hnum]
  have hAy : 2 / 3 * (16 * dbar * L) * (20 * L * Real.sqrt t * dbar) =
      (640 / 3) * dbar ^ 2 * (L ^ 2 * Real.sqrt t) := by ring
  rw [hAy]
  have hbound : (640 / 3) * dbar ^ 2 * (L ^ 2 * Real.sqrt t) ≤
      (640 / 3) * dbar ^ 2 * (t / 20) :=
    mul_le_mul_of_nonneg_left hLt (by positivity)
  nlinarith [sq_nonneg L, sq_nonneg dbar]

/-- Unified Lemma 3.2(4) `(gD)` Bernstein exponent dominance theorem:
all four `(gD)` statistics simultaneously clear their claimed margins (`6.06 > 5`, `4.96 > 4.5`,
`6.06 > 5`, `3.17 > 3`). -/
theorem bernstein_exponents_gD_dominance {t r dbar L : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (hd : 0 < dbar) (hL : 0 < L)
    (htL3 : 64 * L ^ 3 ≤ t) (htL4 : 400 * L ^ 4 ≤ t) :
    bernsteinExp (33 * t * dbar) (4 * Real.sqrt (dbar * L)) (20 * L * Real.sqrt (t * dbar)) ≥
        5 * L ^ 2 ∧
    bernsteinExp (63 * r * dbar) (4 * Real.sqrt (dbar * L))
        (25 * L * Real.sqrt (r * dbar) + 60 * L ^ 2 * Real.sqrt (dbar * L)) >
        4.96 * L ^ 2 ∧
    bernsteinExp (33 * t * dbar ^ 2) (16 * dbar * L) (20 * L * Real.sqrt t * dbar) ≥
        5 * L ^ 2 ∧
    bernsteinExp (63 * r * dbar ^ 2) (16 * dbar * L)
        (20 * L * Real.sqrt r * dbar + 60 * L ^ 3 * dbar) >
        3.17 * L ^ 2 := by
  have h1 := (bernstein_deltaT_dominance ht hd hL htL3).2
  have ⟨h2c, h2⟩ := bernstein_deltaP_dominance hr hd hL
  have h3 := bernstein_QT_dominance ht hd hL htL4
  have ⟨h4c, h4⟩ := bernstein_QP_dominance hr hd hL
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  refine ⟨h1, lt_trans (mul_lt_mul_of_pos_right h2c hL2) h2, h3,
    lt_trans (mul_lt_mul_of_pos_right h4c hL2) h4⟩

/-! ### Part D: Strict Concavity of the One-Variable Model `psiSmModel` on `[1, r_C]` (Lemma 3.2(5)) -/

/-- One-variable smooth `r`-mode model `ψ(r) = r (ln r_eff + 1 - ln r) - (1/2) ln(2 r (k - r)) + (3 a / (2 k)) r^2`
(with `r_eff` held fixed) capturing the leading `r`-dependence of `Ψ_sm(k, r; d)` in Lemma 3.2(5). -/
noncomputable def psiSmModel (rEff k a r : ℝ) : ℝ :=
  r * (Real.log rEff + 1 - Real.log r) - (1 / 2) * Real.log (2 * r * (k - r)) +
    (3 * a / (2 * k)) * r ^ 2

/-- First derivative of `psiSmModel`: `ln(r_eff / r) - 1/(2r) + 1/(2(k - r)) + (3a/k) r`. -/
noncomputable def psiSmModelDeriv (rEff k a r : ℝ) : ℝ :=
  Real.log rEff - Real.log r - 1 / (2 * r) + 1 / (2 * (k - r)) + (3 * a / k) * r

/-- Second derivative of `psiSmModel`: `-1/r + 1/(2 r^2) + 1/(2 (k - r)^2) + 3a/k`. -/
noncomputable def psiSmModelDeriv2 (k a r : ℝ) : ℝ :=
  -(1 / r) + 1 / (2 * r ^ 2) + 1 / (2 * (k - r) ^ 2) + 3 * a / k

/-- Exact first and second derivatives of `psiSmModel` on `(0, k)`. -/
theorem psiSmModel_derivs {rEff k a r : ℝ} (hr0 : 0 < r) (hrk : r < k) :
    HasDerivAt (psiSmModel rEff k a) (psiSmModelDeriv rEff k a r) r ∧
    HasDerivAt (psiSmModelDeriv rEff k a) (psiSmModelDeriv2 k a r) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hkr_pos : 0 < k - r := by linarith
  have hkr_ne : k - r ≠ 0 := ne_of_gt hkr_pos
  have h2rkr_ne : 2 * r * (k - r) ≠ 0 := by positivity
  constructor
  · have h1 : HasDerivAt (fun x : ℝ => x * (Real.log rEff + 1 - Real.log x))
        (1 * (Real.log rEff + 1 - Real.log r) + r * (-r⁻¹)) r := by
      have hlog : HasDerivAt (fun x : ℝ => Real.log rEff + 1 - Real.log x) (-r⁻¹) r :=
        (Real.hasDerivAt_log hr_ne).const_sub (Real.log rEff + 1)
      exact (hasDerivAt_id r).mul hlog
    have h2inner : HasDerivAt (fun x : ℝ => 2 * x * (k - x))
        ((2 * 1) * (k - r) + (2 * r) * (-1)) r := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) r := (hasDerivAt_id r).const_mul 2
      have hb : HasDerivAt (fun x : ℝ => k - x) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub k
      exact ha.mul hb
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * Real.log (2 * x * (k - x)))
        ((1 / 2) * (((2 * 1) * (k - r) + (2 * r) * (-1)) / (2 * r * (k - r)))) r :=
      (h2inner.log h2rkr_ne).const_mul (1 / 2)
    have h3 : HasDerivAt (fun x : ℝ => (3 * a / (2 * k)) * x ^ 2)
        ((3 * a / (2 * k)) * (2 * r ^ 1)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (3 * a / (2 * k))
    have hcomb := (h1.sub h2).add h3
    have hval :
        (1 * (Real.log rEff + 1 - Real.log r) + r * -r⁻¹) -
          1 / 2 * ((2 * 1 * (k - r) + 2 * r * -1) / (2 * r * (k - r))) +
          3 * a / (2 * k) * (2 * r ^ 1) =
        psiSmModelDeriv rEff k a r := by
      unfold psiSmModelDeriv
      field_simp [hr_ne, hkr_ne]
      ring
    unfold psiSmModel
    rwa [hval] at hcomb
  · have h1 : HasDerivAt (fun x : ℝ => Real.log rEff - Real.log x) (-r⁻¹) r :=
      (Real.hasDerivAt_log hr_ne).const_sub (Real.log rEff)
    have h2 : HasDerivAt (fun x : ℝ => 1 / (2 * x)) (-(2 * 1) / (2 * r) ^ 2) r := by
      have hd : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) r := (hasDerivAt_id r).const_mul 2
      have hinv := hd.inv (mul_ne_zero two_ne_zero hr_ne)
      have heq : (fun x : ℝ => 1 / (2 * x)) = fun x => (2 * x)⁻¹ := by funext x; rw [one_div]
      rw [heq]; exact hinv
    have h3 : HasDerivAt (fun x : ℝ => 1 / (2 * (k - x)))
        (-(2 * (-1)) / (2 * (k - r)) ^ 2) r := by
      have hd : HasDerivAt (fun x : ℝ => 2 * (k - x)) (2 * (-1)) r := by
        have hsub : HasDerivAt (fun x : ℝ => k - x) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub k
        exact hsub.const_mul 2
      have hinv := hd.inv (mul_ne_zero two_ne_zero hkr_ne)
      have heq : (fun x : ℝ => 1 / (2 * (k - x))) = fun x => (2 * (k - x))⁻¹ := by
        funext x; rw [one_div]
      rw [heq]; exact hinv
    have h4 : HasDerivAt (fun x : ℝ => (3 * a / k) * x) ((3 * a / k) * 1) r :=
      (hasDerivAt_id r).const_mul (3 * a / k)
    have hcomb := ((h1.sub h2).add h3).add h4
    have hval :
        -r⁻¹ - -(2 * 1) / (2 * r) ^ 2 + -(2 * -1) / (2 * (k - r)) ^ 2 + 3 * a / k * 1 =
        psiSmModelDeriv2 k a r := by
      unfold psiSmModelDeriv2
      field_simp [hr_ne, hkr_ne]
      ring
    unfold psiSmModelDeriv
    rwa [hval] at hcomb

/-- Lemma 3.2(5) quantitative curvature bound on `[1, r_C]` for the one-variable model `psiSmModel`:
`ψ''(r) = -1/r + O(1/r^2 + 1/(r L^2))`, with explicit inequality
`|ψ''(r) + 1/r| ≤ (1/r)(1/(2r) + (3 a + 1)/L^3)` and `ψ''(r) ≤ -1/(8r) < 0` on `[1, r_C]`. -/
theorem psiSmModel_curvature_bound {k a L rC r : ℝ}
    (ha : 0 ≤ a) (hL : 2 ≤ L) (hk : 4 * rC ≤ k) (hrC_k : rC ≤ k / L ^ 3)
    (haL : 3 * a / L ^ 3 ≤ 1 / 4) (hr1 : 1 ≤ r) (hrrC : r ≤ rC) :
    |psiSmModelDeriv2 k a r + 1 / r| ≤ (1 / r) * (1 / (2 * r) + (3 * a + 1) / L ^ 3) ∧
      psiSmModelDeriv2 k a r ≤ -(1 / (8 * r)) := by
  have hr0 : 0 < r := by linarith
  have hrC0 : 0 < rC := by linarith
  have hL0 : 0 < L := by linarith
  have hL3 : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    linarith
  have hk_pos : 0 < k := by linarith
  have hkr : (3 / 4) * k ≤ k - r := by linarith
  have hkr_pos : 0 < k - r := by linarith
  have h1 : psiSmModelDeriv2 k a r + 1 / r =
      1 / (2 * r ^ 2) + 1 / (2 * (k - r) ^ 2) + 3 * a / k := by
    unfold psiSmModelDeriv2; ring
  have hpos_sum : 0 ≤ 1 / (2 * r ^ 2) + 1 / (2 * (k - r) ^ 2) + 3 * a / k := by positivity
  have hrL3 : r * L ^ 3 ≤ k := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 3)).mp hrC_k
    nlinarith
  have hterm_a : 3 * a / k ≤ (1 / r) * (3 * a / L ^ 3) := by
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ hk_pos (by positivity)]
    nlinarith
  have hterm_kr : 1 / (2 * (k - r) ^ 2) ≤ (1 / r) * (1 / L ^ 3) := by
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk_ge_8 : 8 ≤ k := by nlinarith
    have hsq : (9 / 16) * k ^ 2 ≤ (k - r) ^ 2 := by nlinarith
    have h1' : r * L ^ 3 ≤ k := hrL3
    have h2' : k ≤ (9 / 8) * k ^ 2 := by nlinarith
    nlinarith
  have hterm_r : 1 / (2 * r ^ 2) = (1 / r) * (1 / (2 * r)) := by
    field_simp [ne_of_gt hr0]
  constructor
  · rw [h1, abs_of_nonneg hpos_sum]
    have : (1 / r) * (1 / (2 * r) + (3 * a + 1) / L ^ 3) =
        (1 / r) * (1 / (2 * r)) + (1 / r) * (1 / L ^ 3) + (1 / r) * (3 * a / L ^ 3) := by ring
    linarith
  · have h1r : 1 / (2 * r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
    have h1L : 1 / L ^ 3 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsum : 1 / (2 * r) + (3 * a + 1) / L ^ 3 ≤ 1 / 2 + 1 / 4 + 1 / 8 := by
      have : (3 * a + 1) / L ^ 3 = 3 * a / L ^ 3 + 1 / L ^ 3 := by ring
      linarith
    have hmul : (1 / r) * (1 / (2 * r) + (3 * a + 1) / L ^ 3) ≤ (1 / r) * (7 / 8) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hstep : psiSmModelDeriv2 k a r + 1 / r ≤ (1 / r) * (7 / 8) := by
      have : (1 / r) * (1 / (2 * r) + (3 * a + 1) / L ^ 3) =
          (1 / r) * (1 / (2 * r)) + (1 / r) * (1 / L ^ 3) + (1 / r) * (3 * a / L ^ 3) := by ring
      linarith
    have heigh : (1 / r) * (7 / 8) - 1 / r = -(1 / (8 * r)) := by ring
    linarith

/-- Lemma 3.2(5) strict concavity on `[1, r_C]` for the one-variable model `psiSmModel`:
`psiSmModel rEff k a` is strictly concave on `Set.Icc 1 rC`, guaranteeing a unique maximizer on `[1, r_C]`. -/
theorem psiSmModel_strictConcaveOn_Icc {rEff k a L rC : ℝ}
    (ha : 0 ≤ a) (hL : 2 ≤ L) (hk : 4 * rC ≤ k) (hrC_k : rC ≤ k / L ^ 3)
    (haL : 3 * a / L ^ 3 ≤ 1 / 4) :
    StrictConcaveOn ℝ (Set.Icc 1 rC) (psiSmModel rEff k a) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 1 rC)
  · intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hrk : r < k := by linarith [hr.2]
    exact (psiSmModel_derivs hr0 hrk).1.continuousAt.continuousWithinAt
  · intro r hr
    have hmem : r ∈ Set.Ioo 1 rC := by simpa [interior_Icc] using hr
    have hr0 : 0 < r := by linarith [hmem.1]
    have hrk : r < k := by linarith [hmem.2]
    have hd2 : deriv^[2] (psiSmModel rEff k a) r = psiSmModelDeriv2 k a r := by
      have heq_d : deriv (psiSmModel rEff k a) =ᶠ[nhds r] psiSmModelDeriv rEff k a := by
        filter_upwards [Ioo_mem_nhds hr0 hrk] with x hx
        exact (psiSmModel_derivs hx.1 hx.2).1.deriv
      change deriv (deriv (psiSmModel rEff k a)) r = psiSmModelDeriv2 k a r
      rw [heq_d.deriv_eq]
      exact (psiSmModel_derivs hr0 hrk).2.deriv
    rw [hd2]
    have hcurv := (psiSmModel_curvature_bound ha hL hk hrC_k haL (le_of_lt hmem.1) (le_of_lt hmem.2)).2
    have hneg : -(1 / (8 * r)) < 0 := neg_lt_zero.mpr (by positivity)
    linarith

/-- Uniqueness of the maximizer of the one-variable model `psiSmModel` on `[1, r_C]` (Lemma 3.2(5)). -/
theorem psiSmModel_maximizer_unique {rEff k a L rC r₁ r₂ : ℝ}
    (ha : 0 ≤ a) (hL : 2 ≤ L) (hk : 4 * rC ≤ k) (hrC_k : rC ≤ k / L ^ 3)
    (haL : 3 * a / L ^ 3 ≤ 1 / 4)
    (hr₁ : r₁ ∈ Set.Icc 1 rC) (hr₂ : r₂ ∈ Set.Icc 1 rC)
    (hmax₁ : ∀ r ∈ Set.Icc 1 rC, psiSmModel rEff k a r ≤ psiSmModel rEff k a r₁)
    (hmax₂ : ∀ r ∈ Set.Icc 1 rC, psiSmModel rEff k a r ≤ psiSmModel rEff k a r₂) :
    r₁ = r₂ := by
  by_contra hne
  have hsc := psiSmModel_strictConcaveOn_Icc (rEff := rEff) ha hL hk hrC_k haL
  have hmid : (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂ ∈ Set.Icc 1 rC :=
    convex_Icc 1 rC hr₁ hr₂ (by norm_num) (by norm_num) (by norm_num)
  have hstrict := hsc.2 hr₁ hr₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ := hmax₁ _ hmid
  have heq : psiSmModel rEff k a r₁ = psiSmModel rEff k a r₂ :=
    le_antisymm (hmax₂ r₁ hr₁) (hmax₁ r₂ hr₂)
  simp only [smul_eq_mul] at hstrict hle₁
  linarith

/-- Lemma 3.2(5) boundary singularity diagnosis: `psiSmModel` is unbounded above as `r → 0⁺` because
of the `-(1/2) ln(2 r (k - r))` determinant term, so no maximizer exists on `(0, r_C]`. -/
theorem psiSmModel_unbounded_near_zero {rEff k a : ℝ}
    (ha : 0 ≤ a) (hk : 2 ≤ k) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ B < psiSmModel rEff k a r := by
  -- Choose `r = min (1/2) (exp (-2 * (|B| + |ln rEff| + ln(2k) + 2)))`
  set C := |B| + |Real.log rEff| + Real.log (2 * k) + 2
  have hC : 2 ≤ C := by
    have h1 : 0 ≤ |B| := abs_nonneg B
    have h2 : 0 ≤ |Real.log rEff| := abs_nonneg _
    have h3 : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
    linarith
  set r := Real.exp (-2 * C)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  refine ⟨r, hr_pos, hr_lt1, ?_⟩
  unfold psiSmModel
  have hkr_pos : 0 < k - r := by linarith
  have h2rkr_le : 2 * r * (k - r) ≤ 2 * k * r := by nlinarith
  have hlog_le : Real.log (2 * r * (k - r)) ≤ Real.log (2 * k * r) :=
    Real.log_le_log (by positivity) h2rkr_le
  have hlog_mul : Real.log (2 * k * r) = Real.log (2 * k) + Real.log r :=
    Real.log_mul (by linarith) (ne_of_gt hr_pos)
  have hlog_r : Real.log r = -2 * C := Real.log_exp _
  have hr_log_r : r * (1 - Real.log r) ≥ 0 := by
    have : 0 ≤ 1 - Real.log r := by rw [hlog_r]; linarith
    exact mul_nonneg (le_of_lt hr_pos) this
  have hr_rEff : -|Real.log rEff| ≤ r * Real.log rEff := by
    have h1 : -|Real.log rEff| ≤ Real.log rEff := neg_abs_le _
    have h2 : r * (-|Real.log rEff|) ≤ r * Real.log rEff :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
    have h3 : -|Real.log rEff| ≤ r * (-|Real.log rEff|) := by
      nlinarith [abs_nonneg (Real.log rEff)]
    linarith
  have hquad : 0 ≤ (3 * a / (2 * k)) * r ^ 2 := by positivity
  have hB_le : B ≤ |B| := le_abs_self B
  have hsplit : r * (Real.log rEff + 1 - Real.log r) =
      r * Real.log rEff + r * (1 - Real.log r) := by ring
  have hC_def : C = |B| + |Real.log rEff| + Real.log (2 * k) + 2 := rfl
  have hlog2k_nn : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  linarith

end AlphaWallBreaker

end
