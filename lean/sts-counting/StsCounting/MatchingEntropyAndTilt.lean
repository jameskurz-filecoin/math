module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Pillar 5: Weighted Matching Entropy Cancellation, Exact Integrals & Complex Bilinear Tilt

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the algebraic, linear-algebraic, and real-integral backbone of the upper bound
(Sections 8–10 of Paper 16) and its Kahn–Lovász baseline (Section 1.2):

1. **Eight-term entropy cancellation** (`entropy_eight_term_cancellation_rat` and
   `entropy_eight_term_cancellation_real`): all eight leading coefficients in units of `K / D`
   (`1/2, -1, -1, 1/2, 1/4, 0, 1/2, 1/4`) sum identically to `0`.
2. **Exact graph Taylor-grouping identity** (`entropy_taylor_grouping_identity`):
   for any finite symmetric graph `H` with degrees `d_x` and symmetric codegree tilts `u_{xy}`,
   setting `Δ_x = d_x / D - 1` and `X_{xy} = t_x + t_y + u_{xy}`, the quadratic expansion of
   `∑_x t_x + (1/2) ∑_x (s_x - 1) + ∑_{P} u` equals identically
   `(1/2) ∑_x Δ_x - ∑_x t_x Δ_x - D⁻¹ ∑_H u + (2D)⁻¹ ∑_H X^2 + ∑_P u`.
3. **Exact main entropy integral** (`sts_main_entropy_integral`):
   for every real `n > 0`,
   `(n * (n - 1) / 2) * ∫ p in (0:ℝ)..1, p^2 * (Real.log (n * p^3) - 1) = (n * (n - 1) / 6) * (Real.log n - 2)`.
4. **Exact Kahn–Lovász baseline integral** (`kahn_lovasz_baseline_integral`):
   for every real `n > 1`,
   `∫ p in (n ^ (-(1/3 : ℝ)))..1, Real.log (n * p^3) / (4 * p) = (1 / 24) * (Real.log n)^2`.
5. **Complex bilinear tilt identity** (`complex_bilinear_tilt_identity`):
   for any complex symmetric matrix `Γ` (`Γ.transpose = Γ`) and vectors `w, hbar : ι → ℂ`
   with `Γ *ᵥ hbar = 0`, `dotProduct w (Γ *ᵥ w) = dotProduct (w - hbar) (Γ *ᵥ (w - hbar))`.
6. **Real-eigenbasis conjugation nullity** (`real_eigenbasis_nullity_and_conj`):
   if `B : Matrix ι ι ℝ` kills real eigenvectors `v_j`, then `B.map Complex.ofReal` kills BOTH
   `h = ∑_j c_j • (v_j : ι → ℂ)` AND its componentwise complex conjugate `star h`.
7. **Near/far modulus bounds** (`near_inv_sub_conj_bound` and `far_norm_bound`):
   for `1/2 ≤ ‖z‖ ≤ 3/2`, `‖z⁻¹ - star z‖ ≤ 5 * |‖z‖ - 1|`; for `‖z‖ < 1/2 ∨ 3/2 < ‖z‖`,
   `‖z‖ ≤ 3 * |‖z‖ - 1|`.
-/

@[expose] public section

namespace StsCounting

open Finset Matrix intervalIntegral

/-- All eight leading entropy coefficients in units of `K / D` sum identically to `0` in `ℚ`. -/
theorem entropy_eight_term_cancellation_rat :
    (1 / 2 : ℚ) + (-1) + (-1) + (1 / 2) + (1 / 4) + 0 + (1 / 2) + (1 / 4) = 0 := by
  norm_num

/-- All eight leading entropy coefficients in units of `K / D` sum identically to `0` in `ℝ`. -/
theorem entropy_eight_term_cancellation_real :
    (1 / 2 : ℝ) + (-1) + (-1) + (1 / 2) + (1 / 4) + 0 + (1 / 2) + (1 / 4) = 0 := by
  norm_num

/-- **Exact quadratic Taylor-grouping identity** (equation (10.3) in Section 10 of Paper 16):
on any finite graph `H` (symmetric `0/1` adjacency `adj` with zero diagonal) with degrees
`d_x = ∑_y adj x y`, setting `Δ_x = d_x / D - 1`, `X_{xy} = t_x + t_y + u_{xy}`, and
quadratic row sum `s_x = D⁻¹ ∑_y adj x y * (1 - X_{xy} + X_{xy}^2 / 2)`, we have identically:
`∑_x t_x + (1/2) ∑_x (s_x - 1) + P_sum =
  (1/2) ∑_x Δ_x - ∑_x t_x Δ_x - (1/(2D)) ∑_{x,y} adj x y * u_{xy}
  + (1/(4D)) ∑_{x,y} adj x y * X_{xy}^2 + P_sum`,
where `(1/2) ∑_{x,y}` is the sum over unordered edges of `H`. -/
theorem entropy_taylor_grouping_identity {I : Type*} [Fintype I]
    (adj : I → I → ℝ) (hadj : ∀ x y, adj x y = adj y x)
    (t : I → ℝ) (u : I → I → ℝ) (D P_sum : ℝ) (hD : D ≠ 0) :
    let d : I → ℝ := fun x => ∑ y : I, adj x y
    let Δ : I → ℝ := fun x => d x / D - 1
    let X : I → I → ℝ := fun x y => t x + t y + u x y
    let s : I → ℝ := fun x => D⁻¹ * ∑ y : I, adj x y * (1 - X x y + X x y ^ 2 / 2)
    (∑ x : I, t x) + (1 / 2 : ℝ) * (∑ x : I, (s x - 1)) + P_sum =
      (1 / 2 : ℝ) * (∑ x : I, Δ x)
      - (∑ x : I, t x * Δ x)
      - (1 / (2 * D)) * (∑ x : I, ∑ y : I, adj x y * u x y)
      + (1 / (4 * D)) * (∑ x : I, ∑ y : I, adj x y * X x y ^ 2)
      + P_sum := by
  intro d Δ X s
  have hsym_t : ∑ x : I, ∑ y : I, adj x y * t y = ∑ x : I, ∑ y : I, adj x y * t x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hadj y x]
  have hsum_t_deg : ∑ x : I, ∑ y : I, adj x y * t x = ∑ x : I, d x * t x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
  have hs_expand :
      ∑ x : I, (s x - 1) =
        ∑ x : I, Δ x
        - (2 / D) * (∑ x : I, d x * t x)
        - (1 / D) * (∑ x : I, ∑ y : I, adj x y * u x y)
        + (1 / (2 * D)) * (∑ x : I, ∑ y : I, adj x y * X x y ^ 2) := by
    have hstep : ∀ x : I,
        s x - 1 =
          Δ x
          - D⁻¹ * (∑ y : I, adj x y * t x)
          - D⁻¹ * (∑ y : I, adj x y * t y)
          - D⁻¹ * (∑ y : I, adj x y * u x y)
          + (1 / (2 * D)) * (∑ y : I, adj x y * X x y ^ 2) := by
      intro x
      dsimp only [s, Δ, d]
      have h1 : ∀ y : I,
          adj x y * (1 - X x y + X x y ^ 2 / 2) =
          adj x y - adj x y * t x - adj x y * t y - adj x y * u x y +
            (adj x y * X x y ^ 2) / 2 := by
        intro y; dsimp only [X]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
      have hcomm : ∑ y : I, adj x y * t x = ∑ y : I, t x * adj x y :=
        Finset.sum_congr rfl fun y _ => mul_comm _ _
      rw [hcomm]
      field_simp [hD]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsym_t, hsum_t_deg]
    field_simp [hD]
    ring
  have htdelta : ∑ x : I, t x * Δ x = (1 / D) * (∑ x : I, d x * t x) - ∑ x : I, t x := by
    have h1 : ∀ x : I, t x * Δ x = (1 / D) * (d x * t x) - t x := by
      intro x; dsimp only [Δ]; field_simp [hD]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hs_expand, htdelta]
  field_simp [hD]
  ring

/-- Helper antiderivative: `(d/dp) (p^3 * log p - p^3 / 3) = 3 * p^2 * log p` for `p > 0`. -/
private lemma hasDerivAt_p3_log (p : ℝ) (hp : p ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ 3 * Real.log x - x ^ 3 / 3) (3 * p ^ 2 * Real.log p) p := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * p ^ 2) p := by
    simpa using hasDerivAt_pow 3 p
  have h2 : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3 * Real.log x) (3 * p ^ 2 * Real.log p + p ^ 3 * p⁻¹) p :=
    h1.mul h2
  have h4 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (3 * p ^ 2 / 3) p := h1.div_const 3
  have h5 := h3.sub h4
  have hsimp : 3 * p ^ 2 * Real.log p + p ^ 3 * p⁻¹ - 3 * p ^ 2 / 3 = 3 * p ^ 2 * Real.log p := by
    field_simp [hp]; ring
  rwa [hsimp] at h5

/-- Continuous antiderivative on `[0, 1]` for `p^2 * log p` (with `0 * log 0 = 0`). -/
private lemma integral_p2_log :
    ∫ p in (0 : ℝ)..1, p ^ 2 * Real.log p = -(1 / 9 : ℝ) := by
  let F : ℝ → ℝ := fun x => (x ^ 3 * Real.log x - x ^ 3 / 3) / 3
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    have hmul : ContinuousOn (fun x : ℝ => x ^ 3 * Real.log x) (Set.Icc 0 1) := by
      have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
      have h2 : Continuous (fun x : ℝ => x ^ 2 * (x * Real.log x)) := (continuous_pow 2).mul h1
      refine h2.continuousOn.congr fun x _ => ?_
      ring
    have hsub : ContinuousOn (fun x : ℝ => x ^ 3 * Real.log x - x ^ 3 / 3) (Set.Icc 0 1) :=
      hmul.sub ((continuous_pow 3).div_const 3).continuousOn
    exact hsub.div_const 3
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ 2 * Real.log x) x := by
    intro x hx
    have h := (hasDerivAt_p3_log x (ne_of_gt hx.1)).div_const 3
    have hsimp : 3 * x ^ 2 * Real.log x / 3 = x ^ 2 * Real.log x := by ring
    rwa [hsimp] at h
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 2 * Real.log x) MeasureTheory.volume 0 1 := by
    have h1 : Continuous (fun x : ℝ => x ^ 2 * Real.log x) := by
      have hc : Continuous (fun x : ℝ => x * (x * Real.log x)) :=
        continuous_id.mul Real.continuous_mul_log
      refine hc.congr fun x => ?_
      ring
    exact h1.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hcont hderiv hint
  rw [hftc]
  dsimp only [F]
  simp [Real.log_one, Real.log_zero]
  norm_num

/-- **Exact main entropy integral**: for every real `n > 0`,
`(n * (n - 1) / 2) * ∫ p in (0:ℝ)..1, p^2 * (log (n * p^3) - 1) = (n * (n - 1) / 6) * (log n - 2)`. -/
theorem sts_main_entropy_integral (n : ℝ) (hn : 0 < n) :
    (n * (n - 1) / 2) * ∫ p in (0 : ℝ)..1, p ^ 2 * (Real.log (n * p ^ 3) - 1) =
      (n * (n - 1) / 6) * (Real.log n - 2) := by
  have hcongr :
      ∫ p in (0 : ℝ)..1, p ^ 2 * (Real.log (n * p ^ 3) - 1) =
      ∫ p in (0 : ℝ)..1, ((Real.log n - 1) * p ^ 2 + 3 * (p ^ 2 * Real.log p)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ p ∂MeasureTheory.volume, p ≠ (0 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae] with p hp
    intro hmem
    have hpos : 0 < p := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      exact hmem.1
    rw [Real.log_mul (ne_of_gt hn) (ne_of_gt (pow_pos hpos 3)), Real.log_pow]
    ring
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun p : ℝ => (Real.log n - 1) * p ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun p : ℝ => 3 * (p ^ 2 * Real.log p)) MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun p : ℝ => 3 * (p * (p * Real.log p))) :=
      continuous_const.mul (continuous_id.mul Real.continuous_mul_log)
    exact (hc.congr fun p => by ring).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_pow, integral_p2_log]
  norm_num
  ring

/-- **Exact Kahn–Lovász baseline integral** (Proposition 1.4 of Paper 16):
for every real `n > 1`,
`∫ p in (n ^ (-(1/3 : ℝ)))..1, Real.log (n * p^3) / (4 * p) = (1 / 24) * (Real.log n)^2`. -/
theorem kahn_lovasz_baseline_integral (n : ℝ) (hn : 1 < n) :
    ∫ p in (n ^ (-(1 / 3 : ℝ)))..1, Real.log (n * p ^ 3) / (4 * p) =
      (1 / 24 : ℝ) * (Real.log n) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have ha_pos : 0 < n ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have ha_le : n ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_zero n]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hn) (by norm_num)
  let F : ℝ → ℝ := fun p => (Real.log (n * p ^ 3)) ^ 2 / 24
  have hderiv : ∀ p ∈ Set.uIcc (n ^ (-(1 / 3 : ℝ))) 1,
      HasDerivAt F (Real.log (n * p ^ 3) / (4 * p)) p := by
    intro p hp
    rw [Set.uIcc_of_le ha_le] at hp
    have hp0 : 0 < p := lt_of_lt_of_le ha_pos hp.1
    have hnp3 : n * p ^ 3 ≠ 0 := ne_of_gt (mul_pos hn0 (pow_pos hp0 3))
    have h1 : HasDerivAt (fun x : ℝ => n * x ^ 3) (n * (3 * p ^ 2)) p := by
      simpa using (hasDerivAt_pow 3 p).const_mul n
    have h2 : HasDerivAt (fun x : ℝ => Real.log (n * x ^ 3)) ((n * (3 * p ^ 2)) / (n * p ^ 3)) p :=
      h1.log hnp3
    have h3 : HasDerivAt (fun x : ℝ => (Real.log (n * x ^ 3)) ^ 2)
        (2 * Real.log (n * p ^ 3) * ((n * (3 * p ^ 2)) / (n * p ^ 3))) p := by
      convert h2.fun_pow 2 using 1
      ring
    have h4 := h3.div_const 24
    have hsimp : 2 * Real.log (n * p ^ 3) * (n * (3 * p ^ 2) / (n * p ^ 3)) / 24 =
        Real.log (n * p ^ 3) / (4 * p) := by
      have hpne : p ≠ 0 := ne_of_gt hp0
      have hnne : n ≠ 0 := ne_of_gt hn0
      field_simp [hpne, hnne]
      ring
    rwa [hsimp] at h4
  have hint : IntervalIntegrable (fun p : ℝ => Real.log (n * p ^ 3) / (4 * p))
      MeasureTheory.volume (n ^ (-(1 / 3 : ℝ))) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha_le]
    intro p hp
    have hp0 : 0 < p := lt_of_lt_of_le ha_pos hp.1
    have hnp3 : n * p ^ 3 ≠ 0 := ne_of_gt (mul_pos hn0 (pow_pos hp0 3))
    have hnum : ContinuousWithinAt (fun x : ℝ => Real.log (n * x ^ 3))
        (Set.Icc (n ^ (-(1 / 3 : ℝ))) 1) p :=
      ((continuous_const.mul (continuous_pow 3)).continuousWithinAt.log hnp3)
    have hden : ContinuousWithinAt (fun x : ℝ => 4 * x)
        (Set.Icc (n ^ (-(1 / 3 : ℝ))) 1) p :=
      (continuous_const.mul continuous_id).continuousWithinAt
    exact hnum.div hden (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hpow : n * (n ^ (-(1 / 3 : ℝ))) ^ 3 = 1 := by
    rw [← Real.rpow_natCast (n ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul (le_of_lt hn0)]
    have hexp : -(1 / 3 : ℝ) * (3 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hn0)]
  rw [hpow, one_pow, mul_one, Real.log_one]
  ring

/-- **Complex bilinear tilt identity** (Section 8 of Paper 16):
if `Γ : Matrix ι ι ℂ` is complex symmetric (`Γ.transpose = Γ`) and kills `hbar` (`Γ *ᵥ hbar = 0`),
then `w^T Γ w = (w - hbar)^T Γ (w - hbar)` using the complex bilinear dot product (NO adjoint). -/
theorem complex_bilinear_tilt_identity {ι : Type*} [Fintype ι]
    (Γ : Matrix ι ι ℂ) (hSym : Γ.transpose = Γ)
    (w hbar : ι → ℂ) (hNull : Γ *ᵥ hbar = 0) :
    dotProduct w (Γ *ᵥ w) = dotProduct (w - hbar) (Γ *ᵥ (w - hbar)) := by
  have h1 : Γ *ᵥ (w - hbar) = Γ *ᵥ w := by
    rw [Matrix.mulVec_sub, hNull, sub_zero]
  have hleft : dotProduct hbar (Γ *ᵥ w) = 0 := by
    have htr : dotProduct hbar (Γ *ᵥ w) = dotProduct w (Γ.transpose *ᵥ hbar) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr, hSym, hNull, dotProduct_zero]
  rw [h1, sub_dotProduct, hleft, sub_zero]

/-- **Real-eigenbasis conjugation nullity** (Section 8 of Paper 16):
if a real matrix `B` kills real eigenvectors `v_j` (`B *ᵥ v_j = 0`), then its complexification
`B.map Complex.ofReal` kills BOTH `h = ∑_j c_j • (v_j : ι → ℂ)` AND its componentwise complex
conjugate `star h`. -/
theorem real_eigenbasis_nullity_and_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι ι ℝ) (v : κ → ι → ℝ) (c : κ → ℂ)
    (hNull : ∀ j : κ, B *ᵥ v j = 0) :
    let h : ι → ℂ := fun i => ∑ j : κ, c j * (v j i : ℂ)
    (B.map Complex.ofReal) *ᵥ h = 0 ∧ (B.map Complex.ofReal) *ᵥ (star h) = 0 := by
  intro h
  have hmul : ∀ a : κ → ℂ, (B.map Complex.ofReal) *ᵥ (fun i => ∑ j : κ, a j * (v j i : ℂ)) = 0 := by
    intro a
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have hrew : ∀ k : ι, (B i k : ℂ) * (∑ j : κ, a j * (v j k : ℂ)) =
        ∑ j : κ, a j * ((B i k * v j k : ℝ) : ℂ) := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    have h0 : ∑ k : ι, B i k * v j k = 0 := by
      have hj := congr_fun (hNull j) i
      simpa [Matrix.mulVec, dotProduct] using hj
    rw [h0, Complex.ofReal_zero, mul_zero]
  refine ⟨hmul c, ?_⟩
  have hstar : star h = fun i => ∑ j : κ, star (c j) * (v j i : ℂ) := by
    ext i
    simp only [Pi.star_apply, h, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [hstar]
  exact hmul (fun j => star (c j))

/-- **Near-set modulus bound**: for any complex `z` with `1/2 ≤ ‖z‖ ≤ 3/2`,
`‖z⁻¹ - star z‖ ≤ 5 * |‖z‖ - 1|`. -/
theorem near_inv_sub_conj_bound (z : ℂ) (hlo : (1 / 2 : ℝ) ≤ ‖z‖) (hhi : ‖z‖ ≤ 3 / 2) :
    ‖z⁻¹ - star z‖ ≤ 5 * |‖z‖ - 1| := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hzpos)
  have hmul : z * (z⁻¹ - star z) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_sub, mul_inv_cancel₀ hzne, Complex.star_def, Complex.mul_conj']
    push_cast; rfl
  have hnorm : ‖z‖ * ‖z⁻¹ - star z‖ = |1 - ‖z‖ ^ 2| := by
    rw [← norm_mul, hmul, Complex.norm_real, Real.norm_eq_abs]
  have hfac : |1 - ‖z‖ ^ 2| = |‖z‖ - 1| * (‖z‖ + 1) := by
    have h1 : 1 - ‖z‖ ^ 2 = -(‖z‖ - 1) * (‖z‖ + 1) := by ring
    rw [h1, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < ‖z‖ + 1)]
  rw [hfac] at hnorm
  have hle : |‖z‖ - 1| * (‖z‖ + 1) ≤ (5 / 2 : ℝ) * |‖z‖ - 1| := by
    nlinarith [abs_nonneg (‖z‖ - 1)]
  nlinarith [norm_nonneg (z⁻¹ - star z)]

/-- **Far-set modulus bound**: for any complex `z` with `‖z‖ < 1/2` or `3/2 < ‖z‖`,
`‖z‖ ≤ 3 * |‖z‖ - 1|`. -/
theorem far_norm_bound (z : ℂ) (hfar : ‖z‖ < 1 / 2 ∨ 3 / 2 < ‖z‖) :
    ‖z‖ ≤ 3 * |‖z‖ - 1| := by
  rcases hfar with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

end StsCounting
