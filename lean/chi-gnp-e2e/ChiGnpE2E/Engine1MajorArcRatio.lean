module

public import ChiGnpE2E.Engine1MajorArcShift

/-!
# Engine 1: Case 0 (`J_> = ∅`) Major-Arc Fourier Peak Ratio (`engine1_major_arc_ratio_le`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves the Case 0 (`J_> = ∅`) local-limit Fourier peak ratio bound for a bottom row of Engine 1
using the zero-`Complex.log` Gaussian-stripped 3rd-order telescoping decomposition:
- Elementary Gaussian moment integrals (`integral_abs_cube_exp_neg_sq_le`, `integral_pow4_exp_neg_sq_le`).
- Exact independent-Binomial sum slice identity (`sum_prod_binomPMF_eq_binomPMF`).
- Outer-arc integral decay wrapper (`engine1_minor_arc_integral_le`).
- Main Case 0 Fourier ratio theorem (`engine1_major_arc_ratio_le`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

open Finset BigOperators Real Complex MeasureTheory

namespace ChiGnpE2E

/-! ### Part 1: Elementary Gaussian Moment Integrals & Power Telescoping -/

/-- Exact FTC bound: `∫ θ in (-R)..R, |θ|^3 * exp(-c * θ^2) ≤ 1 / c^2` for `c > 0`, `R ≥ 0`. -/
public lemma integral_abs_cube_exp_neg_sq_le {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    ∫ θ in (-R)..R, |θ| ^ 3 * Real.exp (-c * θ ^ 2) ≤ 1 / c ^ 2 := by
  have hpos_int : ∫ u in (0 : ℝ)..R, u ^ 3 * Real.exp (-c * u ^ 2) ≤ 1 / (2 * c ^ 2) := by
    let F : ℝ → ℝ := fun u => -((c * u ^ 2 + 1) / (2 * c ^ 2)) * Real.exp (-c * u ^ 2)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (u ^ 3 * Real.exp (-c * u ^ 2)) u := fun u _ => by
      have h1 : HasDerivAt (fun x : ℝ => -((c * x ^ 2 + 1) / (2 * c ^ 2))) (-(2 * c * u) / (2 * c ^ 2)) u := by
        have hp : HasDerivAt (fun x : ℝ => c * x ^ 2 + 1) (c * (2 * u)) u := by
          simpa [mul_assoc] using ((hasDerivAt_pow 2 u).const_mul c).add_const (1 : ℝ)
        have hd := (hp.div_const (2 * c ^ 2)).neg
        convert hd using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x ^ 2)) ((-2 * c * u) * Real.exp (-c * u ^ 2)) u := by
        have hp : HasDerivAt (fun x : ℝ => -c * x ^ 2) (-c * (2 * u)) u := by
          simpa using (hasDerivAt_pow 2 u).const_mul (-c)
        have he := hp.exp
        convert he using 1; ring
      have hm := h1.mul h2
      convert hm using 1
      field_simp [hc.ne']; ring
    have hcont : Continuous (fun u : ℝ => u ^ 3 * Real.exp (-c * u ^ 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    have hF0 : -((c * (0 : ℝ) ^ 2 + 1) / (2 * c ^ 2)) * Real.exp (-c * (0 : ℝ) ^ 2) = -(1 / (2 * c ^ 2)) := by
      simp
    have hFR : -((c * R ^ 2 + 1) / (2 * c ^ 2)) * Real.exp (-c * R ^ 2) ≤ 0 := by
      have hnn : 0 ≤ (c * R ^ 2 + 1) / (2 * c ^ 2) * Real.exp (-c * R ^ 2) := by positivity
      linarith only [hnn]
    linarith only [hF0, hFR]
  have hcont_abs : Continuous (fun θ : ℝ => |θ| ^ 3 * Real.exp (-c * θ ^ 2)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable (μ := volume) (-R) 0) (hcont_abs.intervalIntegrable (μ := volume) 0 R)).symm
  have hright : ∫ θ in (0 : ℝ)..R, |θ| ^ 3 * Real.exp (-c * θ ^ 2)
      = ∫ u in (0 : ℝ)..R, u ^ 3 * Real.exp (-c * u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hR] at hu
    rw [abs_of_nonneg hu.1]
  have hleft : ∫ θ in (-R)..0, |θ| ^ 3 * Real.exp (-c * θ ^ 2)
      = ∫ u in (0 : ℝ)..R, u ^ 3 * Real.exp (-c * u ^ 2) := by
    have hsub := intervalIntegral.integral_comp_neg (fun θ : ℝ => |θ| ^ 3 * Real.exp (-c * θ ^ 2)) (a := (0 : ℝ)) (b := R)
    simp only [neg_zero, abs_neg, neg_sq] at hsub
    rw [← hsub, hright]
  rw [hsplit, hleft, hright]
  linarith only [hpos_int, show 1 / (2 * c ^ 2) + 1 / (2 * c ^ 2) = 1 / c ^ 2 by field_simp [hc.ne']; ring]

/-- Elementary bound: `∫ θ in (-R)..R, θ^4 * exp(-c * θ^2) ≤ 25 / (c^2 * √c)` for `c > 0`, `R ≥ 0`. -/
public lemma integral_pow4_exp_neg_sq_le {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    ∫ θ in (-R)..R, θ ^ 4 * Real.exp (-c * θ ^ 2) ≤ 25 / (c ^ 2 * Real.sqrt c) := by
  have hpt : ∀ θ : ℝ, θ ^ 4 * Real.exp (-c * θ ^ 2) ≤ (8 / c ^ 2) * Real.exp (-(c / 2) * θ ^ 2) := fun θ => by
    have hy : 0 ≤ (c / 2) * θ ^ 2 := by positivity
    have hexp_ge : ((c / 2) * θ ^ 2) ^ 2 / 2 ≤ Real.exp ((c / 2) * θ ^ 2) := by
      have hsum := Real.sum_le_exp_of_nonneg hy 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith only [hsum, hy]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-c * θ ^ 2)).le
    rw [← Real.exp_add, show (c / 2) * θ ^ 2 + -c * θ ^ 2 = -(c / 2) * θ ^ 2 by ring] at hmul
    have hrew : ((c / 2) * θ ^ 2) ^ 2 / 2 * Real.exp (-c * θ ^ 2)
        = (c ^ 2 / 8) * (θ ^ 4 * Real.exp (-c * θ ^ 2)) := by ring
    rw [hrew] at hmul
    have hdiv := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 8 / c ^ 2 by positivity)
    have hcancel : (8 / c ^ 2) * ((c ^ 2 / 8) * (θ ^ 4 * Real.exp (-c * θ ^ 2))) = θ ^ 4 * Real.exp (-c * θ ^ 2) := by
      field_simp [hc.ne']
    linarith only [hdiv, hcancel]
  have hcont1 : Continuous (fun θ : ℝ => θ ^ 4 * Real.exp (-c * θ ^ 2)) := by fun_prop
  have hcont2 : Continuous (fun θ : ℝ => (8 / c ^ 2) * Real.exp (-(c / 2) * θ ^ 2)) := by fun_prop
  have h1 : ∫ θ in (-R)..R, θ ^ 4 * Real.exp (-c * θ ^ 2)
      ≤ ∫ θ in (-R)..R, (8 / c ^ 2) * Real.exp (-(c / 2) * θ ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith only [hR])
      (hcont1.intervalIntegrable (-R) R) (hcont2.intervalIntegrable (-R) R) (fun θ _ => hpt θ)
  have h2 : ∫ θ in (-R)..R, (8 / c ^ 2) * Real.exp (-(c / 2) * θ ^ 2)
      ≤ (8 / c ^ 2) * Real.sqrt (Real.pi / (c / 2)) := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le (by linarith only [hR])]
    have hint := integrable_exp_neg_mul_sq (show 0 < c / 2 by positivity)
    have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (-R) R) hint
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    have hgauss := integral_gaussian (c / 2)
    have hrew : (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2)) = (fun x : ℝ => Real.exp (-(c / 2 * x ^ 2))) := by
      funext x; congr 1; ring
    rw [hrew] at hle hgauss ⊢
    linarith only [hle, hgauss]
  have h3 : (8 / c ^ 2) * Real.sqrt (Real.pi / (c / 2)) ≤ 25 / (c ^ 2 * Real.sqrt c) := by
    have hsr : Real.sqrt (Real.pi / (c / 2)) = Real.sqrt (2 * Real.pi) / Real.sqrt c := by
      rw [show Real.pi / (c / 2) = (2 * Real.pi) / c by field_simp [hc.ne'], Real.sqrt_div (by positivity)]
    rw [hsr]
    have h8pi : 8 * Real.sqrt (2 * Real.pi) ≤ 25 := by
      have hsq : (8 * Real.sqrt (2 * Real.pi)) ^ 2 ≤ 25 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        nlinarith only [hpi4]
      nlinarith only [hsq, Real.sqrt_nonneg (2 * Real.pi)]
    have hdiv := div_le_div_of_nonneg_right h8pi (show 0 ≤ c ^ 2 * Real.sqrt c by positivity)
    have hrew : (8 / c ^ 2) * (Real.sqrt (2 * Real.pi) / Real.sqrt c) = (8 * Real.sqrt (2 * Real.pi)) / (c ^ 2 * Real.sqrt c) := by
      ring
    linarith only [hdiv, hrew]
  linarith only [h1, h2, h3]

/-- Power telescoping bound: if `1 ≤ M`, `‖u‖ ≤ M`, `‖v‖ ≤ M`, then `‖u^b - v^b‖ ≤ b * ‖u - v‖ * M^b`. -/
public lemma norm_pow_sub_pow_le_of_ge1 {u v : ℂ} {M : ℝ} (hM1 : 1 ≤ M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (b : ℕ) :
    ‖u ^ b - v ^ b‖ ≤ (b : ℝ) * ‖u - v‖ * M ^ b := by
  have hM0 : 0 ≤ M := by linarith only [hM1]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, pow_succ, show u ^ b * u - v ^ b * v = (u ^ b - v ^ b) * u + v ^ b * (u - v) by ring]
    have htri := norm_add_le ((u ^ b - v ^ b) * u) (v ^ b * (u - v))
    rw [norm_mul, norm_mul, norm_pow] at htri
    have ht1 : ‖u ^ b - v ^ b‖ * ‖u‖ ≤ (b : ℝ) * ‖u - v‖ * M ^ (b + 1) := by
      have hm := mul_le_mul ih hu (norm_nonneg _) (by positivity)
      rw [pow_succ]; linarith only [hm]
    have ht2 : ‖v‖ ^ b * ‖u - v‖ ≤ ‖u - v‖ * M ^ (b + 1) := by
      have hp := pow_le_pow_left₀ (norm_nonneg v) hv b
      have hMb : M ^ b ≤ M ^ (b + 1) := by rw [pow_succ]; nlinarith only [pow_nonneg hM0 b, hM1]
      have hm := mul_le_mul_of_nonneg_right (le_trans hp hMb) (norm_nonneg (u - v))
      linarith only [hm]
    rw [Nat.cast_succ]
    linarith only [htri, ht1, ht2]

/-- Exact independent-Binomial sum slice probability equals `binomPMF (∑ j, b j) x a`. -/
public theorem sum_prod_binomPMF_eq_binomPMF {k : ℕ} (b : Fin k → ℕ) (x : ℝ) (a : ℕ) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a)
    ∑ m ∈ slice, ∏ j : Fin k, binomPMF (b j) x (m j) = binomPMF (∑ j : Fin k, b j) x a := by
  intro box slice
  apply Complex.ofReal_injective
  have hL := indepSumProb_eq_fourier_integral b (fun j => binomPMF (b j) x) a
  dsimp only at hL
  set N : ℕ := ∑ j : Fin k, b j
  have hR := indepSumProb_eq_fourier_integral (fun _ : Fin 1 => N) (fun _ => binomPMF N x) a
  dsimp only at hR
  have hR_val : (∑ m ∈ (Fintype.piFinset (fun _ : Fin 1 => range (N + 1))).filter (fun m => ∑ j : Fin 1, m j = a),
      ∏ j : Fin 1, binomPMF N x (m j)) = binomPMF N x a := by
    by_cases ha : a ≤ N
    · let m0 : Fin 1 → ℕ := fun _ => a
      have hmem : m0 ∈ (Fintype.piFinset (fun _ : Fin 1 => range (N + 1))).filter (fun m => ∑ j : Fin 1, m j = a) := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ha), ?_⟩
        simp [m0]
      have hsing : (Fintype.piFinset (fun _ : Fin 1 => range (N + 1))).filter (fun m => ∑ j : Fin 1, m j = a) = {m0} := by
        ext m; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton, Fin.sum_univ_one]
        constructor
        · intro ⟨_, hm⟩; funext i; fin_cases i; exact hm
        · intro hm; subst hm; exact ⟨fun _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ha), rfl⟩
      rw [hsing, Finset.sum_singleton, Fin.prod_univ_one]
    · have hempty : (Fintype.piFinset (fun _ : Fin 1 => range (N + 1))).filter (fun m => ∑ j : Fin 1, m j = a) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        rw [Finset.mem_filter, Fintype.mem_piFinset, Fin.sum_univ_one] at hm
        have hlt := Finset.mem_range.mp (hm.1 0)
        omega
      rw [hempty, Finset.sum_empty]
      unfold binomPMF; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hR_val] at hR
  rw [hL, hR]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  rw [Fin.prod_univ_one, binomCharFn_eq_pow]
  have hprod : ∏ j : Fin k, colCharFn (b j) (binomPMF (b j) x) θ
      = ∏ j : Fin k, (((1 - x : ℝ) : ℂ) + (x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (b j) :=
    Finset.prod_congr rfl fun j _ => binomCharFn_eq_pow (b j) x θ
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-! ### Part 2: Outer-Arc Integral Decay Wrapper -/

/-- Integrates the `engine1_minor_arc_decay` bound over `[-π, -δ] ∪ [δ, π]`. -/
public theorem engine1_minor_arc_integral_le {k ρ : ℕ} {b : Fin k → ℕ}
    {x_α : Fin k → ℝ} {p : Fin k → ℕ → ℝ} {μ : Fin k → ℝ} {Si δ : ℝ}
    (hρ : 1000 ≤ ρ) (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (hSi0 : 0 < Si)
    (hx0 : ∀ j : Fin k, 0 ≤ x_α j) (hx1 : ∀ j : Fin k, x_α j ≤ 1)
    (hp_lo : ∀ j : Fin k, ∀ m ∈ range (b j + 1), Real.exp (-(1 / 2 : ℝ)) * binomPMF (b j) (x_α j) m ≤ p j m)
    (hp_hi : ∀ j : Fin k, ∀ m ∈ range (b j + 1), p j m ≤ Real.exp (1 / 2 : ℝ) * binomPMF (b j) (x_α j) m)
    (hp_sum : ∀ j : Fin k, ∑ m ∈ range (b j + 1), p j m = 1)
    (hp_tv : ∀ j : Fin k, ∑ m ∈ range (b j + 1), |p j m - binomPMF (b j) (x_α j) m| ≤ 1 / 20000)
    (hσ2_le : ∀ j : Fin k, (b j : ℝ) * x_α j * (1 - x_α j) ≤ 24 * (ρ : ℝ))
    (hsum_σ2 : Si / 4 ≤ ∑ j : Fin k, (b j : ℝ) * x_α j * (1 - x_α j)) :
    ‖∫ θ in (-Real.pi)..(-δ), ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ‖
      + ‖∫ θ in δ..Real.pi, ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ‖
      ≤ 2 * Real.pi * (Real.exp (-(1 / 400000) * Si * δ ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by
  set B : ℝ := Real.exp (-(1 / 400000) * Si * δ ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)
  have hpt : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ‖∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ‖ ≤ B := fun θ hlo hhi => by
    have hnorm_eq : ‖∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ‖
        = ∏ j : Fin k, ‖colCharFn (b j) (p j) θ‖ := by
      rw [norm_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [colCharFnCent_eq_mul, norm_mul]
      have hunit : ‖Complex.exp (-Complex.I * (θ : ℂ) * (μ j : ℂ))‖ = 1 := by
        rw [show -Complex.I * (θ : ℂ) * (μ j : ℂ) = ((-(θ * μ j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      rw [hunit, mul_one]
    rw [hnorm_eq]
    have hdec := engine1_minor_arc_decay (J := Finset.univ) (Si := Si) hρ
      (fun j _ => hx0 j) (fun j _ => hx1 j) (fun j _ => hp_lo j) (fun j _ => hp_hi j)
      (fun j _ => hp_sum j) (fun j _ => hp_tv j) (fun j _ => hσ2_le j) hsum_σ2 hhi
    dsimp only at hdec
    by_cases hmid : |θ| ≤ 1 / (80 * Real.sqrt (12 * (ρ : ℝ)))
    · have h1 := hdec.1 hmid
      have hsq : δ ^ 2 ≤ θ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ hδ0.le hlo 2
      have hexp : Real.exp (-(1 / 400000) * Si * θ ^ 2) ≤ Real.exp (-(1 / 400000) * Si * δ ^ 2) := by
        apply Real.exp_le_exp.mpr; nlinarith only [hsq, hSi0]
      dsimp only [B]
      linarith only [h1, hexp, Real.exp_pos (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)]
    · have h2 := hdec.2 (le_of_not_ge hmid)
      dsimp only [B]
      linarith only [h2, Real.exp_pos (-(1 / 400000) * Si * δ ^ 2)]
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hL : ‖∫ θ in (-Real.pi)..(-δ), ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ‖ ≤ Real.pi * B := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -δ) (C := B)
      (f := fun θ => ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ) fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith only [hδpi])] at hθ
        exact hpt θ (by rw [abs_of_neg (by linarith only [hθ.2, hδ0])]; linarith only [hθ.2])
          (abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2, hδ0, hδpi]⟩)
    have hlen : |-δ - -Real.pi| ≤ Real.pi := by
      rw [abs_of_nonneg (by linarith only [hδpi])]; linarith only [hδ0]
    have hm := mul_le_mul_of_nonneg_left hlen hB_nn
    linarith only [h1, hm]
  have hR : ‖∫ θ in δ..Real.pi, ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ‖ ≤ Real.pi * B := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi) (C := B)
      (f := fun θ => ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ) fun θ hθ => by
        rw [Set.uIoc_of_le hδpi] at hθ
        exact hpt θ (by rw [abs_of_pos (by linarith only [hθ.1, hδ0])]; linarith only [hθ.1])
          (abs_le.mpr ⟨by linarith only [hθ.1, hδ0, hδpi], hθ.2⟩)
    have hlen : |Real.pi - δ| ≤ Real.pi := by
      rw [abs_of_nonneg (by linarith only [hδpi])]; linarith only [hδ0]
    have hm := mul_le_mul_of_nonneg_left hlen hB_nn
    linarith only [h1, hm]
  linarith only [hL, hR]

/-! ### Part 3: Case 0 (`J_> = ∅`) Major-Arc Fourier Peak Ratio Theorem -/

/-- Elementary envelope lemma: `exp a + c ≤ exp (a + c)` for `a ≥ 0`, `c ≥ 0`. -/
private lemma exp_add_le_exp_add {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Real.exp a + c ≤ Real.exp (a + c) := by
  have he1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have h1 : Real.exp a + c ≤ Real.exp a * (1 + c) := by nlinarith only [he1, hc]
  have h2 : Real.exp a * (1 + c) ≤ Real.exp a * Real.exp c :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp c]) (Real.exp_pos a).le
  rw [← Real.exp_add] at h2
  linarith only [h1, h2]

set_option maxHeartbeats 800000 in
/-- **Engine 1 Case 0 (`J_> = ∅`) Major-Arc Fourier Peak Ratio Bound (Paper 13 Prop 5.1):**
Under the Case 0 single-column setup with mean-matching tilt `α*`, proves that the tilted
conditioned-sum peak probability `P(∑ Ỹ_j = a_i)` is bounded by
`√(Si / S_til) * binomPMF n_i x a_i * (1 + O(t μ_i (1 + √μ_i) / √Si + t μ_i^2 / Si) + O(√Si * (T5 + minor_arc)))`. -/
public theorem engine1_major_arc_ratio_le {k a_i n_i ρ : ℕ} {b : Fin k → ℕ}
    {x t h δ_lin α_star R_star M_A μ_i τ_tail δ_i : ℝ}
    (ha1 : 1 ≤ a_i) (han : a_i < n_i) (hρ : 1000 ≤ ρ)
    (hx_eq : x = (a_i : ℝ) / (n_i : ℝ)) (hx45 : x ≤ 4 / 5)
    (hsum_b : ∑ j : Fin k, b j = n_i)
    (hSi_ge1 : 1 ≤ (n_i : ℝ) * x * (1 - x))
    (ht0 : 0 < t) (hμ_nn : 0 ≤ μ_i)
    (htμ : t * μ_i ≤ 1 / 10000) (htμ2 : t * μ_i ^ 2 ≤ 1 / 10000) (ht1μ : t * (1 + μ_i) ≤ 1 / 100000)
    (htμ_sr : t * μ_i * (1 + Real.sqrt μ_i) ≤ 1 / 1000000)
    (hα_le : |α_star| ≤ 2 * t * μ_i)
    (hτ_nn : 0 ≤ τ_tail)
    (hδ0 : 0 < δ_i) (hδ_le : δ_i ≤ 1 / 60)
    (hσ_ρ : ∀ j : Fin k, (b j : ℝ) * x * (1 - x) ≤ 12 * (ρ : ℝ))
    (hσ_δ : ∀ j : Fin k, (b j : ℝ) * x * (1 - x) * (2 * δ_i) ^ 2 ≤ 1 / 20)
    (hT4_small : 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail ≤ (1 / 100 : ℝ) * ((n_i : ℝ) * x * (1 - x)))
    (hT5_small : 20000 * (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail ≤ 1 / 100)
    (hmean_match : ∑ j : Fin k, (∑ m ∈ range (b j + 1),
        tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α_star m * (m : ℝ)) = (a_i : ℝ))
    (hS : ∀ j : Fin k, 1 ≤ b j →
      Engine1ColSetup (b j) x t h δ_lin α_star R_star M_A μ_i τ_tail)
    (hlr_tv : ∀ j : Fin k,
      let x_α := x * Real.exp (-α_star) / (1 - x + x * Real.exp (-α_star))
      let p_j := tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α_star
      (∀ m ∈ range (b j + 1),
        Real.exp (-(1 / 2 : ℝ)) * binomPMF (b j) x_α m ≤ p_j m
        ∧ p_j m ≤ Real.exp (1 / 2 : ℝ) * binomPMF (b j) x_α m)
      ∧ ∑ m ∈ range (b j + 1), |p_j m - binomPMF (b j) x_α m| ≤ 1 / 20000) :
    let p : Fin k → ℕ → ℝ := fun j => tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) α_star
    let μ_til : Fin k → ℝ := fun j => ∑ m ∈ range (b j + 1), p j m * (m : ℝ)
    let Si : ℝ := (n_i : ℝ) * x * (1 - x)
    let S_til : ℝ := ∑ j : Fin k, ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a_i)
    let T5 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail
    (∑ m ∈ slice, ∏ j : Fin k, p j (m j))
      ≤ Real.sqrt (Si / S_til) * binomPMF n_i x a_i
          * (1 + 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
               + 10 ^ 8 * Real.sqrt Si * (T5 + Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
                   + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))) := by
  intro p μ_til Si S_til box slice T5
  have hn_pos : (0 : ℝ) < (n_i : ℝ) := by exact_mod_cast (by omega : 0 < n_i)
  have ha_pos : (0 : ℝ) < (a_i : ℝ) := by exact_mod_cast (by omega : 0 < a_i)
  have hx0 : 0 < x := by rw [hx_eq]; positivity
  have hx1 : x < 1 := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hSi_pos : 0 < Si := by dsimp only [Si]; positivity
  have hsum_bR : (∑ j : Fin k, (b j : ℝ)) = (n_i : ℝ) := by exact_mod_cast hsum_b
  have hsum_xb : ∑ j : Fin k, x * (b j : ℝ) = (a_i : ℝ) := by
    rw [← Finset.mul_sum, hsum_bR, hx_eq]; field_simp [hn_pos.ne']
  have hSi_eq : Si = ∑ j : Fin k, (b j : ℝ) * x * (1 - x) := by
    dsimp only [Si]; rw [← hsum_bR, Finset.sum_mul, Finset.sum_mul]
  have hSi_eq_a : Si = (a_i : ℝ) * (1 - x) := by
    dsimp only [Si]; rw [hx_eq]; field_simp [hn_pos.ne']
  -- Apply `engine1_variance_shift_le` to get `S_til` bounds and `|r - 1|`!
  have hvs := engine1_variance_shift_le hx0 hx45 ht0 hμ_nn htμ ht1μ hsum_bR hn_pos hsum_xb
    hmean_match hτ_nn hT4_small hS
  dsimp only at hvs
  set T4 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail
  have hSit_lo : Si / 2 ≤ S_til := hvs.2.1
  have hSit_hi : S_til ≤ 2 * Si := hvs.2.2.1
  have hSit_pos : 0 < S_til := by linarith only [hSit_lo, hSi_pos]
  set r : ℝ := Real.sqrt (Si / S_til)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hSi_pos hSit_pos)
  have hr_diff : |r - 1| ≤ 30 * t * μ_i + 500 * T4 / Si := hvs.2.2.2.1
  have hT4_div : 400 * T4 / Si ≤ 1 / 100 := by
    rw [div_le_iff₀ hSi_pos]; dsimp only [T4, Si]
    linarith only [hT4_small, show 400 * ((∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail)
        = 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail by ring]
  have hr_abs : |r - 1| ≤ 1 / 20 := by
    have h1 : 500 * T4 / Si ≤ 5 / 400 := by
      linarith only [hT4_div, show 400 * T4 / Si = 400 * (T4 / Si) by ring, show 500 * T4 / Si = 500 * (T4 / Si) by ring]
    linarith only [hr_diff, htμ, h1]
  have hr_lo : 9 / 10 ≤ r := by linarith only [(abs_le.mp hr_abs).1]
  have hr_hi : r ≤ 11 / 10 := by linarith only [(abs_le.mp hr_abs).2]
  have hr_sq : r ^ 2 = Si / S_til := Real.sq_sqrt (div_nonneg hSi_pos.le hSit_pos.le)
  have hT4_le_T5 : T4 ≤ 2 * T5 := by
    dsimp only [T4, T5]
    have hsum : ∑ j : Fin k, ((b j : ℝ) ^ 4 + 1) ≤ 2 * ∑ j : Fin k, ((b j : ℝ) ^ 5 + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hbj : b j = 0
      · rw [hbj]; norm_num
      · have hge1 : (1 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbj
        have hb4 : 0 ≤ (b j : ℝ) ^ 4 := by positivity
        nlinarith only [hb4, hge1]
    have hm := mul_le_mul_of_nonneg_right hsum hτ_nn
    linarith only [hm]
  have hT5_nn : 0 ≤ T5 := mul_nonneg (Finset.sum_nonneg fun j _ => by positivity) hτ_nn
  -- Fourier representations of `P(∑ Ỹ_j = a_i)` and `P(∑ Y_j = a_i) = binomPMF n_i x a_i`.
  set P_til : ℝ := ∑ m ∈ slice, ∏ j : Fin k, p j (m j)
  set P_0 : ℝ := binomPMF n_i x a_i
  let Φ_til : ℝ → ℂ := fun θ => ∏ j : Fin k, colCharFnCent (b j) (p j) (μ_til j) θ
  let Φ_0 : ℝ → ℂ := fun θ => ∏ j : Fin k, colCharFnCent (b j) (binomPMF (b j) x) (x * (b j : ℝ)) θ
  have hF_til : (P_til : ℂ) = (1 / ((2 * Real.pi : ℝ) : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, Φ_til θ :=
    indepSumProb_eq_centered_fourier_integral b p μ_til a_i hmean_match
  have hF_0 : (P_0 : ℂ) = (1 / ((2 * Real.pi : ℝ) : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, Φ_0 θ := by
    have h1 := indepSumProb_eq_centered_fourier_integral b (fun j => binomPMF (b j) x) (fun j => x * (b j : ℝ)) a_i hsum_xb
    dsimp only at h1
    have h2 := sum_prod_binomPMF_eq_binomPMF b x a_i
    dsimp only at h2
    rw [hsum_b] at h2
    rw [h2] at h1
    exact h1
  -- Continuity of `Φ_til` and `Φ_0` for interval integral splitting.
  have hcont_col : ∀ (q : ℕ → ℝ) (bj : ℕ) (μj : ℝ), Continuous (fun θ : ℝ => colCharFnCent bj q μj θ) := fun q bj μj => by
    have h1 : (fun θ : ℝ => colCharFnCent bj q μj θ)
        = fun θ => colCharFn bj q θ * Complex.exp (-Complex.I * (θ : ℂ) * (μj : ℂ)) := funext fun θ => colCharFnCent_eq_mul bj q μj θ
    rw [h1]; exact (colCharFn_continuous bj q).mul (by fun_prop)
  have hprod_cont : ∀ (s : Finset (Fin k)) (g : Fin k → ℝ → ℂ),
      (∀ j ∈ s, Continuous (g j)) → Continuous (fun θ => ∏ j ∈ s, g j θ) := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      have h1 : (fun θ => ∏ j ∈ Finset.cons a s ha, g j θ) = fun θ => g a θ * ∏ j ∈ s, g j θ := by
        funext θ; exact Finset.prod_cons ha
      rw [h1]
      exact (hg a (Finset.mem_cons_self a s)).mul (ih fun j hj => hg j (Finset.mem_cons_of_mem hj))
  have hcont_til : Continuous Φ_til := hprod_cont Finset.univ (fun j θ => colCharFnCent (b j) (p j) (μ_til j) θ)
    fun j _ => hcont_col (p j) (b j) (μ_til j)
  have hcont_0 : Continuous Φ_0 := hprod_cont Finset.univ (fun j θ => colCharFnCent (b j) (binomPMF (b j) x) (x * (b j : ℝ)) θ)
    fun j _ => hcont_col (binomPMF (b j) x) (b j) (x * (b j : ℝ))
  -- Split `∫_{-π}^π Φ_til = ∫_{-π}^{-δ_i} + ∫_{-δ_i}^{δ_i} + ∫_{δ_i}^π`, and `∫_{-π}^π Φ_0` at `±(δ_i / r)`.
  have hδ_lt_pi : δ_i ≤ Real.pi := by linarith only [hδ_le, Real.pi_gt_three]
  have hδr_pos : 0 < δ_i / r := div_pos hδ0 hr_pos
  have hδr_le : δ_i / r ≤ 1 / 48 := by
    rw [div_le_iff₀ hr_pos]; linarith only [hδ_le, hr_lo]
  have hδr_pi : δ_i / r ≤ Real.pi := by linarith only [hδr_le, Real.pi_gt_three]
  have hsplit_til : ∫ θ in (-Real.pi)..Real.pi, Φ_til θ
      = (∫ θ in (-Real.pi)..(-δ_i), Φ_til θ) + (∫ θ in (-δ_i)..δ_i, Φ_til θ) + (∫ θ in δ_i..Real.pi, Φ_til θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_til.intervalIntegrable (μ := volume) (-Real.pi) (-δ_i)) (hcont_til.intervalIntegrable (μ := volume) (-δ_i) δ_i)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_til.intervalIntegrable (μ := volume) (-Real.pi) δ_i) (hcont_til.intervalIntegrable (μ := volume) δ_i Real.pi)).symm
    rw [h2, h1]
  have hsplit_0 : ∫ θ' in (-Real.pi)..Real.pi, Φ_0 θ'
      = (∫ θ' in (-Real.pi)..(-(δ_i / r)), Φ_0 θ')
        + (∫ θ' in (-(δ_i / r))..(δ_i / r), Φ_0 θ')
        + (∫ θ' in (δ_i / r)..Real.pi, Φ_0 θ') := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_0.intervalIntegrable (μ := volume) (-Real.pi) (-(δ_i / r))) (hcont_0.intervalIntegrable (μ := volume) (-(δ_i / r)) (δ_i / r))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_0.intervalIntegrable (μ := volume) (-Real.pi) (δ_i / r)) (hcont_0.intervalIntegrable (μ := volume) (δ_i / r) Real.pi)).symm
    rw [h2, h1]
  -- Change of variables `θ = r * θ'` on the major arc `[-δ_i, δ_i]`.
  have hcov : ∫ θ in (-δ_i)..δ_i, Φ_til θ = (r : ℂ) * ∫ θ' in (-(δ_i / r))..(δ_i / r), Φ_til (r * θ') := by
    have h1 := intervalIntegral.integral_comp_mul_left (f := Φ_til) (a := -(δ_i / r)) (b := δ_i / r) (c := r) hr_pos.ne'
    rw [show r * -(δ_i / r) = -δ_i by field_simp [hr_pos.ne'],
        show r * (δ_i / r) = δ_i by field_simp [hr_pos.ne']] at h1
    rw [Complex.real_smul] at h1
    have h2 := congr_arg (fun z : ℂ => (r : ℂ) * z) h1
    rw [← mul_assoc, show (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 by push_cast; field_simp [hr_pos.ne'], one_mul] at h2
    exact h2.symm
  -- Combine Fourier identities into `P_til - r * P_0`!
  have hdiff_C : ((P_til - r * P_0 : ℝ) : ℂ)
      = (1 / ((2 * Real.pi : ℝ) : ℂ))
          * ((r : ℂ) * (∫ θ' in (-(δ_i / r))..(δ_i / r), (Φ_til (r * θ') - Φ_0 θ'))
              + (∫ θ in (-Real.pi)..(-δ_i), Φ_til θ) + (∫ θ in δ_i..Real.pi, Φ_til θ)
              - (r : ℂ) * ((∫ θ' in (-Real.pi)..(-(δ_i / r)), Φ_0 θ') + (∫ θ' in (δ_i / r)..Real.pi, Φ_0 θ'))) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hF_til, hF_0, hsplit_til, hsplit_0, hcov]
    have hsub_int : ∫ θ' in (-(δ_i / r))..(δ_i / r), (Φ_til (r * θ') - Φ_0 θ')
        = (∫ θ' in (-(δ_i / r))..(δ_i / r), Φ_til (r * θ')) - (∫ θ' in (-(δ_i / r))..(δ_i / r), Φ_0 θ') :=
      intervalIntegral.integral_sub
        ((hcont_til.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) _ _)
        (hcont_0.intervalIntegrable (μ := volume) _ _)
    rw [hsub_int]; ring
  -- Outer-arc bound 1: tilted `Φ_til` on `[-π, -δ_i] ∪ [δ_i, π]`.
  have houter_til : ‖∫ θ in (-Real.pi)..(-δ_i), Φ_til θ‖ + ‖∫ θ in δ_i..Real.pi, Φ_til θ‖
      ≤ 2 * Real.pi * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by
    set x_α : ℝ := x * Real.exp (-α_star) / (1 - x + x * Real.exp (-α_star))
    have hlin_α := binomPMF_mul_exp_linear 1 (c := -α_star) hx0 hx1
    dsimp only at hlin_α
    have hxα0 : 0 < x_α := hlin_α.2.1
    have hxα1 : x_α < 1 := hlin_α.2.2.1
    have hα_half : |-α_star| ≤ 1 / 2 := by rw [abs_neg]; linarith only [hα_le, htμ]
    have hdiff_α : |x_α - x| ≤ 8 * t * μ_i * x * (1 - x) := by
      have h1 := hlin_α.2.2.2.2.2.2.1 hα_half; rw [abs_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right hα_le (show 0 ≤ 4 * x * (1 - x) by positivity)
      linarith only [h1, h2, show 4 * |α_star| * x * (1 - x) = |α_star| * (4 * x * (1 - x)) by ring,
        show 2 * t * μ_i * (4 * x * (1 - x)) = 8 * t * μ_i * x * (1 - x) by ring]
    have hxα_lo : (9 / 10 : ℝ) * x ≤ x_α := by
      have h1 : |x_α - x| ≤ (1 / 10 : ℝ) * x := by
        have h12 : 8 * t * μ_i * (1 - x) ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
        have h2 := mul_le_mul_of_nonneg_left h12 hx0.le
        linarith only [hdiff_α, h2, show x * (8 * t * μ_i * (1 - x)) = 8 * t * μ_i * x * (1 - x) by ring]
      linarith only [(abs_le.mp h1).1]
    have hxα_hi : x_α ≤ (11 / 10 : ℝ) * x := by
      have h1 : |x_α - x| ≤ (1 / 10 : ℝ) * x := by
        have h12 : 8 * t * μ_i * (1 - x) ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
        have h2 := mul_le_mul_of_nonneg_left h12 hx0.le
        linarith only [hdiff_α, h2, show x * (8 * t * μ_i * (1 - x)) = 8 * t * μ_i * x * (1 - x) by ring]
      linarith only [(abs_le.mp h1).2]
    have h1xα_lo : (9 / 10 : ℝ) * (1 - x) ≤ 1 - x_α := by
      have h1 : |x_α - x| ≤ (1 / 10 : ℝ) * (1 - x) := by
        have h12 : 8 * t * μ_i * x ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
        have h2 := mul_le_mul_of_nonneg_left h12 h1x_pos.le
        linarith only [hdiff_α, h2, show (1 - x) * (8 * t * μ_i * x) = 8 * t * μ_i * x * (1 - x) by ring]
      linarith only [(abs_le.mp h1).2]
    have h1xα_hi : 1 - x_α ≤ (11 / 10 : ℝ) * (1 - x) := by
      have h1 : |x_α - x| ≤ (1 / 10 : ℝ) * (1 - x) := by
        have h12 : 8 * t * μ_i * x ≤ 1 / 10 := by nlinarith only [htμ, hx0, hx1]
        have h2 := mul_le_mul_of_nonneg_left h12 h1x_pos.le
        linarith only [hdiff_α, h2, show (1 - x) * (8 * t * μ_i * x) = 8 * t * μ_i * x * (1 - x) by ring]
      linarith only [(abs_le.mp h1).1]
    have hxα1xα_hi : x_α * (1 - x_α) ≤ 2 * (x * (1 - x)) := by
      have hm := mul_le_mul hxα_hi h1xα_hi (by linarith only [hxα1]) (by positivity)
      nlinarith only [hm, mul_pos hx0 h1x_pos]
    have hxα1xα_lo : (1 / 4 : ℝ) * (x * (1 - x)) ≤ x_α * (1 - x_α) := by
      have hm := mul_le_mul hxα_lo h1xα_lo (by positivity) hxα0.le
      nlinarith only [hm, mul_pos hx0 h1x_pos]
    have hdec := engine1_minor_arc_integral_le (x_α := fun _ => x_α) (p := p) (μ := μ_til) (Si := Si) (δ := δ_i)
      hρ hδ0 hδ_lt_pi hSi_pos (fun _ => hxα0.le) (fun _ => hxα1.le)
      (fun j m hm => ((hlr_tv j).1 m hm).1) (fun j m hm => ((hlr_tv j).1 m hm).2)
      (fun j => tiltedColPMF_sum_eq_one (b j) hx0 hx1 _ α_star)
      (fun j => (hlr_tv j).2)
      (fun j => by
        have hm := mul_le_mul_of_nonneg_left hxα1xα_hi (Nat.cast_nonneg (b j))
        linarith only [hm, hσ_ρ j,
          show (b j : ℝ) * (x_α * (1 - x_α)) = (b j : ℝ) * x_α * (1 - x_α) by ring,
          show (b j : ℝ) * (2 * (x * (1 - x))) = 2 * ((b j : ℝ) * x * (1 - x)) by ring])
      (by
        have hsum : ∑ j : Fin k, (b j : ℝ) * x_α * (1 - x_α) = (n_i : ℝ) * x_α * (1 - x_α) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_bR]
        rw [hsum]
        have hm := mul_le_mul_of_nonneg_left hxα1xα_lo hn_pos.le
        dsimp only [Si]; linarith only [hm])
    have hexp_le : Real.exp (-(1 / 400000) * Si * δ_i ^ 2) ≤ Real.exp (-(1 / 800000) * Si * δ_i ^ 2) := by
      apply Real.exp_le_exp.mpr; nlinarith only [hSi_pos, sq_nonneg δ_i]
    nlinarith only [hdec, hexp_le, Real.pi_pos]
  -- Outer-arc bound 2: untitled `Φ_0` on `[-π, -δ_i/r] ∪ [δ_i/r, π]`.
  have houter_0 : ‖∫ θ' in (-Real.pi)..(-(δ_i / r)), Φ_0 θ'‖ + ‖∫ θ' in (δ_i / r)..Real.pi, Φ_0 θ'‖
      ≤ 2 * Real.pi * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by
    have hdec := engine1_minor_arc_integral_le (x_α := fun _ => x) (p := fun j => binomPMF (b j) x)
      (μ := fun j => x * (b j : ℝ)) (Si := Si) (δ := δ_i / r)
      hρ hδr_pos hδr_pi hSi_pos (fun _ => hx0.le) (fun _ => hx1.le)
      (fun j m _ => by
        have hnn : 0 ≤ binomPMF (b j) x m := by unfold binomPMF; positivity
        have he : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith only [hnn, he])
      (fun j m _ => by
        have hnn : 0 ≤ binomPMF (b j) x m := by unfold binomPMF; positivity
        have he : 1 ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
        nlinarith only [hnn, he])
      (fun j => binomPMF_sum_eq_one (b j) x)
      (fun j => by simp)
      (fun j => by linarith only [hσ_ρ j, show (0 : ℝ) ≤ 12 * (ρ : ℝ) by positivity])
      (by rw [← hSi_eq]; linarith only [hSi_pos])
    have hδr2 : δ_i ^ 2 / 2 ≤ (δ_i / r) ^ 2 := by
      rw [div_pow, hr_sq]
      have h1 : Si / S_til ≤ 2 := by rw [div_le_iff₀ hSit_pos]; linarith only [hSit_lo]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg δ_i)
      rw [div_le_div_iff₀ two_pos (div_pos hSi_pos hSit_pos)]
      linarith only [h2]
    have hexp_le : Real.exp (-(1 / 400000) * Si * (δ_i / r) ^ 2) ≤ Real.exp (-(1 / 800000) * Si * δ_i ^ 2) := by
      apply Real.exp_le_exp.mpr; nlinarith only [hδr2, hSi_pos]
    nlinarith only [hdec, hexp_le, Real.pi_pos]
  -- Major-arc pointwise 3-piece telescoping on `|θ'| ≤ δ_i / r`!
  have hmajor_pt : ∀ θ' : ℝ, |θ'| ≤ δ_i / r →
      ‖Φ_til (r * θ') - Φ_0 θ'‖
        ≤ 2 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2)
            * ((120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5) * |θ'| ^ 3
                + (100 * t * μ_i ^ 2 * Si + 20000 * T5) * θ' ^ 4) := fun θ' hθ' => by
    have hθ'48 : |θ'| ≤ 1 / 48 := le_trans hθ' hδr_le
    have hrθ'_le : |r * θ'| ≤ δ_i := by
      rw [abs_mul, abs_of_pos hr_pos]
      have := mul_le_mul_of_nonneg_left hθ' hr_pos.le
      rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
    have hrθ'_14 : |r * θ'| ≤ 1 / 4 := by linarith only [hrθ'_le, hδ_le]
    let σ2_til : Fin k → ℝ := fun j => ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2
    let u_til : Fin k → ℂ := fun j =>
      colCharFnCent (b j) (p j) (μ_til j) (r * θ') * Complex.exp ((σ2_til j * (r * θ') ^ 2 / 2 : ℝ) : ℂ)
    let u_0 : Fin k → ℂ := fun j => (bernStripCF x θ') ^ (b j)
    let σ2 : Fin k → ℝ := fun j => (b j : ℝ) * x * (1 - x)
    let E_col : Fin k → ℝ := fun j =>
      100000 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 j * |θ'| ^ 3
        + 80 * t * μ_i ^ 2 * σ2 j * θ' ^ 4
        + 20000 * ((b j : ℝ) ^ 5 + 1) * τ_tail * (|θ'| ^ 3 + θ' ^ 4)
    let M : Fin k → ℝ := fun j => Real.exp (10 * σ2 j * |θ'| ^ 3 + E_col j)
    -- Exact Gaussian factorization: `Φ_til (r θ') = exp(-Si θ'^2 / 2) * ∏ u_til`, `Φ_0 θ' = exp(-Si θ'^2 / 2) * ∏ u_0`!
    have hfac_til : Φ_til (r * θ') = Complex.exp ((-(Si * θ' ^ 2 / 2) : ℝ) : ℂ) * ∏ j : Fin k, u_til j := by
      dsimp only [Φ_til, u_til]
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
          ← Complex.exp_add]
      have hsum_exp : ∑ j : Fin k, ((σ2_til j * (r * θ') ^ 2 / 2 : ℝ) : ℂ) = ((Si * θ' ^ 2 / 2 : ℝ) : ℂ) := by
        have hR : ∑ j : Fin k, σ2_til j * (r * θ') ^ 2 / 2 = Si * θ' ^ 2 / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
          change S_til * (r * θ') ^ 2 / 2 = Si * θ' ^ 2 / 2
          rw [mul_pow, hr_sq]; field_simp [hSit_pos.ne']
        exact_mod_cast hR
      rw [hsum_exp, show ((-(Si * θ' ^ 2 / 2) : ℝ) : ℂ) + ((Si * θ' ^ 2 / 2 : ℝ) : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero, mul_one]
    have hfac_0 : Φ_0 θ' = Complex.exp ((-(Si * θ' ^ 2 / 2) : ℝ) : ℂ) * ∏ j : Fin k, u_0 j := by
      dsimp only [Φ_0, u_0]
      have hcol : ∀ j : Fin k, (bernStripCF x θ') ^ (b j)
          = colCharFnCent (b j) (binomPMF (b j) x) (x * (b j : ℝ)) θ'
              * Complex.exp ((σ2 j * θ' ^ 2 / 2 : ℝ) : ℂ) := fun j => by
        unfold bernStripCF
        rw [mul_pow, ← binomCentCF_eq_pow (b j) x θ', ← Complex.exp_natCast_mul]
        congr 1; congr 1; dsimp only [σ2]; push_cast; ring
      rw [Finset.prod_congr rfl fun j _ => hcol j, Finset.prod_mul_distrib, ← Complex.exp_sum,
          ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      have hsum_exp : ∑ j : Fin k, ((σ2 j * θ' ^ 2 / 2 : ℝ) : ℂ) = ((Si * θ' ^ 2 / 2 : ℝ) : ℂ) := by
        have hR : ∑ j : Fin k, σ2 j * θ' ^ 2 / 2 = Si * θ' ^ 2 / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_mul, ← hSi_eq]
        exact_mod_cast hR
      rw [hsum_exp, show ((-(Si * θ' ^ 2 / 2) : ℝ) : ℂ) + ((Si * θ' ^ 2 / 2 : ℝ) : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero, mul_one]
    -- Per-column 3-piece difference + envelope bounds!
    have hcol_M0 : ∀ j : Fin k, ‖u_0 j‖ ≤ M j := fun j => by
      dsimp only [u_0, M]
      rw [norm_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_bernStripCF_le_exp (q := x) (w := θ') hx0.le hx1.le (by linarith only [hθ'48])) (b j)
      rw [← Real.exp_natCast_mul] at h1
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hEj : 0 ≤ E_col j := by dsimp only [E_col, σ2]; positivity
      have hσj : 0 ≤ σ2 j * |θ'| ^ 3 := by dsimp only [σ2]; positivity
      dsimp only [σ2] at hσj ⊢
      linarith only [hEj, hσj, show (b j : ℝ) * (6 * x * (1 - x) * |θ'| ^ 3) = 6 * ((b j : ℝ) * x * (1 - x) * |θ'| ^ 3) by ring]
    have hcol_3piece : ∀ j : Fin k,
        ‖u_til j‖ ≤ M j
        ∧ ‖u_til j - u_0 j‖
            ≤ E_col j + (3000 * t * μ_i + 240 * |r - 1|) * σ2 j * |θ'| ^ 3 := fun j => by
      by_cases hbj : 1 ≤ b j
      · set S := hS j hbj
        have hσθ : σ2 j * (r * θ') ^ 2 ≤ 1 / 20 := by
          have h1 : (r * θ') ^ 2 ≤ (2 * δ_i) ^ 2 := by
            rw [← sq_abs (r * θ')]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hrθ'_le, hδ0]) 2
          exact le_trans (mul_le_mul_of_nonneg_left h1 (by dsimp only [σ2]; positivity)) (hσ_δ j)
        -- Piece I: `‖u_til j - (bernStripCF S.x_til (r θ'))^{b j}‖ ≤ E_col j`.
        have hP1 : ‖u_til j - (bernStripCF S.x_til (r * θ')) ^ (b j)‖ ≤ E_col j := by
          have h1 := tiltedCol_stripCF_diff_le S ht1μ hσθ hrθ'_14
          dsimp only at h1
          have hr3 : |r * θ'| ^ 3 ≤ 2 * |θ'| ^ 3 := by
            rw [abs_mul, abs_of_pos hr_pos, mul_pow]
            have hr3' : r ^ 3 ≤ 2 := by
              have := pow_le_pow_left₀ hr_pos.le hr_hi 3; norm_num at this; linarith only [this]
            exact mul_le_mul_of_nonneg_right hr3' (by positivity)
          have hr4 : (r * θ') ^ 4 ≤ 2 * θ' ^ 4 := by
            rw [mul_pow]
            have hr4' : r ^ 4 ≤ 2 := by
              have := pow_le_pow_left₀ hr_pos.le hr_hi 4; norm_num at this; linarith only [this]
            exact mul_le_mul_of_nonneg_right hr4' (by positivity)
          have ha := mul_le_mul_of_nonneg_left hr3 (show 0 ≤ 50000 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 j by dsimp only [σ2]; positivity)
          have hb' := mul_le_mul_of_nonneg_left hr4 (show 0 ≤ 40 * t * μ_i ^ 2 * σ2 j by dsimp only [σ2]; positivity)
          have hc' := mul_le_mul_of_nonneg_left (add_le_add hr3 hr4) (show 0 ≤ 10000 * ((b j : ℝ) ^ 5 + 1) * τ_tail by positivity)
          dsimp only [E_col, σ2, u_til, σ2_til] at ha hb' hc' ⊢
          linarith only [h1, ha, hb', hc']
        -- Envelope `‖(bernStripCF S.x_til (r θ'))^{b j}‖ ≤ exp(10 σ2 j |θ'|^3)`.
        have hM_xt : ‖(bernStripCF S.x_til (r * θ')) ^ (b j)‖ ≤ Real.exp (10 * σ2 j * |θ'| ^ 3) := by
          rw [norm_pow]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_bernStripCF_le_exp (q := S.x_til) (w := r * θ') S.hxt0.le S.hxt1.le (by linarith only [hrθ'_14])) (b j)
          rw [← Real.exp_natCast_mul] at h1
          refine le_trans h1 (Real.exp_le_exp.mpr ?_)
          have hr3 : |r * θ'| ^ 3 ≤ (1331 / 1000 : ℝ) * |θ'| ^ 3 := by
            rw [abs_mul, abs_of_pos hr_pos, mul_pow]
            have : r ^ 3 ≤ (11 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_hi 3
            exact mul_le_mul_of_nonneg_right (by linarith only [this]) (by positivity)
          have hm := mul_le_mul S.hxt1xt_le hr3 (by positivity) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 6 * (b j : ℝ) by positivity)
          have hnn : 0 ≤ σ2 j * |θ'| ^ 3 := by dsimp only [σ2]; positivity
          dsimp only [σ2] at hnn ⊢
          linarith only [hm2, hnn,
            show (b j : ℝ) * (6 * S.x_til * (1 - S.x_til) * |r * θ'| ^ 3)
                = 6 * (b j : ℝ) * (S.x_til * (1 - S.x_til) * |r * θ'| ^ 3) by ring,
            show 6 * (b j : ℝ) * ((121 / 100 : ℝ) * (x * (1 - x)) * ((1331 / 1000 : ℝ) * |θ'| ^ 3))
                = (966306 / 100000 : ℝ) * ((b j : ℝ) * x * (1 - x) * |θ'| ^ 3) by ring,
            show 10 * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3 = 10 * ((b j : ℝ) * x * (1 - x) * |θ'| ^ 3) by ring]
        have hu_til_M : ‖u_til j‖ ≤ M j := by
          have htri : ‖u_til j‖ ≤ ‖(bernStripCF S.x_til (r * θ')) ^ (b j)‖ + ‖u_til j - (bernStripCF S.x_til (r * θ')) ^ (b j)‖ := by
            have := norm_add_le ((bernStripCF S.x_til (r * θ')) ^ (b j)) (u_til j - (bernStripCF S.x_til (r * θ')) ^ (b j))
            rwa [add_sub_cancel] at this
          refine le_trans (le_trans htri (add_le_add hM_xt hP1)) ?_
          dsimp only [M]
          exact exp_add_le_exp_add (by dsimp only [σ2]; positivity) (by dsimp only [E_col, σ2]; positivity)
        -- Single-Bernoulli envelope `M_0 := exp(10 * x * (1 - x) * |θ'|^3)` satisfies `M_0^{b j} ≤ 2`!
        set M0 : ℝ := Real.exp (10 * x * (1 - x) * |θ'| ^ 3)
        have hM0_ge1 : 1 ≤ M0 := Real.one_le_exp (by positivity)
        have hM0_pow_le2 : M0 ^ (b j) ≤ 2 := by
          dsimp only [M0]; rw [← Real.exp_natCast_mul]
          have hexp_le : (b j : ℝ) * (10 * x * (1 - x) * |θ'| ^ 3) ≤ 1 / 2 := by
            have h1 : σ2 j * θ' ^ 2 ≤ 1 / 20 := by
              have h2 : θ' ^ 2 ≤ (2 * δ_i) ^ 2 := by
                rw [← sq_abs θ']; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hθ', hδr_le, hδ_le, hr_lo, show δ_i / r ≤ 2 * δ_i by rw [div_le_iff₀ hr_pos]; nlinarith only [hr_lo, hδ0]]) 2
              exact le_trans (mul_le_mul_of_nonneg_left h2 (by dsimp only [σ2]; positivity)) (hσ_δ j)
            have h3 := mul_le_mul h1 hθ'48 (abs_nonneg θ') (by norm_num)
            dsimp only [σ2] at h3
            linarith only [h3,
              show (b j : ℝ) * (10 * x * (1 - x) * |θ'| ^ 3) = 10 * ((b j : ℝ) * x * (1 - x) * θ' ^ 2 * |θ'|) by rw [← sq_abs θ']; ring]
          have hnn : 0 ≤ (b j : ℝ) * (10 * x * (1 - x) * |θ'| ^ 3) := by positivity
          have he := (abs_le.mp (abs_exp_sub_one_sub_le (u := (b j : ℝ) * (10 * x * (1 - x) * |θ'| ^ 3))
            (by rw [abs_of_nonneg hnn]; exact hexp_le))).2
          nlinarith only [he, hnn, hexp_le]
        have hbx_M0 : ‖bernStripCF x (r * θ')‖ ≤ M0 := by
          refine le_trans (norm_bernStripCF_le_exp hx0.le hx1.le (by linarith only [hrθ'_14])) (Real.exp_le_exp.mpr ?_)
          have hr3 : |r * θ'| ^ 3 ≤ (1331 / 1000 : ℝ) * |θ'| ^ 3 := by
            rw [abs_mul, abs_of_pos hr_pos, mul_pow]
            have : r ^ 3 ≤ (11 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_hi 3
            exact mul_le_mul_of_nonneg_right (by linarith only [this]) (by positivity)
          have hm := mul_le_mul_of_nonneg_left hr3 (show 0 ≤ 6 * x * (1 - x) by positivity)
          have hnn : 0 ≤ x * (1 - x) * |θ'| ^ 3 := by positivity
          linarith only [hm, hnn]
        have hbxt_M0 : ‖bernStripCF S.x_til (r * θ')‖ ≤ M0 := by
          refine le_trans (norm_bernStripCF_le_exp S.hxt0.le S.hxt1.le (by linarith only [hrθ'_14])) (Real.exp_le_exp.mpr ?_)
          have hr3 : |r * θ'| ^ 3 ≤ (1331 / 1000 : ℝ) * |θ'| ^ 3 := by
            rw [abs_mul, abs_of_pos hr_pos, mul_pow]
            have : r ^ 3 ≤ (11 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_hi 3
            exact mul_le_mul_of_nonneg_right (by linarith only [this]) (by positivity)
          have hm := mul_le_mul S.hxt1xt_le hr3 (by positivity) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 6)
          have hnn : 0 ≤ x * (1 - x) * |θ'| ^ 3 := by positivity
          linarith only [hm2, hnn,
            show 6 * (S.x_til * (1 - S.x_til) * |r * θ'| ^ 3) = 6 * S.x_til * (1 - S.x_til) * |r * θ'| ^ 3 by ring,
            show 6 * ((121 / 100 : ℝ) * (x * (1 - x)) * ((1331 / 1000 : ℝ) * |θ'| ^ 3))
                = (966306 / 100000 : ℝ) * (x * (1 - x) * |θ'| ^ 3) by ring,
            show 10 * x * (1 - x) * |θ'| ^ 3 = 10 * (x * (1 - x) * |θ'| ^ 3) by ring]
        have hbx0_M0 : ‖bernStripCF x θ'‖ ≤ M0 := by
          refine le_trans (norm_bernStripCF_le_exp hx0.le hx1.le (by linarith only [hθ'48])) (Real.exp_le_exp.mpr ?_)
          have hnn : 0 ≤ x * (1 - x) * |θ'| ^ 3 := by positivity
          linarith only [hnn]
        -- Piece II: `‖(bernStripCF S.x_til (r θ'))^{b j} - (bernStripCF x (r θ'))^{b j}‖ ≤ 3000 t μ_i σ2 j |θ'|^3`.
        have hP2 : ‖(bernStripCF S.x_til (r * θ')) ^ (b j) - (bernStripCF x (r * θ')) ^ (b j)‖
            ≤ 3000 * t * μ_i * σ2 j * |θ'| ^ 3 := by
          have hpow := norm_pow_sub_pow_le_of_ge1 hM0_ge1 hbxt_M0 hbx_M0 (b j)
          have hprob := norm_bernStripCF_prob_diff_le (θ := r * θ') S.hxt0.le S.hxt1.le hx0.le hx1.le (by linarith only [hrθ'_14])
          have hr3 : |r * θ'| ^ 3 ≤ 2 * |θ'| ^ 3 := by
            rw [abs_mul, abs_of_pos hr_pos, mul_pow]
            have hr3' : r ^ 3 ≤ 2 := by
              have := pow_le_pow_left₀ hr_pos.le hr_hi 3; norm_num at this; linarith only [this]
            exact mul_le_mul_of_nonneg_right hr3' (by positivity)
          have h1 : ‖bernStripCF S.x_til (r * θ') - bernStripCF x (r * θ')‖ ≤ 1440 * t * μ_i * x * (1 - x) * |θ'| ^ 3 := by
            have hm := mul_le_mul S.hxt_diff hr3 (by positivity) (by positivity)
            have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 50)
            have hnn : 0 ≤ t * μ_i * x * (1 - x) * |θ'| ^ 3 := by positivity
            linarith only [hprob, hm2, hnn,
              show 50 * |S.x_til - x| * |r * θ'| ^ 3 = 50 * (|S.x_til - x| * |r * θ'| ^ 3) by ring,
              show 50 * (12 * t * μ_i * x * (1 - x) * (2 * |θ'| ^ 3)) = 1200 * (t * μ_i * x * (1 - x) * |θ'| ^ 3) by ring,
              show 1440 * t * μ_i * x * (1 - x) * |θ'| ^ 3 = 1440 * (t * μ_i * x * (1 - x) * |θ'| ^ 3) by ring]
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (b j))) hM0_pow_le2 (by positivity) (by positivity)
          have hnn : 0 ≤ t * μ_i * σ2 j * |θ'| ^ 3 := by dsimp only [σ2]; positivity
          dsimp only [σ2] at hnn ⊢
          linarith only [hpow, hm, hnn,
            show (b j : ℝ) * (1440 * t * μ_i * x * (1 - x) * |θ'| ^ 3) * 2
                = 2880 * (t * μ_i * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3) by ring,
            show 3000 * t * μ_i * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3
                = 3000 * (t * μ_i * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3) by ring]
        -- Piece III: `‖(bernStripCF x (r θ'))^{b j} - (bernStripCF x θ')^{b j}‖ ≤ 240 |r - 1| σ2 j |θ'|^3`.
        have hP3 : ‖(bernStripCF x (r * θ')) ^ (b j) - u_0 j‖ ≤ 240 * |r - 1| * σ2 j * |θ'| ^ 3 := by
          dsimp only [u_0]
          have hpow := norm_pow_sub_pow_le_of_ge1 hM0_ge1 hbx_M0 hbx0_M0 (b j)
          have hsc := norm_bernStripCF_scale_diff_le (r := r) (θ := θ') hx0.le hx1.le (by linarith only [hr_lo]) (by linarith only [hr_hi])
            (by linarith only [hθ'48])
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg (b j))) hM0_pow_le2 (by positivity) (by positivity)
          have hnn : 0 ≤ |r - 1| * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3 := by positivity
          dsimp only [σ2]
          linarith only [hpow, hm, hnn,
            show (b j : ℝ) * (40 * x * (1 - x) * |r - 1| * |θ'| ^ 3) * 2
                = 80 * (|r - 1| * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3) by ring,
            show 240 * |r - 1| * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3
                = 240 * (|r - 1| * ((b j : ℝ) * x * (1 - x)) * |θ'| ^ 3) by ring]
        -- Combine Pieces I, II, III by triangle inequality!
        refine ⟨hu_til_M, ?_⟩
        have htri1 : ‖u_til j - u_0 j‖
            ≤ ‖u_til j - (bernStripCF S.x_til (r * θ')) ^ (b j)‖ + ‖(bernStripCF S.x_til (r * θ')) ^ (b j) - u_0 j‖ := by
          have := norm_add_le (u_til j - (bernStripCF S.x_til (r * θ')) ^ (b j)) ((bernStripCF S.x_til (r * θ')) ^ (b j) - u_0 j)
          rwa [sub_add_sub_cancel] at this
        have htri2 : ‖(bernStripCF S.x_til (r * θ')) ^ (b j) - u_0 j‖
            ≤ ‖(bernStripCF S.x_til (r * θ')) ^ (b j) - (bernStripCF x (r * θ')) ^ (b j)‖
              + ‖(bernStripCF x (r * θ')) ^ (b j) - u_0 j‖ := by
          have := norm_add_le ((bernStripCF S.x_til (r * θ')) ^ (b j) - (bernStripCF x (r * θ')) ^ (b j))
            ((bernStripCF x (r * θ')) ^ (b j) - u_0 j)
          rwa [sub_add_sub_cancel] at this
        linarith only [htri1, htri2, hP1, hP2, hP3,
          show (3000 * t * μ_i + 240 * |r - 1|) * σ2 j * |θ'| ^ 3
              = 3000 * t * μ_i * σ2 j * |θ'| ^ 3 + 240 * |r - 1| * σ2 j * |θ'| ^ 3 by ring]
      · -- Column `b j = 0`: `u_til j = 1 = u_0 j`!
        have hb0 : b j = 0 := by omega
        have hu1 : u_til j = 1 := by
          have hσ0 : σ2_til j = 0 := by dsimp only [σ2_til, μ_til]; rw [hb0]; simp
          dsimp only [u_til]; rw [hσ0, zero_mul, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one]
          have hμ0 : μ_til j = 0 := by dsimp only [μ_til]; rw [hb0]; simp
          have hp01 : p j 0 = 1 := by
            have hs := tiltedColPMF_sum_eq_one (b j) hx0 hx1 (engine1ColExp (b j) x h δ_lin R_star M_A) α_star
            rw [hb0] at hs; simpa [p, hb0] using hs
          rw [hμ0]; unfold colCharFnCent; rw [hb0]; simp [hp01]
        have hu01 : u_0 j = 1 := by dsimp only [u_0]; rw [hb0, pow_zero]
        refine ⟨?_, ?_⟩
        · rw [hu1, norm_one]; dsimp only [M]; exact Real.one_le_exp (by dsimp only [E_col, σ2]; positivity)
        · rw [hu1, hu01, sub_self, norm_zero]; dsimp only [E_col, σ2]; positivity
    -- Apply `norm_prod_sub_prod_le` and combine with `exp(-Si θ'^2 / 2)`!
    rw [hfac_til, hfac_0, ← mul_sub, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have htele := norm_prod_sub_prod_le Finset.univ u_til u_0 M
      (fun j _ => (Real.exp_pos _).le) (fun j _ => (hcol_3piece j).1) (fun j _ => hcol_M0 j)
    have hM_ge1 : ∀ j : Fin k, 1 ≤ M j := fun j => Real.one_le_exp (by dsimp only [E_col, σ2]; positivity)
    have hprod_le : ∀ j : Fin k, ∏ l ∈ Finset.univ.erase j, M l ≤ ∏ l : Fin k, M l := fun j => by
      have hmul := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ j)
      have hnn : 0 ≤ ∏ l ∈ Finset.univ.erase j, M l := Finset.prod_nonneg fun l _ => (Real.exp_pos _).le
      nlinarith only [hmul, hM_ge1 j, hnn]
    have hsum_tele : ‖∏ j : Fin k, u_til j - ∏ j : Fin k, u_0 j‖
        ≤ (∏ l : Fin k, M l) * ∑ j : Fin k, ‖u_til j - u_0 j‖ := by
      refine le_trans htele ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hprod_le j) (norm_nonneg _)
    -- Bound `exp(-Si θ'^2 / 2) * ∏ M l ≤ 2 * exp(-(1/5) Si θ'^2)`!
    have hprod_M : Real.exp (-(Si * θ' ^ 2 / 2)) * ∏ l : Fin k, M l ≤ 2 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2) := by
      dsimp only [M]
      rw [← Real.exp_sum, ← Real.exp_add]
      have hsum_exp : ∑ j : Fin k, (10 * σ2 j * |θ'| ^ 3 + E_col j)
          ≤ (3 / 10 : ℝ) * Si * θ' ^ 2 + 1 / 10 := by
        have hsum_eq : ∑ j : Fin k, (10 * σ2 j * |θ'| ^ 3 + E_col j)
            = (10 + 100000 * t * μ_i * (1 + Real.sqrt μ_i)) * Si * |θ'| ^ 3
              + 80 * t * μ_i ^ 2 * Si * θ' ^ 4
              + 20000 * T5 * (|θ'| ^ 3 + θ' ^ 4) := by
          dsimp only [E_col, T5]
          have hrew : ∀ j : Fin k,
              10 * σ2 j * |θ'| ^ 3
                + (100000 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 j * |θ'| ^ 3
                  + 80 * t * μ_i ^ 2 * σ2 j * θ' ^ 4
                  + 20000 * ((b j : ℝ) ^ 5 + 1) * τ_tail * (|θ'| ^ 3 + θ' ^ 4))
              = ((10 + 100000 * t * μ_i * (1 + Real.sqrt μ_i)) * |θ'| ^ 3 + 80 * t * μ_i ^ 2 * θ' ^ 4) * σ2 j
                + (20000 * τ_tail * (|θ'| ^ 3 + θ' ^ 4)) * ((b j : ℝ) ^ 5 + 1) := fun j => by ring
          have hσ_sum : ∑ j : Fin k, σ2 j = Si := hSi_eq.symm
          rw [Finset.sum_congr rfl fun j _ => hrew j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hσ_sum]; ring
        rw [hsum_eq]
        have h1 : (10 + 100000 * t * μ_i * (1 + Real.sqrt μ_i)) * Si * |θ'| ^ 3 ≤ (11 / 48 : ℝ) * Si * θ' ^ 2 := by
          have ha : 10 + 100000 * t * μ_i * (1 + Real.sqrt μ_i) ≤ 11 := by linarith only [htμ_sr]
          have hb' : |θ'| ^ 3 ≤ (1 / 48 : ℝ) * θ' ^ 2 := by
            rw [show |θ'| ^ 3 = |θ'| * |θ'| ^ 2 by ring, sq_abs]
            exact mul_le_mul_of_nonneg_right hθ'48 (sq_nonneg θ')
          have hm := mul_le_mul (mul_le_mul_of_nonneg_right ha hSi_pos.le) hb' (by positivity) (by positivity)
          linarith only [hm]
        have h2 : 80 * t * μ_i ^ 2 * Si * θ' ^ 4 ≤ (1 / 100 : ℝ) * Si * θ' ^ 2 := by
          have ha : 80 * t * μ_i ^ 2 ≤ 1 / 100 := by linarith only [htμ2]
          have hb' : θ' ^ 4 ≤ θ' ^ 2 := by
            have hsq : θ' ^ 2 ≤ 1 := by
              have := pow_le_pow_left₀ (abs_nonneg θ') hθ'48 2; rw [sq_abs] at this; linarith only [this]
            nlinarith only [hsq, sq_nonneg θ']
          have hm := mul_le_mul (mul_le_mul_of_nonneg_right ha hSi_pos.le) hb' (by positivity) (by positivity)
          linarith only [hm]
        have h3 : 20000 * T5 * (|θ'| ^ 3 + θ' ^ 4) ≤ 1 / 10 := by
          have hT5_100 : 20000 * T5 ≤ 1 / 100 := by
            dsimp only [T5]; linarith only [hT5_small,
              show 20000 * ((∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail)
                  = 20000 * (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail by ring]
          have hθs : |θ'| ^ 3 + θ' ^ 4 ≤ 1 := by
            have h1' : |θ'| ^ 3 ≤ 1 / 2 := by
              have := pow_le_pow_left₀ (abs_nonneg θ') hθ'48 3; linarith only [this]
            have h2' : θ' ^ 4 ≤ 1 / 2 := by
              rw [show θ' ^ 4 = |θ'| ^ 4 by rw [show θ' ^ 4 = (θ' ^ 2) ^ 2 by ring, ← sq_abs θ']; ring]
              have := pow_le_pow_left₀ (abs_nonneg θ') hθ'48 4; linarith only [this]
            linarith only [h1', h2']
          have hm := mul_le_mul hT5_100 hθs (by positivity) (by norm_num)
          linarith only [hm]
        have hnn : 0 ≤ Si * θ' ^ 2 := by positivity
        linarith only [h1, h2, h3, hnn]
      have hexp1 : Real.exp (-(Si * θ' ^ 2 / 2) + ∑ j : Fin k, (10 * σ2 j * |θ'| ^ 3 + E_col j))
          ≤ Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2) * Real.exp (1 / 10 : ℝ) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [hsum_exp]
      have he10 : Real.exp (1 / 10 : ℝ) ≤ 2 := by
        have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := 1 / 10) (by norm_num))).2
        norm_num at h; linarith only [h]
      have hm := mul_le_mul_of_nonneg_left he10 (Real.exp_pos (-(1 / 5 : ℝ) * Si * θ' ^ 2)).le
      linarith only [hexp1, hm]
    -- Sum `‖u_til j - u_0 j‖` over `j : Fin k`.
    have hsum_diff : ∑ j : Fin k, ‖u_til j - u_0 j‖
        ≤ (120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5) * |θ'| ^ 3
          + (100 * t * μ_i ^ 2 * Si + 20000 * T5) * θ' ^ 4 := by
      have h1 : ∑ j : Fin k, ‖u_til j - u_0 j‖
          ≤ ∑ j : Fin k, (E_col j + (3000 * t * μ_i + 240 * |r - 1|) * σ2 j * |θ'| ^ 3) :=
        Finset.sum_le_sum fun j _ => (hcol_3piece j).2
      have h2 : ∑ j : Fin k, (E_col j + (3000 * t * μ_i + 240 * |r - 1|) * σ2 j * |θ'| ^ 3)
          = (100000 * t * μ_i * (1 + Real.sqrt μ_i) + 3000 * t * μ_i + 240 * |r - 1|) * Si * |θ'| ^ 3
            + 20000 * T5 * |θ'| ^ 3
            + (80 * t * μ_i ^ 2 * Si + 20000 * T5) * θ' ^ 4 := by
        dsimp only [E_col, T5]
        have hrew : ∀ j : Fin k,
            (100000 * t * μ_i * (1 + Real.sqrt μ_i) * σ2 j * |θ'| ^ 3
              + 80 * t * μ_i ^ 2 * σ2 j * θ' ^ 4
              + 20000 * ((b j : ℝ) ^ 5 + 1) * τ_tail * (|θ'| ^ 3 + θ' ^ 4))
            + (3000 * t * μ_i + 240 * |r - 1|) * σ2 j * |θ'| ^ 3
            = ((100000 * t * μ_i * (1 + Real.sqrt μ_i) + 3000 * t * μ_i + 240 * |r - 1|) * |θ'| ^ 3
                + 80 * t * μ_i ^ 2 * θ' ^ 4) * σ2 j
              + (20000 * τ_tail * (|θ'| ^ 3 + θ' ^ 4)) * ((b j : ℝ) ^ 5 + 1) := fun j => by ring
        have hσ_sum : ∑ j : Fin k, σ2 j = Si := hSi_eq.symm
        rw [Finset.sum_congr rfl fun j _ => hrew j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hσ_sum]; ring
      have h240r : 240 * |r - 1| * Si ≤ 7200 * t * μ_i * Si + 240000 * T5 := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_diff (by norm_num : (0 : ℝ) ≤ 240)) hSi_pos.le
        have hrew : 240 * (30 * t * μ_i + 500 * T4 / Si) * Si = 7200 * t * μ_i * Si + 120000 * T4 := by
          field_simp [hSi_pos.ne']; ring
        linarith only [hm, hrew, hT4_le_T5]
      have hsr_ge1 : t * μ_i * Si ≤ t * μ_i * (1 + Real.sqrt μ_i) * Si := by
        have hnn : 0 ≤ t * μ_i * Si := by positivity
        nlinarith only [hnn, Real.sqrt_nonneg μ_i]
      have hcoeff3 : (100000 * t * μ_i * (1 + Real.sqrt μ_i) + 3000 * t * μ_i + 240 * |r - 1|) * Si + 20000 * T5
          ≤ 120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5 := by
        have hnn1 : 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) * Si := by positivity
        linarith only [h240r, hsr_ge1, hnn1, hT5_nn]
      have h3 := mul_le_mul_of_nonneg_right hcoeff3 (show 0 ≤ |θ'| ^ 3 by positivity)
      have hnn4 : 0 ≤ t * μ_i ^ 2 * Si * θ' ^ 4 := by positivity
      linarith only [h1, h2, h3, hnn4]
    have hmul := mul_le_mul hprod_M hsum_diff (Finset.sum_nonneg fun j _ => norm_nonneg _)
      (by positivity)
    have hstep1 := mul_le_mul_of_nonneg_left hsum_tele (Real.exp_pos (-(Si * θ' ^ 2 / 2))).le
    linarith only [hstep1, hmul]
  -- Integrate `hmajor_pt` over `[-(δ_i / r), δ_i / r]` using our two elementary Gaussian moment integrals!
  have hmajor_int : ‖∫ θ' in (-(δ_i / r))..(δ_i / r), (Φ_til (r * θ') - Φ_0 θ')‖
      ≤ 2 * (120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5) * (25 / Si ^ 2)
        + 2 * (100 * t * μ_i ^ 2 * Si + 20000 * T5) * (2000 / (Si ^ 2 * Real.sqrt Si)) := by
    set A3 : ℝ := 120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5
    set A4 : ℝ := 100 * t * μ_i ^ 2 * Si + 20000 * T5
    have hA3_nn : 0 ≤ A3 := by dsimp only [A3]; positivity
    have hA4_nn : 0 ≤ A4 := by dsimp only [A4]; positivity
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -(δ_i / r)) (b := δ_i / r)
      (f := fun θ' => Φ_til (r * θ') - Φ_0 θ') (by linarith only [hδr_pos])
    have hcont_norm : Continuous (fun θ' : ℝ => ‖Φ_til (r * θ') - Φ_0 θ'‖) :=
      ((hcont_til.comp (continuous_const.mul continuous_id)).sub hcont_0).norm
    have hcont_rhs : Continuous (fun θ' : ℝ =>
        2 * A3 * (|θ'| ^ 3 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))
          + 2 * A4 * (θ' ^ 4 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))) := by fun_prop
    have h2 : ∫ θ' in (-(δ_i / r))..(δ_i / r), ‖Φ_til (r * θ') - Φ_0 θ'‖
        ≤ ∫ θ' in (-(δ_i / r))..(δ_i / r),
            (2 * A3 * (|θ'| ^ 3 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))
              + 2 * A4 * (θ' ^ 4 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))) := by
      refine intervalIntegral.integral_mono_on (by linarith only [hδr_pos])
        (hcont_norm.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun θ' hθ' => ?_
      have habs : |θ'| ≤ δ_i / r := abs_le.mpr hθ'
      have hp := hmajor_pt θ' habs
      dsimp only [A3, A4]; linarith only [hp]
    have h3 : ∫ θ' in (-(δ_i / r))..(δ_i / r),
          (2 * A3 * (|θ'| ^ 3 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))
            + 2 * A4 * (θ' ^ 4 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2)))
        = 2 * A3 * (∫ θ' in (-(δ_i / r))..(δ_i / r), |θ'| ^ 3 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))
          + 2 * A4 * (∫ θ' in (-(δ_i / r))..(δ_i / r), θ' ^ 4 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2)) := by
      have hc1 : Continuous (fun θ' : ℝ => 2 * A3 * (|θ'| ^ 3 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))) := by fun_prop
      have hc2 : Continuous (fun θ' : ℝ => 2 * A4 * (θ' ^ 4 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2))) := by fun_prop
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hint3 : ∫ θ' in (-(δ_i / r))..(δ_i / r), |θ'| ^ 3 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2) ≤ 25 / Si ^ 2 := by
      have h := integral_abs_cube_exp_neg_sq_le (c := (1 / 5 : ℝ) * Si) (R := δ_i / r) (by positivity) hδr_pos.le
      have hrew : (fun θ' : ℝ => |θ'| ^ 3 * Real.exp (-((1 / 5 : ℝ) * Si) * θ' ^ 2))
          = (fun θ' : ℝ => |θ'| ^ 3 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2)) := by funext θ'; congr 2; ring
      rw [hrew] at h
      have hval : 1 / ((1 / 5 : ℝ) * Si) ^ 2 = 25 / Si ^ 2 := by field_simp [hSi_pos.ne']; ring
      linarith only [h, hval]
    have hint4 : ∫ θ' in (-(δ_i / r))..(δ_i / r), θ' ^ 4 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2)
        ≤ 2000 / (Si ^ 2 * Real.sqrt Si) := by
      have h := integral_pow4_exp_neg_sq_le (c := (1 / 5 : ℝ) * Si) (R := δ_i / r) (by positivity) hδr_pos.le
      have hrew : (fun θ' : ℝ => θ' ^ 4 * Real.exp (-((1 / 5 : ℝ) * Si) * θ' ^ 2))
          = (fun θ' : ℝ => θ' ^ 4 * Real.exp (-(1 / 5 : ℝ) * Si * θ' ^ 2)) := by funext θ'; congr 2; ring
      rw [hrew] at h
      have hsr5 : Real.sqrt ((1 / 5 : ℝ) * Si) = Real.sqrt Si / Real.sqrt 5 := by
        rw [show (1 / 5 : ℝ) * Si = Si / 5 by ring, Real.sqrt_div hSi_pos.le]
      have h5le : Real.sqrt 5 ≤ 3 := by
        have hsq : Real.sqrt 5 ^ 2 ≤ 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 5]
      have hval : 25 / (((1 / 5 : ℝ) * Si) ^ 2 * Real.sqrt ((1 / 5 : ℝ) * Si))
          = (625 * Real.sqrt 5) / (Si ^ 2 * Real.sqrt Si) := by
        rw [hsr5]; field_simp [hSi_pos.ne', (Real.sqrt_pos.mpr hSi_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']; ring
      have hle : (625 * Real.sqrt 5) / (Si ^ 2 * Real.sqrt Si) ≤ 2000 / (Si ^ 2 * Real.sqrt Si) := by
        exact div_le_div_of_nonneg_right (by linarith only [h5le]) (by positivity)
      linarith only [h, hval, hle]
    have hm3 := mul_le_mul_of_nonneg_left hint3 (show 0 ≤ 2 * A3 by positivity)
    have hm4 := mul_le_mul_of_nonneg_left hint4 (show 0 ≤ 2 * A4 by positivity)
    linarith only [h1, h2, h3, hm3, hm4]
  -- Combine major-arc + outer-arc bounds into `|P_til - r * P_0|`!
  have hP_diff : |P_til - r * P_0|
      ≤ (1 / (2 * Real.pi)) * (r * (2 * (120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5) * (25 / Si ^ 2)
            + 2 * (100 * t * μ_i ^ 2 * Si + 20000 * T5) * (2000 / (Si ^ 2 * Real.sqrt Si))))
        + (1 + r) * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by
    have hnorm := congr_arg (fun z : ℂ => ‖z‖) hdiff_C
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos two_pos Real.pi_pos)] at hnorm
    set I_maj := ∫ θ' in (-(δ_i / r))..(δ_i / r), (Φ_til (r * θ') - Φ_0 θ')
    set I_t1 := ∫ θ in (-Real.pi)..(-δ_i), Φ_til θ
    set I_t2 := ∫ θ in δ_i..Real.pi, Φ_til θ
    set I_01 := ∫ θ' in (-Real.pi)..(-(δ_i / r)), Φ_0 θ'
    set I_02 := ∫ θ' in (δ_i / r)..Real.pi, Φ_0 θ'
    have htri : ‖(r : ℂ) * I_maj + I_t1 + I_t2 - (r : ℂ) * (I_01 + I_02)‖
        ≤ r * ‖I_maj‖ + (‖I_t1‖ + ‖I_t2‖) + r * (‖I_01‖ + ‖I_02‖) := by
      have h1 := norm_sub_le ((r : ℂ) * I_maj + I_t1 + I_t2) ((r : ℂ) * (I_01 + I_02))
      have h2 := norm_add_le ((r : ℂ) * I_maj + I_t1) I_t2
      have h3 := norm_add_le ((r : ℂ) * I_maj) I_t1
      have h4 := norm_add_le I_01 I_02
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at h1 h3
      have hm4 := mul_le_mul_of_nonneg_left h4 hr_pos.le
      linarith only [h1, h2, h3, hm4]
    have hbd_in : r * ‖I_maj‖ + (‖I_t1‖ + ‖I_t2‖) + r * (‖I_01‖ + ‖I_02‖)
        ≤ r * (2 * (120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5) * (25 / Si ^ 2)
              + 2 * (100 * t * μ_i ^ 2 * Si + 20000 * T5) * (2000 / (Si ^ 2 * Real.sqrt Si)))
          + (1 + r) * (2 * Real.pi * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
              + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))) := by
      have hm1 := mul_le_mul_of_nonneg_left hmajor_int hr_pos.le
      have hm2 := mul_le_mul_of_nonneg_left houter_0 hr_pos.le
      linarith only [hm1, houter_til, hm2]
    have hmul := mul_le_mul_of_nonneg_left (le_trans htri hbd_in) (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    have hcancel : (1 / (2 * Real.pi)) * ((1 + r) * (2 * Real.pi * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))))
        = (1 + r) * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by
      field_simp [Real.pi_pos.ne']
    rw [hnorm]
    linarith only [hmul, hcancel]
  -- Compare with Stirling peak lower bound `1 / (3 * √Si) ≤ P_0`!
  have hP0_lo : 1 / (3 * Real.sqrt Si) ≤ P_0 := by
    have hst := (binomPMF_peak_lower_simple ha1 han).2
    rw [← hx_eq, ← hSi_eq_a] at hst
    exact hst
  have h1_le_3srP0 : 1 ≤ 3 * Real.sqrt Si * P_0 := by
    have := (div_le_iff₀ (show 0 < 3 * Real.sqrt Si by positivity)).mp hP0_lo
    linarith only [this]
  have hrP0_pos : 0 < r * P_0 := by
    have hP0_pos : 0 < P_0 := lt_of_lt_of_le (by positivity) hP0_lo
    exact mul_pos hr_pos hP0_pos
  have hSi_sr : 1 ≤ Real.sqrt Si := by
    have := Real.sqrt_le_sqrt hSi_ge1; rwa [Real.sqrt_one] at this
  have hinv_Si : 1 / Si ≤ 1 := by rw [div_le_iff₀ hSi_pos]; linarith only [hSi_ge1]
  have hinv_srSi : 1 / Real.sqrt Si ≤ 1 := by rw [div_le_iff₀ (Real.sqrt_pos.mpr hSi_pos)]; linarith only [hSi_sr]
  have h2pi_ge : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [Real.pi_gt_three]
  -- Show `|P_til - r * P_0| ≤ r * P_0 * (...)`!
  have hE_bound : |P_til - r * P_0|
      ≤ r * P_0 * (10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
          + 10 ^ 8 * Real.sqrt Si * (T5 + Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
              + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))) := by
    refine le_trans hP_diff ?_
    -- Multiply RHS of `hP_diff` by `1 ≤ 3 * √Si * P_0` (and `1 + r ≤ 3 * r` since `r ≥ 9/10`!).
    have h1r_le : 1 + r ≤ 3 * r := by linarith only [hr_lo]
    have hmaj_bd : (1 / (2 * Real.pi)) * (r * (2 * (120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5) * (25 / Si ^ 2)
            + 2 * (100 * t * μ_i ^ 2 * Si + 20000 * T5) * (2000 / (Si ^ 2 * Real.sqrt Si))))
        ≤ r * (1 / (3 * Real.sqrt Si))
            * (10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
                + 10 ^ 8 * Real.sqrt Si * T5) := by
      have hsr2 : Real.sqrt Si ^ 2 = Si := Real.sq_sqrt hSi_pos.le
      have hrew : (2 * (120000 * t * μ_i * (1 + Real.sqrt μ_i) * Si + 300000 * T5) * (25 / Si ^ 2)
              + 2 * (100 * t * μ_i ^ 2 * Si + 20000 * T5) * (2000 / (Si ^ 2 * Real.sqrt Si)))
          = (1 / Real.sqrt Si) * (6000000 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si)
              + 400000 * (t * μ_i ^ 2 / Si)
              + (15000000 * (1 / (Si * Real.sqrt Si)) + 80000000 * (1 / Si ^ 2)) * T5) := by
        have hsr_ne : Real.sqrt Si ≠ 0 := (Real.sqrt_pos.mpr hSi_pos).ne'
        field_simp [hSi_pos.ne', hsr_ne]
        ring_nf; rw [hsr2]; ring
      rw [hrew]
      have hT5_coeff : (15000000 * (1 / (Si * Real.sqrt Si)) + 80000000 * (1 / Si ^ 2)) * T5
          ≤ 95000000 * Real.sqrt Si * T5 := by
        have h1 : 1 / (Si * Real.sqrt Si) ≤ Real.sqrt Si := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 ≤ Si * Si := by nlinarith only [hSi_ge1]
          nlinarith only [this, hsr2, hSi_pos]
        have h2 : 1 / Si ^ 2 ≤ Real.sqrt Si := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 ≤ Si ^ 2 := by nlinarith only [hSi_ge1]
          nlinarith only [this, hSi_sr]
        have h3 := mul_le_mul_of_nonneg_right (by linarith only [h1, h2] :
            15000000 * (1 / (Si * Real.sqrt Si)) + 80000000 * (1 / Si ^ 2) ≤ 95000000 * Real.sqrt Si) hT5_nn
        linarith only [h3]
      have h2pi_r : (1 / (2 * Real.pi)) * (r * (1 / Real.sqrt Si)) ≤ r * (1 / (3 * Real.sqrt Si)) := by
        have h1 := mul_le_mul_of_nonneg_right h2pi_ge (show 0 ≤ r * (1 / Real.sqrt Si) by positivity)
        have hnn : 0 ≤ r * (1 / Real.sqrt Si) := by positivity
        linarith only [h1, hnn,
          show r * (1 / (3 * Real.sqrt Si)) = (1 / 3 : ℝ) * (r * (1 / Real.sqrt Si)) by ring]
      have hinner : 6000000 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si) + 400000 * (t * μ_i ^ 2 / Si)
            + (15000000 * (1 / (Si * Real.sqrt Si)) + 80000000 * (1 / Si ^ 2)) * T5
          ≤ 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
            + 10 ^ 8 * Real.sqrt Si * T5 := by
        have hnn1 : 0 ≤ t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si := by positivity
        have hnn2 : 0 ≤ t * μ_i ^ 2 / Si := by positivity
        have hnn3 : 0 ≤ Real.sqrt Si * T5 := by positivity
        linarith only [hT5_coeff, hnn1, hnn2, hnn3]
      have hm := mul_le_mul h2pi_r hinner (by positivity) (by positivity)
      linarith only [hm,
        show (1 / (2 * Real.pi)) * (r * ((1 / Real.sqrt Si) * (6000000 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si)
                + 400000 * (t * μ_i ^ 2 / Si) + (15000000 * (1 / (Si * Real.sqrt Si)) + 80000000 * (1 / Si ^ 2)) * T5)))
            = (1 / (2 * Real.pi)) * (r * (1 / Real.sqrt Si)) * (6000000 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si)
                + 400000 * (t * μ_i ^ 2 / Si) + (15000000 * (1 / (Si * Real.sqrt Si)) + 80000000 * (1 / Si ^ 2)) * T5) by ring]
    have hmaj_P0 : r * (1 / (3 * Real.sqrt Si))
          * (10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si) + 10 ^ 8 * Real.sqrt Si * T5)
        ≤ r * P_0 * (10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
            + 10 ^ 8 * Real.sqrt Si * T5) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP0_lo hr_pos.le) (by positivity)
    have hout_P0 : (1 + r) * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))
        ≤ r * P_0 * (10 ^ 8 * Real.sqrt Si * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))) := by
      have h1 : 1 + r ≤ r * P_0 * (10 ^ 8 * Real.sqrt Si) := by
        have ha : 3 * r ≤ 3 * r * (3 * Real.sqrt Si * P_0) := by
          have := mul_le_mul_of_nonneg_left h1_le_3srP0 (show 0 ≤ 3 * r by positivity); linarith only [this]
        have hnn : 0 ≤ r * P_0 * Real.sqrt Si := by positivity
        linarith only [h1r_le, ha, hnn,
          show 3 * r * (3 * Real.sqrt Si * P_0) = 9 * (r * P_0 * Real.sqrt Si) by ring,
          show r * P_0 * (10 ^ 8 * Real.sqrt Si) = 10 ^ 8 * (r * P_0 * Real.sqrt Si) by ring]
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity :
          0 ≤ Real.exp (-(1 / 800000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))
      linarith only [hm]
    linarith only [hmaj_bd, hmaj_P0, hout_P0]
  have hhi := (abs_le.mp hE_bound).2
  linarith only [hhi]

end ChiGnpE2E
