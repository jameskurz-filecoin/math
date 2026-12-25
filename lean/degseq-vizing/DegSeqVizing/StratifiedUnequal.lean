module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Unequal-Block Stratified-Sample Concavity (`DegSeqVizing.StratifiedUnequal`, Lemma 7-H)

Formalizes the **crown jewel of Paper 12 — Lemma 7-H (Stratified-sample inequality for
unequal blocks)** — end-to-end in Lean 4.37.0 over `Real.log` and `Finset`:

For ANY finite family of blocks `v ∈ V` with arbitrary unequal sizes `d_v : ℕ`, arbitrary
stratum counts `c_{vj} : ℕ` (`∑_j c_{vj} = d_v`, `∑_v c_{vj} = s_j`, `M_U = ∑_v d_v`),
hit fractions `f_j ∈ [0, 1/2]` (`∑_j s_j f_j = M_U f`), per-block miss probabilities
`z_v = (1 - f*)^{d_v} ∈ [0, 1)`, odds `ω_v = z_v / (1 - z_v) ≤ ω_max`, global weighted
mean `ω̄ = (∑_v d_v ω_v) / M_U` with `f* = f / (1 + ω̄)`, stratum `ω`-averages
`ω̃_j = (∑_v c_{vj} ω_v) / s_j`, and optimal stratum tilts `g_j = f_j / (1 + ω̃_j)`:

1. **Block-by-Block Concavity (`lemma7H_block_concavity`):**
   Eliminates all per-vertex compositions `c_{vj}` identically except through `ω̃_j`:
   `∑_v ln(1 - ∏_j (1 - g_j)^{c_{vj}}) ≤ ∑_v ln(1 - z_v) - ∑_j s_j ω̃_j ln((1 - g_j)/(1 - f*))`.
2. **Exact Stratum Minimizer Identity (`lemma7H_minimizer_eq`):**
   At `g = f / (1 + ω)`,
   `-ω ln((1 - g)/(1 - f*)) + KL(f ‖ g) = h(f, ω)` where
   `h(f, ω) = (1 + ω) ln(1 + ω) + (1 - f) ln(1 - f) - (1 + ω - f) ln(1 + ω - f) + ω ln(1 - f*)`,
   and at `(f, ω̄)` with `f* = f / (1 + ω̄)`, `h(f, ω̄) = KL(f ‖ f*)`.
3. **Exact Bivariate Hessian Bounds (`lemma7H_hessian_bounds`):**
   For all `f ∈ [0, 1/2]` and `0 ≤ ω ≤ ω_max`:
   - `h_ff = ω / ((1 - f)(1 + ω - f)) ≤ 4 ω_max`;
   - `h_fω = 1 / (1 + ω - f) ∈ (0, 2]`;
   - `h_ωω = -f / ((1 + ω)(1 + ω - f)) ≤ 0`.
4. **Global Exponent Inequality (`lemma7H_exponent_bound`):**
   `∑_j s_j (h(f_j, ω̃_j) - h(f, ω̄)) ≤ 2 ω_max ∑_j s_j (f_j - f)² + 2 ∑_j s_j |f_j - f| · |ω̃_j - ω̄|`.
5. **Complete Unequal-Block Stratified-Sample Inequality (`lemma7H_full_unequal_block`):**
   `∑_v ln(1 - ∏_j (1 - g_j)^{c_{vj}}) + ∑_j s_j KL(f_j ‖ g_j)
     ≤ ∑_v ln(1 - z_v) + M_U KL(f ‖ f*)
       + 2 ω_max ∑_j s_j (f_j - f)² + 2 ∑_j s_j |f_j - f| · |ω̃_j - ω̄|`.
-/

@[expose] public section

namespace DegSeqVizing

open Finset

section StratifiedUnequal

/-- Binary Kullback–Leibler divergence
`KL(x ‖ y) = x ln(x / y) + (1 - x) ln((1 - x) / (1 - y))`. -/
noncomputable def klDiv (x y : ℝ) : ℝ :=
  x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y))

/-- Optimized per-stratum exponent function of `Lemma 7-H`:
`h(f, ω) = (1 + ω) ln(1 + ω) + (1 - f) ln(1 - f) - (1 + ω - f) ln(1 + ω - f) + ω ln(1 - f*)`. -/
noncomputable def h7H (fStar f ω : ℝ) : ℝ :=
  (1 + ω) * Real.log (1 + ω) + (1 - f) * Real.log (1 - f) -
    (1 + ω - f) * Real.log (1 + ω - f) + ω * Real.log (1 - fStar)

/-- Global tangent-line concavity for `η ↦ ln(1 - z e^η)` at `η = 0`:
for `z ∈ [0, 1)` and `z e^η < 1`, `ln(1 - z e^η) ≤ ln(1 - z) - (z / (1 - z)) η`. -/
theorem log_one_sub_mul_exp_le {z η : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) (hze : z * Real.exp η < 1) :
    Real.log (1 - z * Real.exp η) ≤ Real.log (1 - z) - (z / (1 - z)) * η := by
  have h1mz : 0 < 1 - z := by linarith
  have h1mze : 0 < 1 - z * Real.exp η := by linarith
  have hexp_ge : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hlin_le : (1 - z * Real.exp η) / (1 - z) ≤ 1 - (z / (1 - z)) * η := by
    rw [div_le_iff₀ h1mz]
    have hmul : z * (1 + η) ≤ z * Real.exp η := mul_le_mul_of_nonneg_left hexp_ge hz0
    have hcalc : (1 - z / (1 - z) * η) * (1 - z) = 1 - z * (1 + η) := by
      field_simp [ne_of_gt h1mz]
      ring
    linarith
  have hlog_div :
      Real.log (1 - z * Real.exp η) - Real.log (1 - z) =
        Real.log ((1 - z * Real.exp η) / (1 - z)) :=
    (Real.log_div (ne_of_gt h1mze) (ne_of_gt h1mz)).symm
  have hlog_le : Real.log ((1 - z * Real.exp η) / (1 - z)) ≤
      (1 - z * Real.exp η) / (1 - z) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1mze h1mz)
  linarith

/-- **Step 1 of `Lemma 7-H` (Unequal-Block Concavity Eliminating `c_{vj}`):**
For arbitrary unequal block sizes `d_v` and stratum counts `c_{vj}` (`∑_j c_{vj} = d_v`),
summing the block-wise tangent line eliminates `c_{vj}` identically except through `s_j ω̃_j`:
`∑_v ln(1 - ∏_j (1 - g_j)^{c_{vj}}) ≤ ∑_v ln(1 - z_v) - ∑_j (s_j ω̃_j) ln((1 - g_j)/(1 - f*))`. -/
theorem lemma7H_block_concavity {β ι : Type*} (V : Finset β) (J : Finset ι)
    (d : β → ℕ) (c : β → ι → ℕ) (s g ωtilde : ι → ℝ) (fStar : ℝ)
    (hd : ∀ v ∈ V, ∑ j ∈ J, c v j = d v)
    (hfStar0 : 0 ≤ fStar) (hfStar1 : fStar < 1)
    (hg1 : ∀ j ∈ J, g j < 1)
    (hblock : ∀ v ∈ V, ∏ j ∈ J, (1 - g j) ^ (c v j) < 1)
    (hωtilde : ∀ j ∈ J,
      s j * ωtilde j =
        ∑ v ∈ V, (c v j : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v)))) :
    ∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) ≤
      (∑ v ∈ V, Real.log (1 - (1 - fStar) ^ (d v))) -
        ∑ j ∈ J, (s j * ωtilde j) * Real.log ((1 - g j) / (1 - fStar)) := by
  have h1mf : 0 < 1 - fStar := by linarith
  -- Per-block tangent-line inequality
  have hpt : ∀ v ∈ V,
      Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) ≤
        Real.log (1 - (1 - fStar) ^ (d v)) -
          ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))) *
            ∑ j ∈ J, (c v j : ℝ) * Real.log ((1 - g j) / (1 - fStar)) := by
    intro v hv
    set zv : ℝ := (1 - fStar) ^ (d v)
    set ηv : ℝ := ∑ j ∈ J, (c v j : ℝ) * Real.log ((1 - g j) / (1 - fStar))
    have hzv0 : 0 ≤ zv := pow_nonneg h1mf.le _
    -- Note: `zv < 1` follows if `d v ≥ 1` and `fStar > 0`, OR from `hblock`!
    -- Wait: if `zv = 1` (which happens only if `d v = 0` or `fStar = 0`), then `hblock` says
    -- `∏ (1 - g j)^{c v j} < 1`, so `d v ≥ 1` (since `∏ 1 = 1 < 1` is absurd!).
    -- Wait: what if `fStar = 0` and `d v ≥ 1`? Then `zv = 1`, which gives `1 - zv = 0`!
    -- Let's check: if `zv = 1`, then `Real.log (1 - zv) = Real.log 0 = 0`, and `zv / (1 - zv) = 0`,
    -- while `Real.log (1 - prod) ≤ 0` since `0 < 1 - prod ≤ 1`!
    by_cases hzv1 : zv < 1
    · have hprod_eq : ∏ j ∈ J, (1 - g j) ^ (c v j) = zv * Real.exp ηv := by
        have h1 : Real.exp ηv = ∏ j ∈ J, ((1 - g j) / (1 - fStar)) ^ (c v j) := by
          dsimp only [ηv]
          rw [Real.exp_sum]
          apply Finset.prod_congr rfl
          intro j hj
          have hpos : 0 < (1 - g j) / (1 - fStar) := div_pos (by linarith [hg1 j hj]) h1mf
          rw [Real.exp_natCast_mul, Real.exp_log hpos]
        have h2 : zv = ∏ j ∈ J, (1 - fStar) ^ (c v j) := by
          dsimp only [zv]
          rw [← hd v hv, Finset.prod_pow_eq_pow_sum]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt h1mf)]
      rw [hprod_eq]
      exact log_one_sub_mul_exp_le hzv0 hzv1 (hprod_eq ▸ hblock v hv)
    · have hzv_le1 : zv ≤ 1 := pow_le_one₀ h1mf.le (by linarith)
      have hzv_eq1 : zv = 1 := le_antisymm hzv_le1 (not_lt.mp hzv1)
      rw [hzv_eq1, sub_self, Real.log_zero, div_zero, zero_mul, sub_zero]
      apply Real.log_nonpos
      · linarith [hblock v hv]
      · have hprod_nn : 0 ≤ ∏ j ∈ J, (1 - g j) ^ (c v j) :=
          Finset.prod_nonneg (fun j hj => pow_nonneg (by linarith [hg1 j hj]) _)
        linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib] at hsum
  have hswap :
      ∑ v ∈ V, ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))) *
          ∑ j ∈ J, (c v j : ℝ) * Real.log ((1 - g j) / (1 - fStar)) =
        ∑ j ∈ J, (s j * ωtilde j) * Real.log ((1 - g j) / (1 - fStar)) := by
    calc ∑ v ∈ V, ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))) *
            ∑ j ∈ J, (c v j : ℝ) * Real.log ((1 - g j) / (1 - fStar))
        = ∑ v ∈ V, ∑ j ∈ J,
            ((c v j : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v)))) *
              Real.log ((1 - g j) / (1 - fStar)) := by
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ j ∈ J, ∑ v ∈ V,
            ((c v j : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v)))) *
              Real.log ((1 - g j) / (1 - fStar)) := Finset.sum_comm
      _ = ∑ j ∈ J, (s j * ωtilde j) * Real.log ((1 - g j) / (1 - fStar)) := by
          apply Finset.sum_congr rfl; intro j hj
          rw [← Finset.sum_mul, hωtilde j hj]
  linarith

/-- **Step 2 of `Lemma 7-H` (Exact Stratum Minimizer Identity):**
At `g = f / (1 + ω)` (for `f ∈ [0, 1/2]`, `ω ≥ 0`, `f* ∈ [0, 1)`),
`-ω ln((1 - g)/(1 - f*)) + KL(f ‖ g) = h(f, ω)` identically!
And at `(f, ω̄)` with `f* = f / (1 + ω̄)`, `h(f, ω̄) = KL(f ‖ f*)`. -/
theorem lemma7H_minimizer_eq {fStar f ω : ℝ}
    (hfStar1 : fStar < 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hω0 : 0 ≤ ω) :
    let g : ℝ := f / (1 + ω)
    (-ω) * Real.log ((1 - g) / (1 - fStar)) + klDiv f g = h7H fStar f ω := by
  intro g
  have h1ω : 0 < 1 + ω := by linarith
  have h1f : 0 < 1 - f := by linarith
  have h1ωf : 0 < 1 + ω - f := by linarith
  have h1fS : 0 < 1 - fStar := by linarith
  have h1mg : 1 - g = (1 + ω - f) / (1 + ω) := by
    dsimp only [g]; field_simp [ne_of_gt h1ω]
  have h1mg_pos : 0 < 1 - g := by rw [h1mg]; exact div_pos h1ωf h1ω
  have hlog1 : Real.log ((1 - g) / (1 - fStar)) =
      Real.log (1 + ω - f) - Real.log (1 + ω) - Real.log (1 - fStar) := by
    rw [Real.log_div (ne_of_gt h1mg_pos) (ne_of_gt h1fS), h1mg,
        Real.log_div (ne_of_gt h1ωf) (ne_of_gt h1ω)]
  have hlog2 : Real.log ((1 - f) / (1 - g)) =
      Real.log (1 - f) - Real.log (1 + ω - f) + Real.log (1 + ω) := by
    rw [Real.log_div (ne_of_gt h1f) (ne_of_gt h1mg_pos), h1mg,
        Real.log_div (ne_of_gt h1ωf) (ne_of_gt h1ω)]
    ring
  have hflog : f * Real.log (f / g) = f * Real.log (1 + ω) := by
    by_cases hf : f = 0
    · subst hf; simp
    · have hdiv : f / g = 1 + ω := by dsimp only [g]; field_simp [hf, ne_of_gt h1ω]
      rw [hdiv]
  unfold klDiv h7H
  rw [hlog1, hlog2, hflog]
  ring

/-- Corollary: at `(f, ω̄)` with `f* = f / (1 + ω̄)`, `h(f, ω̄) = KL(f ‖ f*)`. -/
theorem lemma7H_center_eq_klDiv {f ωbar : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hω0 : 0 ≤ ωbar) :
    let fStar : ℝ := f / (1 + ωbar)
    h7H fStar f ωbar = klDiv f fStar := by
  intro fStar
  have h1ω : 0 < 1 + ωbar := by linarith
  have hfS1 : fStar < 1 := by
    dsimp only [fStar]; rw [div_lt_one h1ω]; linarith
  have h := lemma7H_minimizer_eq hfS1 hf0 hf1 hω0
  dsimp only [fStar] at h ⊢
  rw [div_self (by
    have : 0 < 1 - f / (1 + ωbar) := by linarith
    exact ne_of_gt this), Real.log_one, mul_zero, zero_add] at h
  exact h.symm

/-- **Step 3a of `Lemma 7-H` (Exact Hessian Bounds for `h(f, ω)`):**
On `[0, 1/2] × [0, ω_max]`:
- `0 ≤ h_ff = ω / ((1 - f)(1 + ω - f)) ≤ 4 ω_max`;
- `0 < h_fω = 1 / (1 + ω - f) ≤ 2`;
- `h_ωω = -f / ((1 + ω)(1 + ω - f)) ≤ 0`. -/
theorem lemma7H_hessian_bounds {f ω ωmax : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hω0 : 0 ≤ ω) (hωmax : ω ≤ ωmax) :
    let h_ff : ℝ := ω / ((1 - f) * (1 + ω - f))
    let h_fω : ℝ := 1 / (1 + ω - f)
    let h_ωω : ℝ := -f / ((1 + ω) * (1 + ω - f))
    (0 ≤ h_ff ∧ h_ff ≤ 4 * ωmax) ∧
    (0 < h_fω ∧ h_fω ≤ 2) ∧
    (h_ωω ≤ 0) := by
  intro h_ff h_fω h_ωω
  have h1f : (1 / 2 : ℝ) ≤ 1 - f := by linarith
  have h1ωf : (1 / 2 : ℝ) ≤ 1 + ω - f := by linarith
  have h1ω : (1 : ℝ) ≤ 1 + ω := by linarith
  have hprod_ge : (1 / 4 : ℝ) ≤ (1 - f) * (1 + ω - f) := by nlinarith
  have hff_nn : 0 ≤ h_ff := div_nonneg hω0 (by linarith)
  have hff_le : h_ff ≤ 4 * ωmax := by
    dsimp only [h_ff]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hfω_pos : 0 < h_fω := div_pos one_pos (by linarith)
  have hfω_le : h_fω ≤ 2 := by
    dsimp only [h_fω]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hωω_le : h_ωω ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  exact ⟨⟨hff_nn, hff_le⟩, ⟨hfω_pos, hfω_le⟩, hωω_le⟩

/-- Pointwise bivariate Taylor bound for `h7H` on `[0, 1/2] × [0, ω_max]` via 1D calculus
along the segment `t ↦ (f₀ + t (f₁ - f₀), ω₀ + t (ω₁ - ω₀))`. -/
lemma h7H_pointwise_taylor_le {fStar f₀ f₁ ω₀ ω₁ ωmax : ℝ}
    (hf0 : 0 ≤ f₀) (hf0' : f₀ ≤ 1 / 2)
    (hf1 : 0 ≤ f₁) (hf1' : f₁ ≤ 1 / 2)
    (hω0 : 0 ≤ ω₀) (hω0' : ω₀ ≤ ωmax)
    (hω1 : 0 ≤ ω₁) (hω1' : ω₁ ≤ ωmax) :
    let hf_grad : ℝ := Real.log (1 + ω₀ - f₀) - Real.log (1 - f₀)
    let hω_grad : ℝ := Real.log (1 + ω₀) - Real.log (1 + ω₀ - f₀) + Real.log (1 - fStar)
    h7H fStar f₁ ω₁ - h7H fStar f₀ ω₀ - hf_grad * (f₁ - f₀) - hω_grad * (ω₁ - ω₀) ≤
      2 * ωmax * (f₁ - f₀) ^ 2 + 2 * |f₁ - f₀| * |ω₁ - ω₀| := by
  intro hf_grad hω_grad
  set Δf : ℝ := f₁ - f₀
  set Δω : ℝ := ω₁ - ω₀
  set C : ℝ := 2 * ωmax * Δf ^ 2 + 2 * |Δf| * |Δω|
  let ft : ℝ → ℝ := fun t => f₀ + t * Δf
  let ωt : ℝ → ℝ := fun t => ω₀ + t * Δω
  let φ : ℝ → ℝ := fun t => h7H fStar (ft t) (ωt t)
  let φ' : ℝ → ℝ := fun t =>
    (Real.log (1 + ωt t - ft t) - Real.log (1 - ft t)) * Δf +
    (Real.log (1 + ωt t) - Real.log (1 + ωt t - ft t) + Real.log (1 - fStar)) * Δω
  let φ'' : ℝ → ℝ := fun t =>
    (ωt t / ((1 - ft t) * (1 + ωt t - ft t))) * Δf ^ 2 +
    2 * (1 / (1 + ωt t - ft t)) * Δf * Δω +
    (-ft t / ((1 + ωt t) * (1 + ωt t - ft t))) * Δω ^ 2
  -- Segment stays in `[0, 1/2] × [0, ωmax]`
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ft t ∧ ft t ≤ 1 / 2 ∧ 0 ≤ ωt t ∧ ωt t ≤ ωmax := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hft : ft t = (1 - t) * f₀ + t * f₁ := by dsimp only [ft, Δf]; ring
    have hωt : ωt t = (1 - t) * ω₀ + t * ω₁ := by dsimp only [ωt, Δω]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hft]; nlinarith
    · rw [hft]; nlinarith
    · rw [hωt]; nlinarith
    · rw [hωt]; nlinarith
  -- Helper: derivative of `x ↦ u(x) * log(u(x))` is `(log(u(x)) + 1) * u'(x)`
  have h_ulog : ∀ {u : ℝ → ℝ} {u' t : ℝ}, HasDerivAt u u' t → 0 < u t →
      HasDerivAt (fun x => u x * Real.log (u x)) ((Real.log (u t) + 1) * u') t := by
    intro u u' t hu hpos
    have hlog := hu.log (ne_of_gt hpos)
    have hmul := hu.fun_mul hlog
    convert hmul using 1
    field_simp [ne_of_gt hpos]
  -- First derivative of `φ` on `[0, 1]`
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    rcases hseg t ht with ⟨hft0, hft1, hωt0, _⟩
    have h1ω : 0 < 1 + ωt t := by linarith
    have h1f : 0 < 1 - ft t := by linarith
    have h1ωf : 0 < 1 + ωt t - ft t := by linarith
    have hd_ft : HasDerivAt ft Δf t := by
      simpa only [zero_add, one_mul] using (hasDerivAt_const t f₀).fun_add ((hasDerivAt_id' t).mul_const Δf)
    have hd_ωt : HasDerivAt ωt Δω t := by
      simpa only [zero_add, one_mul] using (hasDerivAt_const t ω₀).fun_add ((hasDerivAt_id' t).mul_const Δω)
    have hd_1ω : HasDerivAt (fun x => 1 + ωt x) Δω t := by
      simpa only [zero_add] using (hasDerivAt_const t (1 : ℝ)).fun_add hd_ωt
    have hd_1f : HasDerivAt (fun x => 1 - ft x) (-Δf) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub hd_ft
    have hd_1ωf : HasDerivAt (fun x => 1 + ωt x - ft x) (Δω - Δf) t :=
      hd_1ω.fun_sub hd_ft
    have h1 := h_ulog hd_1ω h1ω
    have h2 := h_ulog hd_1f h1f
    have h3 := h_ulog hd_1ωf h1ωf
    have h4 : HasDerivAt (fun x => ωt x * Real.log (1 - fStar)) (Δω * Real.log (1 - fStar)) t :=
      hd_ωt.mul_const _
    have hall := ((h1.fun_add h2).fun_sub h3).fun_add h4
    change HasDerivAt (fun x =>
      (1 + ωt x) * Real.log (1 + ωt x) + (1 - ft x) * Real.log (1 - ft x) -
        (1 + ωt x - ft x) * Real.log (1 + ωt x - ft x) + ωt x * Real.log (1 - fStar)) (φ' t) t
    convert hall using 1
    dsimp only [φ']; ring
  -- Second derivative of `φ` on `[0, 1]`
  have hφ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := by
    intro t ht
    rcases hseg t ht with ⟨hft0, hft1, hωt0, _⟩
    have h1ω : 0 < 1 + ωt t := by linarith
    have h1f : 0 < 1 - ft t := by linarith
    have h1ωf : 0 < 1 + ωt t - ft t := by linarith
    have hd_ft : HasDerivAt ft Δf t := by
      simpa only [zero_add, one_mul] using (hasDerivAt_const t f₀).fun_add ((hasDerivAt_id' t).mul_const Δf)
    have hd_ωt : HasDerivAt ωt Δω t := by
      simpa only [zero_add, one_mul] using (hasDerivAt_const t ω₀).fun_add ((hasDerivAt_id' t).mul_const Δω)
    have hd_1ω : HasDerivAt (fun x => 1 + ωt x) Δω t := by
      simpa only [zero_add] using (hasDerivAt_const t (1 : ℝ)).fun_add hd_ωt
    have hd_1f : HasDerivAt (fun x => 1 - ft x) (-Δf) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub hd_ft
    have hd_1ωf : HasDerivAt (fun x => 1 + ωt x - ft x) (Δω - Δf) t :=
      hd_1ω.fun_sub hd_ft
    have hl1 := hd_1ω.log (ne_of_gt h1ω)
    have hl2 := hd_1f.log (ne_of_gt h1f)
    have hl3 := hd_1ωf.log (ne_of_gt h1ωf)
    have hp1 := (hl3.fun_sub hl2).mul_const Δf
    have hp2 := ((hl1.fun_sub hl3).fun_add (hasDerivAt_const t (Real.log (1 - fStar)))).mul_const Δω
    have hall := hp1.fun_add hp2
    convert hall using 1
    dsimp only [φ'']
    field_simp [ne_of_gt h1ω, ne_of_gt h1f, ne_of_gt h1ωf]
    ring
  -- Uniform second-derivative upper bound `φ''(t) ≤ 2 C` on `[0, 1]`
  have hφ''_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ'' t ≤ 2 * C := by
    intro t ht
    rcases hseg t ht with ⟨hft0, hft1, hωt0, hωt1⟩
    have hh := lemma7H_hessian_bounds hft0 hft1 hωt0 hωt1
    dsimp only [φ'', C]
    have hterm1 : (ωt t / ((1 - ft t) * (1 + ωt t - ft t))) * Δf ^ 2 ≤ 4 * ωmax * Δf ^ 2 :=
      mul_le_mul_of_nonneg_right hh.1.2 (sq_nonneg Δf)
    have hterm2 : 2 * (1 / (1 + ωt t - ft t)) * Δf * Δω ≤ 4 * |Δf| * |Δω| := by
      have habs : Δf * Δω ≤ |Δf| * |Δω| := by
        calc Δf * Δω ≤ |Δf * Δω| := le_abs_self _
          _ = |Δf| * |Δω| := abs_mul Δf Δω
      have hpos : 0 ≤ 2 * (1 / (1 + ωt t - ft t)) := by linarith [hh.2.1.1]
      calc 2 * (1 / (1 + ωt t - ft t)) * Δf * Δω
          = (2 * (1 / (1 + ωt t - ft t))) * (Δf * Δω) := by ring
        _ ≤ (2 * (1 / (1 + ωt t - ft t))) * (|Δf| * |Δω|) := mul_le_mul_of_nonneg_left habs hpos
        _ ≤ (2 * 2) * (|Δf| * |Δω|) :=
            mul_le_mul_of_nonneg_right (by linarith [hh.2.1.2]) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = 4 * |Δf| * |Δω| := by ring
    have hterm3 : (-ft t / ((1 + ωt t) * (1 + ωt t - ft t))) * Δω ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hh.2.2 (sq_nonneg Δω)
    linarith
  -- Apply monotonicity twice to `ψ(t) = C t^2 - φ(t) + φ(0) + φ'(0) t`
  let ψ : ℝ → ℝ := fun t => C * t ^ 2 - φ t + φ 0 + φ' 0 * t
  let ψ' : ℝ → ℝ := fun t => 2 * C * t - φ' t + φ' 0
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hq : HasDerivAt (fun x : ℝ => C * x ^ 2) (2 * C * t) t := by
      have h1 := ((hasDerivAt_id' t).fun_pow 2).const_mul C
      convert h1 using 1; ring
    have hl : HasDerivAt (fun x : ℝ => φ' 0 * x) (φ' 0) t := by
      simpa using (hasDerivAt_id' t).const_mul (φ' 0)
    have hcomb := ((hq.fun_sub (hφ_deriv t ht)).fun_add (hasDerivAt_const t (φ 0))).fun_add hl
    convert hcomb using 1
    dsimp only [ψ']; ring
  have hψ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (2 * C - φ'' t) t := by
    intro t ht
    have hl : HasDerivAt (fun x : ℝ => 2 * C * x) (2 * C) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * C)
    have hcomb := (hl.fun_sub (hφ'_deriv t ht)).fun_add (hasDerivAt_const t (φ' 0))
    convert hcomb using 1; ring
  have hψ'_mono : MonotoneOn ψ' (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    · intro t ht; exact (hψ'_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hψ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hψ'_deriv t ht').deriv]
      linarith [hφ''_le t ht']
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    · intro t ht; exact (hψ_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hψ_deriv t ht').deriv]
      have h0 : ψ' 0 = 0 := by simp [ψ']
      have hge := hψ'_mono ⟨le_rfl, zero_le_one⟩ ht' ht'.1
      linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : 0 ≤ ψ 1 := by
    have := hψ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    linarith
  have hφ0_eq : φ 0 = h7H fStar f₀ ω₀ := by simp [φ, ft, ωt]
  have hφ1_eq : φ 1 = h7H fStar f₁ ω₁ := by simp [φ, ft, ωt, Δf, Δω]
  have hφ'0_eq : φ' 0 = hf_grad * (f₁ - f₀) + hω_grad * (ω₁ - ω₀) := by
    simp [φ', ft, ωt, hf_grad, hω_grad, Δf, Δω]
  dsimp only [ψ] at hψ1
  rw [hφ0_eq, hφ1_eq, hφ'0_eq] at hψ1
  linarith

/-- **Step 4 of `Lemma 7-H` (Global Exponent Inequality):**
For any stratum weights `s_j ≥ 0`, hit fractions `f_j ∈ [0, 1/2]` with weighted mean `f`,
and stratum `ω`-averages `ω̃_j ∈ [0, ω_max]` with weighted mean `ω̄`,
`∑_j s_j (h(f_j, ω̃_j) - h(f, ω̄))
  ≤ 2 ω_max ∑_j s_j (f_j - f)² + 2 ∑_j s_j |f_j - f| · |ω̃_j - ω̄|`. -/
theorem lemma7H_exponent_bound {ι : Type*} (J : Finset ι)
    (s f_j ωtilde : ι → ℝ) (fStar f ωbar ωmax : ℝ)
    (hs : ∀ j ∈ J, 0 ≤ s j)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hωj : ∀ j ∈ J, 0 ≤ ωtilde j ∧ ωtilde j ≤ ωmax)
    (hω0 : 0 ≤ ωbar) (hωmax : ωbar ≤ ωmax)
    (hmean_f : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hmean_ω : ∑ j ∈ J, s j * ωtilde j = (∑ j ∈ J, s j) * ωbar) :
    ∑ j ∈ J, s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar) ≤
      2 * ωmax * (∑ j ∈ J, s j * (f_j j - f) ^ 2) +
        2 * (∑ j ∈ J, s j * |f_j j - f| * |ωtilde j - ωbar|) := by
  set hf_grad : ℝ := Real.log (1 + ωbar - f) - Real.log (1 - f)
  set hω_grad : ℝ := Real.log (1 + ωbar) - Real.log (1 + ωbar - f) + Real.log (1 - fStar)
  have hsum_df : ∑ j ∈ J, s j * (f_j j - f) = 0 := by
    have : ∑ j ∈ J, s j * (f_j j - f) = (∑ j ∈ J, s j * f_j j) - (∑ j ∈ J, s j) * f := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith
  have hsum_dω : ∑ j ∈ J, s j * (ωtilde j - ωbar) = 0 := by
    have : ∑ j ∈ J, s j * (ωtilde j - ωbar) = (∑ j ∈ J, s j * ωtilde j) - (∑ j ∈ J, s j) * ωbar := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith
  have hpt : ∀ j ∈ J,
      s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar -
        hf_grad * (f_j j - f) - hω_grad * (ωtilde j - ωbar)) ≤
      s j * (2 * ωmax * (f_j j - f) ^ 2 + 2 * |f_j j - f| * |ωtilde j - ωbar|) := by
    intro j hj
    exact mul_le_mul_of_nonneg_left
      (h7H_pointwise_taylor_le hf0 hf1 (hfj j hj).1 (hfj j hj).2 hω0 hωmax (hωj j hj).1 (hωj j hj).2)
      (hs j hj)
  have hsum := Finset.sum_le_sum hpt
  have hlhs :
      ∑ j ∈ J, s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar -
        hf_grad * (f_j j - f) - hω_grad * (ωtilde j - ωbar)) =
      ∑ j ∈ J, s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar) := by
    have h1 :
        ∑ j ∈ J, s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar -
          hf_grad * (f_j j - f) - hω_grad * (ωtilde j - ωbar)) =
        (∑ j ∈ J, s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar)) -
          hf_grad * (∑ j ∈ J, s j * (f_j j - f)) -
          hω_grad * (∑ j ∈ J, s j * (ωtilde j - ωbar)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, hsum_df, hsum_dω]
    ring
  have hrhs :
      ∑ j ∈ J, s j * (2 * ωmax * (f_j j - f) ^ 2 + 2 * |f_j j - f| * |ωtilde j - ωbar|) =
      2 * ωmax * (∑ j ∈ J, s j * (f_j j - f) ^ 2) +
        2 * (∑ j ∈ J, s j * |f_j j - f| * |ωtilde j - ωbar|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  linarith

/-- **CROWN JEWEL OF PAPER 12 (`Lemma 7-H`, Complete Unequal-Block Stratified-Sample Inequality):**
For ANY unequal block sizes `d_v : ℕ`, arbitrary stratum counts `c_{vj}` (`∑_j c_{vj} = d_v`,
`∑_v c_{vj} = s_j`), hit fractions `f_j ∈ [0, 1/2]` with weighted mean `f`,
`f* = f / (1 + ω̄)`, `z_v = (1 - f*)^{d_v}`, `ω_v = z_v / (1 - z_v) ≤ ω_max`,
stratum `ω`-averages `ω̃_j` (`s_j ω̃_j = ∑_v c_{vj} ω_v`), and optimal tilts `g_j = f_j / (1 + ω̃_j)`:
`∑_v ln(1 - ∏_j (1 - g_j)^{c_{vj}}) + ∑_j s_j KL(f_j ‖ g_j)
  ≤ ∑_v ln(1 - z_v) + M_U KL(f ‖ f*)
    + 2 ω_max ∑_j s_j (f_j - f)² + 2 ∑_j s_j |f_j - f| · |ω̃_j - ω̄|`. -/
theorem lemma7H_full_unequal_block {β ι : Type*} (V : Finset β) (J : Finset ι)
    (d : β → ℕ) (c : β → ι → ℕ) (s f_j ωtilde : ι → ℝ) (f ωbar ωmax : ℝ)
    (hs : ∀ j ∈ J, s j = ∑ v ∈ V, (c v j : ℝ))
    (hd : ∀ v ∈ V, ∑ j ∈ J, c v j = d v)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hωbar0 : 0 ≤ ωbar) (hωbar_le : ωbar ≤ ωmax)
    (hωj : ∀ j ∈ J, 0 ≤ ωtilde j ∧ ωtilde j ≤ ωmax)
    (hmean_f : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hωtilde : ∀ j ∈ J,
      let fStar : ℝ := f / (1 + ωbar)
      s j * ωtilde j =
        ∑ v ∈ V, (c v j : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))))
    (hωbar_eq :
      let fStar : ℝ := f / (1 + ωbar)
      (∑ j ∈ J, s j) * ωbar =
        ∑ v ∈ V, (d v : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))))
    (hblock : ∀ v ∈ V, ∏ j ∈ J, (1 - f_j j / (1 + ωtilde j)) ^ (c v j) < 1) :
    let fStar : ℝ := f / (1 + ωbar)
    let g : ι → ℝ := fun j => f_j j / (1 + ωtilde j)
    let MU : ℝ := ∑ v ∈ V, (d v : ℝ)
    (∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j))) +
      ∑ j ∈ J, s j * klDiv (f_j j) (g j) ≤
      (∑ v ∈ V, Real.log (1 - (1 - fStar) ^ (d v))) + MU * klDiv f fStar +
        2 * ωmax * (∑ j ∈ J, s j * (f_j j - f) ^ 2) +
        2 * (∑ j ∈ J, s j * |f_j j - f| * |ωtilde j - ωbar|) := by
  intro fStar g MU
  have h1ωbar : 0 < 1 + ωbar := by linarith
  have hfStar0 : 0 ≤ fStar := div_nonneg hf0 h1ωbar.le
  have hfStar1 : fStar < 1 := by dsimp only [fStar]; rw [div_lt_one h1ωbar]; linarith
  have hs_nn : ∀ j ∈ J, 0 ≤ s j := by
    intro j hj; rw [hs j hj]; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hg1 : ∀ j ∈ J, g j < 1 := by
    intro j hj
    dsimp only [g]
    have hpos : 0 < 1 + ωtilde j := by linarith [(hωj j hj).1]
    rw [div_lt_one hpos]
    linarith [(hfj j hj).2, (hωj j hj).1]
  have hMU_eq : MU = ∑ j ∈ J, s j := by
    dsimp only [MU]
    calc ∑ v ∈ V, (d v : ℝ)
        = ∑ v ∈ V, ∑ j ∈ J, (c v j : ℝ) := by
          apply Finset.sum_congr rfl; intro v hv; rw [← hd v hv]; push_cast; rfl
      _ = ∑ j ∈ J, ∑ v ∈ V, (c v j : ℝ) := Finset.sum_comm
      _ = ∑ j ∈ J, s j := Finset.sum_congr rfl (fun j hj => (hs j hj).symm)
  have hmean_ω : ∑ j ∈ J, s j * ωtilde j = (∑ j ∈ J, s j) * ωbar := by
    rw [hωbar_eq]
    calc ∑ j ∈ J, s j * ωtilde j
        = ∑ j ∈ J, ∑ v ∈ V, (c v j : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))) :=
          Finset.sum_congr rfl (fun j hj => hωtilde j hj)
      _ = ∑ v ∈ V, ∑ j ∈ J, (c v j : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))) :=
          Finset.sum_comm
      _ = ∑ v ∈ V, (d v : ℝ) * ((1 - fStar) ^ (d v) / (1 - (1 - fStar) ^ (d v))) := by
          apply Finset.sum_congr rfl; intro v hv
          rw [← Finset.sum_mul]
          congr 1
          rw [← hd v hv]; push_cast; rfl
  -- Step 1: Block concavity
  have hstep1 := lemma7H_block_concavity V J d c s g ωtilde fStar hd hfStar0 hfStar1 hg1 hblock hωtilde
  -- Step 2: Combine `-∑ s_j ω̃_j λ_j + ∑ s_j KL(f_j || g_j) = ∑ s_j h(f_j, ω̃_j)`
  have hstep2 :
      -(∑ j ∈ J, (s j * ωtilde j) * Real.log ((1 - g j) / (1 - fStar))) +
        ∑ j ∈ J, s j * klDiv (f_j j) (g j) =
      ∑ j ∈ J, s j * h7H fStar (f_j j) (ωtilde j) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hmin := lemma7H_minimizer_eq hfStar1 (hfj j hj).1 (hfj j hj).2 (hωj j hj).1
    dsimp only [g]
    linear_combination s j * hmin
  -- Step 3: `MU * KL(f || f*) = ∑ s_j h(f, ω̄)`
  have hcenter : MU * klDiv f fStar = ∑ j ∈ J, s j * h7H fStar f ωbar := by
    rw [hMU_eq, ← Finset.sum_mul, lemma7H_center_eq_klDiv hf0 hf1 hωbar0]
  -- Step 4: Exponent bound
  have hstep4 := lemma7H_exponent_bound J s f_j ωtilde fStar f ωbar ωmax
    hs_nn hfj hf0 hf1 hωj hωbar0 hωbar_le hmean_f hmean_ω
  have hdiff :
      ∑ j ∈ J, s j * (h7H fStar (f_j j) (ωtilde j) - h7H fStar f ωbar) =
      (∑ j ∈ J, s j * h7H fStar (f_j j) (ωtilde j)) - ∑ j ∈ J, s j * h7H fStar f ωbar := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  linarith

end StratifiedUnequal

end DegSeqVizing
