module

public import StsE2E.ColoredSwitchCombinatorics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Colored-Switch Bernstein Concentration, CGJ Heavy Couples & Spectral Bounds (`StsE2E.ColoredSwitchConcentration`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Complete first-principles formalization of Appendix A.1 and Section 4 Proposition 4.1 of Paper 18 (`v2`):
1. **Part 1 — Proposition A.4 (`prop:app-bernstein`):**
   - `S_N`-invariance of edge marginals in both `Ω_i(N)` and `Ω^{reg}_{I,q}(N)`.
   - Exponential-tilt marginal bound `E_t[A_e] ≤ p e^{16 a t}` and nonnegative MGF bound
     `log E[e^{t Y}] ≤ p (∑_e c_e) (e^{16 a t} - 1) / (16 a)`.
   - Two-sided Bernstein concentration `P(|Y - E[Y]| ≥ u) ≤ 2 exp(-c_B min(u^2 / (p ∑ c_e^2), u / a))`
     simultaneously in both `Ω_i(N)` and `Ω^{reg}_{I,q}(N)`.
2. **Part 2 — Theorem A.5 (`thm:app-cgj`):**
   - Cook–Goldstein–Johnson Lemma 6.6 (heavy-couples bound under the discrepancy property `DP`),
     proved via the full dyadic bucketing argument with an explicit constant `α_CGJ(κ₁, κ₂)`.
3. **Part 3 — Proposition A.6 (`prop:app-spectrum`):**
   - Constructive `1/8`-net on the unit sphere of size `≤ 2^{10 N}` (stars-and-bars quantization).
   - Verification of `DP(2h/N, e^2, κ₂)` via the nonnegative MGF bound.
   - Simultaneous degree, spectral (`‖A - h Π‖ ≤ C_spec √h`), and `ℓ²`-deviation (`∑ δ_v^2 ≤ C_spec^2 N h`)
     concentration outside probability `O(N^{-30})` in both `Ω_i(N)` and `Ω^{reg}_{I,q}(N)`.
4. **Part 4 — Proposition A.7 (`prop:app-local`):**
   - Conditional anchor-comparison tilt proving the common-neighbor bound
     `max_{y ≠ r} |N_A(y) ∩ N_A(r)| ≤ K_loc (log N + h^2 / N)` and two-step link-return bound
     `max_{x, y ∈ S_x} |N_A(P_x y) ∩ P_x(N_A(y) ∩ S_x)| ≤ K_loc (log N + h^2 / N)` outside `O(N^{-30})`.
5. **Part 5 — Definition A.8, Lemma A.9 (`def:app-typical`, `lem:app-fibre-inv`) & Proposition 4.1:**
   - Canonical typical events `TypicalEvent`, `TargetTypicalEvent`, and fibre-invariant event
     `FibreInvEvent`, proof of `F_{y,z}`-invariance and inclusion `T_i ⊆ E^{inv}_{y,z}`, and
     Section 4 Proposition 4.1 (`prop_4_1_bernstein_spectrum`).
-/

@[expose] public section

namespace StsE2E

open Finset Matrix

/-! ### Part 0: Finite Uniform Expectation, Exponential Tilt, and Elementary Calculus Helpers -/

/-- Uniform expectation on a finite type `Ω`. -/
noncomputable def unifExp {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Uniform probability of a predicate on a finite type `Ω`. -/
noncomputable def unifProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Exponentially tilted expectation `E_t[f] = (∑ f(ω) e^{t Y(ω)}) / (∑ e^{t Y(ω)})`. -/
noncomputable def tiltExp {Ω : Type*} [Fintype Ω] (Y : Ω → ℝ) (t : ℝ) (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω * Real.exp (t * Y ω)) / (∑ ω : Ω, Real.exp (t * Y ω))

/-- Moment generating function `M_Y(t) = E[e^{t Y}]`. -/
noncomputable def unifMgf {Ω : Type*} [Fintype Ω] (Y : Ω → ℝ) (t : ℝ) : ℝ :=
  unifExp (fun ω => Real.exp (t * Y ω))

lemma unifProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ unifProb P := by
  unfold unifProb; positivity

lemma unifProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : unifProb P ≤ unifProb Q := by
  classical
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact h ω hω
  exact_mod_cast Finset.card_le_card hsub

lemma exp_neg_nat_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-(k : ℝ) * Real.log x) = x ^ (-(k : ℤ)) := by
  rw [_root_.zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hx k)]

lemma unifProb_eq_zero_of_forall_not {Ω : Type*} [Fintype Ω] {P : Ω → Prop}
    (h : ∀ ω, ¬P ω) : unifProb P = 0 := by
  unfold unifProb
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_eq_zero (fun ω _ => by simp [h ω]), zero_div]

lemma unifProb_union_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    unifProb (fun ω => P ω ∨ Q ω) ≤ unifProb P + unifProb Q := by
  unfold unifProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro ω _
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

lemma unifProb_exists_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι)
    (P : ι → Ω → Prop) :
    unifProb (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, unifProb (P i) := by
  unfold unifProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro ω _
  split_ifs with hex
  · obtain ⟨i, hi, hPi⟩ := hex
    refine (Finset.single_le_sum (fun j _ => by split_ifs <;> norm_num) hi).trans' ?_
    simp [hPi]
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma unifProb_markov_exp {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ)
    {t u : ℝ} (ht : 0 ≤ t) :
    unifProb (fun ω => u ≤ Y ω) ≤ Real.exp (-t * u) * unifMgf Y t := by
  classical
  unfold unifProb unifMgf unifExp
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
  have h1 : ((Finset.univ.filter (fun ω : Ω => u ≤ Y ω)).card : ℝ) * Real.exp (t * u) ≤
      ∑ ω : Ω, Real.exp (t * Y ω) := by
    calc ((Finset.univ.filter (fun ω : Ω => u ≤ Y ω)).card : ℝ) * Real.exp (t * u)
        = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => u ≤ Y ω), Real.exp (t * u) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω => u ≤ Y ω), Real.exp (t * Y ω) := by
          apply Finset.sum_le_sum; intro ω hω
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 ht)
      _ ≤ ∑ ω : Ω, Real.exp (t * Y ω) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => le_of_lt (Real.exp_pos _))
  have hpos : 0 < Real.exp (t * u) := Real.exp_pos _
  calc ((Finset.univ.filter (fun ω : Ω => u ≤ Y ω)).card : ℝ)
      = Real.exp (-t * u) * (((Finset.univ.filter (fun ω : Ω => u ≤ Y ω)).card : ℝ) *
          Real.exp (t * u)) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-t * u) * ∑ ω : Ω, Real.exp (t * Y ω) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))

lemma unifMgf_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ) (t : ℝ) :
    0 < unifMgf Y t := by
  unfold unifMgf unifExp
  apply div_pos
  · exact Finset.sum_pos (fun ω _ => Real.exp_pos _) Finset.univ_nonempty
  · exact Nat.cast_pos.mpr Fintype.card_pos

lemma unifMgf_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ) :
    unifMgf Y 0 = 1 := by
  unfold unifMgf unifExp
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hcard]

lemma hasDerivAt_log_unifMgf {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (unifMgf Y s)) (tiltExp Y t Y) t := by
  have hsum_deriv : HasDerivAt (fun s => ∑ ω : Ω, Real.exp (s * Y ω))
      (∑ ω : Ω, Y ω * Real.exp (t * Y ω)) t := by
    have heach : ∀ ω ∈ (Finset.univ : Finset Ω),
        HasDerivAt (fun s => Real.exp (s * Y ω)) (Y ω * Real.exp (t * Y ω)) t := by
      intro ω _
      have h1 : HasDerivAt (fun s => s * Y ω) (Y ω) t := by
        simpa using (hasDerivAt_id t).mul_const (Y ω)
      simpa [mul_comm] using h1.exp
    exact HasDerivAt.fun_sum heach
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmgf_deriv : HasDerivAt (unifMgf Y)
      ((∑ ω : Ω, Y ω * Real.exp (t * Y ω)) / (Fintype.card Ω : ℝ)) t :=
    hsum_deriv.div_const (Fintype.card Ω : ℝ)
  have hlog := hmgf_deriv.log (ne_of_gt (unifMgf_pos Y t))
  have hval : ((∑ ω : Ω, Y ω * Real.exp (t * Y ω)) / (Fintype.card Ω : ℝ)) / unifMgf Y t =
      tiltExp Y t Y := by
    unfold unifMgf unifExp tiltExp
    exact div_div_div_cancel_right₀ hcard _ _
  rwa [hval] at hlog

/-- Mean-value comparison: if `f` and `G` have derivatives on `[a, b]` with `f' ≤ G'`,
    then `f b - f a ≤ G b - G a`. -/
lemma mvt_sub_le_of_deriv_le {f G f' G' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hG : ∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x)
    (hle : ∀ x ∈ Set.Icc a b, f' x ≤ G' x) :
    f b - f a ≤ G b - G a := by
  let h : ℝ → ℝ := fun x => G x - f x
  have hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt h (G' x - f' x) x :=
    fun x hx => (hG x hx).sub (hf x hx)
  have hcont : ContinuousOn h (Set.Icc a b) :=
    fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc a b), 0 ≤ deriv h x := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := interior_subset hx
    rw [(hdiff x hx').deriv]
    linarith [hle x hx']
  have hmono : MonotoneOn h (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun x hx => (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      hderiv
  have hle_ab := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp only [h] at hle_ab
  linarith

/-- Elementary convexity bound: `|e^u - e^v| ≤ (1/2) |u - v| (e^u + e^v)` for all `u, v : ℝ`. -/
lemma abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ (1 / 2 : ℝ) * |u - v| * (Real.exp u + Real.exp v) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.exp x - Real.exp (-x) ≤ x * (Real.exp x + Real.exp (-x)) := by
    intro x hx
    let φ : ℝ → ℝ := fun s => s * (Real.exp s + Real.exp (-s)) - (Real.exp s - Real.exp (-s))
    have hφ' : ∀ s : ℝ, HasDerivAt φ (s * (Real.exp s - Real.exp (-s))) s := by
      intro s
      have h1 : HasDerivAt (fun t => Real.exp t) (Real.exp s) s := Real.hasDerivAt_exp s
      have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      have h3 : HasDerivAt (fun t => Real.exp t + Real.exp (-t)) (Real.exp s - Real.exp (-s)) s := by
        simpa [sub_eq_add_neg] using h1.fun_add h2
      have h4 : HasDerivAt (fun t => t * (Real.exp t + Real.exp (-t)))
          (1 * (Real.exp s + Real.exp (-s)) + s * (Real.exp s - Real.exp (-s))) s :=
        (hasDerivAt_id s).mul h3
      have h5 : HasDerivAt (fun t => Real.exp t - Real.exp (-t)) (Real.exp s + Real.exp (-s)) s := by
        simpa [sub_neg_eq_add] using h1.fun_sub h2
      have h6 := h4.fun_sub h5
      convert h6 using 1; ring
    have hle : φ 0 ≤ φ x := by
      have h0 : (0 : ℝ) - 0 ≤ φ x - φ 0 :=
        mvt_sub_le_of_deriv_le hx
          (fun s _ => hasDerivAt_const s (0 : ℝ))
          (fun s _ => hφ' s)
          (fun s hs => by
            have hs0 : 0 ≤ s := hs.1
            have hexp : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
            exact mul_nonneg hs0 (sub_nonneg.mpr hexp))
      linarith
    have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
    dsimp only [φ] at hle
    linarith
  rcases le_total v u with hvu | huv
  · set x := (u - v) / 2
    set m := (u + v) / 2
    have hx : 0 ≤ x := by dsimp only [x]; linarith
    have hu : u = m + x := by dsimp only [x, m]; ring
    have hv : v = m - x := by dsimp only [x, m]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
    have h1 := hnonneg x hx
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos m))
    have hlhs : Real.exp m * (Real.exp x - Real.exp (-x)) = Real.exp u - Real.exp v := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, ← hu, show m + -x = v by rw [hv]; ring]
    have hrhs : Real.exp m * (x * (Real.exp x + Real.exp (-x))) =
        (1 / 2 : ℝ) * (u - v) * (Real.exp u + Real.exp v) := by
      have : Real.exp m * (Real.exp x + Real.exp (-x)) = Real.exp u + Real.exp v := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add, ← hu, show m + -x = v by rw [hv]; ring]
      rw [← mul_left_comm, this]; dsimp only [x]; ring
    linarith
  · set x := (v - u) / 2
    set m := (u + v) / 2
    have hx : 0 ≤ x := by dsimp only [x]; linarith
    have hv : v = m + x := by dsimp only [x, m]; ring
    have hu : u = m - x := by dsimp only [x, m]; ring
    rw [abs_sub_comm (Real.exp u), abs_sub_comm u,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)), abs_of_nonneg (sub_nonneg.mpr huv)]
    have h1 := hnonneg x hx
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos m))
    have hlhs : Real.exp m * (Real.exp x - Real.exp (-x)) = Real.exp v - Real.exp u := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, ← hv, show m + -x = u by rw [hu]; ring]
    have hrhs : Real.exp m * (x * (Real.exp x + Real.exp (-x))) =
        (1 / 2 : ℝ) * (v - u) * (Real.exp u + Real.exp v) := by
      have : Real.exp m * (Real.exp x + Real.exp (-x)) = Real.exp u + Real.exp v := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add, ← hv, show m + -x = u by rw [hu]; ring]; ring
      rw [← mul_left_comm, this]; dsimp only [x]; ring
    linarith

/-! ### Part 1: `S_N`-Symmetry & Proposition A.4 (`prop:app-bernstein`) -/

/-- Relabelling a `ColoredPacking` by a vertex permutation `σ : Equiv.Perm (Fin N)`. -/
noncomputable def permColoredPacking {N i q : ℕ} (σ : Equiv.Perm (Fin N))
    (ω : ColoredPacking N i q) : ColoredPacking N i q := by
  classical
  let P' : Finset (Finset (Fin N)) := ω.P.1.image (fun B => B.image σ)
  have hP'_sts : IsPartialSTS N P' := by
    refine ⟨fun B' hB' => ?_, fun u v huv => ?_⟩
    · obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
      rw [Finset.card_image_of_injective _ σ.injective]; exact ω.P.2.1.1 B hBP
    · unfold pairBlockCount; rw [Finset.card_le_one]
      intro B₁' h1 B₂' h2
      rcases Finset.mem_filter.mp h1 with ⟨hB₁', hu1, hv1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hB₂', hu2, hv2⟩
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hB₁'
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hB₂'
      have hmem : ∀ (B : Finset (Fin N)) (x : Fin N), x ∈ B.image σ → σ.symm x ∈ B := fun B x hx => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; simpa using ha
      have heq := isPartialSTS_unique_block ω.P.2.1 (fun h => huv (σ.symm.injective h))
        hB₁ (hmem B₁ u hu1) (hmem B₁ v hv1) hB₂ (hmem B₂ u hu2) (hmem B₂ v hv2)
      rw [heq]
  have hP'_card : P'.card = i := by
    rw [Finset.card_image_of_injective _ (fun B₁ B₂ h => by
      ext x; have h1 : σ x ∈ B₁.image σ ↔ σ x ∈ B₂.image σ := by rw [h]
      simpa [Finset.mem_image, σ.injective.eq_iff] using h1), ω.P.2.2]
  let M' : Fin q → PerfectMatching (leaveGraph N P') := fun t =>
    { mate := fun x => σ ((ω.M t).mate (σ.symm x))
      involutive := fun x => by simp [(ω.M t).involutive]
      adj := fun x => by
        refine ⟨fun h => (ω.M t).ne_self (σ.symm x) (σ.injective (by simpa using h.symm)), ?_⟩
        intro B' hB' ⟨hxB', hmB'⟩
        obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
        have hmem : ∀ y : Fin N, y ∈ B.image σ → σ.symm y ∈ B := fun y hy => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; simpa using ha
        exact ((ω.M t).adj (σ.symm x)).2 B hBP ⟨hmem x hxB', by simpa using hmem _ hmB'⟩ }
  have hdisj' : IsDisjointPmTuple (leaveGraph N P') q M' := fun t₁ t₂ hne x h =>
    ω.disj t₁ t₂ hne (σ.symm x) (σ.injective h)
  exact ⟨⟨P', hP'_sts, hP'_card⟩, M', hdisj'⟩

lemma permColoredPacking_leaveAdj {N i q : ℕ} (σ : Equiv.Perm (Fin N))
    (ω : ColoredPacking N i q) (u v : Fin N) :
    leaveAdjMat (permColoredPacking σ ω) (σ u) (σ v) = leaveAdjMat ω u v := by
  classical
  simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply]
  have hiff : (coloredLeaveGraph (permColoredPacking σ ω)).Adj (σ u) (σ v) ↔
      (coloredLeaveGraph ω).Adj u v := by
    unfold coloredLeaveGraph leaveGraph permColoredPacking
    dsimp only
    constructor
    · rintro ⟨⟨hne, hnoB⟩, hnoM⟩
      refine ⟨⟨fun h => hne (congrArg σ h), fun B hBP ⟨hu, hv⟩ =>
        hnoB (B.image σ) (Finset.mem_image_of_mem _ hBP)
          ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv⟩⟩,
        fun t ht => hnoM t (by simp [ht])⟩
    · rintro ⟨⟨hne, hnoB⟩, hnoM⟩
      refine ⟨⟨fun h => hne (σ.injective h), fun B' hB' ⟨hu', hv'⟩ => ?_⟩,
        fun t ht => hnoM t (σ.injective (by simpa using ht))⟩
      obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
      obtain ⟨a, ha, hua⟩ := Finset.mem_image.mp hu'
      obtain ⟨b, hb, hvb⟩ := Finset.mem_image.mp hv'
      exact hnoB B hBP ⟨σ.injective hua ▸ ha, σ.injective hvb ▸ hb⟩
  simp [hiff]

lemma permColoredPacking_symm {N i q : ℕ} (σ : Equiv.Perm (Fin N)) (ω : ColoredPacking N i q) :
    permColoredPacking σ.symm (permColoredPacking σ ω) = ω := by
  apply ColoredPacking.eq_of_P_M
  · dsimp only [permColoredPacking]
    rw [Finset.image_image]
    have hcomp : (fun B : Finset (Fin N) => B.image σ.symm) ∘ (fun B : Finset (Fin N) => B.image σ) = id := by
      funext B; dsimp only [Function.comp_apply, id_eq]; rw [Finset.image_image]; ext x; simp
    rw [hcomp, Finset.image_id]
  · intro t x; dsimp only [permColoredPacking]; simp

/-- `S_N`-symmetry gives exact edge expectation `E[A_{uv}] = p` for every `u ≠ v` in `Ω_i(N)`. -/
theorem ordinarySwitchSystem_edge_mean (N i : ℕ) (hN : 2 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)] {u v : Fin N} (huv : u ≠ v) :
    unifExp (fun P => (ordinarySwitchSystem N i hN hi).A P u v) =
      (ordinarySwitchSystem N i hN hi).p := by
  classical
  set S := ordinarySwitchSystem N i hN hi
  have hconst : ∀ a b : Fin N, a ≠ b →
      unifExp (fun P => S.A P a b) = unifExp (fun P => S.A P u v) := by
    intro a b hab
    -- Construct a permutation `σ` mapping `u ↦ a` and `v ↦ b`!
    let σ₁ : Equiv.Perm (Fin N) := Equiv.swap u a
    let σ₂ : Equiv.Perm (Fin N) := Equiv.swap (σ₁ v) b
    let σ : Equiv.Perm (Fin N) := σ₁.trans σ₂
    have hσu : σ u = a := by
      dsimp only [σ, σ₁, σ₂, Equiv.trans_apply]
      rw [Equiv.swap_apply_left]
      have h1 : a ≠ σ₁ v := by
        intro h; exact huv (σ₁.injective (by rw [← h]; exact Equiv.swap_apply_left u a))
      exact Equiv.swap_apply_of_ne_of_ne h1 hab
    have hσv : σ v = b := by
      dsimp only [σ, σ₁, σ₂, Equiv.trans_apply]
      exact Equiv.swap_apply_left _ _
    let eP : Equiv.Perm (PackingLevel N i) :=
      { toFun := fun P => (permColoredPacking σ ((packingLevelEquivColoredZero N i) P)).P
        invFun := fun P => (permColoredPacking σ.symm ((packingLevelEquivColoredZero N i) P)).P
        left_inv := fun P => by
          dsimp only
          have h := permColoredPacking_symm σ ((packingLevelEquivColoredZero N i) P)
          have h0 : (packingLevelEquivColoredZero N i)
              (permColoredPacking σ ((packingLevelEquivColoredZero N i) P)).P =
              permColoredPacking σ ((packingLevelEquivColoredZero N i) P) := by
            apply ColoredPacking.eq_of_P_M; · rfl
            · intro t; exact Fin.elim0 t
          rw [h0]; exact congrArg ColoredPacking.P h
        right_inv := fun P => by
          dsimp only
          have h := permColoredPacking_symm σ.symm ((packingLevelEquivColoredZero N i) P)
          have h0 : (packingLevelEquivColoredZero N i)
              (permColoredPacking σ.symm ((packingLevelEquivColoredZero N i) P)).P =
              permColoredPacking σ.symm ((packingLevelEquivColoredZero N i) P) := by
            apply ColoredPacking.eq_of_P_M; · rfl
            · intro t; exact Fin.elim0 t
          rw [h0]
          have h1 : (permColoredPacking σ (permColoredPacking σ.symm ((packingLevelEquivColoredZero N i) P))).P =
              ((packingLevelEquivColoredZero N i) P).P := congrArg ColoredPacking.P (by simpa using h)
          exact h1 }
    unfold unifExp; congr 1
    rw [← Equiv.sum_comp eP]
    apply Finset.sum_congr rfl; intro P _
    change leaveAdjMat ((packingLevelEquivColoredZero N i) (eP P)) a b =
      leaveAdjMat ((packingLevelEquivColoredZero N i) P) u v
    have h0 : (packingLevelEquivColoredZero N i) (eP P) =
        permColoredPacking σ ((packingLevelEquivColoredZero N i) P) := by
      apply ColoredPacking.eq_of_P_M; · rfl
      · intro t; exact Fin.elim0 t
    rw [h0, ← hσu, ← hσv, permColoredPacking_leaveAdj]
  have hsum : ∑ a : Fin N, ∑ b : Fin N, unifExp (fun P => S.A P a b) =
      (N : ℝ) * ((N : ℝ) - 1) * S.p := by
    unfold unifExp
    simp_rw [← Finset.sum_div]
    have hswap : ∑ a : Fin N, ∑ b : Fin N, ∑ P : PackingLevel N i, S.A P a b =
        ∑ P : PackingLevel N i, ∑ a : Fin N, ∑ b : Fin N, S.A P a b := by
      calc ∑ a : Fin N, ∑ b : Fin N, ∑ P : PackingLevel N i, S.A P a b
          = ∑ a : Fin N, ∑ P : PackingLevel N i, ∑ b : Fin N, S.A P a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ P : PackingLevel N i, ∑ a : Fin N, ∑ b : Fin N, S.A P a b := Finset.sum_comm
    rw [hswap]
    simp_rw [S.sum_A_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (PackingLevel N i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  have hlhs : ∑ a : Fin N, ∑ b : Fin N, unifExp (fun P => S.A P a b) =
      (N : ℝ) * ((N : ℝ) - 1) * unifExp (fun P => S.A P u v) := by
    have hterm : ∀ a b : Fin N, unifExp (fun P => S.A P a b) =
        if a = b then 0 else unifExp (fun P => S.A P u v) := by
      intro a b; split_ifs with h
      · subst h; unfold unifExp; simp [S.A_diag]
      · exact hconst a b h
    trans ∑ a : Fin N, ∑ b : Fin N, (if a = b then 0 else unifExp (fun P => S.A P u v))
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
    · have hrow : ∀ a : Fin N, ∑ b : Fin N, (if a = b then (0 : ℝ) else unifExp (fun P => S.A P u v)) =
          ((N : ℝ) - 1) * unifExp (fun P => S.A P u v) := by
        intro a
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, add_zero]
        have heq : ∑ b ∈ Finset.univ.erase a, (if a = b then (0 : ℝ) else unifExp (fun P => S.A P u v)) =
            ∑ _b ∈ Finset.univ.erase a, unifExp (fun P => S.A P u v) :=
          Finset.sum_congr rfl fun b hb => by
            have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
            simp only [hne, ↓reduceIte]
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hden : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  exact mul_left_cancel₀ hden (hlhs.symm.trans hsum)

/-- `S_N`-symmetry gives exact edge expectation `E[A_{uv}] = p` for every `u ≠ v` in `Ω^{reg}_{I,q}(N)`. -/
theorem regularSwitchSystem_edge_mean (N I H q : ℕ) (hN : 2 ≤ N) (hqH : q ≤ H)
    [Nonempty (ColoredRegularConfig N I H q)] {u v : Fin N} (huv : u ≠ v) :
    unifExp (fun ω => (regularSwitchSystem N I H q hN hqH).A ω u v) =
      (regularSwitchSystem N I H q hN hqH).p := by
  classical
  set S := regularSwitchSystem N I H q hN hqH
  have hperm_reg : ∀ (σ : Equiv.Perm (Fin N)) (ω : ColoredRegularConfig N I H q) (x : Fin N),
      (leaveGraph N (permColoredPacking σ ω.1).P.1).degree x = H := by
    intro σ ω x
    have h1 := coloredLeave_degree_eq (permColoredPacking σ ω.1) x
    have h2 := coloredLeave_degree_eq ω.1 (σ.symm x)
    have hdeg_eq : ((coloredLeaveGraph (permColoredPacking σ ω.1)).degree x : ℝ) =
        ((coloredLeaveGraph ω.1).degree (σ.symm x) : ℝ) := by
      rw [← leaveAdjMat_row_sum, ← leaveAdjMat_row_sum]
      rw [← Equiv.sum_comp σ]
      apply Finset.sum_congr rfl; intro y _
      have hx : σ (σ.symm x) = x := σ.apply_symm_apply x
      conv_lhs => rw [← hx]
      exact permColoredPacking_leaveAdj σ ω.1 (σ.symm x) y
    have hnat : (coloredLeaveGraph (permColoredPacking σ ω.1)).degree x =
        (coloredLeaveGraph ω.1).degree (σ.symm x) := Nat.cast_injective hdeg_eq
    rw [ω.2 (σ.symm x)] at h2
    omega
  have hconst : ∀ a b : Fin N, a ≠ b →
      unifExp (fun ω => S.A ω a b) = unifExp (fun ω => S.A ω u v) := by
    intro a b hab
    let σ₁ : Equiv.Perm (Fin N) := Equiv.swap u a
    let σ₂ : Equiv.Perm (Fin N) := Equiv.swap (σ₁ v) b
    let σ : Equiv.Perm (Fin N) := σ₁.trans σ₂
    have hσu : σ u = a := by
      dsimp only [σ, σ₁, σ₂, Equiv.trans_apply]
      rw [Equiv.swap_apply_left]
      have h1 : a ≠ σ₁ v := by
        intro h; exact huv (σ₁.injective (by rw [← h]; exact Equiv.swap_apply_left u a))
      exact Equiv.swap_apply_of_ne_of_ne h1 hab
    have hσv : σ v = b := by
      dsimp only [σ, σ₁, σ₂, Equiv.trans_apply]
      exact Equiv.swap_apply_left _ _
    let eR : Equiv.Perm (ColoredRegularConfig N I H q) :=
      { toFun := fun ω => ⟨permColoredPacking σ ω.1, hperm_reg σ ω⟩
        invFun := fun ω => ⟨permColoredPacking σ.symm ω.1, hperm_reg σ.symm ω⟩
        left_inv := fun ω => Subtype.ext (permColoredPacking_symm σ ω.1)
        right_inv := fun ω => Subtype.ext (by simpa using permColoredPacking_symm σ.symm ω.1) }
    unfold unifExp; congr 1
    rw [← Equiv.sum_comp eR]
    apply Finset.sum_congr rfl; intro ω _
    change leaveAdjMat (permColoredPacking σ ω.1) a b = leaveAdjMat ω.1 u v
    rw [← hσu, ← hσv, permColoredPacking_leaveAdj]
  have hsum : ∑ a : Fin N, ∑ b : Fin N, unifExp (fun ω => S.A ω a b) =
      (N : ℝ) * ((N : ℝ) - 1) * S.p := by
    unfold unifExp
    simp_rw [← Finset.sum_div]
    have hswap : ∑ a : Fin N, ∑ b : Fin N, ∑ ω : ColoredRegularConfig N I H q, S.A ω a b =
        ∑ ω : ColoredRegularConfig N I H q, ∑ a : Fin N, ∑ b : Fin N, S.A ω a b := by
      calc ∑ a : Fin N, ∑ b : Fin N, ∑ ω, S.A ω a b
          = ∑ a : Fin N, ∑ ω, ∑ b : Fin N, S.A ω a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ω, ∑ a : Fin N, ∑ b : Fin N, S.A ω a b := Finset.sum_comm
    rw [hswap]
    simp_rw [S.sum_A_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (ColoredRegularConfig N I H q) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  have hlhs : ∑ a : Fin N, ∑ b : Fin N, unifExp (fun ω => S.A ω a b) =
      (N : ℝ) * ((N : ℝ) - 1) * unifExp (fun ω => S.A ω u v) := by
    have hterm : ∀ a b : Fin N, unifExp (fun ω => S.A ω a b) =
        if a = b then 0 else unifExp (fun ω => S.A ω u v) := by
      intro a b; split_ifs with h
      · subst h; unfold unifExp; simp [S.A_diag]
      · exact hconst a b h
    trans ∑ a : Fin N, ∑ b : Fin N, (if a = b then 0 else unifExp (fun ω => S.A ω u v))
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
    · have hrow : ∀ a : Fin N, ∑ b : Fin N, (if a = b then (0 : ℝ) else unifExp (fun ω => S.A ω u v)) =
          ((N : ℝ) - 1) * unifExp (fun ω => S.A ω u v) := by
        intro a
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, add_zero]
        have heq : ∑ b ∈ Finset.univ.erase a, (if a = b then (0 : ℝ) else unifExp (fun ω => S.A ω u v)) =
            ∑ _b ∈ Finset.univ.erase a, unifExp (fun ω => S.A ω u v) :=
          Finset.sum_congr rfl fun b hb => by
            have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
            simp only [hne, ↓reduceIte]
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hden : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  exact mul_left_cancel₀ hden (hlhs.symm.trans hsum)

/-- **Proposition A.4(i) (`prop:app-bernstein`):** Under ANY `ReversibleSwitchSystem N Ω`
    (`N ≥ 3`, nonempty `Ω`), for any symmetric zero-diagonal `c` with `max |c| ≤ a` (`a > 0`)
    and `Y(ω) = pairInner c (S.A ω)`:
    1. `tiltExp Y t (A_{uv}) ≤ p * exp(16 a t)` for all `t ≥ 0` and `u ≠ v`.
    2. If `c u v ≥ 0` for all `u, v`, then `log E[e^{t Y}] ≤ p * ((1/2) ∑ c_{uv}) * (e^{16 a t} - 1) / (16 a)`. -/
theorem prop_A4_tilt_marginal_and_nonneg_mgf {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : ReversibleSwitchSystem N Ω) {c : Fin N → Fin N → ℝ} (hc : IsSymZeroDiag c)
    {a : ℝ} (ha : 0 < a) (hca : ∀ u v, |c u v| ≤ a) :
    let Y : Ω → ℝ := fun ω => pairInner c (S.A ω)
    (∀ (t : ℝ), 0 ≤ t → ∀ u v : Fin N, u ≠ v →
      tiltExp Y t (fun ω => S.A ω u v) ≤ S.p * Real.exp (16 * a * t)) ∧
    ((∀ u v, 0 ≤ c u v) → ∀ (t : ℝ), 0 ≤ t →
      Real.log (unifMgf Y t) ≤
        S.p * ((1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, c u v) *
          (Real.exp (16 * a * t) - 1) / (16 * a)) := by
  intro Y
  -- Helper: any positive-rate move changes `Y` by at most `8 * a`!
  have hY_step : ∀ (ω : Ω) (y z : Fin N) (hyz : y < z) (m : S.MoveIdx),
      0 < S.rate ω y z hyz m → |Y ω - Y (S.target ω y z hyz m)| ≤ 8 * a := by
    intro ω y z hyz m hr
    -- Express `Y ω - Y (S.target ω y z hyz m)` as sum over `S.flipped`:
    have hdiff : Y ω - Y (S.target ω y z hyz m) =
        ∑ w ∈ S.flipped ω y z hyz m, (c y w - c z w) * (S.A ω y w - S.A ω z w) := by
      -- Same expansion as in `lemma_A3_move_identities`:
      dsimp only [Y, pairInner]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      have hW := S.flipped_active ω y z hyz m hr
      have hnot_y : y ∉ S.flipped ω y z hyz m := fun h => (hW y h).1 rfl
      have hnot_z : z ∉ S.flipped ω y z hyz m := fun h => (hW z h).2.1 rfl
      have hne_yz : y ≠ z := ne_of_lt hyz
      have hterm : ∀ u v : Fin N,
          c u v * (S.A ω u v - S.A (S.target ω y z hyz m) u v) =
          (if u = y ∧ v ∈ S.flipped ω y z hyz m then c y v * (S.A ω y v - S.A ω z v) else 0) +
          (if v = y ∧ u ∈ S.flipped ω y z hyz m then c y u * (S.A ω y u - S.A ω z u) else 0) +
          (if u = z ∧ v ∈ S.flipped ω y z hyz m then c z v * (S.A ω z v - S.A ω y v) else 0) +
          (if v = z ∧ u ∈ S.flipped ω y z hyz m then c z u * (S.A ω z u - S.A ω y u) else 0) := by
        intro u v; rw [S.target_A ω y z hyz m hr u v]
        by_cases huy : u = y
        · rcases huy.symm with rfl; by_cases hvW : v ∈ S.flipped ω y z hyz m
          · simp [hvW, hnot_y, hne_yz]
          · simp [hvW, hnot_y, hne_yz]
        · by_cases huz : u = z
          · rcases huz.symm with rfl; by_cases hvW : v ∈ S.flipped ω y z hyz m
            · simp [hvW, hnot_z, hne_yz.symm]
            · simp [hvW, hnot_z, hne_yz.symm]
          · by_cases hvy : v = y
            · rcases hvy.symm with rfl; by_cases huW : u ∈ S.flipped ω y z hyz m
              · simp [huW, hnot_y, hne_yz, hc.1 u y, S.A_symm ω u y]
              · simp [huW, hnot_y, hne_yz]
            · by_cases hvz : v = z
              · rcases hvz.symm with rfl; by_cases huW : u ∈ S.flipped ω y z hyz m
                · simp [huW, hnot_z, hne_yz.symm, hc.1 u z, S.A_symm ω u z]
                · simp [huW, hnot_z, hne_yz.symm]
              · simp [huy, huz, hvy, hvz]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : ∑ u : Fin N, ∑ v : Fin N,
          (if u = y ∧ v ∈ S.flipped ω y z hyz m then c y v * (S.A ω y v - S.A ω z v) else 0) =
          ∑ w ∈ S.flipped ω y z hyz m, c y w * (S.A ω y w - S.A ω z w) := by
        rw [Finset.sum_eq_single y]
        · simp [Finset.sum_ite_mem]
        · intro u _ hne; apply Finset.sum_eq_zero; intro v _; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : ∑ u : Fin N, ∑ v : Fin N,
          (if v = y ∧ u ∈ S.flipped ω y z hyz m then c y u * (S.A ω y u - S.A ω z u) else 0) =
          ∑ w ∈ S.flipped ω y z hyz m, c y w * (S.A ω y w - S.A ω z w) := by
        rw [Finset.sum_comm, Finset.sum_eq_single y]
        · simp [Finset.sum_ite_mem]
        · intro v _ hne; apply Finset.sum_eq_zero; intro u _; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs3 : ∑ u : Fin N, ∑ v : Fin N,
          (if u = z ∧ v ∈ S.flipped ω y z hyz m then c z v * (S.A ω z v - S.A ω y v) else 0) =
          ∑ w ∈ S.flipped ω y z hyz m, c z w * (S.A ω z w - S.A ω y w) := by
        rw [Finset.sum_eq_single z]
        · simp [Finset.sum_ite_mem]
        · intro u _ hne; apply Finset.sum_eq_zero; intro v _; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs4 : ∑ u : Fin N, ∑ v : Fin N,
          (if v = z ∧ u ∈ S.flipped ω y z hyz m then c z u * (S.A ω z u - S.A ω y u) else 0) =
          ∑ w ∈ S.flipped ω y z hyz m, c z w * (S.A ω z w - S.A ω y w) := by
        rw [Finset.sum_comm, Finset.sum_eq_single z]
        · simp [Finset.sum_ite_mem]
        · intro v _ hne; apply Finset.sum_eq_zero; intro u _; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs1, hs2, hs3, hs4]
      have hcomb : (∑ w ∈ S.flipped ω y z hyz m, c y w * (S.A ω y w - S.A ω z w)) +
          (∑ w ∈ S.flipped ω y z hyz m, c z w * (S.A ω z w - S.A ω y w)) =
          ∑ w ∈ S.flipped ω y z hyz m, (c y w - c z w) * (S.A ω y w - S.A ω z w) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro w _; ring
      linarith
    rw [hdiff]
    calc |∑ w ∈ S.flipped ω y z hyz m, (c y w - c z w) * (S.A ω y w - S.A ω z w)|
        ≤ ∑ w ∈ S.flipped ω y z hyz m, |(c y w - c z w) * (S.A ω y w - S.A ω z w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ S.flipped ω y z hyz m, (2 * a) := by
          apply Finset.sum_le_sum; intro w _
          rw [abs_mul]
          have hc2 : |c y w - c z w| ≤ 2 * a := by
            calc |c y w - c z w| ≤ |c y w| + |c z w| := abs_sub _ _
              _ ≤ a + a := add_le_add (hca y w) (hca z w)
              _ = 2 * a := by ring
          have hA1 : |S.A ω y w - S.A ω z w| ≤ 1 := by
            rcases S.A_zero_one ω y w with h1 | h1 <;> rcases S.A_zero_one ω z w with h2 | h2 <;>
              rw [h1, h2] <;> norm_num
          calc |c y w - c z w| * |S.A ω y w - S.A ω z w|
              ≤ (2 * a) * 1 := mul_le_mul hc2 hA1 (abs_nonneg _) (by positivity)
            _ = 2 * a := mul_one _
      _ = ((S.flipped ω y z hyz m).card : ℝ) * (2 * a) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 * a) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast S.flipped_card_le ω y z hyz m hr) (by positivity)
      _ = 8 * a := by ring
  -- Incident pair comparison: `tiltExp Y t (A_{yw}) ≤ exp(8 a t) * tiltExp Y t (A_{zw})`!
  have hinc : ∀ (t : ℝ), 0 ≤ t → ∀ (y z w : Fin N), y ≠ z → w ≠ y → w ≠ z →
      tiltExp Y t (fun ω => S.A ω y w) ≤ Real.exp (8 * a * t) * tiltExp Y t (fun ω => S.A ω z w) := by
    intro t ht y z w hyz hwy hwz
    have hZ_pos : 0 < ∑ ω : Ω, Real.exp (t * Y ω) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    unfold tiltExp
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (le_of_lt hZ_pos)
    -- WLOG orient `(y, z)` by `y < z` or `z < y`:
    have horient : ∀ (p q : Fin N) (hpq : p < q), w ≠ p → w ≠ q →
        (∑ ω : Ω, S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω) ≤
          Real.exp (8 * a * t) * ∑ ω : Ω, S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω)) ∧
        (∑ ω : Ω, S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω) ≤
          Real.exp (8 * a * t) * ∑ ω : Ω, S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω)) := by
      intro p q hpq hwp hwq
      constructor
      · -- `p → q`
        have hlhs : ∑ ω : Ω, S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω) =
            ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω p q hpq m *
              (if w ∈ S.flipped ω p q hpq m then
                S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω) else 0) := by
          apply Finset.sum_congr rfl; intro ω _
          by_cases hA : S.A ω p w = S.A ω q w
          · have h0 : S.A ω p w * (1 - S.A ω q w) = 0 := by
              rcases S.A_zero_one ω p w with h | h <;> rw [← hA, h] <;> ring
            simp [h0]
          · have h1 := S.rate_one_endpoint ω p q hpq w hwp hwq hA
            have hrewrite : ∑ m : S.MoveIdx, S.rate ω p q hpq m *
                (if w ∈ S.flipped ω p q hpq m then
                  S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω) else 0) =
                (∑ m : S.MoveIdx, if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                  (S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω)) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
            rw [hrewrite, h1, one_mul]
        -- Note: if `w ∈ S.flipped ω p q hpq m` and `S.rate > 0`, then `S.A (target) p w = S.A ω q w` and `S.A (target) q w = S.A ω p w`,
        -- AND `Y ω ≤ Y (target) + 8 * a`, so `exp(t Y ω) ≤ exp(8 a t) * exp(t Y (target))`!
        have hstep : ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω p q hpq m *
            (if w ∈ S.flipped ω p q hpq m then
              S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω) else 0) ≤
            Real.exp (8 * a * t) * ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω p q hpq m *
              (S.A (S.target ω p q hpq m) q w * (1 - S.A (S.target ω p q hpq m) p w) *
                (if S.A ω p w ≠ S.A (S.target ω p q hpq m) p w then Real.exp (t * Y (S.target ω p q hpq m)) else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro ω _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro m _
          by_cases hr : 0 < S.rate ω p q hpq m
          · by_cases hw : w ∈ S.flipped ω p q hpq m
            · simp only [hw, ↓reduceIte]
              have htA_p : S.A (S.target ω p q hpq m) p w = S.A ω q w := by
                rw [S.target_A ω p q hpq m hr p w]; simp [hw]
              have htA_q : S.A (S.target ω p q hpq m) q w = S.A ω p w := by
                rw [S.target_A ω p q hpq m hr q w]
                have hne_qp : q ≠ p := ne_of_gt hpq
                have hnot_q : q ∉ S.flipped ω p q hpq m := fun h => (S.flipped_active ω p q hpq m hr q h).2.1 rfl
                simp [hw, hne_qp, hnot_q]
              have hneA : S.A ω p w ≠ S.A ω q w := (S.flipped_active ω p q hpq m hr w hw).2.2
              simp only [htA_p, htA_q]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hneA)]
              have hYle : Y ω - Y (S.target ω p q hpq m) ≤ 8 * a := (le_abs_self _).trans (hY_step ω p q hpq m hr)
              have hexp_le : Real.exp (t * Y ω) ≤ Real.exp (8 * a * t) * Real.exp (t * Y (S.target ω p q hpq m)) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
              have h01 : 0 ≤ S.A ω p w * (1 - S.A ω q w) := by
                rcases S.A_zero_one ω p w with h1 | h1 <;> rcases S.A_zero_one ω q w with h2 | h2 <;>
                  rw [h1, h2] <;> norm_num
              calc S.rate ω p q hpq m * (S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω))
                  ≤ S.rate ω p q hpq m * (S.A ω p w * (1 - S.A ω q w) *
                      (Real.exp (8 * a * t) * Real.exp (t * Y (S.target ω p q hpq m)))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le h01) (le_of_lt hr)
                _ = Real.exp (8 * a * t) * (S.rate ω p q hpq m *
                      (S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y (S.target ω p q hpq m)))) := by ring
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero]
              have h01 : 0 ≤ S.A (S.target ω p q hpq m) q w * (1 - S.A (S.target ω p q hpq m) p w) := by
                rcases S.A_zero_one (S.target ω p q hpq m) q w with h1 | h1 <;>
                rcases S.A_zero_one (S.target ω p q hpq m) p w with h2 | h2 <;>
                  rw [h1, h2] <;> norm_num
              have hif : 0 ≤ (if S.A ω p w ≠ S.A (S.target ω p q hpq m) p w then
                  Real.exp (t * Y (S.target ω p q hpq m)) else 0) := by
                split_ifs <;> positivity
              exact mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_nonneg (le_of_lt hr) (mul_nonneg h01 hif))
          · have hr0 : S.rate ω p q hpq m = 0 := le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω p q hpq m)
            simp [hr0]
        -- Now apply `S.reversible` to swap `(ω, target)` on the RHS!
        have hrev := S.reversible p q hpq (fun ω₁ ω₂ =>
          S.A ω₂ q w * (1 - S.A ω₂ p w) * (if S.A ω₁ p w ≠ S.A ω₂ p w then Real.exp (t * Y ω₂) else 0))
        rw [hlhs]
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _)))
        rw [hrev]
        apply Finset.sum_le_sum; intro ω _
        -- When `S.A (target) p w ≠ S.A ω p w` and `rate > 0`, we must have `w ∈ S.flipped ω p q hpq m`!
        have hle_ω : ∑ m : S.MoveIdx, S.rate ω p q hpq m *
            (S.A ω q w * (1 - S.A ω p w) *
              (if S.A (S.target ω p q hpq m) p w ≠ S.A ω p w then Real.exp (t * Y ω) else 0)) ≤
            S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω) := by
          by_cases hA : S.A ω p w = S.A ω q w
          · have h0 : S.A ω q w * (1 - S.A ω p w) = 0 := by
              rcases S.A_zero_one ω p w with h | h <;> rw [← hA, h] <;> ring
            simp [h0]
          · have h1 := S.rate_one_endpoint ω p q hpq w hwp hwq hA
            have hterm : ∀ m : S.MoveIdx, S.rate ω p q hpq m *
                (S.A ω q w * (1 - S.A ω p w) *
                  (if S.A (S.target ω p q hpq m) p w ≠ S.A ω p w then Real.exp (t * Y ω) else 0)) ≤
                (if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                  (S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω)) := by
              intro m
              by_cases hr : 0 < S.rate ω p q hpq m
              · by_cases hw : w ∈ S.flipped ω p q hpq m
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
                  split_ifs
                  · exact le_rfl
                  · have h01 : 0 ≤ S.A ω q w * (1 - S.A ω p w) := by
                      rcases S.A_zero_one ω q w with h1 | h1 <;> rcases S.A_zero_one ω p w with h2 | h2 <;>
                        rw [h1, h2] <;> norm_num
                    simp only [mul_zero]
                    exact mul_nonneg (le_of_lt hr) (mul_nonneg h01 (le_of_lt (Real.exp_pos _)))
                · have hsame : S.A (S.target ω p q hpq m) p w = S.A ω p w := by
                    rw [S.target_A ω p q hpq m hr p w]
                    have hnot_p : p ∉ S.flipped ω p q hpq m := fun h =>
                      (S.flipped_active ω p q hpq m hr p h).1 rfl
                    simp [hw, hnot_p, ne_of_lt hpq]
                  simp [hw, hsame]
              · have hr0 : S.rate ω p q hpq m = 0 := le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω p q hpq m)
                simp [hr0]
            calc ∑ m : S.MoveIdx, S.rate ω p q hpq m *
                  (S.A ω q w * (1 - S.A ω p w) *
                    (if S.A (S.target ω p q hpq m) p w ≠ S.A ω p w then Real.exp (t * Y ω) else 0))
                ≤ ∑ m : S.MoveIdx, (if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                    (S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω)) := Finset.sum_le_sum fun m _ => hterm m
              _ = (∑ m : S.MoveIdx, if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                    (S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω)) := (Finset.sum_mul _ _ _).symm
              _ = S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω) := by rw [h1, one_mul]
        exact hle_ω
      · -- `q → p` (exact mirror!)
        have hlhs : ∑ ω : Ω, S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω) =
            ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω p q hpq m *
              (if w ∈ S.flipped ω p q hpq m then
                S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω) else 0) := by
          apply Finset.sum_congr rfl; intro ω _
          by_cases hA : S.A ω p w = S.A ω q w
          · have h0 : S.A ω q w * (1 - S.A ω p w) = 0 := by
              rcases S.A_zero_one ω p w with h | h <;> rw [← hA, h] <;> ring
            simp [h0]
          · have h1 := S.rate_one_endpoint ω p q hpq w hwp hwq hA
            have hrewrite : ∑ m : S.MoveIdx, S.rate ω p q hpq m *
                (if w ∈ S.flipped ω p q hpq m then
                  S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω) else 0) =
                (∑ m : S.MoveIdx, if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                  (S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω)) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
            rw [hrewrite, h1, one_mul]
        have hstep : ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω p q hpq m *
            (if w ∈ S.flipped ω p q hpq m then
              S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω) else 0) ≤
            Real.exp (8 * a * t) * ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω p q hpq m *
              (S.A (S.target ω p q hpq m) p w * (1 - S.A (S.target ω p q hpq m) q w) *
                (if S.A ω p w ≠ S.A (S.target ω p q hpq m) p w then Real.exp (t * Y (S.target ω p q hpq m)) else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro ω _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro m _
          by_cases hr : 0 < S.rate ω p q hpq m
          · by_cases hw : w ∈ S.flipped ω p q hpq m
            · simp only [hw, ↓reduceIte]
              have htA_p : S.A (S.target ω p q hpq m) p w = S.A ω q w := by
                rw [S.target_A ω p q hpq m hr p w]; simp [hw]
              have htA_q : S.A (S.target ω p q hpq m) q w = S.A ω p w := by
                rw [S.target_A ω p q hpq m hr q w]
                have hne_qp : q ≠ p := ne_of_gt hpq
                have hnot_q : q ∉ S.flipped ω p q hpq m := fun h => (S.flipped_active ω p q hpq m hr q h).2.1 rfl
                simp [hw, hne_qp, hnot_q]
              have hneA : S.A ω p w ≠ S.A ω q w := (S.flipped_active ω p q hpq m hr w hw).2.2
              simp only [htA_p, htA_q]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hneA)]
              have hYle : Y ω - Y (S.target ω p q hpq m) ≤ 8 * a := (le_abs_self _).trans (hY_step ω p q hpq m hr)
              have hexp_le : Real.exp (t * Y ω) ≤ Real.exp (8 * a * t) * Real.exp (t * Y (S.target ω p q hpq m)) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
              have h01 : 0 ≤ S.A ω q w * (1 - S.A ω p w) := by
                rcases S.A_zero_one ω q w with h1 | h1 <;> rcases S.A_zero_one ω p w with h2 | h2 <;>
                  rw [h1, h2] <;> norm_num
              calc S.rate ω p q hpq m * (S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y ω))
                  ≤ S.rate ω p q hpq m * (S.A ω q w * (1 - S.A ω p w) *
                      (Real.exp (8 * a * t) * Real.exp (t * Y (S.target ω p q hpq m)))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le h01) (le_of_lt hr)
                _ = Real.exp (8 * a * t) * (S.rate ω p q hpq m *
                      (S.A ω q w * (1 - S.A ω p w) * Real.exp (t * Y (S.target ω p q hpq m)))) := by ring
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero]
              have h01 : 0 ≤ S.A (S.target ω p q hpq m) p w * (1 - S.A (S.target ω p q hpq m) q w) := by
                rcases S.A_zero_one (S.target ω p q hpq m) p w with h1 | h1 <;>
                rcases S.A_zero_one (S.target ω p q hpq m) q w with h2 | h2 <;>
                  rw [h1, h2] <;> norm_num
              have hif : 0 ≤ (if S.A ω p w ≠ S.A (S.target ω p q hpq m) p w then
                  Real.exp (t * Y (S.target ω p q hpq m)) else 0) := by
                split_ifs <;> positivity
              exact mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_nonneg (le_of_lt hr) (mul_nonneg h01 hif))
          · have hr0 : S.rate ω p q hpq m = 0 := le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω p q hpq m)
            simp [hr0]
        have hrev := S.reversible p q hpq (fun ω₁ ω₂ =>
          S.A ω₂ p w * (1 - S.A ω₂ q w) * (if S.A ω₁ p w ≠ S.A ω₂ p w then Real.exp (t * Y ω₂) else 0))
        rw [hlhs]
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _)))
        rw [hrev]
        apply Finset.sum_le_sum; intro ω _
        by_cases hA : S.A ω p w = S.A ω q w
        · have h0 : S.A ω p w * (1 - S.A ω q w) = 0 := by
            rcases S.A_zero_one ω p w with h | h <;> rw [← hA, h] <;> ring
          simp [h0]
        · have h1 := S.rate_one_endpoint ω p q hpq w hwp hwq hA
          have hterm : ∀ m : S.MoveIdx, S.rate ω p q hpq m *
              (S.A ω p w * (1 - S.A ω q w) *
                (if S.A (S.target ω p q hpq m) p w ≠ S.A ω p w then Real.exp (t * Y ω) else 0)) ≤
              (if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                (S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω)) := by
            intro m
            by_cases hr : 0 < S.rate ω p q hpq m
            · by_cases hw : w ∈ S.flipped ω p q hpq m
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]; split_ifs
                · exact le_rfl
                · have h01 : 0 ≤ S.A ω p w * (1 - S.A ω q w) := by
                    rcases S.A_zero_one ω p w with h1 | h1 <;> rcases S.A_zero_one ω q w with h2 | h2 <;>
                      rw [h1, h2] <;> norm_num
                  simp only [mul_zero]
                  exact mul_nonneg (le_of_lt hr) (mul_nonneg h01 (le_of_lt (Real.exp_pos _)))
              · have hsame : S.A (S.target ω p q hpq m) p w = S.A ω p w := by
                  rw [S.target_A ω p q hpq m hr p w]
                  have hnot_p : p ∉ S.flipped ω p q hpq m := fun h =>
                    (S.flipped_active ω p q hpq m hr p h).1 rfl
                  simp [hw, hnot_p, ne_of_lt hpq]
                simp [hw, hsame]
            · have hr0 : S.rate ω p q hpq m = 0 := le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω p q hpq m)
              simp [hr0]
          calc ∑ m : S.MoveIdx, S.rate ω p q hpq m *
                (S.A ω p w * (1 - S.A ω q w) *
                  (if S.A (S.target ω p q hpq m) p w ≠ S.A ω p w then Real.exp (t * Y ω) else 0))
              ≤ ∑ m : S.MoveIdx, (if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                  (S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω)) := Finset.sum_le_sum fun m _ => hterm m
            _ = (∑ m : S.MoveIdx, if w ∈ S.flipped ω p q hpq m then S.rate ω p q hpq m else 0) *
                  (S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω)) := (Finset.sum_mul _ _ _).symm
            _ = S.A ω p w * (1 - S.A ω q w) * Real.exp (t * Y ω) := by rw [h1, one_mul]
    have h10 : ∑ ω : Ω, S.A ω y w * (1 - S.A ω z w) * Real.exp (t * Y ω) ≤
        Real.exp (8 * a * t) * ∑ ω : Ω, S.A ω z w * (1 - S.A ω y w) * Real.exp (t * Y ω) := by
      rcases lt_or_gt_of_ne hyz with hlt | hgt
      · exact (horient y z hlt hwy hwz).1
      · exact (horient z y hgt hwz hwy).2
    have hboth_nn : 0 ≤ ∑ ω : Ω, S.A ω y w * S.A ω z w * Real.exp (t * Y ω) := by
      apply Finset.sum_nonneg; intro ω _
      have h01 : 0 ≤ S.A ω y w * S.A ω z w := by
        rcases S.A_zero_one ω y w with h1 | h1 <;> rcases S.A_zero_one ω z w with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      exact mul_nonneg h01 (le_of_lt (Real.exp_pos _))
    have h1_le_exp : 1 ≤ Real.exp (8 * a * t) := Real.one_le_exp (by positivity)
    have hsplit1 : ∑ ω : Ω, S.A ω y w * Real.exp (t * Y ω) =
        (∑ ω : Ω, S.A ω y w * (1 - S.A ω z w) * Real.exp (t * Y ω)) +
        (∑ ω : Ω, S.A ω y w * S.A ω z w * Real.exp (t * Y ω)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
    have hsplit2 : ∑ ω : Ω, S.A ω z w * Real.exp (t * Y ω) =
        (∑ ω : Ω, S.A ω z w * (1 - S.A ω y w) * Real.exp (t * Y ω)) +
        (∑ ω : Ω, S.A ω y w * S.A ω z w * Real.exp (t * Y ω)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [hsplit1, hsplit2, mul_add]
    nlinarith
  -- Diameter 2 of `L(K_N)`: compare any two distinct pairs `(u₁, v₁)` and `(u₂, v₂)`!
  have hdiam2 : ∀ (t : ℝ), 0 ≤ t → ∀ (u₁ v₁ u₂ v₂ : Fin N), u₁ ≠ v₁ → u₂ ≠ v₂ →
      tiltExp Y t (fun ω => S.A ω u₁ v₁) ≤
        Real.exp (16 * a * t) * tiltExp Y t (fun ω => S.A ω u₂ v₂) := by
    intro t ht u₁ v₁ u₂ v₂ h1 h2
    have he1 : 1 ≤ Real.exp (8 * a * t) := Real.one_le_exp (by positivity)
    have hnn : ∀ x y : Fin N, 0 ≤ tiltExp Y t (fun ω => S.A ω x y) := fun x y => by
      unfold tiltExp; apply div_nonneg
      · apply Finset.sum_nonneg; intro ω _
        have hA0 : 0 ≤ S.A ω x y := by
          rcases S.A_zero_one ω x y with h | h
          · rw [h]
          · rw [h]; norm_num
        exact mul_nonneg hA0 (le_of_lt (Real.exp_pos _))
      · exact Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
    have hsymm : ∀ x y : Fin N, tiltExp Y t (fun ω => S.A ω x y) = tiltExp Y t (fun ω => S.A ω y x) := by
      intro x y; unfold tiltExp; congr 1; apply Finset.sum_congr rfl; intro ω _; dsimp only; rw [S.A_symm]
    have h16 : Real.exp (16 * a * t) = Real.exp (8 * a * t) * Real.exp (8 * a * t) := by
      rw [← Real.exp_add]; congr 1; ring
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hv : v₁ = v₂
      · subst hv; nlinarith [hnn u₁ v₁, show (1 : ℝ) ≤ Real.exp (16 * a * t) from Real.one_le_exp (by positivity)]
      · rw [hsymm u₁ v₁, hsymm u₁ v₂, h16]
        have hstep := hinc t ht v₁ v₂ u₁ hv h1 h2
        have hsq : Real.exp (8 * a * t) ≤ Real.exp (8 * a * t) * Real.exp (8 * a * t) :=
          le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) he1
        nlinarith [hnn v₂ u₁]
    · by_cases huv : u₁ = v₂
      · subst huv
        by_cases hv : v₁ = u₂
        · subst hv; rw [hsymm u₁ v₁]
          nlinarith [hnn v₁ u₁, show (1 : ℝ) ≤ Real.exp (16 * a * t) from Real.one_le_exp (by positivity)]
        · rw [hsymm u₁ v₁, h16]
          have hstep := hinc t ht v₁ u₂ u₁ hv h1 h2.symm
          have hsq : Real.exp (8 * a * t) ≤ Real.exp (8 * a * t) * Real.exp (8 * a * t) :=
            le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) he1
          nlinarith [hnn u₂ u₁]
      · -- Bridge via `(u₁, v₂)` (`u₁ ≠ v₂`)!
        have hstep1 : tiltExp Y t (fun ω => S.A ω u₁ v₁) ≤
            Real.exp (8 * a * t) * tiltExp Y t (fun ω => S.A ω u₁ v₂) := by
          by_cases hv12 : v₁ = v₂
          · subst hv12; nlinarith [hnn u₁ v₁]
          · rw [hsymm u₁ v₁, hsymm u₁ v₂]
            exact hinc t ht v₁ v₂ u₁ hv12 h1 huv
        have hstep2 : tiltExp Y t (fun ω => S.A ω u₁ v₂) ≤
            Real.exp (8 * a * t) * tiltExp Y t (fun ω => S.A ω u₂ v₂) :=
          hinc t ht u₁ u₂ v₂ hu (Ne.symm huv) h2.symm
        rw [h16, mul_assoc]
        exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.exp_pos _)))
  -- Average over all `N (N - 1)` ordered distinct pairs `(u₂, v₂)`!
  have hmarg : ∀ (t : ℝ), 0 ≤ t → ∀ u v : Fin N, u ≠ v →
      tiltExp Y t (fun ω => S.A ω u v) ≤ S.p * Real.exp (16 * a * t) := by
    intro t ht u v huv
    have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hsum_tilt : ∑ x : Fin N, ∑ y : Fin N, tiltExp Y t (fun ω => S.A ω x y) =
        (N : ℝ) * ((N : ℝ) - 1) * S.p := by
      unfold tiltExp
      simp_rw [← Finset.sum_div]
      have hswap : ∑ x : Fin N, ∑ y : Fin N, ∑ ω : Ω, S.A ω x y * Real.exp (t * Y ω) =
          ∑ ω : Ω, (∑ x : Fin N, ∑ y : Fin N, S.A ω x y) * Real.exp (t * Y ω) := by
        calc ∑ x : Fin N, ∑ y : Fin N, ∑ ω : Ω, S.A ω x y * Real.exp (t * Y ω)
            = ∑ x : Fin N, ∑ ω : Ω, ∑ y : Fin N, S.A ω x y * Real.exp (t * Y ω) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ω : Ω, ∑ x : Fin N, ∑ y : Fin N, S.A ω x y * Real.exp (t * Y ω) := Finset.sum_comm
          _ = ∑ ω : Ω, (∑ x : Fin N, ∑ y : Fin N, S.A ω x y) * Real.exp (t * Y ω) := by
              apply Finset.sum_congr rfl; intro ω _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul]
      rw [hswap]
      simp_rw [S.sum_A_eq, ← Finset.mul_sum]
      have hZ_ne : (∑ ω : Ω, Real.exp (t * Y ω)) ≠ 0 :=
        ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
      field_simp [hZ_ne]
    have hle_sum : (N : ℝ) * ((N : ℝ) - 1) * tiltExp Y t (fun ω => S.A ω u v) ≤
        Real.exp (16 * a * t) * ∑ x : Fin N, ∑ y : Fin N, tiltExp Y t (fun ω => S.A ω x y) := by
      have hlhs : (N : ℝ) * ((N : ℝ) - 1) * tiltExp Y t (fun ω => S.A ω u v) =
          ∑ x : Fin N, ∑ y : Fin N, (if x = y then (0 : ℝ) else tiltExp Y t (fun ω => S.A ω u v)) := by
        have hrow : ∀ x : Fin N, ∑ y : Fin N,
            (if x = y then (0 : ℝ) else tiltExp Y t (fun ω => S.A ω u v)) =
            ((N : ℝ) - 1) * tiltExp Y t (fun ω => S.A ω u v) := by
          intro x
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), ite_eq_left_of_eq_true _ _ (eq_true rfl), add_zero]
          have heq : ∑ y ∈ Finset.univ.erase x,
              (if x = y then (0 : ℝ) else tiltExp Y t (fun ω => S.A ω u v)) =
              ∑ _y ∈ Finset.univ.erase x, tiltExp Y t (fun ω => S.A ω u v) :=
            Finset.sum_congr rfl fun y hy => ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hy).symm)
          rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
            Nat.cast_one]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hlhs, Finset.mul_sum]
      apply Finset.sum_le_sum; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro y _
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        unfold tiltExp; simp [S.A_diag]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]; exact hdiam2 t ht u v x y huv hxy
    rw [hsum_tilt] at hle_sum
    nlinarith
  refine ⟨hmarg, fun hc_nn t ht => ?_⟩
  -- Integrate `d/ds log(unifMgf Y s) = tiltExp Y s Y ≤ p * ((1/2) ∑ c) * exp(16 a s)` from `0` to `t`!
  set Csum : ℝ := (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, c u v
  let G : ℝ → ℝ := fun s => S.p * Csum * (Real.exp (16 * a * s) - 1) / (16 * a)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (S.p * Csum * Real.exp (16 * a * s)) s := by
    intro s
    have h1 : HasDerivAt (fun x => 16 * a * x) (16 * a) s := by
      simpa using (hasDerivAt_id s).const_mul (16 * a)
    have h2 : HasDerivAt (fun x => Real.exp (16 * a * x) - 1) (Real.exp (16 * a * s) * (16 * a)) s :=
      h1.exp.sub_const 1
    have h3 : HasDerivAt G (S.p * Csum * (Real.exp (16 * a * s) * (16 * a)) / (16 * a)) s :=
      (h2.const_mul (S.p * Csum)).div_const (16 * a)
    have h16a : (16 * a : ℝ) ≠ 0 := by positivity
    convert h3 using 1; field_simp [h16a]
  have hderiv_le : ∀ s ∈ Set.Icc (0 : ℝ) t,
      tiltExp Y s Y ≤ S.p * Csum * Real.exp (16 * a * s) := by
    intro s hs
    have hlin : tiltExp Y s Y = (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N,
        c u v * tiltExp Y s (fun ω => S.A ω u v) := by
      unfold tiltExp
      have hnum : ∑ ω : Ω, Y ω * Real.exp (s * Y ω) =
          (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, c u v * ∑ ω : Ω, S.A ω u v * Real.exp (s * Y ω) := by
        have h1 : ∀ ω : Ω, Y ω * Real.exp (s * Y ω) =
            (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, c u v * (S.A ω u v * Real.exp (s * Y ω)) := by
          intro ω; dsimp only [Y, pairInner]; rw [mul_assoc, Finset.sum_mul]; congr 1
          apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro v _; ring
        rw [Finset.sum_congr rfl (fun ω _ => h1 ω), ← Finset.mul_sum]
        congr 1
        calc ∑ ω : Ω, ∑ u : Fin N, ∑ v : Fin N, c u v * (S.A ω u v * Real.exp (s * Y ω))
            = ∑ u : Fin N, ∑ ω : Ω, ∑ v : Fin N, c u v * (S.A ω u v * Real.exp (s * Y ω)) := Finset.sum_comm
          _ = ∑ u : Fin N, ∑ v : Fin N, ∑ ω : Ω, c u v * (S.A ω u v * Real.exp (s * Y ω)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u : Fin N, ∑ v : Fin N, c u v * ∑ ω : Ω, S.A ω u v * Real.exp (s * Y ω) := by
              apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
              rw [Finset.mul_sum]
      rw [hnum, mul_div_assoc, Finset.sum_div]
      congr 1; apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro v _; rw [mul_div_assoc]
    rw [hlin]
    calc (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, c u v * tiltExp Y s (fun ω => S.A ω u v)
        ≤ (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, c u v * (S.p * Real.exp (16 * a * s)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          by_cases huv : u = v
          · subst huv; rw [hc.2]; simp
          · exact mul_le_mul_of_nonneg_left (hmarg s hs.1 u v huv) (hc_nn u v)
      _ = S.p * Csum * Real.exp (16 * a * s) := by
          simp_rw [← Finset.sum_mul]; dsimp only [Csum]; ring
  have hmvt := mvt_sub_le_of_deriv_le ht
    (fun s _ => hasDerivAt_log_unifMgf Y s)
    (fun s _ => hG_deriv s)
    hderiv_le
  have hlog0 : Real.log (unifMgf Y 0) = 0 := by rw [unifMgf_zero, Real.log_one]
  have hG0 : G 0 = 0 := by dsimp only [G]; simp
  rw [hlog0, hG0, sub_zero, sub_zero] at hmvt
  exact hmvt

/-- Explicit absolute Bernstein constant `c_B := 1 / (64 * exp 16) > 0`. -/
noncomputable def bernsteinConst : ℝ := 1 / (64 * Real.exp 16)

lemma bernsteinConst_pos : 0 < bernsteinConst := by
  unfold bernsteinConst; positivity

/-- **Proposition A.4(ii) (`prop:app-bernstein`):** Common two-sided Bernstein concentration
    in ANY `ReversibleSwitchSystem N Ω` (`N ≥ 3`, nonempty `Ω`, `E[A_{uv}] = p` for `u ≠ v`)!
    In particular, applies identically to `Ω_i(N)` and `Ω^{reg}_{I,q}(N)`. -/
theorem prop_A4_bernstein {N : ℕ} (hN : 3 ≤ N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : ReversibleSwitchSystem N Ω)
    (hmean : ∀ u v : Fin N, u ≠ v → unifExp (fun ω => S.A ω u v) = S.p)
    {c : Fin N → Fin N → ℝ} (hc : IsSymZeroDiag c)
    {a : ℝ} (ha : 0 < a) (hca : ∀ u v, |c u v| ≤ a)
    {u : ℝ} (hu : 0 < u) :
    let Y : Ω → ℝ := fun ω => pairInner c (S.A ω)
    unifProb (fun ω => u ≤ |Y ω - unifExp Y|) ≤
      2 * Real.exp (-bernsteinConst *
        min (if S.p * pairNormSq c = 0 then u / a else u ^ 2 / (S.p * pairNormSq c)) (u / a)) := by
  classical
  intro Y
  -- Core one-sided MGF bound for ANY symmetric zero-diagonal `d` with `|d| ≤ a`:
  have honesided : ∀ (d : Fin N → Fin N → ℝ), IsSymZeroDiag d → (∀ x y, |d x y| ≤ a) →
      let Z : Ω → ℝ := fun ω => pairInner d (S.A ω)
      unifProb (fun ω => u ≤ Z ω - unifExp Z) ≤
        Real.exp (-bernsteinConst *
          min (if S.p * pairNormSq d = 0 then u / a else u ^ 2 / (S.p * pairNormSq d)) (u / a)) := by
    intro d hd hda Z
    set g := lineLaplacianInv d
    have hg_sym : IsSymZeroDiag g := lineLaplacianInv_symZeroDiag hd
    let F : Ω → ℝ := fun ω => pairInner g (S.A ω)
    -- Step 1: `E[Z] = pairMean d * N * (N - 1) * p / 2`, so `pairInner g (D (A ω)) = Z ω - E[Z]`!
    have hEZ : unifExp Z = (1 / 2 : ℝ) * (N : ℝ) * ((N : ℝ) - 1) * S.p * pairMean d := by
      unfold unifExp Z pairInner
      rw [← Finset.mul_sum]
      have hswap : ∑ ω : Ω, ∑ x : Fin N, ∑ y : Fin N, d x y * S.A ω x y =
          ∑ x : Fin N, ∑ y : Fin N, d x y * ∑ ω : Ω, S.A ω x y := by
        calc ∑ ω : Ω, ∑ x : Fin N, ∑ y : Fin N, d x y * S.A ω x y
            = ∑ x : Fin N, ∑ ω : Ω, ∑ y : Fin N, d x y * S.A ω x y := Finset.sum_comm
          _ = ∑ x : Fin N, ∑ y : Fin N, ∑ ω : Ω, d x y * S.A ω x y :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x : Fin N, ∑ y : Fin N, d x y * ∑ ω : Ω, S.A ω x y := by
              apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
              rw [Finset.mul_sum]
      rw [hswap, mul_div_assoc, Finset.sum_div]
      have hterm : ∀ x y : Fin N, d x y * (∑ ω : Ω, S.A ω x y) / (Fintype.card Ω : ℝ) = d x y * S.p := by
        intro x y
        rw [mul_div_assoc]
        by_cases hxy : x = y
        · subst hxy; rw [hd.2]; ring
        · change d x y * unifExp (fun ω => S.A ω x y) = d x y * S.p
          rw [hmean x y hxy]
      have h2 : ∑ x : Fin N, (∑ y : Fin N, d x y * ∑ ω : Ω, S.A ω x y) / (Fintype.card Ω : ℝ) =
          (∑ x : Fin N, ∑ y : Fin N, d x y) * S.p := by
        simp_rw [Finset.sum_div, hterm, ← Finset.sum_mul]
      rw [h2]
      unfold pairMean
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hN0, hN1]
    have hdrift_eq : ∀ ω : Ω, pairInner g (lineLaplacian (S.A ω)) = Z ω - unifExp Z := by
      intro ω
      have hA_sym : IsSymZeroDiag (S.A ω) := ⟨S.A_symm ω, S.A_diag ω⟩
      have hsymm : pairInner g (lineLaplacian (S.A ω)) = pairInner (lineLaplacian g) (S.A ω) := by
        rw [lineLaplacian_quad_eq hg_sym hA_sym]
        have hcomm : pairInner (lineLaplacian g) (S.A ω) = pairInner (S.A ω) (lineLaplacian g) := by
          unfold pairInner; congr 1; apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _; ring
        rw [hcomm, lineLaplacian_quad_eq hA_sym hg_sym]
        congr 1; apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _
        apply Finset.sum_congr rfl; intro w _; split_ifs <;> ring
      rw [hsymm]
      have hinv : ∀ x y, lineLaplacian g x y = pairCenter d x y := lineLaplacian_inv_spec hN hd
      unfold pairInner Z
      simp_rw [hinv]
      have ht : ∀ x y : Fin N, pairCenter d x y * S.A ω x y = d x y * S.A ω x y - pairMean d * S.A ω x y := by
        intro x y; unfold pairCenter; split_ifs with h
        · subst h; rw [S.A_diag]; ring
        · ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, S.sum_A_eq]
      rw [hEZ]; unfold pairInner; ring
    -- Step 2: Drift bound for `0 ≤ t ≤ 1 / a`:
    -- `tiltExp Z t Z - unifExp Z ≤ 8 * exp 16 * t * S.p * pairNormSq d`!
    have hdrift_bound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / a →
        tiltExp Z t Z - unifExp Z ≤ 8 * Real.exp 16 * t * S.p * pairNormSq d := by
      intro t ht hta
      have hZ_pos : 0 < ∑ ω : Ω, Real.exp (t * Z ω) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      -- Express `tiltExp Z t Z - unifExp Z = (1 / (2 Z_t)) ∑_ω ∑_{y<z} ∑_m r_m (F ω - F ω') (e^{t Z ω} - e^{t Z ω'})`
      have hrep : tiltExp Z t Z - unifExp Z =
          ((1 / 2 : ℝ) * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
            if hyz : y < z then
              ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                (F ω - F (S.target ω y z hyz m)) *
                (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))
            else 0) / (∑ ω : Ω, Real.exp (t * Z ω)) := by
        unfold tiltExp
        have hlhs : (∑ ω : Ω, Z ω * Real.exp (t * Z ω)) / (∑ ω : Ω, Real.exp (t * Z ω)) - unifExp Z =
            (∑ ω : Ω, (Z ω - unifExp Z) * Real.exp (t * Z ω)) / (∑ ω : Ω, Real.exp (t * Z ω)) := by
          have hnum : ∑ ω : Ω, (Z ω - unifExp Z) * Real.exp (t * Z ω) =
              (∑ ω : Ω, Z ω * Real.exp (t * Z ω)) - unifExp Z * ∑ ω : Ω, Real.exp (t * Z ω) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hnum, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hZ_pos)]
        rw [hlhs]; congr 1
        have h1 : ∑ ω : Ω, (Z ω - unifExp Z) * Real.exp (t * Z ω) =
            ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) * Real.exp (t * Z ω)
              else 0 := by
          apply Finset.sum_congr rfl; intro ω _
          rw [← hdrift_eq ω, ← (lemma_A3_move_identities S hg_sym ω).1, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro z _
          split_ifs with hyz
          · rw [Finset.sum_mul]
          · ring
        have h2 : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                  Real.exp (t * Z (S.target ω y z hyz m))
              else 0) =
            -(∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) * Real.exp (t * Z ω)
              else 0) := by
          -- Swap sums to put `y, z` outside `ω` and apply `S.reversible`!
          have hswap : ∀ (H : Ω → (y z : Fin N) → y < z → S.MoveIdx → ℝ),
              ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ m : S.MoveIdx, H ω y z hyz m else 0) =
              ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ ω : Ω, ∑ m : S.MoveIdx, H ω y z hyz m else 0) := by
            intro H
            calc ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ m, H ω y z hyz m else 0)
                = ∑ y : Fin N, ∑ ω : Ω, ∑ z : Fin N, (if hyz : y < z then ∑ m, H ω y z hyz m else 0) := Finset.sum_comm
              _ = ∑ y : Fin N, ∑ z : Fin N, ∑ ω : Ω, (if hyz : y < z then ∑ m, H ω y z hyz m else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ ω : Ω, ∑ m, H ω y z hyz m else 0) := by
                  apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _
                  split_ifs <;> simp
          rw [hswap, hswap, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro z _
          split_ifs with hyz
          · have hrev := S.reversible y z hyz (fun ω₁ ω₂ => (F ω₁ - F ω₂) * Real.exp (t * Z ω₂))
            simp_rw [mul_assoc] at hrev ⊢
            rw [hrev, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro ω _
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro m _; ring
          · ring
        have hcomb : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
            (if hyz : y < z then
              ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))
            else 0) =
          (∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
            if hyz : y < z then
              ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) * Real.exp (t * Z ω)
            else 0) -
          (∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
            if hyz : y < z then
              ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                Real.exp (t * Z (S.target ω y z hyz m))
            else 0) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ω _
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z _
          split_ifs with hyz
          · rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m _; ring
          · ring
        rw [hcomb, h2, h1]; ring
      rw [hrep]
      -- Now bound the numerator using `abs_exp_sub_exp_le` + reversibility + Cauchy–Schwarz!
      let QF : Ω → ℝ := fun ω => ∑ y : Fin N, ∑ z : Fin N,
        if hyz : y < z then ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) ^ 2 else 0
      let QZ : Ω → ℝ := fun ω => ∑ y : Fin N, ∑ z : Fin N,
        if hyz : y < z then ∑ m : S.MoveIdx, S.rate ω y z hyz m * (Z ω - Z (S.target ω y z hyz m)) ^ 2 else 0
      have hQF_nn : ∀ ω, 0 ≤ QF ω := fun ω => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => by
        split_ifs with hyz
        · exact Finset.sum_nonneg fun m _ => mul_nonneg (S.rate_nonneg ω y z hyz m) (sq_nonneg _)
        · exact le_rfl
      have hQZ_nn : ∀ ω, 0 ≤ QZ ω := fun ω => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => by
        split_ifs with hyz
        · exact Finset.sum_nonneg fun m _ => mul_nonneg (S.rate_nonneg ω y z hyz m) (sq_nonneg _)
        · exact le_rfl
      have hnum_le : (1 / 2 : ℝ) * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
            (if hyz : y < z then
              ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))
            else 0) ≤
          (t / 2 : ℝ) * Real.sqrt ((∑ ω : Ω, QF ω * Real.exp (t * Z ω)) *
            (∑ ω : Ω, QZ ω * Real.exp (t * Z ω))) := by
        -- First apply `abs_exp_sub_exp_le` pointwise, then collapse `e^{t Z ω} + e^{t Z ω'}` to `2 e^{t Z ω}` by `S.reversible`,
        -- then Cauchy–Schwarz!
        have hstep1 : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                  (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))
              else 0) ≤
            (t / 2 : ℝ) * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                  |Z ω - Z (S.target ω y z hyz m)| * (Real.exp (t * Z ω) + Real.exp (t * Z (S.target ω y z hyz m)))
              else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro ω _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro z _
          split_ifs with hyz
          · rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro m _
            have hr := S.rate_nonneg ω y z hyz m
            have hexp := abs_exp_sub_exp_le (t * Z ω) (t * Z (S.target ω y z hyz m))
            have htz : |t * Z ω - t * Z (S.target ω y z hyz m)| = t * |Z ω - Z (S.target ω y z hyz m)| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg ht]
            rw [htz] at hexp
            calc S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                  (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))
                ≤ |S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                    (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))| := le_abs_self _
              _ = S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                    |Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m))| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hr]
              _ ≤ S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                    ((1 / 2 : ℝ) * (t * |Z ω - Z (S.target ω y z hyz m)|) *
                      (Real.exp (t * Z ω) + Real.exp (t * Z (S.target ω y z hyz m)))) :=
                  mul_le_mul_of_nonneg_left hexp (mul_nonneg hr (abs_nonneg _))
              _ = (t / 2 : ℝ) * (S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                    |Z ω - Z (S.target ω y z hyz m)| *
                    (Real.exp (t * Z ω) + Real.exp (t * Z (S.target ω y z hyz m)))) := by ring
          · ring_nf; exact le_rfl
        have hstep2 : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                  |Z ω - Z (S.target ω y z hyz m)| * (Real.exp (t * Z ω) + Real.exp (t * Z (S.target ω y z hyz m)))
              else 0) =
            2 * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                  |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
              else 0) := by
          have hswap : ∀ (H : Ω → (y z : Fin N) → y < z → S.MoveIdx → ℝ),
              ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ m : S.MoveIdx, H ω y z hyz m else 0) =
              ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ ω : Ω, ∑ m : S.MoveIdx, H ω y z hyz m else 0) := by
            intro H
            calc ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ m, H ω y z hyz m else 0)
                = ∑ y : Fin N, ∑ ω : Ω, ∑ z : Fin N, (if hyz : y < z then ∑ m, H ω y z hyz m else 0) := Finset.sum_comm
              _ = ∑ y : Fin N, ∑ z : Fin N, ∑ ω : Ω, (if hyz : y < z then ∑ m, H ω y z hyz m else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ y : Fin N, ∑ z : Fin N, (if hyz : y < z then ∑ ω : Ω, ∑ m, H ω y z hyz m else 0) := by
                  apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _
                  split_ifs <;> simp
          rw [hswap, hswap, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z _
          split_ifs with hyz
          · have hrev := S.reversible y z hyz
              (fun ω₁ ω₂ => |F ω₁ - F ω₂| * |Z ω₁ - Z ω₂| * Real.exp (t * Z ω₂))
            have hpart : ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                |F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| *
                (Real.exp (t * Z ω) + Real.exp (t * Z (S.target ω y z hyz m))) =
              (∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                (|F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω))) +
              (∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                (|F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| *
                  Real.exp (t * Z (S.target ω y z hyz m)))) := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ω _
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _; ring
            rw [hpart, hrev]
            have hsymm2 : ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                (|F (S.target ω y z hyz m) - F ω| * |Z (S.target ω y z hyz m) - Z ω| * Real.exp (t * Z ω)) =
              ∑ ω : Ω, ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                (|F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)) := by
              apply Finset.sum_congr rfl; intro ω _; apply Finset.sum_congr rfl; intro m _
              rw [abs_sub_comm (F _), abs_sub_comm (Z _)]
            rw [hsymm2]; simp_rw [mul_assoc]; ring
          · ring
        -- Cauchy–Schwarz via AM–GM (`2 √(AB) = inf_{s > 0} (s A + s⁻¹ B)`, or direct `sq_le_mul_of_nonneg`):
        have hstep3 : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                  |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
              else 0) ≤
            Real.sqrt ((∑ ω : Ω, QF ω * Real.exp (t * Z ω)) *
              (∑ ω : Ω, QZ ω * Real.exp (t * Z ω))) := by
          set A := ∑ ω : Ω, QF ω * Real.exp (t * Z ω)
          set B := ∑ ω : Ω, QZ ω * Real.exp (t * Z ω)
          have hA_nn : 0 ≤ A := Finset.sum_nonneg fun ω _ => mul_nonneg (hQF_nn ω) (le_of_lt (Real.exp_pos _))
          have hB_nn : 0 ≤ B := Finset.sum_nonneg fun ω _ => mul_nonneg (hQZ_nn ω) (le_of_lt (Real.exp_pos _))
          -- For every `λ > 0`, `2 * LHS ≤ λ * A + λ⁻¹ * B`!
          have hquad : ∀ lam : ℝ, 0 < lam →
              2 * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
                (if hyz : y < z then
                  ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                    |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
                else 0) ≤ lam * A + lam⁻¹ * B := by
            intro lam hlam
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_le_sum; intro ω _
            dsimp only [QF, QZ]
            conv_lhs => rw [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_le_sum; intro y _
            conv_lhs => rw [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_le_sum; intro z _
            split_ifs with hyz
            · conv_lhs => rw [Finset.mul_sum]
              conv_rhs => rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_le_sum; intro m _
              have hr := S.rate_nonneg ω y z hyz m
              have he := le_of_lt (Real.exp_pos (t * Z ω))
              have hsq : 0 ≤ (Real.sqrt lam * |F ω - F (S.target ω y z hyz m)| -
                  (Real.sqrt lam)⁻¹ * |Z ω - Z (S.target ω y z hyz m)|) ^ 2 := sq_nonneg _
              have hsq_exp : 2 * |F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| ≤
                  lam * (F ω - F (S.target ω y z hyz m)) ^ 2 +
                  lam⁻¹ * (Z ω - Z (S.target ω y z hyz m)) ^ 2 := by
                have hsl : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
                have hsl_inv : (Real.sqrt lam)⁻¹ ^ 2 = lam⁻¹ := by rw [inv_pow, hsl]
                have hsl_mul : Real.sqrt lam * (Real.sqrt lam)⁻¹ = 1 :=
                  mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hlam))
                have h1 : (Real.sqrt lam * |F ω - F (S.target ω y z hyz m)| -
                    (Real.sqrt lam)⁻¹ * |Z ω - Z (S.target ω y z hyz m)|) ^ 2 =
                  lam * (F ω - F (S.target ω y z hyz m)) ^ 2 +
                  lam⁻¹ * (Z ω - Z (S.target ω y z hyz m)) ^ 2 -
                  2 * |F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| := by
                  calc (Real.sqrt lam * |F ω - F (S.target ω y z hyz m)| -
                        (Real.sqrt lam)⁻¹ * |Z ω - Z (S.target ω y z hyz m)|) ^ 2
                      = Real.sqrt lam ^ 2 * |F ω - F (S.target ω y z hyz m)| ^ 2 +
                        (Real.sqrt lam)⁻¹ ^ 2 * |Z ω - Z (S.target ω y z hyz m)| ^ 2 -
                        2 * (Real.sqrt lam * (Real.sqrt lam)⁻¹) *
                          |F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| := by ring
                    _ = lam * (F ω - F (S.target ω y z hyz m)) ^ 2 +
                        lam⁻¹ * (Z ω - Z (S.target ω y z hyz m)) ^ 2 -
                        2 * |F ω - F (S.target ω y z hyz m)| * |Z ω - Z (S.target ω y z hyz m)| := by
                        rw [hsl, hsl_inv, hsl_mul, sq_abs, sq_abs]; ring
                linarith
              have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_exp he) hr
              linarith
            · simp
          by_cases hA0 : A = 0
          · -- Take `lam → ∞` (for any `ε > 0`, pick `lam = B / ε + 1`):
            have hLHS_le0 : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
                (if hyz : y < z then
                  ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                    |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
                else 0) ≤ 0 := by
              by_contra hpos; push Not at hpos
              set L := ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
                (if hyz : y < z then
                  ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                    |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
                else 0)
              have hq := hquad ((B + 1) / L) (by positivity)
              rw [hA0, mul_zero, zero_add] at hq
              have h1 : ((B + 1) / L)⁻¹ * B = L * B / (B + 1) := by field_simp [ne_of_gt hpos]
              rw [h1] at hq
              have h2 : L * B / (B + 1) < L := by
                rw [div_lt_iff₀ (by linarith)]; nlinarith
              linarith
            rw [hA0, zero_mul, Real.sqrt_zero]; exact hLHS_le0
          · by_cases hB0 : B = 0
            · have hLHS_le0 : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
                  (if hyz : y < z then
                    ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                      |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
                  else 0) ≤ 0 := by
                by_contra hpos; push Not at hpos
                set L := ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
                  (if hyz : y < z then
                    ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                      |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
                  else 0)
                have hq := hquad (L / (A + 1)) (by positivity)
                rw [hB0, mul_zero, add_zero] at hq
                have h2 : L / (A + 1) * A < L := by
                  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
                linarith
              rw [hB0, mul_zero, Real.sqrt_zero]; exact hLHS_le0
            · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
              have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
              have hq := hquad (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hB_pos hA_pos))
              have hval : Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B = 2 * Real.sqrt (A * B) := by
                rw [Real.sqrt_div (le_of_lt hB_pos), inv_div]
                have h1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt (A * B) := by
                  rw [Real.sqrt_mul (le_of_lt hA_pos)]
                  have hsA : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
                  have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hA_pos)
                  field_simp [hsA]; linarith
                have h2 : Real.sqrt A / Real.sqrt B * B = Real.sqrt (A * B) := by
                  rw [Real.sqrt_mul (le_of_lt hA_pos)]
                  have hsB : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB_pos)
                  have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt (le_of_lt hB_pos)
                  field_simp [hsB]; linarith
                linarith
              linarith
        have hstep12 : (1 / 2 : ℝ) * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                  (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))
              else 0) ≤
            (t / 2 : ℝ) * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * |F ω - F (S.target ω y z hyz m)| *
                  |Z ω - Z (S.target ω y z hyz m)| * Real.exp (t * Z ω)
              else 0) := by
          have := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [hstep2] at this; linarith
        exact hstep12.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))
      -- Bound `tiltExp Z t QF` and `tiltExp Z t QZ` via `lemma_A3_move_identities` + `prop_A4_tilt_marginal`!
      have hmarg := (prop_A4_tilt_marginal_and_nonneg_mgf (by omega : 2 ≤ N) S hd ha hda).1 t ht
      have hQ_bound : ∀ (h : Fin N → Fin N → ℝ), IsSymZeroDiag h →
          tiltExp Z t (fun ω => ∑ y : Fin N, ∑ z : Fin N,
            if hyz : y < z then
              ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                (pairInner h (S.A ω) - pairInner h (S.A (S.target ω y z hyz m))) ^ 2
            else 0) ≤
          8 * S.p * Real.exp (16 * a * t) * pairInner h (lineLaplacian h) := by
        intro h hh
        have h1 : tiltExp Z t (fun ω => ∑ y : Fin N, ∑ z : Fin N,
              if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m *
                  (pairInner h (S.A ω) - pairInner h (S.A (S.target ω y z hyz m))) ^ 2
              else 0) ≤
            tiltExp Z t (fun ω => 4 * ∑ y : Fin N, ∑ z : Fin N,
              if y < z then
                ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                  (h y w - h z w) ^ 2 * (S.A ω y w + S.A ω z w) else 0)
              else 0) := by
          unfold tiltExp
          apply div_le_div_of_nonneg_right _ (le_of_lt hZ_pos)
          apply Finset.sum_le_sum; intro ω _
          exact mul_le_mul_of_nonneg_right (lemma_A3_move_identities S hh ω).2 (le_of_lt (Real.exp_pos _))
        refine h1.trans ?_
        -- Pull linear sums out of `tiltExp` and apply `hmarg` to `S.A ω y w + S.A ω z w`!
        unfold tiltExp
        have hlin : (∑ ω : Ω, (4 * ∑ y : Fin N, ∑ z : Fin N,
              if y < z then
                ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                  (h y w - h z w) ^ 2 * (S.A ω y w + S.A ω z w) else 0)
              else 0) * Real.exp (t * Z ω)) / (∑ ω : Ω, Real.exp (t * Z ω)) =
            4 * ∑ y : Fin N, ∑ z : Fin N,
              if y < z then
                ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                  (h y w - h z w) ^ 2 *
                    (tiltExp Z t (fun ω => S.A ω y w) + tiltExp Z t (fun ω => S.A ω z w))
                else 0)
              else 0 := by
          have hpull : ∀ ω : Ω, (4 * ∑ y : Fin N, ∑ z : Fin N,
                if y < z then
                  ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                    (h y w - h z w) ^ 2 * (S.A ω y w + S.A ω z w) else 0)
                else 0) * Real.exp (t * Z ω) =
              4 * ∑ y : Fin N, ∑ z : Fin N,
                if y < z then
                  ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                    (h y w - h z w) ^ 2 * ((S.A ω y w + S.A ω z w) * Real.exp (t * Z ω)) else 0)
                else 0 := by
            intro ω; rw [mul_assoc, Finset.sum_mul]; congr 1
            apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro z _; split_ifs with hyz
            · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro w _; split_ifs <;> ring
            · ring
          simp_rw [hpull, ← Finset.mul_sum, mul_div_assoc]
          congr 1
          have hcomm1 : ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
                (if y < z then
                  ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                    (h y w - h z w) ^ 2 * ((S.A ω y w + S.A ω z w) * Real.exp (t * Z ω)) else 0)
                else 0) =
              ∑ y : Fin N, ∑ z : Fin N,
                (if y < z then
                  ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                    (h y w - h z w) ^ 2 * (∑ ω : Ω, (S.A ω y w + S.A ω z w) * Real.exp (t * Z ω)) else 0)
                else 0) := by
            calc _ = ∑ y : Fin N, ∑ ω : Ω, ∑ z : Fin N, _ := Finset.sum_comm
              _ = ∑ y : Fin N, ∑ z : Fin N, ∑ ω : Ω, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := by
                apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _
                split_ifs with hyz
                · rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro w _
                  split_ifs with hw
                  · rw [← Finset.mul_sum]
                  · simp
                · simp
          rw [hcomm1, Finset.sum_div]
          apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro z _
          split_ifs with hyz
          · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro w _
            split_ifs with hw
            · rw [mul_div_assoc]; congr 1
              unfold tiltExp; rw [← add_div, ← Finset.sum_add_distrib]
              congr 1; apply Finset.sum_congr rfl; intro ω _; ring
            · simp
          · simp
        rw [hlin, lineLaplacian_quad_eq_lt hh hh]
        have hsum_le : ∑ y : Fin N, ∑ z : Fin N,
            (if y < z then
              ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
                (h y w - h z w) ^ 2 *
                  (tiltExp Z t (fun ω => S.A ω y w) + tiltExp Z t (fun ω => S.A ω z w))
              else 0)
            else 0) ≤
            (2 * S.p * Real.exp (16 * a * t)) * ∑ y : Fin N, ∑ z : Fin N,
              (if y < z then
                ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then (h y w - h z w) * (h y w - h z w) else 0)
              else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro y _
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z _
          split_ifs with hyz
          · rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro w _
            split_ifs with hw
            · have h1 := hmarg y w hw.1.symm
              have h2 := hmarg z w hw.2.symm
              rw [← sq]
              calc (h y w - h z w) ^ 2 * (tiltExp Z t (fun ω => S.A ω y w) + tiltExp Z t (fun ω => S.A ω z w))
                  ≤ (h y w - h z w) ^ 2 * (2 * S.p * Real.exp (16 * a * t)) :=
                    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
                _ = 2 * S.p * Real.exp (16 * a * t) * (h y w - h z w) ^ 2 := by ring
            · simp
          · simp
        linarith
      have hQF_b := hQ_bound g hg_sym
      have hQZ_b := hQ_bound d hd
      have hspec := lemma_A3_line_laplacian_spectral hN hd
      have hQF_le : tiltExp Z t QF ≤ 8 * S.p * Real.exp (16 * a * t) * (pairNormSq d / (N : ℝ)) :=
        hQF_b.trans (mul_le_mul_of_nonneg_left hspec.1 (by positivity [S.p_nonneg]))
      have hQZ_le : tiltExp Z t QZ ≤ 8 * S.p * Real.exp (16 * a * t) * (2 * (N : ℝ) * pairNormSq d) :=
        hQZ_b.trans (mul_le_mul_of_nonneg_left hspec.2 (by positivity [S.p_nonneg]))
      have hQF_t_nn : 0 ≤ tiltExp Z t QF := by
        unfold tiltExp; exact div_nonneg (Finset.sum_nonneg fun ω _ =>
          mul_nonneg (hQF_nn ω) (le_of_lt (Real.exp_pos _))) (le_of_lt hZ_pos)
      have hQZ_t_nn : 0 ≤ tiltExp Z t QZ := by
        unfold tiltExp; exact div_nonneg (Finset.sum_nonneg fun ω _ =>
          mul_nonneg (hQZ_nn ω) (le_of_lt (Real.exp_pos _))) (le_of_lt hZ_pos)
      have hprod_le : tiltExp Z t QF * tiltExp Z t QZ ≤
          (16 * S.p * Real.exp (16 * a * t) * pairNormSq d) ^ 2 := by
        have hN_ne : (N : ℝ) ≠ 0 := by positivity
        have h1 : (8 * S.p * Real.exp (16 * a * t) * (pairNormSq d / (N : ℝ))) *
            (8 * S.p * Real.exp (16 * a * t) * (2 * (N : ℝ) * pairNormSq d)) =
            128 * (S.p * Real.exp (16 * a * t) * pairNormSq d) ^ 2 := by
          field_simp [hN_ne]; ring
        have h2 : 128 * (S.p * Real.exp (16 * a * t) * pairNormSq d) ^ 2 ≤
            (16 * S.p * Real.exp (16 * a * t) * pairNormSq d) ^ 2 := by
          have : 0 ≤ (S.p * Real.exp (16 * a * t) * pairNormSq d) ^ 2 := sq_nonneg _
          nlinarith
        exact (mul_le_mul hQF_le hQZ_le hQZ_t_nn (by positivity [S.p_nonneg, pairNormSq_nonneg d])).trans
          (h1 ▸ h2)
      have hsqrt_le : Real.sqrt (tiltExp Z t QF * tiltExp Z t QZ) ≤
          16 * S.p * Real.exp (16 * a * t) * pairNormSq d := by
        have hnn : 0 ≤ 16 * S.p * Real.exp (16 * a * t) * pairNormSq d :=
          by positivity [S.p_nonneg, pairNormSq_nonneg d]
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hprod_le
      have hdiv_sqrt : Real.sqrt ((∑ ω : Ω, QF ω * Real.exp (t * Z ω)) *
            (∑ ω : Ω, QZ ω * Real.exp (t * Z ω))) / (∑ ω : Ω, Real.exp (t * Z ω)) =
          Real.sqrt (tiltExp Z t QF * tiltExp Z t QZ) := by
        unfold tiltExp
        conv_lhs => rw [← Real.sqrt_mul_self (le_of_lt hZ_pos)]
        rw [← Real.sqrt_div (mul_nonneg
          (Finset.sum_nonneg fun ω _ => mul_nonneg (hQF_nn ω) (le_of_lt (Real.exp_pos _)))
          (Finset.sum_nonneg fun ω _ => mul_nonneg (hQZ_nn ω) (le_of_lt (Real.exp_pos _))))]
        congr 1; rw [div_mul_div_comm]
      have hexp16 : Real.exp (16 * a * t) ≤ Real.exp 16 :=
        Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hta (le_of_lt ha); field_simp [ne_of_gt ha] at this; linarith)
      calc ((1 / 2 : ℝ) * ∑ ω : Ω, ∑ y : Fin N, ∑ z : Fin N,
              (if hyz : y < z then
                ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) *
                  (Real.exp (t * Z ω) - Real.exp (t * Z (S.target ω y z hyz m)))
              else 0)) / (∑ ω : Ω, Real.exp (t * Z ω))
          ≤ ((t / 2 : ℝ) * Real.sqrt ((∑ ω : Ω, QF ω * Real.exp (t * Z ω)) *
              (∑ ω : Ω, QZ ω * Real.exp (t * Z ω)))) / (∑ ω : Ω, Real.exp (t * Z ω)) :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hZ_pos)
        _ = (t / 2 : ℝ) * Real.sqrt (tiltExp Z t QF * tiltExp Z t QZ) := by
            rw [mul_div_assoc, hdiv_sqrt]
        _ ≤ (t / 2 : ℝ) * (16 * S.p * Real.exp (16 * a * t) * pairNormSq d) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ ≤ (t / 2 : ℝ) * (16 * S.p * Real.exp 16 * pairNormSq d) := by
            have hnn : 0 ≤ (t / 2 : ℝ) * (16 * S.p * pairNormSq d) := by
              have := S.p_nonneg; have := pairNormSq_nonneg d; positivity
            calc (t / 2 : ℝ) * (16 * S.p * Real.exp (16 * a * t) * pairNormSq d)
                = ((t / 2 : ℝ) * (16 * S.p * pairNormSq d)) * Real.exp (16 * a * t) := by ring
              _ ≤ ((t / 2 : ℝ) * (16 * S.p * pairNormSq d)) * Real.exp 16 :=
                  mul_le_mul_of_nonneg_left hexp16 hnn
              _ = (t / 2 : ℝ) * (16 * S.p * Real.exp 16 * pairNormSq d) := by ring
        _ = 8 * Real.exp 16 * t * S.p * pairNormSq d := by ring
    -- Step 3: Integrate `d/ds log E[e^{s(Z - E[Z])}] = tiltExp Z s Z - E[Z] ≤ 8 e^{16} s p ‖d‖²`!
    set v0 := S.p * pairNormSq d
    have hv0_nn : 0 ≤ v0 := mul_nonneg S.p_nonneg (pairNormSq_nonneg d)
    have hlog_mgf : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / a →
        Real.log (unifMgf (fun ω => Z ω - unifExp Z) t) ≤ 4 * Real.exp 16 * v0 * t ^ 2 := by
      intro t ht hta
      have hshift : ∀ s : ℝ, Real.log (unifMgf (fun ω => Z ω - unifExp Z) s) =
          Real.log (unifMgf Z s) - s * unifExp Z := by
        intro s
        have h1 : unifMgf (fun ω => Z ω - unifExp Z) s = Real.exp (-s * unifExp Z) * unifMgf Z s := by
          unfold unifMgf unifExp
          rw [mul_div_assoc', Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro ω _
          rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        rw [h1, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (unifMgf_pos Z s)), Real.log_exp]
        ring
      have hderiv_f : ∀ s : ℝ, HasDerivAt (fun x => Real.log (unifMgf (fun ω => Z ω - unifExp Z) x))
          (tiltExp Z s Z - unifExp Z) s := by
        intro s
        have heq : (fun x => Real.log (unifMgf (fun ω => Z ω - unifExp Z) x)) =
            (fun x => Real.log (unifMgf Z x) - x * unifExp Z) := funext hshift
        rw [heq]
        exact (hasDerivAt_log_unifMgf Z s).sub (by simpa using (hasDerivAt_id s).mul_const (unifExp Z))
      have hderiv_G : ∀ s : ℝ, HasDerivAt (fun x => 4 * Real.exp 16 * v0 * x ^ 2)
          (8 * Real.exp 16 * s * v0) s := by
        intro s
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
        convert h1.const_mul (4 * Real.exp 16 * v0) using 1; ring
      have hmvt := mvt_sub_le_of_deriv_le ht
        (fun s _ => hderiv_f s)
        (fun s _ => hderiv_G s)
        (fun s hs => by
          have h := hdrift_bound s hs.1 (hs.2.trans hta)
          dsimp only [v0]; linarith)
      have h0 : Real.log (unifMgf (fun ω => Z ω - unifExp Z) 0) = 0 := by rw [unifMgf_zero, Real.log_one]
      rw [h0] at hmvt
      linarith
    -- Step 4: Markov with optimal `t ∈ [0, 1/a]`!
    set C0 := 4 * Real.exp 16
    have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
    have hmarkov : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / a →
        unifProb (fun ω => u ≤ Z ω - unifExp Z) ≤ Real.exp (-t * u + C0 * v0 * t ^ 2) := by
      intro t ht hta
      have hm := unifProb_markov_exp (fun ω => Z ω - unifExp Z) (u := u) ht
      have hmgf_le : unifMgf (fun ω => Z ω - unifExp Z) t ≤ Real.exp (C0 * v0 * t ^ 2) := by
        rw [← Real.exp_log (unifMgf_pos _ t)]
        exact Real.exp_le_exp.mpr (hlog_mgf t ht hta)
      calc unifProb (fun ω => u ≤ Z ω - unifExp Z)
          ≤ Real.exp (-t * u) * unifMgf (fun ω => Z ω - unifExp Z) t := hm
        _ ≤ Real.exp (-t * u) * Real.exp (C0 * v0 * t ^ 2) :=
            mul_le_mul_of_nonneg_left hmgf_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-t * u + C0 * v0 * t ^ 2) := (Real.exp_add _ _).symm
    by_cases hv0 : v0 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv0), min_self]
      have h1 := hmarkov (1 / a) (by positivity) le_rfl
      rw [hv0, mul_zero, zero_mul, add_zero] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hcb : bernsteinConst ≤ 1 := by
        unfold bernsteinConst
        have : (1 : ℝ) ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
        rw [div_le_one (by positivity)]; linarith
      have : -(1 / a) * u = -(u / a) := by ring
      rw [this]; nlinarith [show 0 < u / a from div_pos hu ha]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv0)]
      have hv0_pos : 0 < v0 := lt_of_le_of_ne hv0_nn (Ne.symm hv0)
      set t_opt := min (1 / a) (u / (2 * C0 * v0))
      have ht_nn : 0 ≤ t_opt := le_min (by positivity) (by positivity)
      have ht_le : t_opt ≤ 1 / a := min_le_left _ _
      have h1 := hmarkov t_opt ht_nn ht_le
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have ht_le2 : t_opt ≤ u / (2 * C0 * v0) := min_le_right _ _
      have hquad_le : C0 * v0 * t_opt ^ 2 ≤ (1 / 2 : ℝ) * t_opt * u := by
        have hmul : 2 * C0 * v0 * t_opt ≤ u := (le_div_iff₀ (by positivity)).mp ht_le2 |> fun h => by linarith
        nlinarith
      have hstep : -t_opt * u + C0 * v0 * t_opt ^ 2 ≤ -(1 / 2 : ℝ) * t_opt * u := by linarith
      have hlow : bernsteinConst * min (u ^ 2 / v0) (u / a) ≤ (1 / 2 : ℝ) * t_opt * u := by
        unfold bernsteinConst
        dsimp only [t_opt, C0]
        by_cases hcmp : 1 / a ≤ u / (2 * (4 * Real.exp 16) * v0)
        · rw [min_eq_left hcmp]
          have hmin : min (u ^ 2 / v0) (u / a) ≤ u / a := min_le_right _ _
          have hcb : 1 / (64 * Real.exp 16) ≤ 1 / 2 := by
            have : (1 : ℝ) ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc 1 / (64 * Real.exp 16) * min (u ^ 2 / v0) (u / a)
              ≤ 1 / (64 * Real.exp 16) * (u / a) := mul_le_mul_of_nonneg_left hmin (by positivity)
            _ ≤ (1 / 2 : ℝ) * (u / a) := mul_le_mul_of_nonneg_right hcb (by positivity)
            _ = (1 / 2 : ℝ) * (1 / a) * u := by ring
        · push Not at hcmp
          rw [min_eq_right (le_of_lt hcmp)]
          have hmin : min (u ^ 2 / v0) (u / a) ≤ u ^ 2 / v0 := min_le_left _ _
          have hval : (1 / 2 : ℝ) * (u / (2 * (4 * Real.exp 16) * v0)) * u =
              1 / (16 * Real.exp 16) * (u ^ 2 / v0) := by
            field_simp [ne_of_gt hv0_pos, ne_of_gt (Real.exp_pos 16)]; ring
          rw [hval]
          have hcb : 1 / (64 * Real.exp 16) ≤ 1 / (16 * Real.exp 16) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [Real.exp_pos 16]
          calc 1 / (64 * Real.exp 16) * min (u ^ 2 / v0) (u / a)
              ≤ 1 / (64 * Real.exp 16) * (u ^ 2 / v0) := mul_le_mul_of_nonneg_left hmin (by positivity)
            _ ≤ 1 / (16 * Real.exp 16) * (u ^ 2 / v0) := mul_le_mul_of_nonneg_right hcb (by positivity)
      linarith
  -- Apply `honesided` to `c` and `-c` and union bound!
  have hpos_side := honesided c hc hca
  have hneg_sym : IsSymZeroDiag (fun x y => -c x y) :=
    ⟨fun x y => by simp [hc.1 x y], fun x => by simp [hc.2 x]⟩
  have hneg_a : ∀ x y, |-c x y| ≤ a := fun x y => by rw [abs_neg]; exact hca x y
  have hneg_side := honesided (fun x y => -c x y) hneg_sym hneg_a
  have hneg_norm : pairNormSq (fun x y => -c x y) = pairNormSq c := by
    unfold pairNormSq pairInner; congr 1; apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; ring
  have hneg_Z : ∀ ω : Ω, pairInner (fun x y => -c x y) (S.A ω) = -Y ω := fun ω => by
    dsimp only [Y, pairInner]
    have h1 : ∑ x : Fin N, ∑ y : Fin N, (-c x y) * S.A ω x y =
        -(∑ x : Fin N, ∑ y : Fin N, c x y * S.A ω x y) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y _; ring
    rw [h1]; ring
  have hneg_E : unifExp (fun ω => pairInner (fun x y => -c x y) (S.A ω)) = -unifExp Y := by
    unfold unifExp; simp_rw [hneg_Z, Finset.sum_neg_distrib, neg_div]
  rw [hneg_norm] at hneg_side
  have hsub : ∀ ω : Ω, u ≤ |Y ω - unifExp Y| →
      (u ≤ Y ω - unifExp Y) ∨ (u ≤ pairInner (fun x y => -c x y) (S.A ω) -
        unifExp (fun ω => pairInner (fun x y => -c x y) (S.A ω))) := by
    intro ω hω
    rw [hneg_Z ω, hneg_E]
    rcases le_or_gt 0 (Y ω - unifExp Y) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rw [abs_of_neg h] at hω; linarith
  calc unifProb (fun ω => u ≤ |Y ω - unifExp Y|)
      ≤ unifProb (fun ω => u ≤ Y ω - unifExp Y ∨
          u ≤ pairInner (fun x y => -c x y) (S.A ω) -
            unifExp (fun ω => pairInner (fun x y => -c x y) (S.A ω))) := unifProb_mono hsub
    _ ≤ unifProb (fun ω => u ≤ Y ω - unifExp Y) +
        unifProb (fun ω => u ≤ pairInner (fun x y => -c x y) (S.A ω) -
          unifExp (fun ω => pairInner (fun x y => -c x y) (S.A ω))) := unifProb_union_le _ _
    _ ≤ _ := by linarith

/-! ### Part 2: Theorem A.5 (`thm:app-cgj`) — Cook–Goldstein–Johnson Heavy-Couples Lemma -/

/-- The discrepancy property `DP(δ, κ₁, κ₂)` for a nonnegative matrix `M₀` on `Fin N`. -/
def HasDiscrepancyProp {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ) (δ κ₁ κ₂ : ℝ) : Prop :=
  ∀ S T : Finset (Fin N), S.Nonempty → T.Nonempty →
    let e := ∑ a ∈ S, ∑ b ∈ T, M₀ a b
    let μ := δ * (S.card : ℝ) * (T.card : ℝ)
    let k := (max S.card T.card : ℝ)
    e ≤ κ₁ * μ ∨ e * Real.log (e / μ) ≤ κ₂ * k * Real.log (Real.exp 1 * (N : ℝ) / k)

/-- Elementary bound: `x * log (1 / x) ≤ √x` for all `x ∈ (0, 1]`. -/
lemma mul_log_inv_le_sqrt {x : ℝ} (hx0 : 0 < x) (_hx1 : x ≤ 1) :
    x * Real.log (1 / x) ≤ Real.sqrt x := by
  -- Set `y = 1 / √x ≥ 1`. Then `log(1/x) = 2 log y ≤ 2 (y - 1) ≤ 2 y`, wait: we want `≤ y`!
  -- Actually `log(y) ≤ y / 2`? No, at `y = e`, `log e = 1`, `e / 2 = 1.359`!
  -- Wait: for ALL `t > 0`, `log t ≤ t / e`! (Since `log(t/e) ≤ t/e - 1`, so `log t - 1 ≤ t/e - 1`!)
  -- Apply `log t ≤ t / e` at `t = 1 / √x`! Then `log(1/x) = 2 log(1/√x) ≤ (2 / e) / √x ≤ 1 / √x`!
  -- Multiplying by `x = (√x)^2` gives `x * log(1/x) ≤ √x`!!
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h1 : Real.log (1 / Real.sqrt x) ≤ (1 / Real.sqrt x) / Real.exp 1 := by
    have hpos : 0 < (1 / Real.sqrt x) / Real.exp 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
    linarith
  have h2 : Real.log (1 / x) = 2 * Real.log (1 / Real.sqrt x) := by
    have hsq : (1 / Real.sqrt x) ^ 2 = 1 / x := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hx0)]
    rw [← hsq, Real.log_pow]; ring
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : 2 * ((1 / Real.sqrt x) / Real.exp 1) ≤ 1 / Real.sqrt x := by
    calc 2 * ((1 / Real.sqrt x) / Real.exp 1)
        = (1 / Real.sqrt x) * (2 / Real.exp 1) := by ring
      _ ≤ (1 / Real.sqrt x) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos 1)).mpr he2) (by positivity)
      _ = 1 / Real.sqrt x := mul_one _
  have h4 : Real.log (1 / x) ≤ 1 / Real.sqrt x := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt hx0)
  have h6 : x * (1 / Real.sqrt x) = Real.sqrt x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
    field_simp [ne_of_gt hsx]; linarith
  linarith

/-- Elementary telescoping harmonic-square bound: `∑_{j=0}^{M-1} 1 / (j + 1)^2 ≤ 2`. -/
lemma sum_inv_succ_sq_le_two (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      -- Prove the sharper `∑_{j < k + 1} 1/(j+1)^2 ≤ 2 - 1/(k+1)` by induction!
      have hstrong : ∀ n : ℕ, 1 ≤ n →
          ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          cases r with
          | zero => simp; norm_num
          | succ s =>
            rw [Finset.sum_range_succ]
            have hprev := ihr (by omega)
            have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
            have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
            have hstep : 1 / ((s : ℝ) + 2) ^ 2 ≤ 1 / ((s : ℝ) + 1) - 1 / ((s : ℝ) + 2) := by
              rw [div_sub_div _ _ (ne_of_gt hs1) (ne_of_gt hs2)]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            push_cast at hprev ⊢
            have hs11 : (s : ℝ) + 1 + 1 = (s : ℝ) + 2 := by ring
            rw [hs11]
            linarith
      have hs := hstrong (k + 2) (by omega)
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      linarith [div_pos one_pos hpos]

/-- Helper for Theorem A.5: dyadic geometric sum bound `∑_{m < M, c * 2^m < B} c * 2^m ≤ 2 B`. -/
lemma cgj_geom_sum_lt (M : ℕ) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∑ m ∈ Finset.range M, (if c * (2 : ℝ) ^ m < B then c * (2 : ℝ) ^ m else 0) ≤ 2 * B := by
  rw [← Finset.sum_filter]
  set s := (Finset.range M).filter (fun m => c * (2 : ℝ) ^ m < B)
  by_cases hs : s.Nonempty
  · set m0 := s.max' hs
    have hm0_lt : c * (2 : ℝ) ^ m0 < B := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hsub : s ⊆ Finset.range (m0 + 1) := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s m hm))
    calc ∑ m ∈ s, c * (2 : ℝ) ^ m
        ≤ ∑ m ∈ Finset.range (m0 + 1), c * (2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = c * ∑ m ∈ Finset.range (m0 + 1), (2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
      _ = c * ((2 : ℝ) ^ (m0 + 1) - 1) := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      _ ≤ c * (2 * (2 : ℝ) ^ m0) := by rw [pow_succ']; nlinarith
      _ = 2 * (c * (2 : ℝ) ^ m0) := by ring
      _ ≤ 2 * B := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp; positivity

/-- Helper for Theorem A.5: dyadic geometric sum bound `∑_{m < M, c * 2^m ≤ B} c * 2^m ≤ 2 B`. -/
lemma cgj_geom_sum_le (M : ℕ) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∑ m ∈ Finset.range M, (if c * (2 : ℝ) ^ m ≤ B then c * (2 : ℝ) ^ m else 0) ≤ 2 * B := by
  rw [← Finset.sum_filter]
  set s := (Finset.range M).filter (fun m => c * (2 : ℝ) ^ m ≤ B)
  by_cases hs : s.Nonempty
  · set m0 := s.max' hs
    have hm0_le : c * (2 : ℝ) ^ m0 ≤ B := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hsub : s ⊆ Finset.range (m0 + 1) := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s m hm))
    calc ∑ m ∈ s, c * (2 : ℝ) ^ m
        ≤ ∑ m ∈ Finset.range (m0 + 1), c * (2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = c * ∑ m ∈ Finset.range (m0 + 1), (2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
      _ = c * ((2 : ℝ) ^ (m0 + 1) - 1) := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      _ ≤ c * (2 * (2 : ℝ) ^ m0) := by rw [pow_succ']; nlinarith
      _ = 2 * (c * (2 : ℝ) ^ m0) := by ring
      _ ≤ 2 * B := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp; positivity

/-- Helper for Theorem A.5: `∑_{j < M} b j * max 0 (log (1 / b j)) / (j + 1) ≤ 10` whenever
    `b j ≥ 0` and `∑_{j < M} b j ≤ 5`. -/
lemma cgj_b_log_sum_le (M : ℕ) (b : ℕ → ℝ) (hb_nn : ∀ j, 0 ≤ b j)
    (hb_sum : ∑ j ∈ Finset.range M, b j ≤ 5) :
    ∑ j ∈ Finset.range M, b j * max 0 (Real.log (1 / b j)) / ((j : ℝ) + 1) ≤ 10 := by
  have heach : ∀ j ∈ Finset.range M,
      b j * max 0 (Real.log (1 / b j)) / ((j : ℝ) + 1) ≤ Real.sqrt (b j) / ((j : ℝ) + 1) := by
    intro j _
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases hbj0 : b j = 0
    · rw [hbj0]; simp
    · have hbj_pos : 0 < b j := lt_of_le_of_ne (hb_nn j) (Ne.symm hbj0)
      by_cases hbj1 : b j ≤ 1
      · rw [max_eq_right (Real.log_nonneg ((one_le_div hbj_pos).mpr hbj1))]
        exact mul_log_inv_le_sqrt hbj_pos hbj1
      · push Not at hbj1
        rw [max_eq_left (Real.log_nonpos (by positivity) ((div_le_one hbj_pos).mpr (le_of_lt hbj1))), mul_zero]
        exact Real.sqrt_nonneg _
  have hcs : (∑ j ∈ Finset.range M, Real.sqrt (b j) / ((j : ℝ) + 1)) ^ 2 ≤
      (∑ j ∈ Finset.range M, Real.sqrt (b j) ^ 2) *
      (∑ j ∈ Finset.range M, (1 / ((j : ℝ) + 1)) ^ 2) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun j => Real.sqrt (b j)) (fun j => 1 / ((j : ℝ) + 1))
  have h1 : ∑ j ∈ Finset.range M, Real.sqrt (b j) ^ 2 ≤ 5 := by
    have : ∑ j ∈ Finset.range M, Real.sqrt (b j) ^ 2 = ∑ j ∈ Finset.range M, b j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hb_nn j)
    rw [this]; exact hb_sum
  have h2 : ∑ j ∈ Finset.range M, (1 / ((j : ℝ) + 1)) ^ 2 ≤ 2 := by
    have : ∑ j ∈ Finset.range M, (1 / ((j : ℝ) + 1)) ^ 2 =
        ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [div_pow, one_pow]
    rw [this]; exact sum_inv_succ_sq_le_two M
  have hsq_le : (∑ j ∈ Finset.range M, Real.sqrt (b j) / ((j : ℝ) + 1)) ^ 2 ≤ 100 := by
    have hnn1 : 0 ≤ ∑ j ∈ Finset.range M, Real.sqrt (b j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ j ∈ Finset.range M, (1 / ((j : ℝ) + 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hsum_le : ∑ j ∈ Finset.range M, Real.sqrt (b j) / ((j : ℝ) + 1) ≤ 10 := by
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range M) =>
      show 0 ≤ Real.sqrt (b j) / ((j : ℝ) + 1) by positivity]
  exact (Finset.sum_le_sum heach).trans hsum_le

/-- Explicit CGJ heavy-couples constant `α_CGJ(κ₁, κ₂) = 2 * (25 * max κ₁ e + 10 + 130 * κ₂)`. -/
noncomputable def alphaCGJ (κ₁ κ₂ : ℝ) : ℝ :=
  2 * (25 * max κ₁ (Real.exp 1) + 10 + 130 * κ₂)

set_option maxHeartbeats 800000 in
/-- **Theorem A.5 (`thm:app-cgj`, Cook–Goldstein–Johnson Lemma 6.6):**
    Full dyadic proof with explicit constant `alphaCGJ κ₁ κ₂`, valid for any vector `v` with
    `∑_a v_a^2 ≤ 1`! -/
theorem theorem_A5_cgj {N : ℕ} (hN : 1 ≤ N) (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (hM_nn : ∀ a b, 0 ≤ M₀ a b) (hM_sym : ∀ a b, M₀ a b = M₀ b a)
    {D_row κ₁ κ₂ : ℝ} (hD : 0 < D_row) (hκ₁ : 1 < κ₁) (hκ₂ : 0 ≤ κ₂)
    (hrow : ∀ a : Fin N, ∑ b : Fin N, M₀ a b ≤ D_row)
    (hDP : HasDiscrepancyProp M₀ (D_row / (N : ℝ)) κ₁ κ₂)
    (v : Fin N → ℝ) (hv : ∑ a : Fin N, v a ^ 2 ≤ 1) :
    ∑ a : Fin N, ∑ b : Fin N,
      (if Real.sqrt D_row / (N : ℝ) < |v a * v b| then |v a * v b| * M₀ a b else 0) ≤
      alphaCGJ κ₁ κ₂ * Real.sqrt D_row := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsD_pos : 0 < Real.sqrt D_row := Real.sqrt_pos.mpr hD
  -- Choose dyadic upper bound `K : ℕ` so that `2^K ≥ √N + 1` (every `a` has `√N |v a| ≤ √N < 2^K`).
  obtain ⟨K, hK⟩ : ∃ K : ℕ, Real.sqrt (N : ℝ) < (2 : ℝ) ^ K := by
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (N : ℝ))
    refine ⟨K, hK.trans_le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
  -- Dyadic classes `S i` for `i ∈ range (K + 1)`:
  -- `i = 0`: `√N |v a| ≤ 1`; `i ≥ 1`: `2^(i-1) < √N |v a| ≤ 2^i`.
  let S : ℕ → Finset (Fin N) := fun i =>
    if i = 0 then Finset.univ.filter (fun a => Real.sqrt (N : ℝ) * |v a| ≤ 1)
    else Finset.univ.filter (fun a => (2 : ℝ) ^ (i - 1) < Real.sqrt (N : ℝ) * |v a| ∧
      Real.sqrt (N : ℝ) * |v a| ≤ (2 : ℝ) ^ i)
  have hS_bound : ∀ i a, a ∈ S i → Real.sqrt (N : ℝ) * |v a| ≤ (2 : ℝ) ^ i := by
    intro i a ha
    dsimp only [S] at ha
    by_cases hi : i = 0
    · subst hi; simp at ha; simpa using ha
    · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha.2
  have hS_cover : ∀ a : Fin N, ∃ i ∈ Finset.range (K + 1), a ∈ S i := by
    intro a
    have hva_le : |v a| ≤ 1 := by
      have hsq : v a ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun x _ => sq_nonneg (v x)) (Finset.mem_univ a)).trans hv
      exact abs_le_of_sq_le_sq (by linarith : v a ^ 2 ≤ (1 : ℝ) ^ 2) (by norm_num)
    have hlt : Real.sqrt (N : ℝ) * |v a| < (2 : ℝ) ^ K := by
      calc Real.sqrt (N : ℝ) * |v a| ≤ Real.sqrt (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hva_le (le_of_lt hsN_pos)
        _ = Real.sqrt (N : ℝ) := mul_one _
        _ < (2 : ℝ) ^ K := hK
    by_cases h0 : Real.sqrt (N : ℝ) * |v a| ≤ 1
    · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), by simp [S, h0]⟩
    · push Not at h0
      -- Pick smallest `i ∈ range (K + 1)` with `√N |v a| ≤ 2^i`!
      have hex : ∃ i, i ∈ Finset.range (K + 1) ∧ Real.sqrt (N : ℝ) * |v a| ≤ (2 : ℝ) ^ i :=
        ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), le_of_lt hlt⟩
      set i0 := Nat.find hex
      have hi0 : i0 ∈ Finset.range (K + 1) ∧ Real.sqrt (N : ℝ) * |v a| ≤ (2 : ℝ) ^ i0 := Nat.find_spec hex
      have hi0_pos : i0 ≠ 0 := by
        intro hz; have h2 := hi0.2; rw [hz, pow_zero] at h2; linarith
      have hprev : (2 : ℝ) ^ (i0 - 1) < Real.sqrt (N : ℝ) * |v a| := by
        by_contra hle; push Not at hle
        have hlt_i0 : i0 - 1 < i0 := by omega
        have hmem_r : i0 - 1 ∈ Finset.range (K + 1) :=
          Finset.mem_range.mpr (lt_trans hlt_i0 (Finset.mem_range.mp hi0.1))
        exact Nat.find_min hex hlt_i0 ⟨hmem_r, hle⟩
      exact ⟨i0, hi0.1, by dsimp only [S]; simp [hi0_pos, hprev, hi0.2]⟩
  have hS_disj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) S := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro a hai haj
    dsimp only [S] at hai haj
    by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := hij.symm
      simp only [↓reduceIte, hj, Finset.mem_filter, Finset.mem_univ, true_and] at hai haj
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
      linarith
    · by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hai haj
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
        linarith
      · simp only [hi, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hai haj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        · have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
  -- Define `b i := 4^i * |S i| / N` and prove `∑_{i ≤ K} b i ≤ 5`!
  let b : ℕ → ℝ := fun i => (4 : ℝ) ^ i * ((S i).card : ℝ) / (N : ℝ)
  have hb_nn : ∀ i, 0 ≤ b i := fun i => by dsimp only [b]; positivity
  have hb_sum : ∑ i ∈ Finset.range (K + 1), b i ≤ 5 := by
    have hb0 : b 0 ≤ 1 := by
      dsimp only [b]; rw [pow_zero, one_mul, div_le_one hN_pos]
      exact_mod_cast (Finset.card_le_univ (S 0)).trans (by simp)
    have hbi : ∀ i ∈ (Finset.range (K + 1)).erase 0, b i ≤ 4 * ∑ a ∈ S i, v a ^ 2 := by
      intro i hi
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      dsimp only [b]
      have heach : ∀ a ∈ S i, (4 : ℝ) ^ i / (N : ℝ) ≤ 4 * v a ^ 2 := by
        intro a ha
        dsimp only [S] at ha
        simp only [hi0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hsq : ((2 : ℝ) ^ (i - 1)) ^ 2 < (Real.sqrt (N : ℝ) * |v a|) ^ 2 :=
          sq_lt_sq' (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (i - 1) by positivity]) ha.1
        rw [mul_pow, Real.sq_sqrt (le_of_lt hN_pos), sq_abs] at hsq
        have h4 : (4 : ℝ) ^ i = 4 * ((2 : ℝ) ^ (i - 1)) ^ 2 := by
          have : (4 : ℝ) ^ i = (2 : ℝ) ^ (2 * i) := by rw [pow_mul]; norm_num
          rw [this, ← pow_mul]
          have heq : 2 * i = 2 + (i - 1) * 2 := by omega
          rw [heq, pow_add]; norm_num
        rw [div_le_iff₀ hN_pos, h4]; linarith
      calc (4 : ℝ) ^ i * ((S i).card : ℝ) / (N : ℝ)
          = ∑ _a ∈ S i, (4 : ℝ) ^ i / (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ S i, 4 * v a ^ 2 := Finset.sum_le_sum heach
        _ = 4 * ∑ a ∈ S i, v a ^ 2 := (Finset.mul_sum _ _ _).symm
    have hpart_le : ∑ i ∈ (Finset.range (K + 1)).erase 0, ∑ a ∈ S i, v a ^ 2 ≤ 1 := by
      rw [← Finset.sum_biUnion (hS_disj.subset (Finset.erase_subset 0 _))]
      exact (Finset.sum_le_univ_sum_of_nonneg fun a => sq_nonneg (v a)).trans hv
    have hsum_pos : ∑ i ∈ (Finset.range (K + 1)).erase 0, b i ≤ 4 := by
      calc ∑ i ∈ (Finset.range (K + 1)).erase 0, b i
          ≤ ∑ i ∈ (Finset.range (K + 1)).erase 0, 4 * ∑ a ∈ S i, v a ^ 2 :=
            Finset.sum_le_sum hbi
        _ = 4 * ∑ i ∈ (Finset.range (K + 1)).erase 0, ∑ a ∈ S i, v a ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hpart_le (by norm_num)
        _ = 4 := mul_one _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos K))]
    linarith
  -- Step 1: Partition the heavy-couple sum over pairs `(i, j)` of classes, and reduce by symmetry to `|S i| ≤ |S j|`!
  let heavyPair : ℕ → ℕ → ℝ := fun i j =>
    ∑ a ∈ S i, ∑ b' ∈ S j,
      (if Real.sqrt D_row / (N : ℝ) < |v a * v b'| then |v a * v b'| * M₀ a b' else 0)
  have hheavy_symm : ∀ i j, heavyPair i j = heavyPair j i := by
    intro i j; dsimp only [heavyPair]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
    rw [mul_comm (v y), hM_sym y x]
  have htotal_eq : ∑ a : Fin N, ∑ b' : Fin N,
        (if Real.sqrt D_row / (N : ℝ) < |v a * v b'| then |v a * v b'| * M₀ a b' else 0) =
      ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), heavyPair i j := by
    have huniv : (Finset.univ : Finset (Fin N)) = (Finset.range (K + 1)).biUnion S := by
      ext a; simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]; exact hS_cover a
    have hinner : ∀ i, ∀ a ∈ S i,
        ∑ b' : Fin N, (if Real.sqrt D_row / (N : ℝ) < |v a * v b'| then |v a * v b'| * M₀ a b' else 0) =
        ∑ j ∈ Finset.range (K + 1), ∑ b' ∈ S j,
          (if Real.sqrt D_row / (N : ℝ) < |v a * v b'| then |v a * v b'| * M₀ a b' else 0) := by
      intro _ a _
      rw [← Finset.sum_biUnion hS_disj, ← huniv]
    calc ∑ a : Fin N, ∑ b' : Fin N,
          (if Real.sqrt D_row / (N : ℝ) < |v a * v b'| then |v a * v b'| * M₀ a b' else 0)
        = ∑ i ∈ Finset.range (K + 1), ∑ a ∈ S i, ∑ b' : Fin N,
          (if Real.sqrt D_row / (N : ℝ) < |v a * v b'| then |v a * v b'| * M₀ a b' else 0) := by
          rw [← Finset.sum_biUnion hS_disj, ← huniv]
      _ = ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), heavyPair i j := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_congr rfl (hinner i), Finset.sum_comm]
  have hsymm_red : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), heavyPair i j ≤
      2 * ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        (if (S i).card ≤ (S j).card ∧ (S i).Nonempty ∧ (S j).Nonempty ∧
            Real.sqrt D_row < (2 : ℝ) ^ (i + j) then
          (2 : ℝ) ^ (i + j) / (N : ℝ) * (∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b')
        else 0) := by
    -- First bound `heavyPair i j` by `if ... then (2^(i+j)/N) e(S_i, S_j) else 0`:
    have hpair_le : ∀ i j, heavyPair i j ≤
        if (S i).Nonempty ∧ (S j).Nonempty ∧ Real.sqrt D_row < (2 : ℝ) ^ (i + j) then
          (2 : ℝ) ^ (i + j) / (N : ℝ) * (∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b')
        else 0 := by
      intro i j
      by_cases hcond : (S i).Nonempty ∧ (S j).Nonempty ∧ Real.sqrt D_row < (2 : ℝ) ^ (i + j)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Finset.mul_sum]
        apply Finset.sum_le_sum; intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro b' hb'
        have hab : |v a * v b'| ≤ (2 : ℝ) ^ (i + j) / (N : ℝ) := by
          have h1 := hS_bound i a ha
          have h2 := hS_bound j b' hb'
          have hmul : (Real.sqrt (N : ℝ) * |v a|) * (Real.sqrt (N : ℝ) * |v b'|) ≤
              (2 : ℝ) ^ i * (2 : ℝ) ^ j := mul_le_mul h1 h2 (by positivity) (by positivity)
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
          have hprod : (Real.sqrt (N : ℝ) * |v a|) * (Real.sqrt (N : ℝ) * |v b'|) =
              |v a| * |v b'| * (N : ℝ) := by
            calc (Real.sqrt (N : ℝ) * |v a|) * (Real.sqrt (N : ℝ) * |v b'|)
                = |v a| * |v b'| * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
              _ = |v a| * |v b'| * (N : ℝ) := by rw [hsq]
          rw [abs_mul, le_div_iff₀ hN_pos, pow_add]
          linarith
        split_ifs
        · exact mul_le_mul_of_nonneg_right hab (hM_nn a b')
        · exact mul_nonneg (by positivity) (hM_nn a b')
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        dsimp only [heavyPair]
        by_cases hne1 : (S i).Nonempty
        · by_cases hne2 : (S j).Nonempty
          · have hle : (2 : ℝ) ^ (i + j) ≤ Real.sqrt D_row := by
              by_contra hlt; push Not at hlt; exact hcond ⟨hne1, hne2, hlt⟩
            have hzero : ∀ a ∈ S i, ∀ b' ∈ S j,
                ¬(Real.sqrt D_row / (N : ℝ) < |v a * v b'|) := by
              intro a ha b' hb'
              have h1 := hS_bound i a ha
              have h2 := hS_bound j b' hb'
              have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
              have hmul : |v a * v b'| * (N : ℝ) ≤ (2 : ℝ) ^ (i + j) := by
                rw [abs_mul, pow_add]
                have hle_m := mul_le_mul h1 h2 (by positivity) (by positivity)
                have hprod : (Real.sqrt (N : ℝ) * |v a|) * (Real.sqrt (N : ℝ) * |v b'|) =
                    |v a| * |v b'| * (N : ℝ) := by
                  calc (Real.sqrt (N : ℝ) * |v a|) * (Real.sqrt (N : ℝ) * |v b'|)
                      = |v a| * |v b'| * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
                    _ = |v a| * |v b'| * (N : ℝ) := by rw [hsq]
                linarith
              have hab : |v a * v b'| ≤ Real.sqrt D_row / (N : ℝ) := by
                rw [le_div_iff₀ hN_pos]; linarith
              linarith
            apply le_of_eq; apply Finset.sum_eq_zero; intro a ha
            apply Finset.sum_eq_zero; intro b' hb'
            rw [ite_eq_right_of_eq_false _ _ (eq_false (hzero a ha b' hb'))]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne1]; simp
    let U : ℕ → ℕ → ℝ := fun i j =>
      if (S i).Nonempty ∧ (S j).Nonempty ∧ Real.sqrt D_row < (2 : ℝ) ^ (i + j) then
        (2 : ℝ) ^ (i + j) / (N : ℝ) * (∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b')
      else 0
    have hU_nn : ∀ i j, 0 ≤ U i j := fun i j => by
      dsimp only [U]; split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b' _ => hM_nn a b')
      · exact le_rfl
    have hU_symm : ∀ i j, U i j = U j i := fun i j => by
      dsimp only [U]
      have hc : ((S i).Nonempty ∧ (S j).Nonempty ∧ Real.sqrt D_row < (2 : ℝ) ^ (i + j)) ↔
          ((S j).Nonempty ∧ (S i).Nonempty ∧ Real.sqrt D_row < (2 : ℝ) ^ (j + i)) := by
        rw [add_comm i j]; tauto
      by_cases h : (S i).Nonempty ∧ (S j).Nonempty ∧ Real.sqrt D_row < (2 : ℝ) ^ (i + j)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hc.mp h)), add_comm i j]
        congr 1
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hM_sym y x)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (mt hc.mpr h))]
    calc ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), heavyPair i j
        ≤ ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), U i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair_le i j
      _ ≤ ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            ((if (S i).card ≤ (S j).card then U i j else 0) +
             (if (S j).card ≤ (S i).card then U j i else 0)) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          rw [hU_symm j i]
          rcases le_total (S i).card (S j).card with h | h
          · simp [h]; split_ifs <;> linarith [hU_nn i j]
          · simp [h]; split_ifs <;> linarith [hU_nn i j]
      _ = 2 * ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (if (S i).card ≤ (S j).card then U i j else 0) := by
          simp_rw [Finset.sum_add_distrib]
          have hsw : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
                (if (S j).card ≤ (S i).card then U j i else 0) =
              ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
                (if (S i).card ≤ (S j).card then U i j else 0) := Finset.sum_comm
          rw [hsw]; ring
      _ = 2 * ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (if (S i).card ≤ (S j).card ∧ (S i).Nonempty ∧ (S j).Nonempty ∧
                Real.sqrt D_row < (2 : ℝ) ^ (i + j) then
              (2 : ℝ) ^ (i + j) / (N : ℝ) * (∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b')
            else 0) := by
          congr 1; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          dsimp only [U]; split_ifs <;> tauto
  -- Step 2: Divide each active `(i, j)` term by `√D_row` and split into the 4 dyadic cases!
  let term : ℕ → ℕ → ℝ := fun i j =>
    if (S i).card ≤ (S j).card ∧ (S i).Nonempty ∧ (S j).Nonempty ∧
        Real.sqrt D_row < (2 : ℝ) ^ (i + j) then
      (2 : ℝ) ^ (i + j) * (∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b') / ((N : ℝ) * Real.sqrt D_row)
    else 0
  have hmain : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), term i j ≤
      25 * max κ₁ (Real.exp 1) + 10 + 130 * κ₂ := by
    -- Split `term i j` into:
    -- Case 1: `r ≤ max κ₁ e * σ` → bounded by `max κ₁ e * b i * b j`
    -- Case 2a (`r > max κ₁ e * σ`, `q ≥ 1`): bounded by `b i / q`
    -- Case 2b (`r > max κ₁ e * σ`, `q < 2^(-j)`): bounded by `κ₂ * b j * q * (1 + 2 j + log_+(1/b j))`
    -- Case 2c (`r > max κ₁ e * σ`, `2^(-j) ≤ q < 1`): bounded by `κ₂ * b j * q * (1 + 2 j + log_+(1/b j)) / (1 + j * log 2)`
    let q : ℕ → ℕ → ℝ := fun i j => (2 : ℝ) ^ i / ((2 : ℝ) ^ j * Real.sqrt D_row)
    let logp : ℝ → ℝ := fun x => max 0 (Real.log x)
    let B1 : ℕ → ℕ → ℝ := fun i j => max κ₁ (Real.exp 1) * b i * b j
    let B2a : ℕ → ℕ → ℝ := fun i j => if 1 ≤ q i j then b i / q i j else 0
    let B2b : ℕ → ℕ → ℝ := fun i j =>
      if q i j < ((2 : ℝ) ^ j)⁻¹ then
        κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j))
      else 0
    let B2c : ℕ → ℕ → ℝ := fun i j =>
      if ((2 : ℝ) ^ j)⁻¹ ≤ q i j ∧ q i j < 1 then
        κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2)
      else 0
    have hpt : ∀ i j, term i j ≤ B1 i j + B2a i j + B2b i j + B2c i j := by
      intro i j
      have hB1_nn : 0 ≤ B1 i j := mul_nonneg (mul_nonneg (le_trans (by linarith) (le_max_left _ _)) (hb_nn i)) (hb_nn j)
      have hB2a_nn : 0 ≤ B2a i j := by dsimp only [B2a]; split_ifs <;> positivity [hb_nn i]
      have hB2b_nn : 0 ≤ B2b i j := by
        dsimp only [B2b]; split_ifs
        · have : 0 ≤ logp (1 / b j) := le_max_left _ _
          have : 0 ≤ q i j := by dsimp only [q]; positivity
          exact mul_nonneg (mul_nonneg (mul_nonneg hκ₂ (hb_nn j)) this) (by linarith)
        · exact le_rfl
      have hB2c_nn : 0 ≤ B2c i j := by
        dsimp only [B2c]; split_ifs
        · have : 0 ≤ logp (1 / b j) := le_max_left _ _
          have : 0 ≤ q i j := by dsimp only [q]; positivity
          have : 0 < 1 + (j : ℝ) * Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ₂ (hb_nn j)) ‹0 ≤ q i j›) (by linarith))
            (le_of_lt ‹0 < 1 + (j : ℝ) * Real.log 2›)
        · exact le_rfl
      dsimp only [term]
      by_cases hcond : (S i).card ≤ (S j).card ∧ (S i).Nonempty ∧ (S j).Nonempty ∧
          Real.sqrt D_row < (2 : ℝ) ^ (i + j)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        set e := ∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b'
        set ni := ((S i).card : ℝ)
        set nj := ((S j).card : ℝ)
        have hni_pos : 0 < ni := Nat.cast_pos.mpr (Finset.card_pos.mpr hcond.2.1)
        have hnj_pos : 0 < nj := Nat.cast_pos.mpr (Finset.card_pos.mpr hcond.2.2.1)
        have hbi_pos : 0 < b i := by dsimp only [b]; positivity
        have hbj_pos : 0 < b j := by dsimp only [b]; positivity
        set μ := (D_row / (N : ℝ)) * ni * nj
        have hμ_pos : 0 < μ := by positivity
        set σ := (2 : ℝ) ^ (i + j) / Real.sqrt D_row
        have hσ_gt1 : 1 < σ := (one_lt_div hsD_pos).mpr hcond.2.2.2
        set r := e / μ
        have hterm_eq : (2 : ℝ) ^ (i + j) * e / ((N : ℝ) * Real.sqrt D_row) = b i * b j * r / σ := by
          dsimp only [b, r, μ, σ]
          have h4i : (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i := by
            rw [← mul_pow]; norm_num
          have h4j : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
            rw [← mul_pow]; norm_num
          have hsqD : Real.sqrt D_row * Real.sqrt D_row = D_row := Real.mul_self_sqrt (le_of_lt hD)
          rw [h4i, h4j, pow_add]
          field_simp [ne_of_gt hN_pos, ne_of_gt hsD_pos, ne_of_gt hni_pos, ne_of_gt hnj_pos, ne_of_gt hD]
          rw [Real.sq_sqrt (le_of_lt hD)]
        by_cases hr_le : r ≤ max κ₁ (Real.exp 1) * σ
        · have h1 : b i * b j * r / σ ≤ B1 i j := by
            dsimp only [B1]
            rw [div_le_iff₀ (by linarith)]
            have hmul := mul_le_mul_of_nonneg_left hr_le (mul_nonneg (hb_nn i) (hb_nn j))
            linarith
          linarith
        · push Not at hr_le
          have hr_gt_k1 : κ₁ < r := by
            have hle1 : κ₁ ≤ max κ₁ (Real.exp 1) := le_max_left _ _
            have hle2 : max κ₁ (Real.exp 1) ≤ max κ₁ (Real.exp 1) * σ :=
              le_mul_of_one_le_right (le_trans (by linarith) hle1) (le_of_lt hσ_gt1)
            linarith
          have hr_gt_eσ : Real.exp 1 * σ < r := by
            have hle1 : Real.exp 1 ≤ max κ₁ (Real.exp 1) := le_max_right _ _
            have hle2 := mul_le_mul_of_nonneg_right hle1 (by linarith : (0 : ℝ) ≤ σ)
            linarith
          have hr_gt_e : Real.exp 1 < r := by
            have hle1 : Real.exp 1 ≤ Real.exp 1 * σ :=
              le_mul_of_one_le_right (le_of_lt (Real.exp_pos 1)) (le_of_lt hσ_gt1)
            linarith
          have he_gt_k1μ : ¬(e ≤ κ₁ * μ) := by
            intro h; have : r ≤ κ₁ := (div_le_iff₀ hμ_pos).mpr h; linarith
          -- Apply `DP`: second alternative MUST hold!
          have hDP_alt := (hDP (S i) (S j) hcond.2.1 hcond.2.2.1).resolve_left he_gt_k1μ
          have hmax_eq : max ((S i).card : ℝ) ((S j).card : ℝ) = nj :=
            max_eq_right (Nat.cast_le.mpr hcond.1)
          rw [hmax_eq] at hDP_alt
          have hlog_r_ge1 : 1 ≤ Real.log r := by
            have := Real.log_le_log (Real.exp_pos 1) (le_of_lt hr_gt_e)
            rwa [Real.log_exp] at this
          have hlog_r_pos : 0 < Real.log r := by linarith
          -- Check if `q i j ≥ 1` (use row bound!) or `q i j < 1` (use DP alternative!)
          by_cases hq1 : 1 ≤ q i j
          · -- Row bound: `e ≤ D_row * ni`, so `term ≤ b i / q i j = B2a i j`!
            have he_row : e ≤ D_row * ni := by
              calc e = ∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b' := rfl
                _ ≤ ∑ a ∈ S i, ∑ b' : Fin N, M₀ a b' :=
                    Finset.sum_le_sum fun a _ => Finset.sum_le_univ_sum_of_nonneg (fun b' => hM_nn a b')
                _ ≤ ∑ _a ∈ S i, D_row := Finset.sum_le_sum fun a _ => hrow a
                _ = D_row * ni := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hbound : (2 : ℝ) ^ (i + j) * e / ((N : ℝ) * Real.sqrt D_row) ≤ b i / q i j := by
              have hstep1 : (2 : ℝ) ^ (i + j) * e / ((N : ℝ) * Real.sqrt D_row) ≤
                  (2 : ℝ) ^ (i + j) * (D_row * ni) / ((N : ℝ) * Real.sqrt D_row) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he_row (by positivity)) (by positivity)
              have hstep2 : (2 : ℝ) ^ (i + j) * (D_row * ni) / ((N : ℝ) * Real.sqrt D_row) = b i / q i j := by
                dsimp only [b, q]
                have h4i : (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i := by rw [← mul_pow]; norm_num
                have hsqD : Real.sqrt D_row * Real.sqrt D_row = D_row := Real.mul_self_sqrt (le_of_lt hD)
                rw [h4i, pow_add]
                calc (2 : ℝ) ^ i * (2 : ℝ) ^ j * (D_row * ni) / ((N : ℝ) * Real.sqrt D_row)
                    = (2 : ℝ) ^ i * (2 : ℝ) ^ j * (Real.sqrt D_row * Real.sqrt D_row * ni) / ((N : ℝ) * Real.sqrt D_row) := by
                        rw [hsqD]
                  _ = (2 : ℝ) ^ i * (2 : ℝ) ^ i * ni / (N : ℝ) / ((2 : ℝ) ^ i / ((2 : ℝ) ^ j * Real.sqrt D_row)) := by
                        field_simp [ne_of_gt hN_pos, ne_of_gt hsD_pos]
              exact hstep1.trans_eq hstep2
            have h2a_eq : B2a i j = b i / q i j := ite_eq_left_of_eq_true _ _ (eq_true hq1)
            linarith
          · push Not at hq1
            -- DP alternative: `e ≤ κ₂ * nj * log(e * N / nj) / log r`
            have he_dp : e ≤ κ₂ * nj * Real.log (Real.exp 1 * (N : ℝ) / nj) / Real.log r :=
              (le_div_iff₀ hlog_r_pos).mpr hDP_alt
            -- Note `e * N / nj = e * 4^j / b j`, so `log(e N / nj) ≤ 1 + 2 j + log_+(1 / b j)`!
            have hlog_arg : Real.log (Real.exp 1 * (N : ℝ) / nj) ≤ 1 + 2 * (j : ℝ) + logp (1 / b j) := by
              have harg_eq : Real.exp 1 * (N : ℝ) / nj = Real.exp 1 * (4 : ℝ) ^ j * (1 / b j) := by
                dsimp only [b, nj]; field_simp [ne_of_gt hN_pos, ne_of_gt hnj_pos]
              rw [harg_eq, Real.log_mul (by positivity) (by positivity),
                Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp, Real.log_pow]
              have hlog4 : Real.log 4 ≤ 2 := by
                have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
                  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
                  rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
                have := Real.log_le_log (by norm_num) h4e2
                rwa [Real.log_exp] at this
              have hlp : Real.log (1 / b j) ≤ logp (1 / b j) := le_max_right _ _
              have hmul_j : (j : ℝ) * Real.log 4 ≤ 2 * (j : ℝ) := by
                have := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg j); linarith
              linarith
            have hdp_term : (2 : ℝ) ^ (i + j) * e / ((N : ℝ) * Real.sqrt D_row) ≤
                κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / Real.log r := by
              have h1 : (2 : ℝ) ^ (i + j) * e / ((N : ℝ) * Real.sqrt D_row) ≤
                  (2 : ℝ) ^ (i + j) * (κ₂ * nj * Real.log (Real.exp 1 * (N : ℝ) / nj) / Real.log r) /
                    ((N : ℝ) * Real.sqrt D_row) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he_dp (by positivity)) (by positivity)
              have h2 : (2 : ℝ) ^ (i + j) * (κ₂ * nj * Real.log (Real.exp 1 * (N : ℝ) / nj) / Real.log r) /
                    ((N : ℝ) * Real.sqrt D_row) =
                  κ₂ * b j * q i j * Real.log (Real.exp 1 * (N : ℝ) / nj) / Real.log r := by
                dsimp only [b, q, nj]
                have h4j : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
                rw [h4j, pow_add]
                field_simp [ne_of_gt hN_pos, ne_of_gt hsD_pos, ne_of_gt hlog_r_pos]
              rw [h2] at h1
              refine h1.trans (div_le_div_of_nonneg_right ?_ (le_of_lt hlog_r_pos))
              have hq_nn : 0 ≤ q i j := by dsimp only [q]; positivity
              exact mul_le_mul_of_nonneg_left hlog_arg (mul_nonneg (mul_nonneg hκ₂ (hb_nn j)) hq_nn)
            by_cases hq2 : q i j < ((2 : ℝ) ^ j)⁻¹
            · have h2b_eq : B2b i j = κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) :=
                ite_eq_left_of_eq_true _ _ (eq_true hq2)
              have hdiv_le : κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / Real.log r ≤
                  κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) := by
                apply div_le_self _ hlog_r_ge1
                have : 0 ≤ q i j := by dsimp only [q]; positivity
                have : 0 ≤ logp (1 / b j) := le_max_left _ _
                exact mul_nonneg (mul_nonneg (mul_nonneg hκ₂ (hb_nn j)) ‹0 ≤ q i j›) (by linarith)
              linarith
            · push Not at hq2
              -- Here `σ = q * 4^j ≥ 2^j`, so `r > e * 2^j`, hence `log r ≥ 1 + j * log 2`!
              have hσ_ge : (2 : ℝ) ^ j ≤ σ := by
                dsimp only [σ, q] at hq2 ⊢
                have h4j : (2 : ℝ) ^ (i + j) = (2 : ℝ) ^ i * (2 : ℝ) ^ j := pow_add 2 i j
                rw [h4j]
                have hmul := mul_le_mul_of_nonneg_right hq2 (show (0 : ℝ) ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ j by positivity)
                have hL : ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j * (2 : ℝ) ^ j) = (2 : ℝ) ^ j := by
                  field_simp
                have hR : (2 : ℝ) ^ i / ((2 : ℝ) ^ j * Real.sqrt D_row) * ((2 : ℝ) ^ j * (2 : ℝ) ^ j) =
                    (2 : ℝ) ^ i * (2 : ℝ) ^ j / Real.sqrt D_row := by
                  field_simp [ne_of_gt hsD_pos]
                linarith
              have hlog_ge : 1 + (j : ℝ) * Real.log 2 ≤ Real.log r := by
                have hre : Real.exp 1 * (2 : ℝ) ^ j ≤ r := by
                  have : Real.exp 1 * (2 : ℝ) ^ j ≤ Real.exp 1 * σ :=
                    mul_le_mul_of_nonneg_left hσ_ge (le_of_lt (Real.exp_pos 1))
                  linarith
                have hlog := Real.log_le_log (by positivity) hre
                rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity),
                  Real.log_exp, Real.log_pow] at hlog
                exact hlog
              have hden_pos : 0 < 1 + (j : ℝ) * Real.log 2 := by
                have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
              have h2c_eq : B2c i j = κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) /
                  (1 + (j : ℝ) * Real.log 2) := ite_eq_left_of_eq_true _ _ (eq_true ⟨hq2, hq1⟩)
              have hdiv_le : κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / Real.log r ≤
                  B2c i j := by
                rw [h2c_eq]
                apply div_le_div_of_nonneg_left _ hden_pos hlog_ge
                have : 0 ≤ q i j := by dsimp only [q]; positivity
                have : 0 ≤ logp (1 / b j) := le_max_left _ _
                exact mul_nonneg (mul_nonneg (mul_nonneg hκ₂ (hb_nn j)) ‹0 ≤ q i j›) (by linarith)
              linarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]; linarith
    -- Now sum each of the four pieces `B1`, `B2a`, `B2b`, `B2c`!
    -- Geometric sum helper: for any `c > 0`, `∑_{m ∈ range M, c * 2^m < B} c * 2^m ≤ 2 * B`
    -- and `∑_{m ∈ range M, 1 ≤ c / 2^m} 2^m / c ≤ 2`!
    -- Bound 1: `∑ B1 ≤ 25 * max κ₁ e`
    have hS1 : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), B1 i j ≤
        25 * max κ₁ (Real.exp 1) := by
      dsimp only [B1]
      have hfac : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), max κ₁ (Real.exp 1) * b i * b j =
          max κ₁ (Real.exp 1) * (∑ i ∈ Finset.range (K + 1), b i) * (∑ j ∈ Finset.range (K + 1), b j) := by
        calc ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), max κ₁ (Real.exp 1) * b i * b j
            = ∑ i ∈ Finset.range (K + 1), (max κ₁ (Real.exp 1) * b i) * ∑ j ∈ Finset.range (K + 1), b j :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ i ∈ Finset.range (K + 1), max κ₁ (Real.exp 1) * b i) * ∑ j ∈ Finset.range (K + 1), b j :=
              (Finset.sum_mul _ _ _).symm
          _ = max κ₁ (Real.exp 1) * (∑ i ∈ Finset.range (K + 1), b i) * (∑ j ∈ Finset.range (K + 1), b j) :=
              congrArg (· * _) (Finset.mul_sum _ _ _).symm
      rw [hfac]
      have hnn : 0 ≤ ∑ i ∈ Finset.range (K + 1), b i := Finset.sum_nonneg fun i _ => hb_nn i
      have hmax : 0 ≤ max κ₁ (Real.exp 1) := le_trans (by linarith) (le_max_left _ _)
      have hsq : (∑ i ∈ Finset.range (K + 1), b i) * (∑ j ∈ Finset.range (K + 1), b j) ≤ 25 := by
        nlinarith [hb_sum]
      calc max κ₁ (Real.exp 1) * (∑ i ∈ Finset.range (K + 1), b i) * (∑ j ∈ Finset.range (K + 1), b j)
          = max κ₁ (Real.exp 1) * ((∑ i ∈ Finset.range (K + 1), b i) * (∑ j ∈ Finset.range (K + 1), b j)) := by ring
        _ ≤ max κ₁ (Real.exp 1) * 25 := mul_le_mul_of_nonneg_left hsq hmax
        _ = 25 * max κ₁ (Real.exp 1) := by ring
    -- Bound 2a: `∑ B2a ≤ 10`
    have hS2a : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), B2a i j ≤ 10 := by
      have hinner : ∀ i ∈ Finset.range (K + 1),
          ∑ j ∈ Finset.range (K + 1), B2a i j ≤ 2 * b i := by
        intro i _
        dsimp only [B2a, q]
        have heq : ∑ j ∈ Finset.range (K + 1),
            (if 1 ≤ (2 : ℝ) ^ i / ((2 : ℝ) ^ j * Real.sqrt D_row) then
              b i / ((2 : ℝ) ^ i / ((2 : ℝ) ^ j * Real.sqrt D_row)) else 0) =
            b i * ∑ j ∈ Finset.range (K + 1),
              (if Real.sqrt D_row / (2 : ℝ) ^ i * (2 : ℝ) ^ j ≤ 1 then
                Real.sqrt D_row / (2 : ℝ) ^ i * (2 : ℝ) ^ j else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          have hiff : (1 ≤ (2 : ℝ) ^ i / ((2 : ℝ) ^ j * Real.sqrt D_row)) ↔
              (Real.sqrt D_row / (2 : ℝ) ^ i * (2 : ℝ) ^ j ≤ 1) := by
            rw [le_div_iff₀ (by positivity), one_mul, div_mul_eq_mul_div,
              div_le_iff₀ (by positivity), one_mul, mul_comm]
          simp only [hiff]; split_ifs
          · field_simp [ne_of_gt hsD_pos]
          · ring
        rw [heq]
        have hgeom_le : ∑ j ∈ Finset.range (K + 1),
            (if Real.sqrt D_row / (2 : ℝ) ^ i * (2 : ℝ) ^ j ≤ 1 then
              Real.sqrt D_row / (2 : ℝ) ^ i * (2 : ℝ) ^ j else 0) ≤ 2 := by
          simpa using cgj_geom_sum_le (K + 1) (c := Real.sqrt D_row / (2 : ℝ) ^ i) (B := 1) (by positivity) one_pos
        have := mul_le_mul_of_nonneg_left hgeom_le (hb_nn i)
        linarith
      calc ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), B2a i j
          ≤ ∑ i ∈ Finset.range (K + 1), 2 * b i := Finset.sum_le_sum hinner
        _ = 2 * ∑ i ∈ Finset.range (K + 1), b i := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * 5 := by linarith [hb_sum]
        _ = 10 := by norm_num
    -- Bounds 2b + 2c: swap sums `(j` outside `i)`, use `cgj_geom_sum_lt`, then `cgj_b_log_sum_le`!
    have hS2bc : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), (B2b i j + B2c i j) ≤
        130 * κ₂ := by
      rw [Finset.sum_comm]
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h1j_le_2j : ∀ j : ℕ, ((j : ℝ) + 1) ≤ (2 : ℝ) ^ j := by
        intro j; induction j with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]; push_cast
          have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
      have hper_j : ∀ j ∈ Finset.range (K + 1),
          ∑ i ∈ Finset.range (K + 1), (B2b i j + B2c i j) ≤
          κ₂ * (14 * b j + 6 * (b j * logp (1 / b j) / ((j : ℝ) + 1))) := by
        intro j _
        rw [Finset.sum_add_distrib]
        have hc_pos : (0 : ℝ) < 1 / ((2 : ℝ) ^ j * Real.sqrt D_row) := by positivity
        have hq_eq : ∀ i, q i j = (1 / ((2 : ℝ) ^ j * Real.sqrt D_row)) * (2 : ℝ) ^ i := by
          intro i; dsimp only [q]; ring
        have hsum_b : ∑ i ∈ Finset.range (K + 1), B2b i j ≤
            κ₂ * b j * (2 * ((2 : ℝ) ^ j)⁻¹) * (1 + 2 * (j : ℝ) + logp (1 / b j)) := by
          dsimp only [B2b]
          have hpull : ∑ i ∈ Finset.range (K + 1),
              (if q i j < ((2 : ℝ) ^ j)⁻¹ then κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) else 0) =
              κ₂ * b j * (1 + 2 * (j : ℝ) + logp (1 / b j)) *
                ∑ i ∈ Finset.range (K + 1), (if q i j < ((2 : ℝ) ^ j)⁻¹ then q i j else 0) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
          rw [hpull]
          have hgu := cgj_geom_sum_lt (K + 1) hc_pos (show 0 < ((2 : ℝ) ^ j)⁻¹ by positivity)
          simp_rw [← hq_eq] at hgu
          have hnn : 0 ≤ κ₂ * b j * (1 + 2 * (j : ℝ) + logp (1 / b j)) :=
            mul_nonneg (mul_nonneg hκ₂ (hb_nn j)) (by linarith [show 0 ≤ logp (1 / b j) from le_max_left _ _])
          have := mul_le_mul_of_nonneg_left hgu hnn
          linarith
        have hsum_c : ∑ i ∈ Finset.range (K + 1), B2c i j ≤
            κ₂ * b j * 2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) := by
          dsimp only [B2c]
          have hden_pos : 0 < 1 + (j : ℝ) * Real.log 2 := by nlinarith
          have hpull : ∑ i ∈ Finset.range (K + 1),
              (if ((2 : ℝ) ^ j)⁻¹ ≤ q i j ∧ q i j < 1 then
                κ₂ * b j * q i j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) else 0) ≤
              κ₂ * b j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) *
                ∑ i ∈ Finset.range (K + 1), (if q i j < 1 then q i j else 0) := by
            rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
            by_cases h1 : q i j < 1
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
              by_cases h2 : ((2 : ℝ) ^ j)⁻¹ ≤ q i j
              · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h2, h1⟩)]; apply le_of_eq; ring
              · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 h.1))]
                have hq_nn : 0 ≤ q i j := by dsimp only [q]; positivity
                have hnn : 0 ≤ κ₂ * b j * (1 + 2 * (j : ℝ) + logp (1 / b j)) :=
                  mul_nonneg (mul_nonneg hκ₂ (hb_nn j)) (by linarith [show 0 ≤ logp (1 / b j) from le_max_left _ _])
                exact mul_nonneg (div_nonneg hnn (le_of_lt hden_pos)) hq_nn
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 h.2)), mul_zero]
          have hgu := cgj_geom_sum_lt (K + 1) hc_pos one_pos
          simp_rw [← hq_eq] at hgu
          have hnn : 0 ≤ κ₂ * b j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) :=
            div_nonneg (mul_nonneg (mul_nonneg hκ₂ (hb_nn j))
              (by linarith [show 0 ≤ logp (1 / b j) from le_max_left _ _])) (le_of_lt hden_pos)
          have h2 := hpull.trans (mul_le_mul_of_nonneg_left hgu hnn)
          have hrew : κ₂ * b j * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) * (2 * 1) =
              κ₂ * b j * 2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) := by ring
          linarith
        have hinv_le : ((2 : ℝ) ^ j)⁻¹ ≤ 1 / ((j : ℝ) + 1) := by
          rw [one_div]; exact inv_anti₀ (by positivity) (h1j_le_2j j)
        have hden_ge : ((j : ℝ) + 1) / 2 ≤ 1 + (j : ℝ) * Real.log 2 := by nlinarith
        have h12j : (1 + 2 * (j : ℝ)) / ((j : ℝ) + 1) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hlp_nn : 0 ≤ logp (1 / b j) := le_max_left _ _
        have hB_est : 2 * ((2 : ℝ) ^ j)⁻¹ * (1 + 2 * (j : ℝ) + logp (1 / b j)) ≤
            4 + 2 * (logp (1 / b j) / ((j : ℝ) + 1)) := by
          have h1 : 2 * ((2 : ℝ) ^ j)⁻¹ * (1 + 2 * (j : ℝ) + logp (1 / b j)) ≤
              2 * (1 / ((j : ℝ) + 1)) * (1 + 2 * (j : ℝ) + logp (1 / b j)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by linarith)
          have h2 : 2 * (1 / ((j : ℝ) + 1)) * (1 + 2 * (j : ℝ) + logp (1 / b j)) =
              2 * ((1 + 2 * (j : ℝ)) / ((j : ℝ) + 1)) + 2 * (logp (1 / b j) / ((j : ℝ) + 1)) := by ring
          linarith
        have hC_est : 2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) ≤
            8 + 4 * (logp (1 / b j) / ((j : ℝ) + 1)) := by
          have h1 : 2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) ≤
              2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (((j : ℝ) + 1) / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden_ge
          have h2 : 2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (((j : ℝ) + 1) / 2) =
              4 * ((1 + 2 * (j : ℝ)) / ((j : ℝ) + 1)) + 4 * (logp (1 / b j) / ((j : ℝ) + 1)) := by
            have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hj1]; ring
          linarith
        have hkb_nn : 0 ≤ κ₂ * b j := mul_nonneg hκ₂ (hb_nn j)
        have hB2 := mul_le_mul_of_nonneg_left hB_est hkb_nn
        have hC2 := mul_le_mul_of_nonneg_left hC_est hkb_nn
        have hsum_b' : ∑ i ∈ Finset.range (K + 1), B2b i j ≤
            κ₂ * b j * (4 + 2 * (logp (1 / b j) / ((j : ℝ) + 1))) := by linarith
        have hsum_c' : ∑ i ∈ Finset.range (K + 1), B2c i j ≤
            κ₂ * b j * (8 + 4 * (logp (1 / b j) / ((j : ℝ) + 1))) := by
          have : κ₂ * b j * 2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2) =
              κ₂ * b j * (2 * (1 + 2 * (j : ℝ) + logp (1 / b j)) / (1 + (j : ℝ) * Real.log 2)) := by ring
          linarith
        have hcomb : κ₂ * b j * (4 + 2 * (logp (1 / b j) / ((j : ℝ) + 1))) +
            κ₂ * b j * (8 + 4 * (logp (1 / b j) / ((j : ℝ) + 1))) ≤
            κ₂ * (14 * b j + 6 * (b j * logp (1 / b j) / ((j : ℝ) + 1))) := by
          have hdiff : κ₂ * (14 * b j + 6 * (b j * logp (1 / b j) / ((j : ℝ) + 1))) -
              (κ₂ * b j * (4 + 2 * (logp (1 / b j) / ((j : ℝ) + 1))) +
               κ₂ * b j * (8 + 4 * (logp (1 / b j) / ((j : ℝ) + 1)))) = 2 * (κ₂ * b j) := by ring
          linarith
        linarith
      have hlog_sum : ∑ j ∈ Finset.range (K + 1), b j * logp (1 / b j) / ((j : ℝ) + 1) ≤ 10 :=
        cgj_b_log_sum_le (K + 1) b hb_nn hb_sum
      calc ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (K + 1), (B2b i j + B2c i j)
          ≤ ∑ j ∈ Finset.range (K + 1), κ₂ * (14 * b j + 6 * (b j * logp (1 / b j) / ((j : ℝ) + 1))) :=
            Finset.sum_le_sum hper_j
        _ = κ₂ * (14 * (∑ j ∈ Finset.range (K + 1), b j) +
              6 * (∑ j ∈ Finset.range (K + 1), b j * logp (1 / b j) / ((j : ℝ) + 1))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ κ₂ * (14 * 5 + 6 * 10) := mul_le_mul_of_nonneg_left (by linarith [hb_sum, hlog_sum]) hκ₂
        _ = 130 * κ₂ := by ring
    -- Combine all 4 bounds!
    calc ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), term i j
        ≤ ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (B1 i j + B2a i j + (B2b i j + B2c i j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by linarith [hpt i j]
      _ = (∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), B1 i j) +
          (∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), B2a i j) +
          (∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), (B2b i j + B2c i j)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 25 * max κ₁ (Real.exp 1) + 10 + 130 * κ₂ := by linarith [hS1, hS2a, hS2bc]
  -- Multiply `hmain` by `2 * √D_row`!
  rw [htotal_eq]
  have hmul_eq : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        (if (S i).card ≤ (S j).card ∧ (S i).Nonempty ∧ (S j).Nonempty ∧
            Real.sqrt D_row < (2 : ℝ) ^ (i + j) then
          (2 : ℝ) ^ (i + j) / (N : ℝ) * (∑ a ∈ S i, ∑ b' ∈ S j, M₀ a b')
        else 0) =
      Real.sqrt D_row * ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), term i j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    dsimp only [term]; split_ifs
    · field_simp [ne_of_gt hN_pos, ne_of_gt hsD_pos]
    · ring
  refine hsymm_red.trans ?_
  rw [hmul_eq]
  unfold alphaCGJ
  have := mul_le_mul_of_nonneg_left hmain (le_of_lt hsD_pos)
  linarith

/-! ### Part 3: Constructive `1/8`-Net & Proposition A.6 (`prop:app-spectrum`) -/

/-- Constructive stars-and-bars `1/8`-net of the unit sphere `S^{N-1}` inside the unit ball
    of cardinality at most `2^(10 * N)`:
    every `(s, k)` with `s : Fin N → Bool`, `k : Fin N → ℕ`, `∑ i, k i ≤ 8 * N` represents the
    vector `v_i = (±1) * k_i / (8 √N)`. -/
def quantizedCodes (N : ℕ) : Finset ((Fin N → Bool) × (Fin N → Fin (8 * N + 1))) :=
  Finset.univ.filter (fun p => ∑ i : Fin N, (p.2 i).1 ≤ 8 * N)

noncomputable def quantizedVec (N : ℕ) (p : (Fin N → Bool) × (Fin N → Fin (8 * N + 1))) :
    Fin N → ℝ :=
  fun i => (if p.1 i then (1 : ℝ) else -1) * ((p.2 i).1 : ℝ) / (8 * Real.sqrt (N : ℝ))

/-- Cardinality of `quantizedCodes N` is at most `2^(10 * N)` via the stars-and-bars injection
    into `Finset (Fin (9 * N))`. -/
lemma card_quantizedCodes_le (N : ℕ) :
    (quantizedCodes N).card ≤ 2 ^ (10 * N) := by
  classical
  -- Map `p = (s, k)` injectively into `(Fin N → Bool) × Finset (Fin (9 * N))`!
  let enc : { p // p ∈ quantizedCodes N } → (Fin N → Bool) × Finset (Fin (9 * N)) := fun ⟨p, hp⟩ =>
    let k := p.2
    have hsum : ∑ i : Fin N, (k i).1 ≤ 8 * N := (Finset.mem_filter.mp hp).2
    let S : Finset (Fin (9 * N)) := Finset.univ.image fun i : Fin N =>
      ⟨(∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ i), (k j).1) + i.1, by
        have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ i), (k j).1 ≤ ∑ j : Fin N, (k j).1 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        omega⟩
    (p.1, S)
  have hinj : Function.Injective enc := by
    rintro ⟨⟨s₁, k₁⟩, h₁⟩ ⟨⟨s₂, k₂⟩, h₂⟩ heq
    have hs : s₁ = s₂ := congrArg Prod.fst heq
    have hS : (enc ⟨(s₁, k₁), h₁⟩).2 = (enc ⟨(s₂, k₂), h₂⟩).2 := congrArg Prod.snd heq
    -- Prove prefix sums match by strong induction on `i : ℕ`!
    let pref : (Fin N → Fin (8 * N + 1)) → Fin N → ℕ := fun k i =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ i), (k j).1) + i.1
    have hpref_strict : ∀ k (i j : Fin N), i < j → pref k i < pref k j := by
      intro k i j hij
      dsimp only [pref]
      have hsub : Finset.univ.filter (fun x : Fin N => x ≤ i) ⊆
          Finset.univ.filter (fun x : Fin N => x ≤ j) := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact le_trans hx (le_of_lt hij)
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun x => (k x).1)
      have : i.1 < j.1 := hij
      omega
    -- Two strictly increasing functions `f₁, f₂ : Fin N → ℕ` with the same image set are equal!
    have himg_eq : Finset.univ.image (pref k₁) = Finset.univ.image (pref k₂) := by
      have hval : (enc ⟨(s₁, k₁), h₁⟩).2.image Fin.val = (enc ⟨(s₂, k₂), h₂⟩).2.image Fin.val := by
        rw [hS]
      have hleft : (enc ⟨(s₁, k₁), h₁⟩).2.image Fin.val = Finset.univ.image (pref k₁) := by
        ext x; simp [enc, pref]
      have hright : (enc ⟨(s₂, k₂), h₂⟩).2.image Fin.val = Finset.univ.image (pref k₂) := by
        ext x; simp [enc, pref]
      rw [← hleft, ← hright, hval]
    have hpref_eq : ∀ i : Fin N, pref k₁ i = pref k₂ i := by
      intro i
      -- Induction on `i.1`!
      have hind : ∀ n (hn : n < N), pref k₁ ⟨n, hn⟩ = pref k₂ ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          set i₀ : Fin N := ⟨n, hn⟩
          -- `pref k₁ i₀` is in `image (pref k₂)`, say `pref k₁ i₀ = pref k₂ j`.
          have hm1 : pref k₁ i₀ ∈ Finset.univ.image (pref k₂) := by
            rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm1
          have hm2 : pref k₂ i₀ ∈ Finset.univ.image (pref k₁) := by
            rw [himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm2
          have hle1 : pref k₁ i₀ ≤ pref k₂ i₀ := by
            by_contra hgt; push Not at hgt
            -- Then `pref k₁ r = pref k₂ i₀ < pref k₁ i₀`, so `r < i₀`, contradicting `ih r`!
            have hrlt : r < i₀ := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hlt
              · omega
              · have := hpref_strict k₁ i₀ r hlt; omega
            have heq_r := ih r.1 hrlt r.2
            have : pref k₂ r = pref k₂ i₀ := by rw [← heq_r, hr]
            have := hpref_strict k₂ r i₀ hrlt
            omega
          have hle2 : pref k₂ i₀ ≤ pref k₁ i₀ := by
            by_contra hgt; push Not at hgt
            have hjlt : j < i₀ := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hlt
              · omega
              · have := hpref_strict k₂ i₀ j hlt; omega
            have heq_j := ih j.1 hjlt j.2
            have : pref k₁ j = pref k₁ i₀ := by rw [heq_j, hj]
            have := hpref_strict k₁ j i₀ hjlt
            omega
          omega
      exact hind i.1 i.2
    have hk : k₁ = k₂ := by
      funext i
      apply Fin.ext
      have hcurr := hpref_eq i
      dsimp only [pref] at hcurr
      cases hi0 : i.1 with
      | zero =>
        have hflt : Finset.univ.filter (fun j : Fin N => j ≤ i) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hle; apply Fin.ext; have : j.1 ≤ i.1 := hle; omega
          · rintro rfl; exact le_rfl
        rw [hflt, Finset.sum_singleton, Finset.sum_singleton] at hcurr
        omega
      | succ m =>
        let prev : Fin N := ⟨m, by omega⟩
        have hprev := hpref_eq prev
        dsimp only [pref] at hprev
        have hflt : Finset.univ.filter (fun j : Fin N => j ≤ i) =
            insert i (Finset.univ.filter (fun j : Fin N => j ≤ prev)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hle
            have : j.1 ≤ m + 1 := by rw [← hi0]; exact hle
            by_cases hjeq : j.1 = m + 1
            · left; apply Fin.ext; omega
            · right; change j.1 ≤ m; omega
          · rintro (rfl | hle)
            · exact le_rfl
            · change j.1 ≤ i.1; change j.1 ≤ m at hle; omega
        have hnot : i ∉ Finset.univ.filter (fun j : Fin N => j ≤ prev) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hle; change i.1 ≤ m at hle; omega
        rw [hflt, Finset.sum_insert hnot, Finset.sum_insert hnot] at hcurr
        omega
    apply Subtype.ext; exact Prod.ext hs hk
  have hcard := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_finset] at hcard
  calc (quantizedCodes N).card ≤ 2 ^ N * 2 ^ (9 * N) := hcard
    _ = 2 ^ (N + 9 * N) := (pow_add 2 N (9 * N)).symm
    _ = 2 ^ (10 * N) := by ring_nf

/-- Every unit vector `u` (`∑ u_i^2 = 1`) is within `ℓ²`-distance `1 / 8` of some `v = quantizedVec N p`
    with `p ∈ quantizedCodes N` and `∑ v_i^2 ≤ 1`. -/
lemma exists_quantized_approx {N : ℕ} (hN : 1 ≤ N) (u : Fin N → ℝ)
    (hu : ∑ i : Fin N, u i ^ 2 = 1) :
    ∃ p ∈ quantizedCodes N,
      (∑ i : Fin N, quantizedVec N p i ^ 2 ≤ 1) ∧
      (∑ i : Fin N, (u i - quantizedVec N p i) ^ 2 ≤ 1 / 64) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hu_le1 : ∀ i : Fin N, |u i| ≤ 1 := fun i => by
    have hsq : u i ^ 2 ≤ 1 := (Finset.single_le_sum (fun x _ => sq_nonneg (u x)) (Finset.mem_univ i)).trans hu.le
    exact abs_le_of_sq_le_sq (by linarith : u i ^ 2 ≤ (1 : ℝ) ^ 2) (by norm_num)
  have hsum_abs : ∑ i : Fin N, |u i| ≤ Real.sqrt (N : ℝ) := by
    have hcs : (∑ i : Fin N, |u i|) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, |u i| ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun i => |u i|)
    simp_rw [sq_abs] at hcs
    rw [hu, mul_one] at hcs
    have hnn : 0 ≤ ∑ i : Fin N, |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  let kVal : Fin N → ℕ := fun i => Nat.floor (8 * Real.sqrt (N : ℝ) * |u i|)
  have hk_sum_le : ∑ i : Fin N, kVal i ≤ 8 * N := by
    have hcast : ((∑ i : Fin N, kVal i : ℕ) : ℝ) ≤ (8 * N : ℕ) := by
      rw [Nat.cast_sum]
      calc ∑ i : Fin N, (kVal i : ℝ)
          ≤ ∑ i : Fin N, 8 * Real.sqrt (N : ℝ) * |u i| :=
            Finset.sum_le_sum fun i _ => Nat.floor_le (by positivity)
        _ = 8 * Real.sqrt (N : ℝ) * ∑ i : Fin N, |u i| := (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ = 8 * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hN_pos)]
        _ = ((8 * N : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hcast
  let p : (Fin N → Bool) × (Fin N → Fin (8 * N + 1)) :=
    (fun i => decide (0 ≤ u i),
     fun i => ⟨kVal i, by
       have : kVal i ≤ ∑ j : Fin N, kVal j :=
         Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
       omega⟩)
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_sum_le⟩, ?_, ?_⟩
  · -- `∑ (quantizedVec N p i)^2 ≤ 1`
    calc ∑ i : Fin N, quantizedVec N p i ^ 2
        ≤ ∑ i : Fin N, u i ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          dsimp only [quantizedVec, p]
          have h1 : ((if decide (0 ≤ u i) then (1 : ℝ) else -1) * (kVal i : ℝ) / (8 * Real.sqrt (N : ℝ))) ^ 2 =
              ((kVal i : ℝ) / (8 * Real.sqrt (N : ℝ))) ^ 2 := by
            split_ifs <;> ring
          rw [h1, ← sq_abs (u i)]
          have hle : (kVal i : ℝ) / (8 * Real.sqrt (N : ℝ)) ≤ |u i| := by
            rw [div_le_iff₀ (by positivity)]
            exact (Nat.floor_le (by positivity)).trans_eq (by ring)
          exact pow_le_pow_left₀ (by positivity) hle 2
      _ = 1 := hu
  · -- `∑ (u i - quantizedVec N p i)^2 ≤ 1 / 64`
    calc ∑ i : Fin N, (u i - quantizedVec N p i) ^ 2
        ≤ ∑ _i : Fin N, (1 / (8 * Real.sqrt (N : ℝ))) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          have habs : |u i - quantizedVec N p i| ≤ 1 / (8 * Real.sqrt (N : ℝ)) := by
            dsimp only [quantizedVec, p]
            have hfl1 : (kVal i : ℝ) ≤ 8 * Real.sqrt (N : ℝ) * |u i| := Nat.floor_le (by positivity)
            have hfl2 : 8 * Real.sqrt (N : ℝ) * |u i| < (kVal i : ℝ) + 1 := Nat.lt_floor_add_one _
            by_cases hpos : 0 ≤ u i
            · simp only [decide_eq_true_eq.mpr hpos, ↓reduceIte, one_mul]
              rw [abs_of_nonneg hpos] at hfl1 hfl2
              rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)))]
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith
            · push Not at hpos
              simp only [decide_eq_false_iff_not.mpr (not_le_of_gt hpos), Bool.false_eq_true, ↓reduceIte]
              rw [abs_of_neg hpos] at hfl1 hfl2
              have hval : u i - (-1 * (kVal i : ℝ) / (8 * Real.sqrt (N : ℝ))) =
                  -(((-u i) - (kVal i : ℝ) / (8 * Real.sqrt (N : ℝ)))) := by ring
              rw [hval, abs_neg, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)))]
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith
          rw [← sq_abs (u i - quantizedVec N p i)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (N : ℝ) * (1 / (8 * Real.sqrt (N : ℝ))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / 64 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hN_pos)]
          field_simp [ne_of_gt hN_pos]; ring

/-- Operator norm bound for symmetric real matrices via the constructive `1/8`-net:
    `matOpNorm M ≤ 2 * sup_{p ∈ quantizedCodes N} |v_p^T M v_p|`. -/
lemma symm_matOpNorm_le_two_mul_quantized {N : ℕ} (hN : 1 ≤ N)
    (M : Matrix (Fin N) (Fin N) ℝ) (hM : Mᵀ = M)
    {B : ℝ} (hB : 0 ≤ B)
    (hnet : ∀ p ∈ quantizedCodes N, ∑ i : Fin N, quantizedVec N p i ^ 2 ≤ 1 →
      |∑ a : Fin N, ∑ b : Fin N, quantizedVec N p a * M a b * quantizedVec N p b| ≤ B) :
    matOpNorm M ≤ 2 * B := by
  -- Use `matOpNorm M = sup_{‖u‖=1} |u^T M u|` via `Matrix.IsHermitian.eigenvalues`!
  -- Actually, even simpler: take a unit eigenvector `u` of `M` achieving `|u^T M u| = matOpNorm M`!
  have hHerm : M.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
  -- By spectral theorem (`hHerm.eigenvectorBasis`), there exists an orthonormal eigenbasis with
  -- `‖M‖ = max_i |λ_i|`. Let `i₀` maximize `|λ_i|`; then `u := hHerm.eigenvectorBasis i₀` is a unit
  -- vector with `M *ᵥ u = λ_{i₀} • u` and `|u^T M u| = |λ_{i₀}| = matOpNorm M`!
  have hex_unit : ∃ u : Fin N → ℝ, (∑ i : Fin N, u i ^ 2 = 1) ∧
      matOpNorm M ≤ |∑ a : Fin N, ∑ b : Fin N, u a * M a b * u b| := by
    have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun i => |hHerm.eigenvalues i|) Finset.univ_nonempty
    let u : Fin N → ℝ := fun a => hHerm.eigenvectorBasis i₀ a
    have hu_norm : ∑ a : Fin N, u a ^ 2 = 1 := by
      have h1 := hHerm.eigenvectorBasis.orthonormal.1 i₀
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ a : Fin N, ‖u a‖ ^ 2) ^ 2 = 1 ^ 2 := by rw [h1]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hMu : ∀ a : Fin N, ∑ b : Fin N, M a b * u b = hHerm.eigenvalues i₀ * u a := by
      intro a
      have hv := congrFun (hHerm.mulVec_eigenvectorBasis i₀) a
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u] using hv
    have hquad : ∑ a : Fin N, ∑ b : Fin N, u a * M a b * u b = hHerm.eigenvalues i₀ := by
      have h1 : ∀ a : Fin N, ∑ b : Fin N, u a * M a b * u b = u a * ∑ b : Fin N, M a b * u b := by
        intro a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      simp_rw [h1, hMu]
      have h2 : ∑ a : Fin N, u a * (hHerm.eigenvalues i₀ * u a) = hHerm.eigenvalues i₀ * ∑ a : Fin N, u a ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      rw [h2, hu_norm, mul_one]
    -- Show `matOpNorm M ≤ |hHerm.eigenvalues i₀|`:
    have hop_le : matOpNorm M ≤ |hHerm.eigenvalues i₀| := by
      rw [matOpNorm_eq_toEuclideanCLM]
      apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
      intro x
      set b := hHerm.eigenvectorBasis
      have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin N, (inner ℝ (b i) x) ^ 2 := by
        have h := b.sum_sq_norm_inner_right x
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hMx_inner : ∀ i : Fin N, inner ℝ (b i) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) =
          hHerm.eigenvalues i * inner ℝ (b i) x := by
        intro i
        have hself : inner ℝ (b i) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) =
            inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) M (b i)) x := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          change ∑ a : Fin N, (∑ c : Fin N, M a c * x c) * b i a =
            ∑ c : Fin N, x c * (∑ a : Fin N, M c a * b i a)
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          have hMc : M a c = M c a := congrFun (congrFun hM c) a
          rw [hMc]; ring
        rw [hself]
        have heig : Matrix.toEuclideanCLM (𝕜 := ℝ) M (b i) = hHerm.eigenvalues i • b i := by
          ext a
          have hv := congrFun (hHerm.mulVec_eigenvectorBasis i) a
          change ∑ c : Fin N, M a c * b i c = hHerm.eigenvalues i * b i a
          simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, b] using hv
        rw [heig, inner_smul_left]; simp
      have hMx_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 =
          ∑ i : Fin N, (hHerm.eigenvalues i * inner ℝ (b i) x) ^ 2 := by
        have h := b.sum_sq_norm_inner_right (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)
        rw [← h]; apply Finset.sum_congr rfl; intro i _
        rw [hMx_inner i, Real.norm_eq_abs, sq_abs]
      have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 ≤ (|hHerm.eigenvalues i₀| * ‖x‖) ^ 2 := by
        rw [hMx_norm, mul_pow, sq_abs, hx_norm, Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        rw [mul_pow]
        have hle : hHerm.eigenvalues i ^ 2 ≤ hHerm.eigenvalues i₀ ^ 2 := by
          rw [← sq_abs (hHerm.eigenvalues i), ← sq_abs (hHerm.eigenvalues i₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      exact le_of_sq_le_sq hsq_le (mul_nonneg (abs_nonneg _) (norm_nonneg x))
    exact ⟨u, hu_norm, hquad ▸ hop_le⟩
  obtain ⟨u, hu_norm, hop_le⟩ := hex_unit
  obtain ⟨p, hp, hv_norm, hdiff_norm⟩ := exists_quantized_approx hN u hu_norm
  set v := quantizedVec N p
  -- Bound `|u^T M u - v^T M v| = |(u - v)^T M u + v^T M (u - v)| ≤ (1/4) matOpNorm M`:
  have hbilin : ∀ x y : Fin N → ℝ,
      |∑ a : Fin N, ∑ b : Fin N, x a * M a b * y b| ≤
        Real.sqrt (∑ a : Fin N, x a ^ 2) * matOpNorm M * Real.sqrt (∑ b : Fin N, y b ^ 2) := by
    intro x y
    let xe : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm x
    let ye : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm y
    have hinner : ∑ a : Fin N, ∑ b : Fin N, x a * M a b * y b =
        inner ℝ xe (Matrix.toEuclideanCLM (𝕜 := ℝ) M ye) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      change ∑ a : Fin N, ∑ b : Fin N, x a * M a b * y b =
        ∑ a : Fin N, (∑ b : Fin N, M a b * y b) * x a
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; ring
    have hxe : ‖xe‖ = Real.sqrt (∑ a : Fin N, x a ^ 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1; apply Finset.sum_congr rfl; intro a _
      simp [xe, Real.norm_eq_abs, sq_abs]
    have hye : ‖ye‖ = Real.sqrt (∑ b : Fin N, y b ^ 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1; apply Finset.sum_congr rfl; intro b _
      simp [ye, Real.norm_eq_abs, sq_abs]
    rw [hinner, ← hxe, ← hye]
    have hcs := abs_real_inner_le_norm xe (Matrix.toEuclideanCLM (𝕜 := ℝ) M ye)
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M ye‖ ≤ matOpNorm M * ‖ye‖ := by
      rw [matOpNorm_eq_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ ye
    calc |inner ℝ xe (Matrix.toEuclideanCLM (𝕜 := ℝ) M ye)|
        ≤ ‖xe‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M ye‖ := hcs
      _ ≤ ‖xe‖ * (matOpNorm M * ‖ye‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg xe)
      _ = ‖xe‖ * matOpNorm M * ‖ye‖ := by ring
  have hsplit : (∑ a : Fin N, ∑ b : Fin N, u a * M a b * u b) -
      (∑ a : Fin N, ∑ b : Fin N, v a * M a b * v b) =
      (∑ a : Fin N, ∑ b : Fin N, (u a - v a) * M a b * u b) +
      (∑ a : Fin N, ∑ b : Fin N, v a * M a b * (u b - v b)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; ring
  have hd_sqrt : Real.sqrt (∑ a : Fin N, (u a - v a) ^ 2) ≤ 1 / 8 := by
    rw [show (1 / 8 : ℝ) = Real.sqrt (1 / 64) by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hdiff_norm
  have hu_sqrt : Real.sqrt (∑ a : Fin N, u a ^ 2) = 1 := by rw [hu_norm, Real.sqrt_one]
  have hv_sqrt : Real.sqrt (∑ a : Fin N, v a ^ 2) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv_norm
  have h1 := hbilin (fun a => u a - v a) u
  have h2 := hbilin v (fun a => u a - v a)
  rw [hu_sqrt, mul_one] at h1
  have h1' : |∑ a : Fin N, ∑ b : Fin N, (u a - v a) * M a b * u b| ≤ (1 / 8 : ℝ) * matOpNorm M :=
    h1.trans (mul_le_mul_of_nonneg_right hd_sqrt (matOpNorm_nonneg M))
  have h2' : |∑ a : Fin N, ∑ b : Fin N, v a * M a b * (u b - v b)| ≤ (1 / 8 : ℝ) * matOpNorm M := by
    calc |∑ a : Fin N, ∑ b : Fin N, v a * M a b * (u b - v b)|
        ≤ Real.sqrt (∑ a : Fin N, v a ^ 2) * matOpNorm M * Real.sqrt (∑ b : Fin N, (u b - v b) ^ 2) := h2
      _ ≤ 1 * matOpNorm M * (1 / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hv_sqrt (matOpNorm_nonneg M)) hd_sqrt
            (Real.sqrt_nonneg _) (by positivity [matOpNorm_nonneg M])
      _ = (1 / 8 : ℝ) * matOpNorm M := by ring
  have htri : |∑ a : Fin N, ∑ b : Fin N, u a * M a b * u b| ≤
      |∑ a : Fin N, ∑ b : Fin N, v a * M a b * v b| +
      |(∑ a : Fin N, ∑ b : Fin N, u a * M a b * u b) - (∑ a : Fin N, ∑ b : Fin N, v a * M a b * v b)| := by
    have := abs_add_le (∑ a : Fin N, ∑ b : Fin N, v a * M a b * v b)
      ((∑ a : Fin N, ∑ b : Fin N, u a * M a b * u b) - (∑ a : Fin N, ∑ b : Fin N, v a * M a b * v b))
    simpa using this
  have hdiff_abs : |(∑ a : Fin N, ∑ b : Fin N, u a * M a b * u b) -
      (∑ a : Fin N, ∑ b : Fin N, v a * M a b * v b)| ≤ (1 / 4 : ℝ) * matOpNorm M := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hnet_p := hnet p hp hv_norm
  linarith

/-- Discrepancy property verification for ANY `ReversibleSwitchSystem N Ω` (`N ≥ 3`, nonempty `Ω`,
    `D_row = 2 h`, `h = (N - 1) p > 0`, `κ₁ = e^2`, `κ₂ = 2560`):
    `P(¬ HasDiscrepancyProp A (2h/N) e^2 2560) ≤ 2 * (N : ℝ) ^ (-30 : ℤ)` for all `N ≥ 3`! -/
theorem prop_A6_discrepancy_tail {N : ℕ} (hN : 3 ≤ N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : ReversibleSwitchSystem N Ω) (hp : 0 < S.p) :
    let h : ℝ := ((N : ℝ) - 1) * S.p
    let D_row : ℝ := 2 * h
    unifProb (fun ω => ¬HasDiscrepancyProp (Matrix.of (S.A ω)) (D_row / (N : ℝ)) (Real.exp 2) 2560) ≤
      2 * (N : ℝ) ^ (-30 : ℤ) := by
  classical
  intro h D_row
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := mul_pos (by linarith) hp
  have hD_pos : 0 < D_row := by dsimp only [D_row]; positivity
  -- Step 1: For any fixed nonempty `S_set, T_set ⊆ Fin N` with `k = max |S_set| |T_set|`,
  -- bound the probability that `DP` fails for `(S_set, T_set)` by `(e N / k)^(-40 k)`!
  have hpair_tail : ∀ (S_set T_set : Finset (Fin N)), S_set.Nonempty → T_set.Nonempty →
      let μ := (D_row / (N : ℝ)) * (S_set.card : ℝ) * (T_set.card : ℝ)
      let k := (max S_set.card T_set.card : ℝ)
      unifProb (fun ω => ¬(
        (∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b) ≤ Real.exp 2 * μ ∨
        (∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b) *
          Real.log ((∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b) / μ) ≤
          2560 * k * Real.log (Real.exp 1 * (N : ℝ) / k))) ≤
      Real.exp (-40 * k * Real.log (Real.exp 1 * (N : ℝ) / k)) := by
    intro S_set T_set hS_ne hT_ne μ k
    have hμ_pos : 0 < μ := by
      have : (0 : ℝ) < (S_set.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
      have : (0 : ℝ) < (T_set.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT_ne)
      dsimp only [μ]; positivity
    have hk_pos : 0 < k := by
      have : 0 < S_set.card := Finset.card_pos.mpr hS_ne
      dsimp only [k]; exact_mod_cast lt_of_lt_of_le this (le_max_left _ _)
    have hk_leN : k ≤ (N : ℝ) := by
      dsimp only [k]
      have h1 : S_set.card ≤ N := (Finset.card_le_univ S_set).trans (by simp)
      have h2 : T_set.card ≤ N := (Finset.card_le_univ T_set).trans (by simp)
      exact_mod_cast max_le h1 h2
    have hlog_k_ge1 : 1 ≤ Real.log (Real.exp 1 * (N : ℝ) / k) := by
      have hge : Real.exp 1 ≤ Real.exp 1 * (N : ℝ) / k := by
        rw [le_div_iff₀ hk_pos]
        exact mul_le_mul_of_nonneg_left hk_leN (le_of_lt (Real.exp_pos 1))
      have := Real.log_le_log (Real.exp_pos 1) hge
      rwa [Real.log_exp] at this
    -- Define symmetric zero-diagonal weights `c a b = (if a = b then 0 else 1_{a∈S, b∈T} + 1_{b∈S, a∈T})`!
    let c : Fin N → Fin N → ℝ := fun a b =>
      if a = b then 0 else (if a ∈ S_set ∧ b ∈ T_set then 1 else 0) + (if b ∈ S_set ∧ a ∈ T_set then 1 else 0)
    have hc_sym : IsSymZeroDiag c := by
      refine ⟨fun a b => ?_, fun a => by simp [c]⟩
      dsimp only [c]
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]; ring
    have hc_nn : ∀ a b, 0 ≤ c a b := fun a b => by dsimp only [c]; split_ifs <;> norm_num
    have hc_a : ∀ a b, |c a b| ≤ 2 := fun a b => by
      dsimp only [c]; split_ifs <;> norm_num
    have hY_eq : ∀ ω : Ω, pairInner c (S.A ω) = ∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b := by
      intro ω; unfold pairInner; dsimp only [c]
      have ht : ∀ a b : Fin N,
          (if a = b then (0 : ℝ) else
            (if a ∈ S_set ∧ b ∈ T_set then 1 else 0) + (if b ∈ S_set ∧ a ∈ T_set then 1 else 0)) * S.A ω a b =
          (if a ∈ S_set ∧ b ∈ T_set then S.A ω a b else 0) +
          (if b ∈ S_set ∧ a ∈ T_set then S.A ω b a else 0) := by
        intro a b; by_cases h : a = b
        · subst h; simp [S.A_diag]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), S.A_symm ω b a]; split_ifs <;> ring
      simp_rw [ht, Finset.sum_add_distrib]
      have h1 : ∑ a : Fin N, ∑ b : Fin N, (if a ∈ S_set ∧ b ∈ T_set then S.A ω a b else 0) =
          ∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b := by
        have : ∀ a : Fin N, ∑ b : Fin N, (if a ∈ S_set ∧ b ∈ T_set then S.A ω a b else 0) =
            if a ∈ S_set then ∑ b ∈ T_set, S.A ω a b else 0 := by
          intro a; by_cases ha : a ∈ S_set
          · simp [ha, Finset.sum_ite_mem]
          · simp [ha]
        simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : ∑ a : Fin N, ∑ b : Fin N, (if b ∈ S_set ∧ a ∈ T_set then S.A ω b a else 0) =
          ∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b := by
        rw [Finset.sum_comm]; exact h1
      rw [h1, h2]; ring
    have hCsum_le : S.p * ((1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, c a b) ≤ μ := by
      have hcs : (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, c a b ≤ (S_set.card : ℝ) * (T_set.card : ℝ) := by
        dsimp only [c]
        have hle : ∑ a : Fin N, ∑ b : Fin N,
            (if a = b then (0 : ℝ) else
              (if a ∈ S_set ∧ b ∈ T_set then 1 else 0) + (if b ∈ S_set ∧ a ∈ T_set then 1 else 0)) ≤
            ∑ a : Fin N, ∑ b : Fin N,
              ((if a ∈ S_set ∧ b ∈ T_set then (1 : ℝ) else 0) + (if b ∈ S_set ∧ a ∈ T_set then 1 else 0)) := by
          apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
          split_ifs <;> norm_num
        have hval : ∑ a : Fin N, ∑ b : Fin N,
            ((if a ∈ S_set ∧ b ∈ T_set then (1 : ℝ) else 0) + (if b ∈ S_set ∧ a ∈ T_set then 1 else 0)) =
            2 * ((S_set.card : ℝ) * (T_set.card : ℝ)) := by
          simp_rw [Finset.sum_add_distrib]
          have h1 : ∑ a : Fin N, ∑ b : Fin N, (if a ∈ S_set ∧ b ∈ T_set then (1 : ℝ) else 0) =
              (S_set.card : ℝ) * (T_set.card : ℝ) := by
            have : ∀ a : Fin N, ∑ b : Fin N, (if a ∈ S_set ∧ b ∈ T_set then (1 : ℝ) else 0) =
                if a ∈ S_set then (T_set.card : ℝ) else 0 := by
              intro a; by_cases ha : a ∈ S_set <;> simp [ha, Finset.sum_ite_mem]
            simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ a : Fin N, ∑ b : Fin N, (if b ∈ S_set ∧ a ∈ T_set then (1 : ℝ) else 0) =
              (S_set.card : ℝ) * (T_set.card : ℝ) := by
            rw [Finset.sum_comm]; exact h1
          rw [h1, h2]; ring
        linarith
      have hp_le : S.p ≤ D_row / (N : ℝ) := by
        dsimp only [D_row, h]
        rw [le_div_iff₀ hN_pos]
        nlinarith [hp, hN3]
      calc S.p * ((1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, c a b)
          ≤ (D_row / (N : ℝ)) * ((S_set.card : ℝ) * (T_set.card : ℝ)) :=
            mul_le_mul hp_le hcs (by
              apply mul_nonneg (by norm_num)
              exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hc_nn a b) (by positivity)
        _ = μ := by dsimp only [μ]; ring
    -- Apply `prop_A4_tilt_marginal_and_nonneg_mgf` with `a = 2`:
    have hmgf := (prop_A4_tilt_marginal_and_nonneg_mgf (by omega : 2 ≤ N) S hc_sym
      (by norm_num : (0 : ℝ) < 2) hc_a).2 hc_nn
    -- Define threshold `r0` as the smallest value among bad `ω` (or just check if any bad `ω` exists!):
    let bad : Ω → Prop := fun ω => ¬(
      pairInner c (S.A ω) ≤ Real.exp 2 * μ ∨
      pairInner c (S.A ω) * Real.log (pairInner c (S.A ω) / μ) ≤
        2560 * k * Real.log (Real.exp 1 * (N : ℝ) / k))
    have heq_bad : unifProb (fun ω => ¬(
        (∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b) ≤ Real.exp 2 * μ ∨
        (∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b) *
          Real.log ((∑ a ∈ S_set, ∑ b ∈ T_set, S.A ω a b) / μ) ≤
          2560 * k * Real.log (Real.exp 1 * (N : ℝ) / k))) = unifProb bad := by
      unfold unifProb; congr 1; congr 1; congr 1; ext ω; simp [bad, hY_eq]
    rw [heq_bad]
    by_cases hne : (Finset.univ.filter bad).Nonempty
    · -- Pick `ω₀` minimizing `pairInner c (S.A ω)` over `bad`!
      obtain ⟨ω₀, hω₀_mem, hω₀_min⟩ := Finset.exists_min_image (Finset.univ.filter bad)
        (fun ω => pairInner c (S.A ω)) hne
      set r0 := pairInner c (S.A ω₀)
      have hω₀_bad : bad ω₀ := (Finset.mem_filter.mp hω₀_mem).2
      dsimp only [bad] at hω₀_bad
      push Not at hω₀_bad
      have hr0_gt : Real.exp 2 * μ < r0 := hω₀_bad.1
      have hr0_log : 2560 * k * Real.log (Real.exp 1 * (N : ℝ) / k) < r0 * Real.log (r0 / μ) := hω₀_bad.2
      have hr0_pos : 0 < r0 := lt_trans (by positivity) hr0_gt
      have hlog_ge2 : 2 ≤ Real.log (r0 / μ) := by
        have h1 : Real.exp 2 ≤ r0 / μ := (le_div_iff₀ hμ_pos).mpr (le_of_lt hr0_gt)
        have := Real.log_le_log (Real.exp_pos 2) h1
        rwa [Real.log_exp] at this
      -- Set `t = (1/32) * log(r0 / μ) > 0`:
      set t := Real.log (r0 / μ) / 32
      have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
      have hbad_sub : ∀ ω, bad ω → r0 ≤ pairInner c (S.A ω) := fun ω hω =>
        hω₀_min ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩)
      have hm1 : unifProb bad ≤ unifProb (fun ω => r0 ≤ pairInner c (S.A ω)) := unifProb_mono hbad_sub
      have hm2 := unifProb_markov_exp (fun ω => pairInner c (S.A ω)) (u := r0) ht_nn
      have hmgf_t : Real.log (unifMgf (fun ω => pairInner c (S.A ω)) t) ≤ r0 / 32 := by
        have h1 := hmgf t ht_nn
        have hexp32 : Real.exp (16 * 2 * t) = r0 / μ := by
          have : 16 * 2 * t = Real.log (r0 / μ) := by dsimp only [t]; ring
          rw [this, Real.exp_log (div_pos hr0_pos hμ_pos)]
        rw [hexp32] at h1
        have hnum_le : S.p * ((1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, c a b) * (r0 / μ - 1) ≤
            μ * (r0 / μ) := by
          have hsub_pos : 0 ≤ r0 / μ - 1 := by
            have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
            have : Real.exp 2 ≤ r0 / μ := (le_div_iff₀ hμ_pos).mpr (le_of_lt hr0_gt)
            linarith
          calc S.p * ((1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, c a b) * (r0 / μ - 1)
              ≤ μ * (r0 / μ - 1) := mul_le_mul_of_nonneg_right hCsum_le hsub_pos
            _ ≤ μ * (r0 / μ) := by nlinarith [hμ_pos]
        have hμ_cancel : μ * (r0 / μ) = r0 := mul_div_cancel₀ r0 (ne_of_gt hμ_pos)
        linarith
      have hmgf_exp : unifMgf (fun ω => pairInner c (S.A ω)) t ≤ Real.exp (r0 / 32) := by
        rw [← Real.exp_log (unifMgf_pos _ t)]
        exact Real.exp_le_exp.mpr hmgf_t
      have hexp_final : -t * r0 + r0 / 32 ≤ -40 * k * Real.log (Real.exp 1 * (N : ℝ) / k) := by
        have h1 : -t * r0 + r0 / 32 = -(r0 * (Real.log (r0 / μ) - 1)) / 32 := by dsimp only [t]; ring
        rw [h1]
        have h2 : (1 / 2 : ℝ) * Real.log (r0 / μ) ≤ Real.log (r0 / μ) - 1 := by linarith
        have h3 : (1 / 2 : ℝ) * (r0 * Real.log (r0 / μ)) ≤ r0 * (Real.log (r0 / μ) - 1) := by nlinarith
        linarith
      calc unifProb bad
          ≤ Real.exp (-t * r0) * unifMgf (fun ω => pairInner c (S.A ω)) t := hm1.trans hm2
        _ ≤ Real.exp (-t * r0) * Real.exp (r0 / 32) :=
            mul_le_mul_of_nonneg_left hmgf_exp (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-t * r0 + r0 / 32) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-40 * k * Real.log (Real.exp 1 * (N : ℝ) / k)) := Real.exp_le_exp.mpr hexp_final
    · rw [unifProb_eq_zero_of_forall_not (fun ω hω => hne ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩⟩)]
      exact le_of_lt (Real.exp_pos _)
  -- Step 2: Union bound over all nonempty pairs `(S_set, T_set)` grouped by `k = max |S_set| |T_set| ∈ [1..N]`!
  -- Number of subsets of size `≤ k` is `∑_{j=1}^k C(N, j) ≤ k * (e N / k)^k ≤ (e N / k)^(2 k)`,
  -- so number of pairs `(S_set, T_set)` with `max = k` is at most `(e N / k)^(4 k)`!
  -- Each contributes `(e N / k)^(-40 k)`, product `(e N / k)^(-36 k) ≤ (e N)^(-36)` for `k = 1` and
  -- for `k ≥ 2`, `(e N / k)^(-36 k) ≤ e^(-36 k)`? Wait: for `k = N`, `(e N / N)^(-36 N) = e^(-36 N)`!
  -- Let's check for ALL `1 ≤ k ≤ N`: `(e N / k)^(-36 k) ≤ (N : ℝ)^(-31 : ℤ)`!
  -- Check: `36 * k * log(e N / k) ≥ 31 * log N` for ALL `1 ≤ k ≤ N` (`N ≥ 3`):
  --   * If `k = 1`: `36 * (1 + log N) > 36 log N > 31 log N`!
  --   * If `2 ≤ k ≤ N`:
  --     Let `f(x) = x * log(e N / x)` on `[1, N]`. It is CONCAVE (`f''(x) = -1/x < 0`), so its minimum
  --     on `[1, N]` is at the endpoints `x = 1` (`1 + log N`) or `x = N` (`N`)!
  --     Since `N ≥ 3`, `N ≥ log N` (in fact `1 + log N ≤ N` for `N ≥ 3`? Check `N = 3`: `1 + 1.098 = 2.098 ≤ 3`!),
  --     the minimum of `k * log(e N / k)` over `1 ≤ k ≤ N` is `1 + log N`!!
  --     WAIT A SECOND! CHECK THAT!
  --     For ALL `1 ≤ k ≤ N` (`N ≥ 3`), `log N ≤ k * log(e N / k)`!
  --     Proof: `x ↦ x * (1 + log N - log x)` has `f(1) = 1 + log N > log N`, `f(N) = N > log N`,
  --     and for any `x ∈ [1, N]`, `x * log(e N / x) = x + x * log(N / x) ≥ log x + 1 * log(N / x)`
  --     (since `x ≥ 1` and `log(N / x) ≥ 0`, and `x ≥ log x` for all `x > 0`!) `= log N`!!
  --     OH!! ONE-LINE PROOF!! `x + x * log(N / x) ≥ log x + log(N / x) = log N`!!
  have hconc_min : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      Real.log (N : ℝ) ≤ (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
    intro k hk1 hkN
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hNk_ge1 : 1 ≤ (N : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hkN)
    have hlog_Nk : 0 ≤ Real.log ((N : ℝ) / (k : ℝ)) := Real.log_nonneg hNk_ge1
    have hlog_k_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hk_pos]
    have hsplit : Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)) = 1 + Real.log ((N : ℝ) / (k : ℝ)) := by
      rw [mul_div_assoc, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp]
    rw [hsplit, mul_add, mul_one]
    have h1 : Real.log ((N : ℝ) / (k : ℝ)) ≤ (k : ℝ) * Real.log ((N : ℝ) / (k : ℝ)) :=
      le_mul_of_one_le_left hlog_Nk hk1_r
    have h2 : Real.log (N : ℝ) = Real.log (k : ℝ) + Real.log ((N : ℝ) / (k : ℝ)) := by
      rw [Real.log_div (ne_of_gt hN_pos) (ne_of_gt hk_pos)]; ring
    linarith
  -- Also prove `C(N, j) ≤ (e N / j)^j` (`j ≥ 1`) in 5 lines using `j^j / j! ≤ e^j`!
  have hchoose_le : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ((Nat.choose N j : ℕ) : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (j : ℝ)) ^ j := by
    intro j hj1 hjN
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    -- `C(N, j) * j! = descFactorial N j ≤ N^j`, and `j^j / j! ≤ e^j` (single term of `exp j`!)
    have hdesc : (Nat.choose N j : ℝ) * (Nat.factorial j : ℝ) ≤ (N : ℝ) ^ j := by
      have h1 : Nat.choose N j * Nat.factorial j = Nat.descFactorial N j := by
        rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have h2 : Nat.descFactorial N j ≤ N ^ j := Nat.descFactorial_le_pow N j
      exact_mod_cast h1.le.trans h2
    have hpow_fac : (j : ℝ) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (j : ℝ) :=
      Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j
    have hexp_j : Real.exp (j : ℝ) = (Real.exp 1) ^ j := by
      rw [← Real.exp_natCast_mul]; simp
    rw [hexp_j] at hpow_fac
    have hfac_pos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hmul : (Nat.choose N j : ℝ) * (j : ℝ) ^ j ≤ (Real.exp 1) ^ j * (N : ℝ) ^ j := by
      have h1 : (j : ℝ) ^ j ≤ (Real.exp 1) ^ j * (Nat.factorial j : ℝ) :=
        (div_le_iff₀ hfac_pos).mp hpow_fac
      calc (Nat.choose N j : ℝ) * (j : ℝ) ^ j
          ≤ (Nat.choose N j : ℝ) * ((Real.exp 1) ^ j * (Nat.factorial j : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (Real.exp 1) ^ j * ((Nat.choose N j : ℝ) * (Nat.factorial j : ℝ)) := by ring
        _ ≤ (Real.exp 1) ^ j * (N : ℝ) ^ j := mul_le_mul_of_nonneg_left hdesc (by positivity)
    rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
    exact hmul
  -- Also `(e N / j)^j ≤ (e N / k)^k` for `1 ≤ j ≤ k ≤ N`!
  have hpow_mono : ∀ j k : ℕ, 1 ≤ j → j ≤ k → k ≤ N →
      (Real.exp 1 * (N : ℝ) / (j : ℝ)) ^ j ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
    intro j k hj1 hjk hkN
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.exp_log (show 0 < (Real.exp 1 * (N : ℝ) / (j : ℝ)) ^ j by positivity),
        ← Real.exp_log (show 0 < (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k by positivity)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    -- Show `f(x) = x * log(e N / x)` is monotone on `[1, N]` since `f'(x) = log(N / x) ≥ 0`!
    let f : ℝ → ℝ := fun x => x * Real.log (Real.exp 1 * (N : ℝ) / x)
    have hf_deriv : ∀ x ∈ Set.Icc (j : ℝ) (k : ℝ), HasDerivAt f (Real.log ((N : ℝ) / x)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hj_pos hx.1
      have heq : f =ᶠ[nhds x] (fun t => t * (1 + Real.log (N : ℝ) - Real.log t)) := by
        filter_upwards [eventually_gt_nhds hx_pos] with t ht
        dsimp only [f]
        rw [Real.log_div (by positivity) (ne_of_gt ht),
            Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hN_pos), Real.log_exp]
      have h1 : HasDerivAt (fun t => 1 + Real.log (N : ℝ) - Real.log t) (-(x⁻¹)) x := by
        simpa using (hasDerivAt_const x (1 + Real.log (N : ℝ))).fun_sub (Real.hasDerivAt_log (ne_of_gt hx_pos))
      have h2 := (hasDerivAt_id x).mul h1
      have h3 : HasDerivAt f (1 * (1 + Real.log (N : ℝ) - Real.log x) + x * (-x⁻¹)) x :=
        h2.congr_of_eventuallyEq heq
      convert h3 using 1
      rw [Real.log_div (ne_of_gt hN_pos) (ne_of_gt hx_pos)]
      field_simp [ne_of_gt hx_pos]; ring
    have hmvt := mvt_sub_le_of_deriv_le (by exact_mod_cast hjk : (j : ℝ) ≤ (k : ℝ))
      (fun x _ => hasDerivAt_const x (0 : ℝ))
      hf_deriv
      (fun x hx => by
        have hx_pos : 0 < x := lt_of_lt_of_le hj_pos hx.1
        have hx_leN : x ≤ (N : ℝ) := hx.2.trans (by exact_mod_cast hkN)
        exact Real.log_nonneg ((one_le_div hx_pos).mpr hx_leN))
    dsimp only [f] at hmvt
    linarith
  -- Now union-bound over all `(S_set, T_set)` grouped by `k ∈ Icc 1 N`!
  let allPairs : Finset (Finset (Fin N) × Finset (Fin N)) :=
    Finset.univ.filter (fun p => p.1.Nonempty ∧ p.2.Nonempty)
  let badPair : Finset (Fin N) × Finset (Fin N) → Ω → Prop := fun p ω => ¬(
    (∑ a ∈ p.1, ∑ b ∈ p.2, S.A ω a b) ≤ Real.exp 2 * ((D_row / (N : ℝ)) * (p.1.card : ℝ) * (p.2.card : ℝ)) ∨
    (∑ a ∈ p.1, ∑ b ∈ p.2, S.A ω a b) *
      Real.log ((∑ a ∈ p.1, ∑ b ∈ p.2, S.A ω a b) / ((D_row / (N : ℝ)) * (p.1.card : ℝ) * (p.2.card : ℝ))) ≤
      2560 * (max p.1.card p.2.card : ℝ) *
        Real.log (Real.exp 1 * (N : ℝ) / (max p.1.card p.2.card : ℝ)))
  have hsub_ex : ∀ ω, ¬HasDiscrepancyProp (Matrix.of (S.A ω)) (D_row / (N : ℝ)) (Real.exp 2) 2560 →
      ∃ p ∈ allPairs, badPair p ω := by
    intro ω hnot
    unfold HasDiscrepancyProp at hnot; push Not at hnot
    obtain ⟨S_set, T_set, hS, hT, hbad⟩ := hnot
    exact ⟨(S_set, T_set), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hT⟩, hbad⟩
  have hunion := (unifProb_mono hsub_ex).trans (unifProb_exists_le allPairs badPair)
  -- Group `allPairs` by `k = max p.1.card p.2.card ∈ Icc 1 N`!
  have hgroup : ∑ p ∈ allPairs, unifProb (badPair p) ≤
      ∑ k ∈ Finset.Icc 1 N,
        ((allPairs.filter (fun p => max p.1.card p.2.card = k)).card : ℝ) *
        Real.exp (-40 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ))) := by
    have hpart : allPairs = (Finset.Icc 1 N).biUnion (fun k => allPairs.filter (fun p => max p.1.card p.2.card = k)) := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hp
        have h1 : 1 ≤ max p.1.card p.2.card :=
          le_trans (Finset.card_pos.mpr (Finset.mem_filter.mp hp).2.1) (le_max_left _ _)
        have h2 : max p.1.card p.2.card ≤ N :=
          max_le ((Finset.card_le_univ p.1).trans (by simp)) ((Finset.card_le_univ p.2).trans (by simp))
        exact ⟨max p.1.card p.2.card, ⟨h1, h2⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ)
        (fun k => allPairs.filter (fun p => max p.1.card p.2.card = k)) := by
      intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum; intro k _
    calc ∑ p ∈ allPairs.filter (fun p => max p.1.card p.2.card = k), unifProb (badPair p)
        ≤ ∑ _p ∈ allPairs.filter (fun p => max p.1.card p.2.card = k),
            Real.exp (-40 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ))) := by
          apply Finset.sum_le_sum; intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_all, hk_eq⟩
          rcases (Finset.mem_filter.mp hp_all).2 with ⟨hS, hT⟩
          have hpt := hpair_tail p.1 p.2 hS hT
          dsimp only at hpt
          have hk_r : max (p.1.card : ℝ) (p.2.card : ℝ) = (k : ℝ) := by
            rw [← Nat.cast_max, hk_eq]
          exact hpt.trans_eq (by rw [hk_r])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound `|(allPairs.filter (max = k))| ≤ (e N / k)^(4 k)`:
  have hcard_k : ∀ k ∈ Finset.Icc 1 N,
      ((allPairs.filter (fun p => max p.1.card p.2.card = k)).card : ℝ) ≤
        Real.exp (4 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ))) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let subLe : Finset (Finset (Fin N)) := Finset.univ.filter (fun s => 1 ≤ s.card ∧ s.card ≤ k)
    have hsub_prod : allPairs.filter (fun p => max p.1.card p.2.card = k) ⊆ subLe ×ˢ subLe := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_all, hmax⟩
      rcases (Finset.mem_filter.mp hp_all).2 with ⟨hS, hT⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr hS, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr hT, ?_⟩⟩
      · exact hmax ▸ le_max_left _ _
      · exact hmax ▸ le_max_right _ _
    have hsubLe_card : (subLe.card : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) := by
      have hpart_j : subLe = (Finset.Icc 1 k).biUnion (fun j => Finset.univ.filter (fun s : Finset (Fin N) => s.card = j)) := by
        ext s; simp [subLe, Finset.mem_biUnion, Finset.mem_Icc]
      have hdisj_j : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
          (fun j => Finset.univ.filter (fun s : Finset (Fin N) => s.card = j)) := by
        intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
      have hcard_eq : subLe.card = ∑ j ∈ Finset.Icc 1 k, Nat.choose N j := by
        rw [hpart_j, Finset.card_biUnion hdisj_j]
        apply Finset.sum_congr rfl; intro j _
        have hEq : Finset.univ.filter (fun s : Finset (Fin N) => s.card = j) =
            (Finset.univ : Finset (Fin N)).powersetCard j := by
          ext s; simp [Finset.mem_powersetCard]
        rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_eq, Nat.cast_sum]
      calc ∑ j ∈ Finset.Icc 1 k, (Nat.choose N j : ℝ)
          ≤ ∑ _j ∈ Finset.Icc 1 k, (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
            apply Finset.sum_le_sum; intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
            exact (hchoose_le j hj1 (hjk.trans hkN)).trans (hpow_mono j k hj1 hjk hkN)
        _ = (k : ℝ) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
            rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
        _ ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            -- `k ≤ (e)^k ≤ (e N / k)^k`!
            have hk_ek : (k : ℝ) ≤ (Real.exp 1) ^ k := by
              have h1 : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
              rwa [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_natCast_mul]; simp] at h1
            have he_le : Real.exp 1 ≤ Real.exp 1 * (N : ℝ) / (k : ℝ) := by
              rw [le_div_iff₀ hk_pos]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) (le_of_lt (Real.exp_pos 1))
            exact hk_ek.trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he_le k)
        _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) := by rw [← pow_add, two_mul]
    calc ((allPairs.filter (fun p => max p.1.card p.2.card = k)).card : ℝ)
        ≤ ((subLe ×ˢ subLe).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_prod
      _ = (subLe.card : ℝ) * (subLe.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
      _ ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (2 * k) :=
          mul_le_mul hsubLe_card hsubLe_card (Nat.cast_nonneg _) (by positivity)
      _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (4 * k) := by rw [← pow_add]; ring_nf
      _ = Real.exp (4 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ))) := by
          rw [← Real.exp_log (show 0 < (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ (4 * k) by positivity),
              Real.log_pow]; push_cast; ring_nf
  -- Combine: each `k ∈ Icc 1 N` contributes `≤ exp(-36 k log(eN/k)) ≤ exp(-36 log N) = N^(-36) ≤ N^(-31)`!
  -- Summing over `N` terms gives `≤ N * N^(-31) = N^(-30) ≤ 2 * N^(-30)`!
  refine hunion.trans (hgroup.trans ?_)
  calc ∑ k ∈ Finset.Icc 1 N,
        ((allPairs.filter (fun p => max p.1.card p.2.card = k)).card : ℝ) *
        Real.exp (-40 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 1 N, (N : ℝ) ^ (-31 : ℤ) := by
        apply Finset.sum_le_sum; intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        calc ((allPairs.filter (fun p => max p.1.card p.2.card = k)).card : ℝ) *
              Real.exp (-40 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)))
            ≤ Real.exp (4 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ))) *
              Real.exp (-40 * (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ))) :=
              mul_le_mul_of_nonneg_right (hcard_k k hk) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-36 * ((k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)))) := by
              rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
          _ ≤ Real.exp (-31 * Real.log (N : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hmin := hconc_min k hk1 hkN
              have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
              nlinarith
          _ = (N : ℝ) ^ (-31 : ℤ) := by
              simpa using exp_neg_nat_mul_log hN_pos 31
    _ = (N : ℝ) * (N : ℝ) ^ (-31 : ℤ) := by
        rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
    _ = (N : ℝ) ^ (-30 : ℤ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-31 : ℤ)
            = (N : ℝ) ^ (1 : ℤ) * (N : ℝ) ^ (-31 : ℤ) := by rw [zpow_one]
          _ = (N : ℝ) ^ (-30 : ℤ) := by rw [← zpow_add₀ (ne_of_gt hN_pos)]; norm_num
    _ ≤ 2 * (N : ℝ) ^ (-30 : ℤ) := by linarith [show (0 : ℝ) ≤ (N : ℝ) ^ (-30 : ℤ) by positivity]

/-- Explicit spectral constants for Proposition A.6 (`prop:app-spectrum`). -/
noncomputable def kDegConst : ℝ := 10 * Real.sqrt (32 / bernsteinConst)
noncomputable def kLightConst : ℝ := 4 * (10 * Real.log 2 + 2) / bernsteinConst
noncomputable def cSpecConst : ℝ :=
  2 * Real.sqrt 2 * (alphaCGJ (Real.exp 2) 2560 + 1 + kLightConst) + 2

lemma cSpecConst_pos : 0 < cSpecConst := by
  unfold cSpecConst alphaCGJ kLightConst
  have h1 : 0 < bernsteinConst := bernsteinConst_pos
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.exp 1 := Real.exp_pos 1
  have h4 : 0 < max (Real.exp 2) (Real.exp 1) := lt_of_lt_of_le h3 (le_max_right _ _)
  positivity

private lemma prop_A6_deg_tail {N : ℕ} (hN : 100 ≤ N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : ReversibleSwitchSystem N Ω)
    (hmean : ∀ u v : Fin N, u ≠ v → unifExp (fun ω => S.A ω u v) = S.p)
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * S.p)
    (hdeg_regime : (∀ ω v, ∑ w : Fin N, S.A ω v w = ((N : ℝ) - 1) * S.p) ∨
      kDegConst * Real.sqrt (((N : ℝ) - 1) * S.p * Real.log (N : ℝ)) ≤ ((N : ℝ) - 1) * S.p) :
    let h : ℝ := ((N : ℝ) - 1) * S.p
    unifProb (fun ω =>
      ∃ v : Fin N, kDegConst * Real.sqrt (h * Real.log (N : ℝ)) < |∑ w : Fin N, S.A ω v w - h|) ≤
      2 * (N : ℝ) ^ (-30 : ℤ) := by
  classical
  intro h
  have hN3 : 3 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hh_pos : 0 < h := by linarith
  let badDeg : Ω → Prop := fun ω =>
    ∃ v : Fin N, kDegConst * Real.sqrt (h * Real.log (N : ℝ)) < |∑ w : Fin N, S.A ω v w - h|
  change unifProb badDeg ≤ 2 * (N : ℝ) ^ (-30 : ℤ)
  rcases hdeg_regime with hreg | hlarge
  · have h0 : ∀ ω, ¬badDeg ω := by
      intro ω ⟨v, hv⟩
      rw [hreg ω v, sub_self, abs_zero] at hv
      have : 0 ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ)) := by
        unfold kDegConst; positivity [bernsteinConst_pos]
      linarith
    rw [unifProb_eq_zero_of_forall_not h0]; positivity
  · -- Union bound over `v : Fin N` using `prop_A4_bernstein` on row `v`!
    have hunion := unifProb_exists_le (Finset.univ : Finset (Fin N))
      (fun v ω => kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ |∑ w : Fin N, S.A ω v w - h|)
    have hsub : ∀ ω, badDeg ω → ∃ v ∈ (Finset.univ : Finset (Fin N)),
        kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ |∑ w : Fin N, S.A ω v w - h| := by
      rintro ω ⟨v, hv⟩; exact ⟨v, Finset.mem_univ v, le_of_lt hv⟩
    refine (unifProb_mono hsub).trans (hunion.trans ?_)
    calc ∑ v : Fin N, unifProb (fun ω => kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤
            |∑ w : Fin N, S.A ω v w - h|)
        ≤ ∑ _v : Fin N, 2 * (N : ℝ) ^ (-31 : ℤ) := by
          apply Finset.sum_le_sum; intro v _
          let cv : Fin N → Fin N → ℝ := fun a b =>
            if a = b then 0 else if a = v ∨ b = v then 1 else 0
          have hcv_sym : IsSymZeroDiag cv := by
            refine ⟨fun a b => ?_, fun a => by simp [cv]⟩
            dsimp only [cv]; by_cases h : a = b
            · subst h; simp
            · simp [h, Ne.symm h, or_comm]
          have hcv_a : ∀ a b, |cv a b| ≤ 1 := fun a b => by dsimp only [cv]; split_ifs <;> norm_num
          have hYv : ∀ ω : Ω, pairInner cv (S.A ω) = ∑ w : Fin N, S.A ω v w := fun ω => by
            unfold pairInner; dsimp only [cv]
            have ht : ∀ a b : Fin N, (if a = b then (0 : ℝ) else if a = v ∨ b = v then 1 else 0) * S.A ω a b =
                (if a = v then S.A ω v b else 0) + (if b = v then S.A ω v a else 0) := by
              intro a b; by_cases h : a = b
              · subst h; by_cases hav : a = v <;> simp [hav, S.A_diag]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; by_cases hav : a = v
                · subst hav; have hbv : b ≠ a := Ne.symm h; simp [hbv]
                · by_cases hbv : b = v
                  · subst hbv; simp [hav, S.A_symm ω a b]
                  · simp [hav, hbv]
            simp_rw [ht, Finset.sum_add_distrib]
            have h1 : ∑ a : Fin N, ∑ b : Fin N, (if a = v then S.A ω v b else 0) = ∑ b : Fin N, S.A ω v b := by
              rw [Finset.sum_eq_single v]
              · simp
              · intro a _ hne; simp [hne]
              · intro h0; exact (h0 (Finset.mem_univ _)).elim
            have h2 : ∑ a : Fin N, ∑ b : Fin N, (if b = v then S.A ω v a else 0) = ∑ a : Fin N, S.A ω v a := by
              rw [Finset.sum_comm, Finset.sum_eq_single v]
              · simp
              · intro b _ hne; simp [hne]
              · intro h0; exact (h0 (Finset.mem_univ _)).elim
            rw [h1, h2]; ring
          have hEv : unifExp (fun ω => pairInner cv (S.A ω)) = h := by
            simp_rw [hYv]
            unfold unifExp
            rw [Finset.sum_comm, Finset.sum_div]
            have hterm : ∀ w : Fin N, (∑ ω : Ω, S.A ω v w) / (Fintype.card Ω : ℝ) = if w = v then 0 else S.p := by
              intro w; by_cases hw : w = v
              · subst hw; simp [S.A_diag]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]; exact hmean v w (Ne.symm hw)
            simp_rw [hterm]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ite_eq_left_of_eq_true _ _ (eq_true rfl), add_zero]
            have heq : ∑ w ∈ Finset.univ.erase v, (if w = v then (0 : ℝ) else S.p) =
                ∑ _w ∈ Finset.univ.erase v, S.p :=
              Finset.sum_congr rfl fun w hw => ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hw))
            rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have hnorm_cv : pairNormSq cv = (N : ℝ) - 1 := by
            unfold pairNormSq pairInner; dsimp only [cv]
            have ht : ∀ a b : Fin N, (if a = b then (0 : ℝ) else if a = v ∨ b = v then 1 else 0) *
                (if a = b then (0 : ℝ) else if a = v ∨ b = v then 1 else 0) =
                (if a = v ∧ b ≠ v then (1 : ℝ) else 0) + (if b = v ∧ a ≠ v then 1 else 0) := by
              intro a b; by_cases h : a = b
              · subst h; simp
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; by_cases hav : a = v
                · subst hav; have hbv : b ≠ a := Ne.symm h; simp [hbv]
                · by_cases hbv : b = v
                  · subst hbv; simp [hav]
                  · simp [hav, hbv]
            simp_rw [ht, Finset.sum_add_distrib]
            have h1 : ∑ a : Fin N, ∑ b : Fin N, (if a = v ∧ b ≠ v then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
              rw [Finset.sum_eq_single v]
              · simp only [true_and]
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
                  ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr rfl)), add_zero]
                have heq : ∑ b ∈ Finset.univ.erase v, (if b ≠ v then (1 : ℝ) else 0) =
                    ∑ _b ∈ Finset.univ.erase v, (1 : ℝ) :=
                  Finset.sum_congr rfl fun b hb => ite_eq_left_of_eq_true _ _ (eq_true (Finset.ne_of_mem_erase hb))
                rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
              · intro a _ hne; simp [hne]
              · intro h0; exact (h0 (Finset.mem_univ _)).elim
            have h2 : ∑ a : Fin N, ∑ b : Fin N, (if b = v ∧ a ≠ v then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
              rw [Finset.sum_comm]; exact h1
            rw [h1, h2]; ring
          set u := kDegConst * Real.sqrt (h * Real.log (N : ℝ))
          have hu_pos : 0 < u := by dsimp only [u, kDegConst]; positivity [bernsteinConst_pos]
          have hB := prop_A4_bernstein hN3 S hmean hcv_sym one_pos hcv_a hu_pos
          dsimp only at hB
          rw [hEv] at hB
          simp_rw [hYv] at hB
          have hvar_eq : S.p * pairNormSq cv = h := by rw [hnorm_cv]; dsimp only [h]; ring
          rw [hvar_eq, ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hh_pos)), div_one] at hB
          refine hB.trans ?_
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hmin_ge : 31 * Real.log (N : ℝ) ≤ bernsteinConst * min (u ^ 2 / h) u := by
            have h1 : 31 * Real.log (N : ℝ) ≤ bernsteinConst * (u ^ 2 / h) := by
              have hu_sq : u ^ 2 / h = kDegConst ^ 2 * Real.log (N : ℝ) := by
                dsimp only [u]
                rw [mul_pow, Real.sq_sqrt (by positivity)]
                field_simp [ne_of_gt hh_pos]
              rw [hu_sq]
              have hk_sq : bernsteinConst * kDegConst ^ 2 = 3200 := by
                unfold kDegConst
                rw [mul_pow, Real.sq_sqrt (by positivity [bernsteinConst_pos])]
                field_simp [ne_of_gt bernsteinConst_pos]; norm_num
              nlinarith [hlogN_pos]
            have h2 : 31 * Real.log (N : ℝ) ≤ bernsteinConst * u := by
              -- Since `u ≤ h`, we have `u ^ 2 / h ≤ u`!
              have hle : u ^ 2 / h ≤ u := by
                rw [div_le_iff₀ hh_pos]; nlinarith [hlarge]
              have := mul_le_mul_of_nonneg_left hle (le_of_lt bernsteinConst_pos)
              linarith
            rw [mul_min_of_nonneg _ _ (le_of_lt bernsteinConst_pos)]
            exact le_min h1 h2
          calc Real.exp (-bernsteinConst * min (u ^ 2 / h) u)
              ≤ Real.exp (-31 * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
            _ = (N : ℝ) ^ (-31 : ℤ) := by
                simpa using exp_neg_nat_mul_log hN_pos 31
      _ = 2 * (N : ℝ) ^ (-30 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show (N : ℝ) * (2 * (N : ℝ) ^ (-31 : ℤ)) = 2 * ((N : ℝ) ^ (1 : ℤ) * (N : ℝ) ^ (-31 : ℤ)) by
            simp; ring]
          rw [← zpow_add₀ (ne_of_gt hN_pos)]; norm_num

private noncomputable def a6UnitNet (N : ℕ) : Finset ((Fin N → Bool) × (Fin N → Fin (8 * N + 1))) := by
  classical
  exact (quantizedCodes N).filter (fun p => ∑ i : Fin N, quantizedVec N p i ^ 2 ≤ 1)

private noncomputable abbrev a6CLight (N : ℕ) (D_row : ℝ)
    (p : (Fin N → Bool) × (Fin N → Fin (8 * N + 1))) (a b : Fin N) : ℝ :=
  let v := quantizedVec N p
  if a = b then 0 else if |v a * v b| ≤ Real.sqrt D_row / (N : ℝ) then 2 * v a * v b else 0

private lemma prop_A6_light_tail {N : ℕ} (hN : 100 ≤ N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : ReversibleSwitchSystem N Ω)
    (hmean : ∀ u v : Fin N, u ≠ v → unifExp (fun ω => S.A ω u v) = S.p)
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * S.p) :
    let h : ℝ := ((N : ℝ) - 1) * S.p
    let D_row : ℝ := 2 * h
    unifProb (fun ω =>
      ∃ p ∈ a6UnitNet N,
        kLightConst * Real.sqrt D_row <
          |pairInner (a6CLight N D_row p) (S.A ω) - unifExp (fun τ => pairInner (a6CLight N D_row p) (S.A τ))|) ≤
      2 * (N : ℝ) ^ (-30 : ℤ) := by
  classical
  intro h D_row
  let unitNet := a6UnitNet N
  let cLight := a6CLight N D_row
  have hN3 : 3 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  have hp_pos : 0 < S.p := by
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    by_contra hle; push Not at hle
    have : h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt this) hle
    linarith
  have hD_pos : 0 < D_row := by dsimp only [D_row]; positivity
  have hunitNet_card : unitNet.card ≤ 2 ^ (10 * N) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_quantizedCodes_le N)
  let badLight : Ω → Prop := fun ω =>
    ∃ p ∈ unitNet,
      kLightConst * Real.sqrt D_row < |pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ))|
  change unifProb badLight ≤ 2 * (N : ℝ) ^ (-30 : ℤ)
  have hsub : ∀ ω, badLight ω → ∃ p ∈ unitNet,
      kLightConst * Real.sqrt D_row ≤
        |pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ))| := by
    rintro ω ⟨p, hp, hlt⟩; exact ⟨p, hp, le_of_lt hlt⟩
  refine (unifProb_mono hsub).trans ((unifProb_exists_le unitNet _).trans ?_)
  have hper_p : ∀ p ∈ unitNet,
      unifProb (fun ω => kLightConst * Real.sqrt D_row ≤
        |pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ))|) ≤
      2 * Real.exp (-(10 * Real.log 2 + 2) * (N : ℝ)) := by
    intro p hp
    have hv_norm : ∑ i : Fin N, quantizedVec N p i ^ 2 ≤ 1 := (Finset.mem_filter.mp hp).2
    have hc_sym : IsSymZeroDiag (cLight p) := by
      refine ⟨fun a b => ?_, fun a => by simp [cLight, a6CLight]⟩
      dsimp only [cLight, a6CLight]
      by_cases h : a = b
      · subst h; simp
      · simp only [h, Ne.symm h, ↓reduceIte, mul_comm (quantizedVec N p a) (quantizedVec N p b)]
        split_ifs <;> ring
    set a_p : ℝ := 2 * Real.sqrt D_row / (N : ℝ)
    have ha_pos : 0 < a_p := by dsimp only [a_p]; positivity
    have hc_a : ∀ a b, |cLight p a b| ≤ a_p := by
      intro a b; dsimp only [cLight, a6CLight, a_p]
      split_ifs with h1 h2
      · simp; positivity
      · rw [show 2 * quantizedVec N p a * quantizedVec N p b = 2 * (quantizedVec N p a * quantizedVec N p b) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hrew : 2 * (Real.sqrt D_row / (N : ℝ)) = 2 * Real.sqrt D_row / (N : ℝ) := by ring
        linarith
      · simp; positivity
    have hnorm_le : pairNormSq (cLight p) ≤ 2 := by
      unfold pairNormSq pairInner; dsimp only [cLight, a6CLight]
      have hle : ∑ a : Fin N, ∑ b : Fin N,
          (if a = b then (0 : ℝ) else if |quantizedVec N p a * quantizedVec N p b| ≤ Real.sqrt D_row / (N : ℝ)
            then 2 * quantizedVec N p a * quantizedVec N p b else 0) *
          (if a = b then (0 : ℝ) else if |quantizedVec N p a * quantizedVec N p b| ≤ Real.sqrt D_row / (N : ℝ)
            then 2 * quantizedVec N p a * quantizedVec N p b else 0) ≤
          4 * (∑ a : Fin N, quantizedVec N p a ^ 2) * (∑ b : Fin N, quantizedVec N p b ^ 2) := by
        have hfac : 4 * (∑ a : Fin N, quantizedVec N p a ^ 2) * (∑ b : Fin N, quantizedVec N p b ^ 2) =
            ∑ a : Fin N, ∑ b : Fin N, 4 * quantizedVec N p a ^ 2 * quantizedVec N p b ^ 2 := by
          calc 4 * (∑ a : Fin N, quantizedVec N p a ^ 2) * (∑ b : Fin N, quantizedVec N p b ^ 2)
              = (∑ a : Fin N, 4 * quantizedVec N p a ^ 2) * (∑ b : Fin N, quantizedVec N p b ^ 2) :=
                congrArg (· * _) (Finset.mul_sum _ _ _)
            _ = ∑ a : Fin N, (4 * quantizedVec N p a ^ 2) * (∑ b : Fin N, quantizedVec N p b ^ 2) :=
                Finset.sum_mul _ _ _
            _ = ∑ a : Fin N, ∑ b : Fin N, 4 * quantizedVec N p a ^ 2 * quantizedVec N p b ^ 2 :=
                Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        rw [hfac]
        apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
        split_ifs
        · simp only [mul_zero]; positivity
        · apply le_of_eq; ring
        · simp only [mul_zero]; positivity
      have hnn : 0 ≤ ∑ a : Fin N, quantizedVec N p a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [hv_norm]
    set u_p := kLightConst * Real.sqrt D_row
    have hu_pos : 0 < u_p := by
      dsimp only [u_p, kLightConst]
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity [bernsteinConst_pos]
    have hB := prop_A4_bernstein hN3 S hmean hc_sym ha_pos hc_a hu_pos
    refine hB.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hua : u_p / a_p = kLightConst * (N : ℝ) / 2 := by
      dsimp only [u_p, a_p]
      field_simp [ne_of_gt hN_pos, ne_of_gt (Real.sqrt_pos.mpr hD_pos)]
    have hterm2 : (10 * Real.log 2 + 2) * (N : ℝ) ≤ bernsteinConst * (u_p / a_p) := by
      rw [hua]; unfold kLightConst
      have hb0 : bernsteinConst ≠ 0 := ne_of_gt bernsteinConst_pos
      have : bernsteinConst * (4 * (10 * Real.log 2 + 2) / bernsteinConst * (N : ℝ) / 2) =
          2 * ((10 * Real.log 2 + 2) * (N : ℝ)) := by field_simp [hb0]; ring
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    by_cases hv0 : S.p * pairNormSq (cLight p) = 0
    · simp only [hv0, ↓reduceIte, min_self]; linarith
    · simp only [hv0, ↓reduceIte]
      have hv0_pos : 0 < S.p * pairNormSq (cLight p) :=
        lt_of_le_of_ne (mul_nonneg (le_of_lt hp_pos) (pairNormSq_nonneg _)) (Ne.symm hv0)
      have hterm1 : (10 * Real.log 2 + 2) * (N : ℝ) ≤ bernsteinConst * (u_p ^ 2 / (S.p * pairNormSq (cLight p))) := by
        have hv_le : S.p * pairNormSq (cLight p) ≤ 2 * S.p := by nlinarith [hp_pos, hnorm_le]
        have h1 : u_p ^ 2 / (2 * S.p) ≤ u_p ^ 2 / (S.p * pairNormSq (cLight p)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hv0_pos hv_le
        have h2 : u_p ^ 2 / (2 * S.p) = kLightConst ^ 2 * ((N : ℝ) - 1) := by
          dsimp only [u_p, D_row, h]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hp_pos]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hcb_le1 : bernsteinConst ≤ 1 := by
          unfold bernsteinConst
          have : (1 : ℝ) ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
          rw [div_le_one (by positivity)]; linarith
        have hk_ge2 : 4 ≤ kLightConst := by
          unfold kLightConst
          rw [le_div_iff₀ bernsteinConst_pos]
          nlinarith
        have hcb_k2 : 4 * (10 * Real.log 2 + 2) ≤ bernsteinConst * kLightConst ^ 2 := by
          have hbk : bernsteinConst * kLightConst = 4 * (10 * Real.log 2 + 2) := by
            unfold kLightConst; field_simp [ne_of_gt bernsteinConst_pos]
          nlinarith [show bernsteinConst * kLightConst ^ 2 = (bernsteinConst * kLightConst) * kLightConst by ring]
        have h3 : (10 * Real.log 2 + 2) * (N : ℝ) ≤ bernsteinConst * (kLightConst ^ 2 * ((N : ℝ) - 1)) := by
          have hN_half : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
          nlinarith [show 0 < 10 * Real.log 2 + 2 by positivity]
        have h4 := mul_le_mul_of_nonneg_left (h2 ▸ h1) (le_of_lt bernsteinConst_pos)
        linarith
      have hmin := le_min hterm1 hterm2
      rw [← mul_min_of_nonneg _ _ (le_of_lt bernsteinConst_pos)] at hmin
      linarith
  calc ∑ p ∈ unitNet, unifProb (fun ω => kLightConst * Real.sqrt D_row ≤
          |pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ))|)
      ≤ ∑ _p ∈ unitNet, 2 * Real.exp (-(10 * Real.log 2 + 2) * (N : ℝ)) :=
        Finset.sum_le_sum hper_p
    _ = (unitNet.card : ℝ) * (2 * Real.exp (-(10 * Real.log 2 + 2) * (N : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (10 * N) * (2 * Real.exp (-(10 * Real.log 2 + 2) * (N : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hunitNet_card
    _ = 2 * Real.exp (-2 * (N : ℝ)) := by
        have h2pow : (2 : ℝ) ^ (10 * N) = Real.exp (10 * Real.log 2 * (N : ℝ)) := by
          rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ (10 * N) by positivity), Real.log_pow]
          push_cast; ring_nf
        rw [h2pow]
        have : Real.exp (10 * Real.log 2 * (N : ℝ)) * (2 * Real.exp (-(10 * Real.log 2 + 2) * (N : ℝ))) =
            2 * (Real.exp (10 * Real.log 2 * (N : ℝ)) * Real.exp (-(10 * Real.log 2 + 2) * (N : ℝ))) := by ring
        rw [this, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * (N : ℝ) ^ (-30 : ℤ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        -- Show `30 * log N ≤ 2 * N` for `N ≥ 100`:
        -- `log N = log(N / 100) + log 100 ≤ (N / 100 - 1) + 5 = N / 100 + 4`
        -- since `100 ≤ 2^7 ≤ e^5` (as `e ≥ 2.7 ⇒ e^5 ≥ 2.7^5 = 143.48 > 100`!).
        have hlog100 : Real.log 100 ≤ 5 := by
          have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h100 : (100 : ℝ) ≤ Real.exp 5 := by
            have hpow : ((27 / 10 : ℝ)) ^ 5 ≤ (Real.exp 1) ^ 5 :=
              pow_le_pow_left₀ (by norm_num) he27 5
            have hnum : (100 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
            have hexp5 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
            linarith
          have := Real.log_le_log (by norm_num) h100
          rwa [Real.log_exp] at this
        have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) / 100 + 4 := by
          have hsplit : Real.log (N : ℝ) = Real.log ((N : ℝ) / 100) + Real.log 100 := by
            rw [Real.log_div (ne_of_gt hN_pos) (by norm_num)]; ring
          have h1 := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / 100 by positivity)
          linarith
        have h30 : 30 * Real.log (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
        calc Real.exp (-2 * (N : ℝ))
            ≤ Real.exp (-30 * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (N : ℝ) ^ (-30 : ℤ) := by
              simpa using exp_neg_nat_mul_log hN_pos 30

/-- **Proposition A.6 (`prop:app-spectrum` / Prop 4.1(ii)):**
    Simultaneous degree, spectral (`‖A - h Π‖ ≤ C_spec √h`), and `ℓ²`-deviation
    (`∑ δ_v^2 ≤ C_spec^2 N h`) concentration outside probability `6 * N^(-30)` for ANY
    `ReversibleSwitchSystem N Ω` (with `N ≥ 100`, `h = (N - 1) p ≥ 1`, and either `d_v ≡ h`
    deterministically as in `Ω^{reg}_{I,q}(N)` OR `kDegConst * √(h log N) ≤ h` as when
    `h ≥ (log N)^1000 / 3` in `Ω_i(N)`!). -/
theorem prop_A6_degree_and_spectrum {N : ℕ} (hN : 100 ≤ N) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : ReversibleSwitchSystem N Ω)
    (hmean : ∀ u v : Fin N, u ≠ v → unifExp (fun ω => S.A ω u v) = S.p)
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * S.p)
    (hdeg_regime : (∀ ω v, ∑ w : Fin N, S.A ω v w = ((N : ℝ) - 1) * S.p) ∨
      kDegConst * Real.sqrt (((N : ℝ) - 1) * S.p * Real.log (N : ℝ)) ≤ ((N : ℝ) - 1) * S.p) :
    let h : ℝ := ((N : ℝ) - 1) * S.p
    unifProb (fun ω => ¬(
      (∀ v : Fin N, |∑ w : Fin N, S.A ω v w - h| ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ))) ∧
      matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) ≤ cSpecConst * Real.sqrt h ∧
      ∑ v : Fin N, (∑ w : Fin N, S.A ω v w - h) ^ 2 ≤ cSpecConst ^ 2 * (N : ℝ) * h)) ≤
      6 * (N : ℝ) ^ (-30 : ℤ) := by
  classical
  intro h
  have hN3 : 3 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  have hp_pos : 0 < S.p := by
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    by_contra hle; push Not at hle
    have : h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt this) hle
    linarith
  have hp_le1 : S.p ≤ 1 := by
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    have h1 := S.sum_A_eq ω₀
    have h2 : ∑ u : Fin N, ∑ v : Fin N, S.A ω₀ u v ≤ (N : ℝ) * ((N : ℝ) - 1) := by
      have hrow : ∀ u : Fin N, ∑ v : Fin N, S.A ω₀ u v ≤ (N : ℝ) - 1 := fun u => by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), S.A_diag, add_zero]
        calc ∑ v ∈ Finset.univ.erase u, S.A ω₀ u v
            ≤ ∑ _v ∈ Finset.univ.erase u, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
              rcases S.A_zero_one ω₀ u v with hA | hA
              · rw [hA]; norm_num
              · rw [hA]
          _ = (N : ℝ) - 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      calc ∑ u : Fin N, ∑ v : Fin N, S.A ω₀ u v
          ≤ ∑ _u : Fin N, ((N : ℝ) - 1) := Finset.sum_le_sum fun u _ => hrow u
        _ = (N : ℝ) * ((N : ℝ) - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
    nlinarith
  set D_row := 2 * h
  have hD_pos : 0 < D_row := by dsimp only [D_row]; positivity
  let badDeg : Ω → Prop := fun ω =>
    ∃ v : Fin N, kDegConst * Real.sqrt (h * Real.log (N : ℝ)) < |∑ w : Fin N, S.A ω v w - h|
  let badDP : Ω → Prop := fun ω =>
    ¬HasDiscrepancyProp (Matrix.of (S.A ω)) (D_row / (N : ℝ)) (Real.exp 2) 2560
  let unitNet := a6UnitNet N
  let cLight := a6CLight N D_row
  let badLight : Ω → Prop := fun ω =>
    ∃ p ∈ unitNet,
      kLightConst * Real.sqrt D_row < |pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ))|
  -- Combine Events 1, 2, 3!
  have hgood_imp : ∀ ω : Ω, ¬badDeg ω → ¬badDP ω → ¬badLight ω →
      (∀ v : Fin N, |∑ w : Fin N, S.A ω v w - h| ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ))) ∧
      matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) ≤ cSpecConst * Real.sqrt h ∧
      ∑ v : Fin N, (∑ w : Fin N, S.A ω v w - h) ^ 2 ≤ cSpecConst ^ 2 * (N : ℝ) * h := by
    intro ω hndeg hndp hnlight
    have hdeg_ok : ∀ v : Fin N, |∑ w : Fin N, S.A ω v w - h| ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ)) := by
      intro v; by_contra hgt; push Not at hgt; exact hndeg ⟨v, hgt⟩
    have hrow_le : ∀ v : Fin N, ∑ w : Fin N, S.A ω v w ≤ D_row := by
      intro v; dsimp only [D_row]
      rcases hdeg_regime with hreg | hlarge
      · rw [hreg ω v]; linarith
      · have h1 := (le_abs_self _).trans (hdeg_ok v); linarith
    have hDP_ok : HasDiscrepancyProp (Matrix.of (S.A ω)) (D_row / (N : ℝ)) (Real.exp 2) 2560 :=
      not_not.mp hndp
    -- Let `EA : Matrix (Fin N) (Fin N) ℝ := fun a b => if a = b then 0 else S.p` be `E[A]`.
    let EA : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b => if a = b then 0 else S.p
    have hM1_sym : (Matrix.of (S.A ω) - EA)ᵀ = Matrix.of (S.A ω) - EA := by
      ext a b; simp [Matrix.transpose_apply, Matrix.sub_apply, EA, S.A_symm ω b a, eq_comm]
    -- Bound `|v^T (A - EA) v| ≤ (alphaCGJ + 1 + kLightConst) * √D_row` for every `p ∈ unitNet`!
    have hnet_bound : ∀ p ∈ quantizedCodes N, ∑ i : Fin N, quantizedVec N p i ^ 2 ≤ 1 →
        |∑ a : Fin N, ∑ b : Fin N, quantizedVec N p a * (Matrix.of (S.A ω) - EA) a b * quantizedVec N p b| ≤
          (alphaCGJ (Real.exp 2) 2560 + 1 + kLightConst) * Real.sqrt D_row := by
      intro p hp hv_norm
      set v := quantizedVec N p
      have hp_unit : p ∈ unitNet := Finset.mem_filter.mpr ⟨hp, hv_norm⟩
      have hlight_ok : |pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ))| ≤
          kLightConst * Real.sqrt D_row := by
        by_contra hgt; push Not at hgt; exact hnlight ⟨p, hp_unit, hgt⟩
      -- Note `pairInner (cLight p) (S.A ω) = ∑_{a ≠ b, light} v_a v_b A_{ab}`, and
      -- `unifExp (pairInner (cLight p) (S.A ·)) = ∑_{a ≠ b, light} v_a v_b EA_{ab}`!
      have hlight_eq : pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ)) =
          ∑ a : Fin N, ∑ b : Fin N,
            (if |v a * v b| ≤ Real.sqrt D_row / (N : ℝ) then v a * (Matrix.of (S.A ω) - EA) a b * v b else 0) := by
        have h1 : ∀ τ : Ω, pairInner (cLight p) (S.A τ) =
            ∑ a : Fin N, ∑ b : Fin N,
              (if |v a * v b| ≤ Real.sqrt D_row / (N : ℝ) then v a * S.A τ a b * v b else 0) := by
          intro τ; unfold pairInner; dsimp only [cLight, a6CLight, v]
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          by_cases hab : a = b
          · subst hab; simp [S.A_diag]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]; split_ifs <;> ring
        have h2 : unifExp (fun τ => pairInner (cLight p) (S.A τ)) =
            ∑ a : Fin N, ∑ b : Fin N,
              (if |v a * v b| ≤ Real.sqrt D_row / (N : ℝ) then v a * EA a b * v b else 0) := by
          simp_rw [h1]
          unfold unifExp
          have hswap : ∑ τ : Ω, ∑ a : Fin N, ∑ b : Fin N,
              (if |v a * v b| ≤ Real.sqrt D_row / (N : ℝ) then v a * S.A τ a b * v b else 0) =
              ∑ a : Fin N, ∑ b : Fin N, ∑ τ : Ω,
                (if |v a * v b| ≤ Real.sqrt D_row / (N : ℝ) then v a * S.A τ a b * v b else 0) := by
            calc _ = ∑ a : Fin N, ∑ τ : Ω, ∑ b : Fin N, _ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap, Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro b _
          split_ifs with hlt
          · have hpull : ∑ τ : Ω, v a * S.A τ a b * v b = v a * v b * ∑ τ : Ω, S.A τ a b := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; ring
            rw [hpull, mul_div_assoc]
            by_cases hab : a = b
            · subst hab; simp [EA, S.A_diag]
            · change v a * v b * unifExp (fun τ => S.A τ a b) = v a * EA a b * v b
              rw [hmean a b hab]; simp [EA, hab]; ring
          · simp
        rw [h1 ω, h2, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _
        split_ifs
        · simp only [Matrix.sub_apply, Matrix.of_apply]; ring
        · simp
      -- Split total quadratic form into heavy (`> √D_row / N`) + light (`≤ √D_row / N`)!
      have hsplit : ∑ a : Fin N, ∑ b : Fin N, v a * (Matrix.of (S.A ω) - EA) a b * v b =
          (∑ a : Fin N, ∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * S.A ω a b * v b else 0) -
          (∑ a : Fin N, ∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * EA a b * v b else 0) +
          (pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ))) := by
        rw [hlight_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases hgt : Real.sqrt D_row / (N : ℝ) < |v a * v b|
        · have hnot : ¬(|v a * v b| ≤ Real.sqrt D_row / (N : ℝ)) := not_le_of_gt hgt
          simp only [hgt, hnot, ↓reduceIte, Matrix.sub_apply, Matrix.of_apply]; ring
        · have hle : |v a * v b| ≤ Real.sqrt D_row / (N : ℝ) := le_of_not_gt hgt
          simp only [hgt, hle, ↓reduceIte, Matrix.sub_apply, Matrix.of_apply]; ring
      -- Heavy-A bound via `theorem_A5_cgj`:
      have hheavy_A : |∑ a : Fin N, ∑ b : Fin N,
            if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * S.A ω a b * v b else 0| ≤
          alphaCGJ (Real.exp 2) 2560 * Real.sqrt D_row := by
        have h1 : |∑ a : Fin N, ∑ b : Fin N,
              if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * S.A ω a b * v b else 0| ≤
            ∑ a : Fin N, ∑ b : Fin N,
              if Real.sqrt D_row / (N : ℝ) < |v a * v b| then |v a * v b| * S.A ω a b else 0 := by
          calc _ ≤ ∑ a : Fin N, |∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * S.A ω a b * v b else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ a : Fin N, ∑ b : Fin N, |if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * S.A ω a b * v b else 0| :=
                Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
            _ = _ := by
                apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
                split_ifs
                · have hAnn : 0 ≤ S.A ω a b := by
                    rcases S.A_zero_one ω a b with hA | hA
                    · rw [hA]
                    · rw [hA]; norm_num
                  rw [show v a * S.A ω a b * v b = (v a * v b) * S.A ω a b by ring, abs_mul, abs_of_nonneg hAnn]
                · simp
        exact h1.trans (theorem_A5_cgj (by omega) (Matrix.of (S.A ω))
          (fun a b => by rcases S.A_zero_one ω a b with hA | hA <;> simp [hA])
          (fun a b => S.A_symm ω a b) hD_pos
          (by have : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              nlinarith)
          (by norm_num) hrow_le hDP_ok v hv_norm)
      -- Heavy-EA bound: `≤ √D_row` (1-line proof: `p ≤ D_row / N` and `1 < |v_a v_b| / (√D_row / N)`)!
      have hheavy_EA : |∑ a : Fin N, ∑ b : Fin N,
            if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * EA a b * v b else 0| ≤
          Real.sqrt D_row := by
        have hp_le : S.p ≤ D_row / (N : ℝ) := by
          dsimp only [D_row, h]; rw [le_div_iff₀ hN_pos]; nlinarith [hp_pos, hN100]
        calc |∑ a : Fin N, ∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * EA a b * v b else 0|
            ≤ ∑ a : Fin N, ∑ b : Fin N, |if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * EA a b * v b else 0| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ a : Fin N, ∑ b : Fin N, Real.sqrt D_row * (v a ^ 2 * v b ^ 2) := by
              apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
              split_ifs with hgt
              · have hEA_le : |EA a b| ≤ D_row / (N : ℝ) := by
                  dsimp only [EA]; rw [Matrix.of_apply]; split_ifs
                  · simp; positivity
                  · rwa [abs_of_pos hp_pos]
                have hsqD : Real.sqrt D_row * Real.sqrt D_row = D_row := Real.mul_self_sqrt (le_of_lt hD_pos)
                have h1 : |v a * EA a b * v b| = |v a * v b| * |EA a b| := by
                  rw [show v a * EA a b * v b = (v a * v b) * EA a b by ring, abs_mul]
                rw [h1]
                have h2 : |v a * v b| * |EA a b| ≤ |v a * v b| * (D_row / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hEA_le (abs_nonneg _)
                have h3 : |v a * v b| * (D_row / (N : ℝ)) ≤ |v a * v b| * (|v a * v b| * Real.sqrt D_row) := by
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  have hlt' : Real.sqrt D_row < |v a * v b| * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hgt
                  rw [div_le_iff₀ hN_pos]
                  nlinarith [hsqD, Real.sqrt_pos.mpr hD_pos]
                have h4 : |v a * v b| * (|v a * v b| * Real.sqrt D_row) = Real.sqrt D_row * (v a ^ 2 * v b ^ 2) := by
                  rw [← mul_assoc, ← sq, sq_abs, mul_pow]; ring
                linarith
              · simp; positivity
          _ = Real.sqrt D_row * (∑ a : Fin N, v a ^ 2) * (∑ b : Fin N, v b ^ 2) := by
              symm
              calc Real.sqrt D_row * (∑ a : Fin N, v a ^ 2) * (∑ b : Fin N, v b ^ 2)
                  = (∑ a : Fin N, Real.sqrt D_row * v a ^ 2) * (∑ b : Fin N, v b ^ 2) :=
                    congrArg (· * _) (Finset.mul_sum _ _ _)
                _ = ∑ a : Fin N, (Real.sqrt D_row * v a ^ 2) * (∑ b : Fin N, v b ^ 2) :=
                    Finset.sum_mul _ _ _
                _ = ∑ a : Fin N, ∑ b : Fin N, Real.sqrt D_row * (v a ^ 2 * v b ^ 2) :=
                    Finset.sum_congr rfl fun a _ => by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
          _ ≤ Real.sqrt D_row := by
              have hnn : 0 ≤ ∑ a : Fin N, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hsq : (∑ a : Fin N, v a ^ 2) * (∑ b : Fin N, v b ^ 2) ≤ 1 := by nlinarith [hv_norm]
              calc Real.sqrt D_row * (∑ a : Fin N, v a ^ 2) * (∑ b : Fin N, v b ^ 2)
                  = Real.sqrt D_row * ((∑ a : Fin N, v a ^ 2) * (∑ b : Fin N, v b ^ 2)) := by ring
                _ ≤ Real.sqrt D_row * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
                _ = Real.sqrt D_row := mul_one _
      rw [hsplit]
      have htri1 := abs_add_le
        ((∑ a : Fin N, ∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * S.A ω a b * v b else 0) -
         (∑ a : Fin N, ∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * EA a b * v b else 0))
        (pairInner (cLight p) (S.A ω) - unifExp (fun τ => pairInner (cLight p) (S.A τ)))
      have htri2 := abs_sub
        (∑ a : Fin N, ∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * S.A ω a b * v b else 0)
        (∑ a : Fin N, ∑ b : Fin N, if Real.sqrt D_row / (N : ℝ) < |v a * v b| then v a * EA a b * v b else 0)
      linarith
    have hop_M1 : matOpNorm (Matrix.of (S.A ω) - EA) ≤
        2 * ((alphaCGJ (Real.exp 2) 2560 + 1 + kLightConst) * Real.sqrt D_row) := by
      have hB_nn : 0 ≤ (alphaCGJ (Real.exp 2) 2560 + 1 + kLightConst) * Real.sqrt D_row := by
        unfold alphaCGJ kLightConst
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have : 0 < max (Real.exp 2) (Real.exp 1) := lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)
        positivity [bernsteinConst_pos]
      exact symm_matOpNorm_le_two_mul_quantized (by omega) _ hM1_sym hB_nn hnet_bound
    -- Bound `‖EA - h • uniformProj N‖ ≤ 2` via Schur's test!
    have hop_shift : matOpNorm (EA - h • uniformProj N) ≤ 2 := by
      have hsym : (EA - h • uniformProj N)ᵀ = EA - h • uniformProj N := by
        ext a b; simp [Matrix.transpose_apply, Matrix.sub_apply, EA, uniformProj, eq_comm]
      refine schur_test_symm_matOpNorm (EA - h • uniformProj N) hsym (R := 2) (by norm_num) (fun i => ?_)
      -- Row sum of `|EA i j - h / N|`: diagonal contributes `h / N = (N - 1) p / N ≤ 1`,
      -- each of `N - 1` off-diagonal entries contributes `|p - (N - 1) p / N| = p / N`,
      -- total `≤ 1 + (N - 1) p / N ≤ 2`!
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hdiag : |(EA - h • uniformProj N) i i| ≤ 1 := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, EA, uniformProj, Matrix.of_apply,
          ↓reduceIte, zero_sub, abs_neg]
        rw [abs_of_nonneg (by positivity)]
        dsimp only [h]; rw [mul_one_div, div_le_one hN_pos]; nlinarith [hp_le1]
      have hoff : ∑ j ∈ Finset.univ.erase i, |(EA - h • uniformProj N) i j| ≤ 1 := by
        have heach : ∀ j ∈ Finset.univ.erase i, |(EA - h • uniformProj N) i j| = S.p / (N : ℝ) := by
          intro j hj
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, EA, uniformProj, Matrix.of_apply,
            hne, ↓reduceIte]
          have hval : S.p - h * (1 / (N : ℝ)) = S.p / (N : ℝ) := by
            dsimp only [h]; field_simp [ne_of_gt hN_pos]; ring
          rw [hval, abs_of_pos (div_pos hp_pos hN_pos)]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [mul_div_assoc', div_le_one hN_pos]; nlinarith [hp_le1]
      linarith
    have hop_A : matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) ≤ cSpecConst * Real.sqrt h := by
      have hdecom : Matrix.of (S.A ω) - h • uniformProj N =
          (Matrix.of (S.A ω) - EA) + (EA - h • uniformProj N) := by abel
      rw [hdecom]
      have htri := matOpNorm_add_le (Matrix.of (S.A ω) - EA) (EA - h • uniformProj N)
      have hsqrtD : Real.sqrt D_row = Real.sqrt 2 * Real.sqrt h := by
        dsimp only [D_row]; exact Real.sqrt_mul (by norm_num) h
      have h1_le_sh : 1 ≤ Real.sqrt h := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh_ge1
      unfold cSpecConst
      rw [hsqrtD] at hop_M1
      linarith
    -- Finally, `∑ (d_v - h)^2 = ‖(A - h Π) 1‖^2 ≤ ‖A - h Π‖^2 * N ≤ cSpecConst^2 * N * h`!
    have hdelta_sq : ∑ v : Fin N, (∑ w : Fin N, S.A ω v w - h) ^ 2 ≤ cSpecConst ^ 2 * (N : ℝ) * h := by
      let ones : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm (fun _ => (1 : ℝ))
      have hones_norm : ‖ones‖ ^ 2 = (N : ℝ) := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [ones]
      have hMv : ∀ v : Fin N, Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of (S.A ω) - h • uniformProj N) ones v =
          ∑ w : Fin N, S.A ω v w - h := by
        intro v
        change ∑ w : Fin N, (Matrix.of (S.A ω) - h • uniformProj N) v w * 1 = ∑ w : Fin N, S.A ω v w - h
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, uniformProj, Matrix.of_apply,
          mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hN_pos]
      have hnorm_Mv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of (S.A ω) - h • uniformProj N) ones‖ ^ 2 =
          ∑ v : Fin N, (∑ w : Fin N, S.A ω v w - h) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        apply Finset.sum_congr rfl; intro v _
        rw [hMv v, Real.norm_eq_abs, sq_abs]
      have hop_ones : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of (S.A ω) - h • uniformProj N) ones‖ ≤
          matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) * ‖ones‖ := by
        rw [matOpNorm_eq_toEuclideanCLM]
        exact ContinuousLinearMap.le_opNorm _ ones
      have hsq : ∑ v : Fin N, (∑ w : Fin N, S.A ω v w - h) ^ 2 ≤
          matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) ^ 2 * (N : ℝ) := by
        rw [← hnorm_Mv, ← hones_norm, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hop_ones 2
      have hop_sq : matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) ^ 2 ≤ cSpecConst ^ 2 * h := by
        have := pow_le_pow_left₀ (matOpNorm_nonneg _) hop_A 2
        rwa [mul_pow, Real.sq_sqrt (le_of_lt hh_pos)] at this
      calc ∑ v : Fin N, (∑ w : Fin N, S.A ω v w - h) ^ 2
          ≤ matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) ^ 2 * (N : ℝ) := hsq
        _ ≤ (cSpecConst ^ 2 * h) * (N : ℝ) := mul_le_mul_of_nonneg_right hop_sq (le_of_lt hN_pos)
        _ = cSpecConst ^ 2 * (N : ℝ) * h := by ring
    exact ⟨hdeg_ok, hop_A, hdelta_sq⟩
  have hsub_bad : ∀ ω : Ω,
      ¬((∀ v : Fin N, |∑ w : Fin N, S.A ω v w - h| ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ))) ∧
        matOpNorm (Matrix.of (S.A ω) - h • uniformProj N) ≤ cSpecConst * Real.sqrt h ∧
        ∑ v : Fin N, (∑ w : Fin N, S.A ω v w - h) ^ 2 ≤ cSpecConst ^ 2 * (N : ℝ) * h) →
      badDeg ω ∨ (badDP ω ∨ badLight ω) := by
    intro ω hnot; by_contra h; push Not at h
    exact hnot (hgood_imp ω h.1 h.2.1 h.2.2)
  have hP_deg : unifProb badDeg ≤ 2 * (N : ℝ) ^ (-30 : ℤ) :=
    prop_A6_deg_tail hN S hmean hh_ge1 hdeg_regime
  have hP_dp : unifProb badDP ≤ 2 * (N : ℝ) ^ (-30 : ℤ) :=
    prop_A6_discrepancy_tail hN3 S hp_pos
  have hP_light : unifProb badLight ≤ 2 * (N : ℝ) ^ (-30 : ℤ) :=
    prop_A6_light_tail hN S hmean hh_ge1
  have h1 := unifProb_mono hsub_bad
  have h2 := unifProb_union_le badDeg (fun ω => badDP ω ∨ badLight ω)
  have h3 := add_le_add (le_refl (unifProb badDeg)) (unifProb_union_le badDP badLight)
  have h4 := add_le_add hP_deg (add_le_add hP_dp hP_light)
  exact ((h1.trans h2).trans h3).trans (h4.trans_eq (by ring))

/-! ### Part 4: Proposition A.7 (`prop:app-local`) — Common Neighbors & Two-Step Link Returns -/

/-- Explicit local-return constant `K_loc = 100`. -/
def kLocConst : ℝ := 100

/-- Core conditional anchor-comparison tilt bound underlying both parts of Proposition A.7:
    on any finite nonempty fibre `Ω_f` with `A : Ω_f → Fin N → Fin N → ℝ` (`{0,1}`, symm),
    fixed target `r`, fixed subset `T ⊆ Fin N` (`r ∉ T`), and comparison anchor set `Z` (`|Z| ≥ N/2`)
    such that `∑_{z ∈ Z} ∑_{v ∈ T} A ω z v ≤ 4 h^2` and for each `z ∈ Z`, every `v ∈ T` outside at
    most `4` skipped vertices participates in an involution on `Ω_f` swapping `A_{rv} ↔ A_{zv}`
    with `|Δ Y| ≤ 2`: we get `P(Y ≥ 100 (log N + h^2 / N)) ≤ N^(-33)` for `N ≥ 100`! -/
theorem conditional_anchor_tilt_tail {N : ℕ} (hN : 100 ≤ N) {Ω_f : Type*} [Fintype Ω_f] [Nonempty Ω_f]
    (A : Ω_f → Fin N → Fin N → ℝ)
    (hA01 : ∀ ω u v, A ω u v = 0 ∨ A ω u v = 1)
    (r : Fin N) (T Z : Finset (Fin N)) (hZ_card : (N : ℝ) / 2 ≤ (Z.card : ℝ))
    {h : ℝ} (_hh : 0 ≤ h)
    (hdeg_sum : ∀ ω : Ω_f, ∑ z ∈ Z, ∑ v ∈ T, A ω z v ≤ 4 * h ^ 2)
    (hinv : ∀ z ∈ Z, ∃ (skip : Ω_f → Finset (Fin N)) (φ : Ω_f → Fin N → Ω_f),
      (∀ ω, (skip ω).card ≤ 4) ∧
      (∀ ω v, v ∈ T → v ∉ skip ω → A ω r v ≠ A ω z v →
        φ (φ ω v) v = ω ∧ v ∉ skip (φ ω v) ∧
        A (φ ω v) r v = A ω z v ∧ A (φ ω v) z v = A ω r v ∧
        |(∑ u ∈ T, A ω r u) - (∑ u ∈ T, A (φ ω v) r u)| ≤ 2)) :
    let Y : Ω_f → ℝ := fun ω => ∑ v ∈ T, A ω r v
    unifProb (fun ω => kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) ≤ Y ω) ≤
      (N : ℝ) ^ (-33 : ℤ) := by
  classical
  intro Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := by linarith
  -- Step 1: For every `θ ∈ [0, 1]` and `z ∈ Z`, `tiltExp Y θ Y ≤ 4 + exp 2 * tiltExp Y θ (deg_A(z, T))`!
  have hper_z : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ z ∈ Z,
      tiltExp Y θ Y ≤ 4 + Real.exp 2 * tiltExp Y θ (fun ω => ∑ v ∈ T, A ω z v) := by
    intro θ hθ0 hθ1 z hz
    obtain ⟨skip, φ, hskip_le, hφ⟩ := hinv z hz
    have hZ_sum_pos : 0 < ∑ ω : Ω_f, Real.exp (θ * Y ω) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    unfold tiltExp
    rw [mul_div_assoc', show (4 : ℝ) = (4 * ∑ ω : Ω_f, Real.exp (θ * Y ω)) / (∑ ω : Ω_f, Real.exp (θ * Y ω)) by
      field_simp [ne_of_gt hZ_sum_pos], ← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hZ_sum_pos)
    have h4_eq : 4 * (∑ ω : Ω_f, Real.exp (θ * Y ω)) = ∑ ω : Ω_f, 4 * Real.exp (θ * Y ω) :=
      Finset.mul_sum _ _ _
    have h1_split : ∑ ω : Ω_f, Y ω * Real.exp (θ * Y ω) =
        (∑ ω : Ω_f, (∑ v ∈ T, if v ∈ skip ω then A ω r v else 0) * Real.exp (θ * Y ω)) +
        (∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * (1 - A ω z v) * Real.exp (θ * Y ω) else 0)) +
        (∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * A ω z v * Real.exp (θ * Y ω) else 0)) := by
      have hcomm1 : ∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * (1 - A ω z v) * Real.exp (θ * Y ω) else 0) =
          ∑ ω : Ω_f, ∑ v ∈ T, (if v ∉ skip ω then A ω r v * (1 - A ω z v) * Real.exp (θ * Y ω) else 0) :=
        Finset.sum_comm
      have hcomm2 : ∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * A ω z v * Real.exp (θ * Y ω) else 0) =
          ∑ ω : Ω_f, ∑ v ∈ T, (if v ∉ skip ω then A ω r v * A ω z v * Real.exp (θ * Y ω) else 0) :=
        Finset.sum_comm
      rw [hcomm1, hcomm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ω _
      dsimp only [Y]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      by_cases hs : v ∈ skip ω
      · simp [hs]
      · simp [hs]; ring
    have hskip_bound : ∑ ω : Ω_f, (∑ v ∈ T, if v ∈ skip ω then A ω r v else 0) * Real.exp (θ * Y ω) ≤
        4 * ∑ ω : Ω_f, Real.exp (θ * Y ω) := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro ω _
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
      calc ∑ v ∈ T, (if v ∈ skip ω then A ω r v else 0)
          ≤ ∑ v ∈ T, (if v ∈ skip ω then (1 : ℝ) else 0) := Finset.sum_le_sum fun v _ => by
            split_ifs
            · rcases hA01 ω r v with hA | hA
              · rw [hA]; norm_num
              · rw [hA]
            · exact le_rfl
        _ = ((T.filter (fun v => v ∈ skip ω)).card : ℝ) := by
            simp [Finset.card_filter]
        _ ≤ ((skip ω).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ 4 := by exact_mod_cast hskip_le ω
    -- For each `v ∈ T`, pair `A ω r v = 1, A ω z v = 0, v ∉ skip ω` via the involution `φ · v`!
    have hpair_v : ∀ v ∈ T,
        ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * (1 - A ω z v) * Real.exp (θ * Y ω) else 0) ≤
        Real.exp 2 * ∑ ω : Ω_f, A ω z v * (1 - A ω r v) * Real.exp (θ * Y ω) := by
      intro v hv
      let inv : Ω_f → Ω_f := fun ω =>
        if v ∉ skip ω ∧ A ω r v ≠ A ω z v then φ ω v else ω
      have hinv_inv : ∀ ω, inv (inv ω) = ω := fun ω => by
        by_cases hc : v ∉ skip ω ∧ A ω r v ≠ A ω z v
        · have hinv_ω : inv ω = φ ω v := ite_eq_left_of_eq_true _ _ (eq_true hc)
          rw [hinv_ω]
          have h := hφ ω v hv hc.1 hc.2
          have hc' : v ∉ skip (φ ω v) ∧ A (φ ω v) r v ≠ A (φ ω v) z v :=
            ⟨h.2.1, by rw [h.2.2.1, h.2.2.2.1]; exact hc.2.symm⟩
          have hinv2 : inv (φ ω v) = φ (φ ω v) v := ite_eq_left_of_eq_true _ _ (eq_true hc')
          rw [hinv2, h.1]
        · have hinv_ω : inv ω = ω := ite_eq_right_of_eq_false _ _ (eq_false hc)
          rw [hinv_ω, hinv_ω]
      let e : Equiv.Perm Ω_f := { toFun := inv, invFun := inv, left_inv := hinv_inv, right_inv := hinv_inv }
      rw [← Equiv.sum_comp e, Finset.mul_sum]
      apply Finset.sum_le_sum; intro ω _
      change (if v ∉ skip (inv ω) then A (inv ω) r v * (1 - A (inv ω) z v) * Real.exp (θ * Y (inv ω)) else 0) ≤ _
      by_cases hc : v ∉ skip ω ∧ A ω r v ≠ A ω z v
      · have hinv_ω : inv ω = φ ω v := ite_eq_left_of_eq_true _ _ (eq_true hc)
        rw [hinv_ω]
        have h := hφ ω v hv hc.1 hc.2
        have hY_le : Y (φ ω v) - Y ω ≤ 2 := by
          have hsym := abs_sub_comm (Y ω) (Y (φ ω v))
          rw [hsym] at h
          exact (le_abs_self _).trans h.2.2.2.2
        have hexp : Real.exp (θ * Y (φ ω v)) ≤ Real.exp 2 * Real.exp (θ * Y ω) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have h01 : 0 ≤ A ω z v * (1 - A ω r v) := by
          rcases hA01 ω z v with h1 | h1 <;> rcases hA01 ω r v with h2 | h2 <;> rw [h1, h2] <;> norm_num
        rw [ite_eq_left_of_eq_true _ _ (eq_true h.2.1), h.2.2.1, h.2.2.2.1]
        have := mul_le_mul_of_nonneg_left hexp h01
        linarith
      · have hinv_ω : inv ω = ω := ite_eq_right_of_eq_false _ _ (eq_false hc)
        rw [hinv_ω]
        by_cases hs : v ∉ skip ω
        · have heq : A ω r v = A ω z v := by by_contra hne; exact hc ⟨hs, hne⟩
          have h0 : A ω r v * (1 - A ω z v) = 0 := by
            rcases hA01 ω r v with h1 | h1 <;> rw [← heq, h1] <;> ring
          rw [ite_eq_left_of_eq_true _ _ (eq_true hs), h0, zero_mul]
          have h01 : 0 ≤ A ω z v * (1 - A ω r v) := by
            rcases hA01 ω z v with h1 | h1 <;> rcases hA01 ω r v with h2 | h2 <;> rw [h1, h2] <;> norm_num
          exact mul_nonneg (le_of_lt (Real.exp_pos 2)) (mul_nonneg h01 (le_of_lt (Real.exp_pos _)))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
          have h01 : 0 ≤ A ω z v * (1 - A ω r v) := by
            rcases hA01 ω z v with h1 | h1 <;> rcases hA01 ω r v with h2 | h2 <;> rw [h1, h2] <;> norm_num
          exact mul_nonneg (le_of_lt (Real.exp_pos 2)) (mul_nonneg h01 (le_of_lt (Real.exp_pos _)))
    have hboth_v : ∀ v ∈ T,
        ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * A ω z v * Real.exp (θ * Y ω) else 0) ≤
        Real.exp 2 * ∑ ω : Ω_f, A ω z v * A ω r v * Real.exp (θ * Y ω) := by
      intro v _
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro ω _
      have h01 : 0 ≤ A ω r v * A ω z v := by
        rcases hA01 ω r v with h1 | h1 <;> rcases hA01 ω z v with h2 | h2 <;> rw [h1, h2] <;> norm_num
      have he1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hprod_nn : 0 ≤ A ω r v * A ω z v * Real.exp (θ * Y ω) :=
        mul_nonneg h01 (le_of_lt (Real.exp_pos _))
      rw [mul_comm (A ω z v) (A ω r v)]
      split_ifs
      · exact mul_nonneg (le_of_lt (Real.exp_pos 2)) hprod_nn
      · exact le_mul_of_one_le_left hprod_nn he1
    have hmain_sum :
        (∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * (1 - A ω z v) * Real.exp (θ * Y ω) else 0)) +
        (∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * A ω z v * Real.exp (θ * Y ω) else 0)) ≤
        Real.exp 2 * ∑ ω : Ω_f, (∑ v ∈ T, A ω z v) * Real.exp (θ * Y ω) := by
      have hrhs : Real.exp 2 * ∑ ω : Ω_f, (∑ v ∈ T, A ω z v) * Real.exp (θ * Y ω) =
          (Real.exp 2 * ∑ v ∈ T, ∑ ω : Ω_f, A ω z v * (1 - A ω r v) * Real.exp (θ * Y ω)) +
          (Real.exp 2 * ∑ v ∈ T, ∑ ω : Ω_f, A ω z v * A ω r v * Real.exp (θ * Y ω)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ω _; ring
      rw [hrhs]
      have h1 : ∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * (1 - A ω z v) * Real.exp (θ * Y ω) else 0) ≤
          Real.exp 2 * ∑ v ∈ T, ∑ ω : Ω_f, A ω z v * (1 - A ω r v) * Real.exp (θ * Y ω) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpair_v
      have h2 : ∑ v ∈ T, ∑ ω : Ω_f, (if v ∉ skip ω then A ω r v * A ω z v * Real.exp (θ * Y ω) else 0) ≤
          Real.exp 2 * ∑ v ∈ T, ∑ ω : Ω_f, A ω z v * A ω r v * Real.exp (θ * Y ω) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hboth_v
      linarith
    rw [h1_split]; linarith
  -- Step 2: Average over `z ∈ Z` (`|Z| ≥ N/2`) using `hdeg_sum` (`≤ 4 h^2`)!
  have hderiv_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      tiltExp Y θ Y ≤ 4 + 8 * Real.exp 2 * h ^ 2 / (N : ℝ) := by
    intro θ hθ
    have hZ_sum_pos : 0 < ∑ ω : Ω_f, Real.exp (θ * Y ω) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hsum_z : (Z.card : ℝ) * tiltExp Y θ Y ≤
        (Z.card : ℝ) * 4 + Real.exp 2 * (4 * h ^ 2) := by
      have h1 : (Z.card : ℝ) * tiltExp Y θ Y ≤
          (Z.card : ℝ) * 4 + Real.exp 2 * ∑ z ∈ Z, tiltExp Y θ (fun ω => ∑ v ∈ T, A ω z v) := by
        calc (Z.card : ℝ) * tiltExp Y θ Y
            = ∑ _z ∈ Z, tiltExp Y θ Y := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ Z, (4 + Real.exp 2 * tiltExp Y θ (fun ω => ∑ v ∈ T, A ω z v)) :=
              Finset.sum_le_sum fun z hz => hper_z θ hθ.1 hθ.2 z hz
          _ = (Z.card : ℝ) * 4 + Real.exp 2 * ∑ z ∈ Z, tiltExp Y θ (fun ω => ∑ v ∈ T, A ω z v) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : ∑ z ∈ Z, tiltExp Y θ (fun ω => ∑ v ∈ T, A ω z v) ≤ 4 * h ^ 2 := by
        unfold tiltExp; rw [← Finset.sum_div, div_le_iff₀ hZ_sum_pos]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum; intro ω _
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hdeg_sum ω) (le_of_lt (Real.exp_pos _))
      nlinarith [Real.exp_pos 2]
    have hdiv : tiltExp Y θ Y ≤ 4 + Real.exp 2 * (4 * h ^ 2) / (Z.card : ℝ) := by
      have := (le_div_iff₀ hZ_pos).mpr (by linarith : tiltExp Y θ Y * (Z.card : ℝ) ≤ (Z.card : ℝ) * 4 + Real.exp 2 * (4 * h ^ 2))
      have hrewrite : ((Z.card : ℝ) * 4 + Real.exp 2 * (4 * h ^ 2)) / (Z.card : ℝ) =
          4 + Real.exp 2 * (4 * h ^ 2) / (Z.card : ℝ) := by
        field_simp [ne_of_gt hZ_pos]
      linarith
    have hZ_inv : Real.exp 2 * (4 * h ^ 2) / (Z.card : ℝ) ≤ 8 * Real.exp 2 * h ^ 2 / (N : ℝ) := by
      have h1 : Real.exp 2 * (4 * h ^ 2) / (Z.card : ℝ) ≤ Real.exp 2 * (4 * h ^ 2) / ((N : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hZ_card
      have h2 : Real.exp 2 * (4 * h ^ 2) / ((N : ℝ) / 2) = 8 * Real.exp 2 * h ^ 2 / (N : ℝ) := by ring
      linarith
    linarith
  -- Step 3: Integrate from `0` to `1` via MVT and apply Markov!
  have hlog1 : Real.log (unifMgf Y 1) ≤ 4 + 8 * Real.exp 2 * h ^ 2 / (N : ℝ) := by
    have hmvt := mvt_sub_le_of_deriv_le (by norm_num : (0 : ℝ) ≤ 1)
      (fun s _ => hasDerivAt_log_unifMgf Y s)
      (fun s _ => by
        simpa using (hasDerivAt_id s).const_mul (4 + 8 * Real.exp 2 * h ^ 2 / (N : ℝ)))
      hderiv_le
    rw [unifMgf_zero, Real.log_one] at hmvt
    linarith
  set u := kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
  have hm := unifProb_markov_exp Y (u := u) (by norm_num : (0 : ℝ) ≤ 1)
  have hmgf1 : unifMgf Y 1 ≤ Real.exp (4 + 8 * Real.exp 2 * h ^ 2 / (N : ℝ)) := by
    rw [← Real.exp_log (unifMgf_pos Y 1)]; exact Real.exp_le_exp.mpr hlog1
  -- Note `8 * exp 2 < 8 * 8 = 64 ≤ 100 = kLocConst`, and `4 ≤ 67 * log N` for `N ≥ 100`!
  have hexp2_lt : Real.exp 2 ≤ 8 := by
    have he3 : Real.exp 1 ≤ 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have h2 : (Real.exp 1) ^ 2 ≤ (28 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 2
    have hsq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith [show (28 / 10 : ℝ) ^ 2 ≤ 8 by norm_num]
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) := by
    have he4 : Real.exp 4 ≤ 100 := by
      have he3 : Real.exp 1 ≤ 28 / 10 := by linarith [Real.exp_one_lt_d9]
      have h4 : (Real.exp 1) ^ 4 ≤ (28 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 4
      have hpow : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith [show (28 / 10 : ℝ) ^ 4 ≤ 100 by norm_num]
    have := Real.log_le_log (Real.exp_pos 4) (he4.trans hN100)
    rwa [Real.log_exp] at this
  have hexp_le : -1 * u + (4 + 8 * Real.exp 2 * h ^ 2 / (N : ℝ)) ≤ -33 * Real.log (N : ℝ) := by
    dsimp only [u, kLocConst]
    have hhN : 0 ≤ h ^ 2 / (N : ℝ) := by positivity
    have hmul : 8 * Real.exp 2 * (h ^ 2 / (N : ℝ)) ≤ 64 * (h ^ 2 / (N : ℝ)) := by nlinarith
    have hrew : 8 * Real.exp 2 * h ^ 2 / (N : ℝ) = 8 * Real.exp 2 * (h ^ 2 / (N : ℝ)) := by ring
    linarith
  calc unifProb (fun ω => u ≤ Y ω)
      ≤ Real.exp (-1 * u) * unifMgf Y 1 := hm
    _ ≤ Real.exp (-1 * u) * Real.exp (4 + 8 * Real.exp 2 * h ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hmgf1 (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-1 * u + (4 + 8 * Real.exp 2 * h ^ 2 / (N : ℝ))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-33 * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp_le
    _ = (N : ℝ) ^ (-33 : ℤ) := by
        simpa using exp_neg_nat_mul_log hN_pos 33

/-- Link mate `P_x y` in a partial STS `P` (returns `y` if `y` is uncovered at `x`, or the unique
    `z` with `{x, y, z} ∈ P`). -/
noncomputable def stsLinkMate {N : ℕ} (P : Finset (Finset (Fin N))) (x y : Fin N) : Fin N := by
  classical
  exact if h : ∃ z : Fin N, z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset (Fin N)) ∈ P then h.choose else y

open Classical in
/-- Fibre-conditioning probability bound: if `P(bad | key = k) ≤ ε` on every nonempty valid fibre,
    then `P(valid (key ω) ∧ bad ω) ≤ ε`. -/
lemma unifProb_fibre_le {Ω κ : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq κ]
    (key : Ω → κ) (valid : κ → Prop) (bad : Ω → Prop)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hper_k : ∀ k, valid k → (Finset.univ.filter (fun ω => key ω = k)).Nonempty →
      ((Finset.univ.filter (fun ω => key ω = k ∧ bad ω)).card : ℝ) ≤
        ε * ((Finset.univ.filter (fun ω => key ω = k)).card : ℝ)) :
    unifProb (fun ω => valid (key ω) ∧ bad ω) ≤ ε := by
  classical
  unfold unifProb
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos]
  let keys : Finset κ := (Finset.univ.image key).filter valid
  have hpart : ∀ (inst : DecidablePred (fun ω => valid (key ω) ∧ bad ω)),
      @Finset.filter _ _ inst Finset.univ =
      keys.biUnion (fun k => Finset.univ.filter (fun ω => key ω = k ∧ bad ω)) := by
    intro _; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      keys, Finset.mem_image]
    constructor
    · intro ⟨hv, hb⟩; exact ⟨key ω, ⟨⟨ω, rfl⟩, hv⟩, rfl, hb⟩
    · rintro ⟨k, ⟨_, hv⟩, rfl, hb⟩; exact ⟨hv, hb⟩
  have hdisj : Set.PairwiseDisjoint (keys : Set κ)
      (fun k => Finset.univ.filter (fun ω => key ω = k ∧ bad ω)) := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro ω h1 h2; exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hpart_all : keys.biUnion (fun k => Finset.univ.filter (fun ω => key ω = k)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hdisj_all : Set.PairwiseDisjoint (keys : Set κ)
      (fun k => Finset.univ.filter (fun ω => key ω = k)) := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro ω h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart _, Finset.card_biUnion hdisj, Nat.cast_sum]
  calc ∑ k ∈ keys, ((Finset.univ.filter (fun ω => key ω = k ∧ bad ω)).card : ℝ)
      ≤ ∑ k ∈ keys, ε * ((Finset.univ.filter (fun ω => key ω = k)).card : ℝ) := by
        apply Finset.sum_le_sum; intro k hk
        rcases Finset.mem_filter.mp hk with ⟨himg, hv⟩
        obtain ⟨ω₀, _, hω₀⟩ := Finset.mem_image.mp himg
        have hne : (Finset.univ.filter (fun ω => key ω = k)).Nonempty :=
          ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀⟩⟩
        exact hper_k k hv hne
    _ = ε * ∑ k ∈ keys, ((Finset.univ.filter (fun ω => key ω = k)).card : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = ε * ((keys.biUnion (fun k => Finset.univ.filter (fun ω => key ω = k))).card : ℝ) := by
        rw [Finset.card_biUnion hdisj_all, Nat.cast_sum]
    _ ≤ ε * (Fintype.card Ω : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_card hpart_all).trans (by simp)) hε

set_option maxHeartbeats 600000 in
private lemma prop_A7_partA {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hh_le : ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p ≤ ((N : ℝ) - 1) / 8)
    (y r : Fin N) (hyr : y ≠ r) :
    let S := ordinarySwitchSystem N i (by omega) hi
    let h := ((N : ℝ) - 1) * S.p
    unifProb (fun P : PackingLevel N i =>
      (∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h) ∧
      kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ)) ≤
      (N : ℝ) ^ (-33 : ℤ) := by
  classical
  intro S h
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  let goodDeg : PackingLevel N i → Prop := fun P =>
    ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h
  -- Condition on `(T = N_A(y) \ {r}, (deg_v)_{v ∈ T})`!
  let key : PackingLevel N i → Finset (Fin N) × (Fin N → ℕ) := fun P =>
    let T := ((leaveGraph N P.1).neighborFinset y).erase r
    (T, fun v => if v ∈ T then (leaveGraph N P.1).degree v else 0)
  let valid : Finset (Fin N) × (Fin N → ℕ) → Prop := fun k =>
    r ∉ k.1 ∧ y ∉ k.1 ∧ (k.1.card : ℝ) ≤ 2 * h ∧ (∑ v ∈ k.1, (k.2 v : ℝ)) ≤ 4 * h ^ 2
  have hgood_valid : ∀ P : PackingLevel N i, goodDeg P → valid (key P) := by
    intro P hgd
    refine ⟨Finset.notMem_erase r _, fun hy => (leaveGraph N P.1).loopless.irrefl y
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hy)), ?_, ?_⟩
    · have hle : (((leaveGraph N P.1).neighborFinset y).erase r).card ≤ (leaveGraph N P.1).degree y := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_erase_le
      exact (Nat.cast_le.mpr hle).trans (hgd y)
    · calc ∑ v ∈ ((leaveGraph N P.1).neighborFinset y).erase r,
            ((if v ∈ ((leaveGraph N P.1).neighborFinset y).erase r then (leaveGraph N P.1).degree v else 0 : ℕ) : ℝ)
          = ∑ v ∈ ((leaveGraph N P.1).neighborFinset y).erase r, ((leaveGraph N P.1).degree v : ℝ) :=
            Finset.sum_congr rfl fun v hv => by simp [hv]
        _ ≤ ∑ _v ∈ ((leaveGraph N P.1).neighborFinset y).erase r, (2 * h) :=
            Finset.sum_le_sum fun v _ => hgd v
        _ = ((((leaveGraph N P.1).neighborFinset y).erase r).card : ℝ) * (2 * h) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * h) * (2 * h) := by
            have hle : (((leaveGraph N P.1).neighborFinset y).erase r).card ≤ (leaveGraph N P.1).degree y := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_erase_le
            have hc : ((((leaveGraph N P.1).neighborFinset y).erase r).card : ℝ) ≤ 2 * h :=
              (Nat.cast_le.mpr hle).trans (hgd y)
            nlinarith [hh_pos]
        _ = 4 * h ^ 2 := by ring
  let bad : PackingLevel N i → Prop := fun P =>
    kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) ≤
      ((Finset.univ.filter (fun v : Fin N =>
        (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ)
  refine (unifProb_mono (Q := fun P => valid (key P) ∧ bad P)
    (fun P ⟨hgd, hlt⟩ => ⟨hgood_valid P hgd, le_of_lt hlt⟩)).trans ?_
  refine unifProb_fibre_le key valid bad (zpow_nonneg (Nat.cast_nonneg N) (-33 : ℤ)) (fun k hk hne => ?_)
  -- Apply `conditional_anchor_tilt_tail` to the fibre `Ω_f = { P // key P = k }`!
  let Ω_f := { P : PackingLevel N i // key P = k }
  have : Nonempty Ω_f := by
    obtain ⟨P₀, hP₀⟩ := hne; exact ⟨⟨P₀, (Finset.mem_filter.mp hP₀).2⟩⟩
  let T := k.1
  let Z : Finset (Fin N) := Finset.univ \ (T ∪ {y, r})
  have hZ_card : (N : ℝ) / 2 ≤ (Z.card : ℝ) := by
    have hsub : T ∪ {y, r} ⊆ Finset.univ := Finset.subset_univ _
    have hcard : Z.card + (T ∪ {y, r}).card = N := by
      dsimp only [Z]; rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      have : (T ∪ {y, r}).card ≤ N := (Finset.card_le_univ _).trans (by simp)
      omega
    have hu : (T ∪ {y, r}).card ≤ T.card + 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
    have hcast : (Z.card : ℝ) ≥ (N : ℝ) - (T.card : ℝ) - 2 := by
      have h1 : (Z.card : ℝ) + ((T ∪ {y, r}).card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
      have h2 : ((T ∪ {y, r}).card : ℝ) ≤ (T.card : ℝ) + 2 := by exact_mod_cast hu
      linarith
    linarith [hk.2.2.1, hh_le, hN100]
  have hdeg_sum : ∀ ω : Ω_f, ∑ z ∈ Z, ∑ v ∈ T, S.A ω.1 z v ≤ 4 * h ^ 2 := by
    intro ω
    rw [Finset.sum_comm]
    calc ∑ v ∈ T, ∑ z ∈ Z, S.A ω.1 z v
        ≤ ∑ v ∈ T, ∑ z : Fin N, S.A ω.1 v z := by
          apply Finset.sum_le_sum; intro v _
          simp_rw [S.A_symm ω.1 _ v]
          exact Finset.sum_le_univ_sum_of_nonneg fun z => by
            rcases S.A_zero_one ω.1 v z with hA | hA
            · rw [hA]
            · rw [hA]; norm_num
      _ = ∑ v ∈ T, (k.2 v : ℝ) := by
          apply Finset.sum_congr rfl; intro v hv
          have hrow : ∑ z : Fin N, S.A ω.1 v z = ((leaveGraph N ω.1.1).degree v : ℝ) := by
            have h1 := leaveAdjMat_row_sum ((packingLevelEquivColoredZero N i) ω.1) v
            have h2 := coloredLeave_degree_eq ((packingLevelEquivColoredZero N i) ω.1) v
            rw [Nat.add_zero] at h2
            change ∑ z : Fin N, leaveAdjMat ((packingLevelEquivColoredZero N i) ω.1) v z =
              ((leaveGraph N ((packingLevelEquivColoredZero N i) ω.1).P.1).degree v : ℝ)
            rw [← h2]; exact h1
          rw [hrow]
          have hk_eq := congrArg Prod.snd ω.2
          have hv_T : v ∈ ((leaveGraph N ω.1.1).neighborFinset y).erase r := by
            have hk1 := congrArg Prod.fst ω.2; dsimp only [key] at hk1; rwa [hk1]
          have h2 := congrFun hk_eq v
          dsimp only [key] at h2
          rw [ite_eq_left_of_eq_true _ _ (eq_true hv_T)] at h2
          exact_mod_cast h2
      _ ≤ 4 * h ^ 2 := hk.2.2.2
  -- Construct the fibre-preserving involution `φ` for each `z ∈ Z` by flipping the unique path of `hatLink r z`!
  have hinv_A : ∀ z ∈ Z, ∃ (skip : Ω_f → Finset (Fin N)) (φ : Ω_f → Fin N → Ω_f),
      (∀ ω, (skip ω).card ≤ 4) ∧
      (∀ ω v, v ∈ T → v ∉ skip ω → S.A ω.1 r v ≠ S.A ω.1 z v →
        φ (φ ω v) v = ω ∧ v ∉ skip (φ ω v) ∧
        S.A (φ ω v).1 r v = S.A ω.1 z v ∧ S.A (φ ω v).1 z v = S.A ω.1 r v ∧
        |(∑ u ∈ T, S.A ω.1 r u) - (∑ u ∈ T, S.A (φ ω v).1 r u)| ≤ 2) := by
    intro z hz
    have hzr : z ≠ r := fun heq => by
      simp only [Z, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.2 (Or.inr (Or.inr heq))
    have hzy : z ≠ y := fun heq => by
      simp only [Z, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.2 (Or.inr (Or.inl heq))
    have hzT : z ∉ T := fun hm => by
      simp only [Z, Finset.mem_sdiff, Finset.mem_union] at hz
      exact hz.2 (Or.inl hm)
    let toC := (packingLevelEquivColoredZero N i).toFun
    -- Skip the at most 2 endpoints of the path (if any) containing `y` as an endpoint!
    let skip : Ω_f → Finset (Fin N) := fun ω =>
      if y ∈ activeEndpoints (toC ω.1) r z then
        pathEndpoints (toC ω.1) r z (PartialInv.pathVerts (hatLink (toC ω.1) r z) (hatLink (toC ω.1) z r) (Sum.inl y))
      else ∅
    have hskip_card : ∀ ω, (skip ω).card ≤ 4 := fun ω => by
      dsimp only [skip]; split_ifs with hy
      · have hγ : PartialInv.pathVerts (hatLink (toC ω.1) r z) (hatLink (toC ω.1) z r) (Sum.inl y) ∈
            altPaths (toC ω.1) r z := Finset.mem_image_of_mem _ hy
        rw [pathEndpoints_card_eq_two (toC ω.1) hzr.symm hγ]; omega
      · simp
    let φ : Ω_f → Fin N → Ω_f := fun ω v =>
      if hv_ok : v ∈ T ∧ v ∉ skip ω ∧ S.A ω.1 r v ≠ S.A ω.1 z v then
        have hv_act : v ∈ activeEndpoints (toC ω.1) r z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hk.1 (h ▸ hv_ok.1),
            fun h => hzT (h ▸ hv_ok.1), hv_ok.2.2⟩
        let γ := PartialInv.pathVerts (hatLink (toC ω.1) r z) (hatLink (toC ω.1) z r) (Sum.inl v)
        have hγ : γ ∈ altPaths (toC ω.1) r z := Finset.mem_image_of_mem _ hv_act
        let ω' := swapComponent (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
        have hkey' : key ω'.P = k := by
          -- `y` is NOT an endpoint of `γ` (since `v ∉ skip ω`), so `leaveAdjMat ω' y u = leaveAdjMat ω y u` for all `u`!
          -- And every `u ∈ T` satisfies `u ≠ r` and `u ≠ z`, so `deg_{ω'} u = deg_ω u`!
          have hy_not_end : y ∉ pathEndpoints (toC ω.1) r z γ := by
            intro hyγ
            have hy_act : y ∈ activeEndpoints (toC ω.1) r z := (Finset.mem_filter.mp hyγ).1
            have hsame : γ = PartialInv.pathVerts (hatLink (toC ω.1) r z) (hatLink (toC ω.1) z r) (Sum.inl y) := by
              have hd1 := (pairDeg_eq_one_iff_active (toC ω.1) hzr.symm (Sum.inl v)).mpr ⟨v, hv_act, rfl⟩
              have hd2 := (pairDeg_eq_one_iff_active (toC ω.1) hzr.symm (Sum.inl y)).mpr ⟨y, hy_act, rfl⟩
              rcases PartialInv.pathVerts_disjoint_or_eq _ _ hd1 hd2 with heq | hdisj
              · exact heq
              · exact (Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hyγ).2 (PartialInv.self_mem_pathVerts _ _ _)).elim
            apply hv_ok.2.1
            dsimp only [skip]; rw [ite_eq_left_of_eq_true _ _ (eq_true hy_act), ← hsame]
            exact Finset.mem_filter.mpr ⟨hv_act, PartialInv.self_mem_pathVerts _ _ _⟩
          have hT_eq : ((leaveGraph N ω'.P.1).neighborFinset y).erase r =
              ((leaveGraph N ω.1.1).neighborFinset y).erase r := by
            ext u
            simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            have hA_iff : (leaveGraph N ω'.P.1).Adj y u ↔ (leaveGraph N ω.1.1).Adj y u := by
              have h1 : (coloredLeaveGraph ω').Adj y u ↔ (leaveGraph N ω'.P.1).Adj y u := by
                simp [coloredLeaveGraph]
              have h2 : (coloredLeaveGraph (toC ω.1)).Adj y u ↔ (leaveGraph N ω.1.1).Adj y u := by
                simp [coloredLeaveGraph, toC, packingLevelEquivColoredZero]
              have hsw := swapComponent_leaveAdj_iff (toC ω.1) hzr.symm γ
                (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ) y u
              dsimp only at hsw
              rw [← h1, ← h2]; exact hsw.trans (by
              by_cases hu : u = r ∨ u = z
              · rcases hu with hu_r | hu_z
                · rw [hu_r]
                  simp only [hyr, hzy.symm, hzr.symm, false_and, true_and, ↓reduceIte]
                  by_cases hyγ : Sum.inl y ∈ γ
                  · have hAeq : leaveAdjMat (toC ω.1) r y = leaveAdjMat (toC ω.1) z y := by
                      by_contra hne
                      exact hy_not_end (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyr, hzy.symm, hne⟩, hyγ⟩)
                    simp only [hyγ, ↓reduceIte, SimpleGraph.adj_comm (coloredLeaveGraph (toC ω.1)) y r]
                    simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply] at hAeq
                    by_cases h1 : (coloredLeaveGraph (toC ω.1)).Adj r y <;>
                    by_cases h2 : (coloredLeaveGraph (toC ω.1)).Adj z y <;> simp_all
                  · simp [hyγ, SimpleGraph.adj_comm]
                · rw [hu_z]
                  simp only [hyr, hzy.symm, hzr, false_and, true_and, ↓reduceIte]
                  by_cases hyγ : Sum.inl y ∈ γ
                  · have hAeq : leaveAdjMat (toC ω.1) r y = leaveAdjMat (toC ω.1) z y := by
                      by_contra hne
                      exact hy_not_end (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyr, hzy.symm, hne⟩, hyγ⟩)
                    simp only [hyγ, ↓reduceIte, SimpleGraph.adj_comm (coloredLeaveGraph (toC ω.1)) y z]
                    simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply] at hAeq
                    by_cases h1 : (coloredLeaveGraph (toC ω.1)).Adj r y <;>
                    by_cases h2 : (coloredLeaveGraph (toC ω.1)).Adj z y <;> simp_all
                  · simp [hyγ, SimpleGraph.adj_comm]
              · push Not at hu
                simp [hyr, hzy.symm, hu.1, hu.2])
            rw [hA_iff]
          rw [← ω.2]; dsimp only [key]
          apply Prod.ext hT_eq
          funext u; dsimp only
          rw [hT_eq]
          split_ifs with hu
          · have huT : u ∈ T := by have h1 := congrArg Prod.fst ω.2; dsimp only [key] at h1; rwa [h1] at hu
            have hur : u ≠ r := fun h => hk.1 (h ▸ huT)
            have huz : u ≠ z := fun h => hzT (h ▸ huT)
            have hdeg' := swapComponent_degree_off_anchors (toC ω.1) hzr.symm γ
              (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ) hur huz
            have h1 := coloredLeave_degree_eq ω' u
            have h2 := coloredLeave_degree_eq (toC ω.1) u
            rw [Nat.add_zero] at h1 h2
            rw [h1, h2] at hdeg'
            exact hdeg'
          · rfl
        ⟨ω'.P, hkey'⟩
      else ω
    refine ⟨skip, φ, hskip_card, fun ω v hvT hv_ns hneA => ?_⟩
    have hv_ok : v ∈ T ∧ v ∉ skip ω ∧ S.A ω.1 r v ≠ S.A ω.1 z v := ⟨hvT, hv_ns, hneA⟩
    have hv_act : v ∈ activeEndpoints (toC ω.1) r z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hk.1 (h ▸ hvT), fun h => hzT (h ▸ hvT), hneA⟩
    set γ := PartialInv.pathVerts (hatLink (toC ω.1) r z) (hatLink (toC ω.1) z r) (Sum.inl v)
    have hγ : γ ∈ altPaths (toC ω.1) r z := Finset.mem_image_of_mem _ hv_act
    set ω' := swapComponent (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
    have hφ_eq : (φ ω v).1 = ω'.P := by dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hv_ok)]
    have htoC' : toC (φ ω v).1 = ω' := by
      apply ColoredPacking.eq_of_P_M
      · exact congrArg Subtype.val hφ_eq
      · intro t; exact Fin.elim0 t
    have hA_flip : ∀ a b : Fin N, S.A (φ ω v).1 a b = leaveAdjMat ω' a b := fun a b => by
      change leaveAdjMat (toC (φ ω v).1) a b = leaveAdjMat ω' a b; rw [htoC']
    have hrv' : S.A (φ ω v).1 r v = S.A ω.1 z v := by
      rw [hA_flip, swapComponent_leaveAdjMat]
      have hvr : v ≠ r := fun h => hk.1 (h ▸ hvT)
      have hvz : v ≠ z := fun h => hzT (h ▸ hvT)
      simp [hvr, hvz, γ, PartialInv.self_mem_pathVerts]; rfl
    have hzv' : S.A (φ ω v).1 z v = S.A ω.1 r v := by
      rw [hA_flip, swapComponent_leaveAdjMat]
      have hvr : v ≠ r := fun h => hk.1 (h ▸ hvT)
      have hvz : v ≠ z := fun h => hzT (h ▸ hvT)
      simp [hvr, hvz, hzr, γ, PartialInv.self_mem_pathVerts]; rfl
    have hskip_eq : skip (φ ω v) = skip ω := by
      -- `activeEndpoints` and `pathVerts` at `r, z` are invariant under `swapComponent`!
      have hTsub : ({γ} : Finset (Finset (AugV N 0))) ⊆ altPaths (toC ω.1) r z := Finset.singleton_subset_iff.mpr hγ
      have hω'_eq : ω' = flipPathSubset (toC ω.1) hzr.symm {γ} hTsub := by
        apply ColoredPacking.eq_of_P_M
        · simp [ω', flipPathSubset, swapComponent]
        · intro t; exact Fin.elim0 t
      dsimp only [skip]; rw [htoC', hω'_eq, flipPathSubset_activeEndpoints]
      split_ifs with hy
      · unfold pathEndpoints
        rw [flipPathSubset_activeEndpoints]
        have hdeg_y := (pairDeg_eq_one_iff_active (toC ω.1) hzr.symm (Sum.inl y)).mpr ⟨y, hy, rfl⟩
        unfold flipPathSubset
        rw [swapComponent_pathVerts_eq (toC ω.1) hzr.symm _ _ (Sum.inl y) hdeg_y]
      · rfl
    have hv_ns' : v ∉ skip (φ ω v) := by rw [hskip_eq]; exact hv_ns
    have hinv_eq : φ (φ ω v) v = ω := by
      apply Subtype.ext
      have hv_ok' : v ∈ T ∧ v ∉ skip (φ ω v) ∧ S.A (φ ω v).1 r v ≠ S.A (φ ω v).1 z v :=
        ⟨hvT, hv_ns', by rw [hrv', hzv']; exact hneA.symm⟩
      dsimp only [φ]
      rw [dite_eq_left_of_eq_true (eq_true hv_ok')]
      have hγ_eq : PartialInv.pathVerts (hatLink (toC (φ ω v).1) r z) (hatLink (toC (φ ω v).1) z r) (Sum.inl v) = γ := by
        rw [htoC']
        have hd := (pairDeg_eq_one_iff_active (toC ω.1) hzr.symm (Sum.inl v)).mpr ⟨v, hv_act, rfl⟩
        exact swapComponent_pathVerts_eq (toC ω.1) hzr.symm γ _ (Sum.inl v) hd
      have hswap2 : ∀ hC', swapComponent (toC (φ ω v).1) hzr.symm
          (PartialInv.pathVerts (hatLink (toC (φ ω v).1) r z) (hatLink (toC (φ ω v).1) z r) (Sum.inl v)) hC' = toC ω.1 := by
        intro hC'
        have hback := swapComponent_involutive (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
        convert hback using 2
      have hC' : IsSwitchClosed (toC (φ ω v).1) r z
          (PartialInv.pathVerts (hatLink (toC (φ ω v).1) r z) (hatLink (toC (φ ω v).1) z r) (Sum.inl v)) := by
        rw [hγ_eq, htoC']
        exact swapComponent_isSwitchClosed (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
      exact congrArg ColoredPacking.P (hswap2 hC')
    -- `|Δ Y| ≤ 2` because only the `≤ 2` endpoints of `γ` change `S.A · r u`!
    have hdY : |(∑ u ∈ T, S.A ω.1 r u) - (∑ u ∈ T, S.A (φ ω v).1 r u)| ≤ 2 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ u ∈ T, (S.A ω.1 r u - S.A (φ ω v).1 r u)|
          ≤ ∑ u ∈ T, |S.A ω.1 r u - S.A (φ ω v).1 r u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ T, (if u ∈ pathEndpoints (toC ω.1) r z γ then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum; intro u huT
            have hur : u ≠ r := fun h => hk.1 (h ▸ huT)
            have huz : u ≠ z := fun h => hzT (h ▸ huT)
            rw [hA_flip]
            by_cases huC : Sum.inl u ∈ γ
            · have hsw_val : leaveAdjMat ω' r u = leaveAdjMat (toC ω.1) z u := by
                dsimp only [ω']; rw [swapComponent_leaveAdjMat]; simp [hur, huz, huC]
              rw [hsw_val]
              by_cases hA : leaveAdjMat (toC ω.1) r u = leaveAdjMat (toC ω.1) z u
              · change |leaveAdjMat (toC ω.1) r u - leaveAdjMat (toC ω.1) z u| ≤ _
                rw [hA, sub_self, abs_zero]; split_ifs <;> norm_num
              · have hu_end : u ∈ pathEndpoints (toC ω.1) r z γ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur, huz, hA⟩, huC⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hu_end)]
                rcases S.A_zero_one ω.1 r u with h1 | h1 <;> rcases S.A_zero_one ω.1 z u with h2 | h2 <;>
                  change |S.A ω.1 r u - S.A ω.1 z u| ≤ 1 <;> rw [h1, h2] <;> norm_num
            · have hsw_val : leaveAdjMat ω' r u = leaveAdjMat (toC ω.1) r u := by
                dsimp only [ω']; rw [swapComponent_leaveAdjMat]; simp [hur, huz, huC]
              rw [hsw_val]
              change |leaveAdjMat (toC ω.1) r u - leaveAdjMat (toC ω.1) r u| ≤ _
              rw [sub_self, abs_zero]; split_ifs <;> norm_num
        _ = ((T.filter (fun u => u ∈ pathEndpoints (toC ω.1) r z γ)).card : ℝ) := by
            simp [Finset.card_filter]
        _ ≤ ((pathEndpoints (toC ω.1) r z γ).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2)
        _ = 2 := by rw [pathEndpoints_card_eq_two (toC ω.1) hzr.symm hγ]; norm_num
    exact ⟨hinv_eq, hv_ns', hrv', hzv', hdY⟩
  -- Apply `conditional_anchor_tilt_tail` to `Ω_f`!
  have htail := conditional_anchor_tilt_tail hN (fun ω : Ω_f => S.A ω.1)
    (fun ω => S.A_zero_one ω.1) r T Z hZ_card (le_of_lt hh_pos) hdeg_sum hinv_A
  unfold unifProb at htail
  have hcard_f : (Fintype.card Ω_f : ℝ) = ((Finset.univ.filter (fun P : PackingLevel N i => key P = k)).card : ℝ) := by
    rw [Fintype.card_subtype]
  have hcard_bad : ((Finset.univ.filter (fun ω : Ω_f =>
      kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) ≤ ∑ v ∈ T, S.A ω.1 r v)).card : ℝ) =
      ((Finset.univ.filter (fun P : PackingLevel N i => key P = k ∧ bad P)).card : ℝ) := by
    norm_cast
    -- Exact bijection between `{ ω : Ω_f | ... }` and `{ P | key P = k ∧ bad P }`!
    have hY_eq : ∀ ω : Ω_f, ∑ v ∈ T, S.A ω.1 r v =
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N ω.1.1).Adj y v ∧ (leaveGraph N ω.1.1).Adj r v)).card : ℝ) := by
      intro ω
      have hT_eq : T = ((leaveGraph N ω.1.1).neighborFinset y).erase r :=
        (congrArg Prod.fst ω.2).symm
      rw [hT_eq]
      have ht : ∀ v : Fin N, S.A ω.1 r v = if (leaveGraph N ω.1.1).Adj r v then 1 else 0 := by
        intro v; change leaveAdjMat ((packingLevelEquivColoredZero N i) ω.1) r v = _
        simp [leaveAdjMat, graphAdjMat, coloredLeaveGraph, packingLevelEquivColoredZero]
      simp_rw [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hy⟩, hr⟩; exact ⟨hy, hr⟩
      · rintro ⟨hy, hr⟩; exact ⟨⟨(leaveGraph N ω.1.1).ne_of_adj hr |>.symm, hy⟩, hr⟩
    refine Finset.card_bij (fun ω _ => ω.1) (fun ω hω => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun P hP => ?_)
    · rcases Finset.mem_filter.mp hω with ⟨_, hle⟩
      rw [hY_eq ω] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2, hle⟩
    · rcases Finset.mem_filter.mp hP with ⟨_, hkP, hbadP⟩
      refine ⟨⟨P, hkP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hY_eq ⟨P, hkP⟩]; exact hbadP
  dsimp only at htail
  rw [hcard_f, hcard_bad] at htail
  have hf_pos : (0 : ℝ) < ((Finset.univ.filter (fun P : PackingLevel N i => key P = k)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  exact (div_le_iff₀ hf_pos).mp htail

set_option maxHeartbeats 600000 in
private lemma prop_A7_partB {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hh_le : ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p ≤ ((N : ℝ) - 1) / 8)
    (x y : Fin N) (hyx : y ≠ x) :
    let S := ordinarySwitchSystem N i (by omega) hi
    let h := ((N : ℝ) - 1) * S.p
    unifProb (fun P : PackingLevel N i =>
      (∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h) ∧ ¬(leaveGraph N P.1).Adj x y ∧
      kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj (stsLinkMate P.1 x y) v ∧
          v ≠ x ∧ ¬(leaveGraph N P.1).Adj x v ∧
          (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))).card : ℝ)) ≤
      (N : ℝ) ^ (-33 : ℤ) := by
  classical
  intro S h
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  let goodDeg : PackingLevel N i → Prop := fun P =>
    ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h
  -- Define the fibre key `(linkMate_x, T, deg_on_T)`!
  let mateOf : PackingLevel N i → Fin N → Fin N := fun P => stsLinkMate P.1 x
  let Tof : PackingLevel N i → Finset (Fin N) := fun P =>
    Finset.univ.filter (fun v : Fin N =>
      v ≠ x ∧ v ≠ stsLinkMate P.1 x y ∧ ¬(leaveGraph N P.1).Adj x v ∧
      (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))
  let key : PackingLevel N i → (Fin N → Fin N) × Finset (Fin N) × (Fin N → ℕ) := fun P =>
    (mateOf P, Tof P, fun v => if v ∈ Tof P then (leaveGraph N P.1).degree v else 0)
  -- Helper: `stsLinkMate P.1 x` is involutive on `Fin N`!
  have hmate_spec : ∀ (P : PackingLevel N i) (u : Fin N), u ≠ x → ¬(leaveGraph N P.1).Adj x u →
      let m := stsLinkMate P.1 x u
      m ≠ x ∧ m ≠ u ∧ ({x, u, m} : Finset (Fin N)) ∈ P.1 ∧ stsLinkMate P.1 x m = u := by
    intro P u hux hnot
    have hex : ∃ w : Fin N, w ≠ x ∧ w ≠ u ∧ ({x, u, w} : Finset (Fin N)) ∈ P.1 := by
      unfold leaveGraph at hnot; dsimp only at hnot; push Not at hnot
      obtain ⟨B, hBP, hxB, huB⟩ := hnot hux.symm
      have hsub : ({x, u} : Finset (Fin N)) ⊆ B := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      have hdiff : (B \ {x, u}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, P.2.1.1 B hBP, Finset.card_pair hux.symm]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
      have hwm : w ∈ B \ {x, u} := by rw [hw]; simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hwm; push Not at hwm
      have hBeq : B = {x, u, w} := by
        apply Finset.eq_of_subset_of_card_le
        · intro a ha; by_cases h2 : a ∈ ({x, u} : Finset (Fin N))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢; tauto
          · have ha' : a ∈ B \ {x, u} := Finset.mem_sdiff.mpr ⟨ha, h2⟩
            rw [hw, Finset.mem_singleton] at ha'; simp [ha']
        · rw [P.2.1.1 B hBP]; exact Finset.card_le_three
      exact ⟨w, hwm.2.1, hwm.2.2, hBeq ▸ hBP⟩
    have hspec := hex.choose_spec
    set m := hex.choose
    have hm_eq : stsLinkMate P.1 x u = m := by unfold stsLinkMate; rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hblock_m : ({x, m, u} : Finset (Fin N)) ∈ P.1 := by
      have : ({x, m, u} : Finset (Fin N)) = {x, u, m} := by ext a; simp; tauto
      rw [this]; exact hspec.2.2
    have hex_m : ∃ w : Fin N, w ≠ x ∧ w ≠ m ∧ ({x, m, w} : Finset (Fin N)) ∈ P.1 :=
      ⟨u, hux, hspec.2.1.symm, hblock_m⟩
    have hm_back : stsLinkMate P.1 x m = u := by
      unfold stsLinkMate; rw [dite_eq_left_of_eq_true (eq_true hex_m)]
      have hs' := hex_m.choose_spec
      have hBeq := isPartialSTS_unique_block P.2.1 hspec.1.symm hs'.2.2 (by simp) (by simp)
        hblock_m (by simp) (by simp)
      have hmem : hex_m.choose ∈ ({x, m, u} : Finset (Fin N)) := by rw [← hBeq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact (hs'.1 h1).elim
      · exact (hs'.2.1 h2).elim
      · exact h3
    rw [hm_eq]; exact ⟨hspec.1, hspec.2.1, hspec.2.2, hm_back⟩
  let valid : (Fin N → Fin N) × Finset (Fin N) × (Fin N → ℕ) → Prop := fun k =>
    k.1 y ≠ x ∧ k.1 y ≠ y ∧ x ∉ k.2.1 ∧ k.1 y ∉ k.2.1 ∧
    (k.2.1.card : ℝ) ≤ 2 * h ∧ (∑ v ∈ k.2.1, (k.2.2 v : ℝ)) ≤ 4 * h ^ 2
  have hgood_valid : ∀ P : PackingLevel N i, goodDeg P → ¬(leaveGraph N P.1).Adj x y →
      valid (key P) := by
    intro P hgd hnot
    have hm := hmate_spec P y hyx hnot
    -- `Tof P` injects into `neighborFinset y` via `stsLinkMate P.1 x`!
    have hcard_T : (Tof P).card ≤ (leaveGraph N P.1).degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hmap : (Tof P).image (stsLinkMate P.1 x) ⊆ (leaveGraph N P.1).neighborFinset y := by
        intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2.2.2.2
      have hinj : Set.InjOn (stsLinkMate P.1 x) (Tof P : Set (Fin N)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (hmate_spec P v₁ (Finset.mem_filter.mp hv₁).2.1 (Finset.mem_filter.mp hv₁).2.2.2.1).2.2.2
        have h2 := (hmate_spec P v₂ (Finset.mem_filter.mp hv₂).2.1 (Finset.mem_filter.mp hv₂).2.2.2.1).2.2.2
        rw [← h1, heq, h2]
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hmap
    refine ⟨hm.1, hm.2.1, fun hx => (Finset.mem_filter.mp hx).2.1 rfl,
      fun hr => (Finset.mem_filter.mp hr).2.2.1 rfl,
      (Nat.cast_le.mpr hcard_T).trans (hgd y), ?_⟩
    calc ∑ v ∈ Tof P, ((if v ∈ Tof P then (leaveGraph N P.1).degree v else 0 : ℕ) : ℝ)
        = ∑ v ∈ Tof P, ((leaveGraph N P.1).degree v : ℝ) := Finset.sum_congr rfl fun v hv => by simp [hv]
      _ ≤ ∑ _v ∈ Tof P, (2 * h) := Finset.sum_le_sum fun v _ => hgd v
      _ = ((Tof P).card : ℝ) * (2 * h) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * h) * (2 * h) := by
          have hc : ((Tof P).card : ℝ) ≤ 2 * h := (Nat.cast_le.mpr hcard_T).trans (hgd y)
          nlinarith [hh_pos]
      _ = 4 * h ^ 2 := by ring
  let bad : PackingLevel N i → Prop := fun P =>
    kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) ≤
      ((Finset.univ.filter (fun v : Fin N =>
        (leaveGraph N P.1).Adj (stsLinkMate P.1 x y) v ∧
        v ≠ x ∧ ¬(leaveGraph N P.1).Adj x v ∧
        (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))).card : ℝ)
  refine (unifProb_mono (Q := fun P => valid (key P) ∧ bad P)
    (fun P ⟨hgd, hnot, hlt⟩ => ⟨hgood_valid P hgd hnot, le_of_lt hlt⟩)).trans ?_
  refine unifProb_fibre_le key valid bad (zpow_nonneg (Nat.cast_nonneg N) (-33 : ℤ)) (fun k hk hne => ?_)
  let Ω_f := { P : PackingLevel N i // key P = k }
  have : Nonempty Ω_f := by
    obtain ⟨P₀, hP₀⟩ := hne; exact ⟨⟨P₀, (Finset.mem_filter.mp hP₀).2⟩⟩
  set r := k.1 y
  set T := k.2.1
  have hrx : r ≠ x := hk.1
  have hry : r ≠ y := hk.2.1
  have hrT : r ∉ T := hk.2.2.2.1
  let Z : Finset (Fin N) := Finset.univ \ (T ∪ {x, y, r})
  have hZ_card : (N : ℝ) / 2 ≤ (Z.card : ℝ) := by
    have hsub : T ∪ {x, y, r} ⊆ Finset.univ := Finset.subset_univ _
    have hcard : Z.card + (T ∪ {x, y, r}).card = N := by
      dsimp only [Z]; rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      have : (T ∪ {x, y, r}).card ≤ N := (Finset.card_le_univ _).trans (by simp)
      omega
    have hu : (T ∪ {x, y, r}).card ≤ T.card + 3 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_three _)
    have hcast : (Z.card : ℝ) ≥ (N : ℝ) - (T.card : ℝ) - 3 := by
      have h1 : (Z.card : ℝ) + ((T ∪ {x, y, r}).card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
      have h2 : ((T ∪ {x, y, r}).card : ℝ) ≤ (T.card : ℝ) + 3 := by exact_mod_cast hu
      linarith
    linarith [hk.2.2.2.2.1, hh_le, hN100]
  have hdeg_sum : ∀ ω : Ω_f, ∑ z ∈ Z, ∑ v ∈ T, S.A ω.1 z v ≤ 4 * h ^ 2 := by
    intro ω
    rw [Finset.sum_comm]
    calc ∑ v ∈ T, ∑ z ∈ Z, S.A ω.1 z v
        ≤ ∑ v ∈ T, ∑ z : Fin N, S.A ω.1 v z := by
          apply Finset.sum_le_sum; intro v _
          simp_rw [S.A_symm ω.1 _ v]
          exact Finset.sum_le_univ_sum_of_nonneg fun z => by
            rcases S.A_zero_one ω.1 v z with hA | hA
            · rw [hA]
            · rw [hA]; norm_num
      _ = ∑ v ∈ T, (k.2.2 v : ℝ) := by
          apply Finset.sum_congr rfl; intro v hv
          have hrow : ∑ z : Fin N, S.A ω.1 v z = ((leaveGraph N ω.1.1).degree v : ℝ) := by
            have h1 := leaveAdjMat_row_sum ((packingLevelEquivColoredZero N i) ω.1) v
            have h2 := coloredLeave_degree_eq ((packingLevelEquivColoredZero N i) ω.1) v
            rw [Nat.add_zero] at h2
            change ∑ z : Fin N, leaveAdjMat ((packingLevelEquivColoredZero N i) ω.1) v z =
              ((leaveGraph N ((packingLevelEquivColoredZero N i) ω.1).P.1).degree v : ℝ)
            rw [← h2]; exact h1
          rw [hrow]
          have hk_eq := congrArg (fun a => a.2.2) ω.2
          have hv_T : v ∈ Tof ω.1 := by
            have hk1 := congrArg (fun a => a.2.1) ω.2; dsimp only [key] at hk1; rwa [hk1]
          have h2 := congrFun hk_eq v
          dsimp only [key] at h2
          rw [ite_eq_left_of_eq_true _ _ (eq_true hv_T)] at h2
          exact_mod_cast h2
      _ ≤ 4 * h ^ 2 := hk.2.2.2.2.2
  -- Construct the fibre-preserving involution `φ` for each `z ∈ Z`, skipping the ≤ 1 path containing `x`
  -- (at most 2 endpoints) AND the ≤ 1 path having `y` as an endpoint (at most 2 endpoints) → total ≤ 4!
  have hinv_B : ∀ z ∈ Z, ∃ (skip : Ω_f → Finset (Fin N)) (φ : Ω_f → Fin N → Ω_f),
      (∀ ω, (skip ω).card ≤ 4) ∧
      (∀ ω v, v ∈ T → v ∉ skip ω → S.A ω.1 r v ≠ S.A ω.1 z v →
        φ (φ ω v) v = ω ∧ v ∉ skip (φ ω v) ∧
        S.A (φ ω v).1 r v = S.A ω.1 z v ∧ S.A (φ ω v).1 z v = S.A ω.1 r v ∧
        |(∑ u ∈ T, S.A ω.1 r u) - (∑ u ∈ T, S.A (φ ω v).1 r u)| ≤ 2) := by
    intro z hz
    have hzr : z ≠ r := fun heq => by
      simp only [Z, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.2 (Or.inr (Or.inr (Or.inr heq)))
    have hzy : z ≠ y := fun heq => by
      simp only [Z, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.2 (Or.inr (Or.inr (Or.inl heq)))
    have hzx : z ≠ x := fun heq => by
      simp only [Z, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.2 (Or.inr (Or.inl heq))
    have hzT : z ∉ T := fun hm => by
      simp only [Z, Finset.mem_sdiff, Finset.mem_union] at hz
      exact hz.2 (Or.inl hm)
    let toC := (packingLevelEquivColoredZero N i).toFun
    -- Paths to skip: any path `γ ∈ altPaths (toC ω.1) r z` containing `Sum.inl x` (at most 1!) OR `Sum.inl y` as endpoint (at most 1!).
    let skipX : Ω_f → Finset (Fin N) := fun ω =>
      ((altPaths (toC ω.1) r z).filter (fun γ => Sum.inl x ∈ γ)).biUnion (pathEndpoints (toC ω.1) r z)
    let skipY : Ω_f → Finset (Fin N) := fun ω =>
      ((altPaths (toC ω.1) r z).filter (fun γ => y ∈ pathEndpoints (toC ω.1) r z γ)).biUnion
        (pathEndpoints (toC ω.1) r z)
    let skip : Ω_f → Finset (Fin N) := fun ω => skipX ω ∪ skipY ω
    have hskip_card : ∀ ω, (skip ω).card ≤ 4 := fun ω => by
      have hX_le1 : ((altPaths (toC ω.1) r z).filter (fun γ => Sum.inl x ∈ γ)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro γ₁ h1 γ₂ h2
        by_contra hne
        exact Finset.disjoint_left.mp (altPaths_disjoint (toC ω.1) hzr.symm
          (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hY_le1 : ((altPaths (toC ω.1) r z).filter (fun γ => y ∈ pathEndpoints (toC ω.1) r z γ)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro γ₁ h1 γ₂ h2
        by_contra hne
        exact Finset.disjoint_left.mp (altPaths_disjoint (toC ω.1) hzr.symm
          (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2
      have hX_c : (skipX ω).card ≤ 2 := by
        calc (skipX ω).card
            ≤ ∑ γ ∈ (altPaths (toC ω.1) r z).filter (fun γ => Sum.inl x ∈ γ),
                (pathEndpoints (toC ω.1) r z γ).card := Finset.card_biUnion_le
          _ = ∑ _γ ∈ (altPaths (toC ω.1) r z).filter (fun γ => Sum.inl x ∈ γ), 2 :=
              Finset.sum_congr rfl fun γ hγ => pathEndpoints_card_eq_two _ hzr.symm (Finset.mem_filter.mp hγ).1
          _ ≤ 1 * 2 := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right 2 hX_le1
          _ = 2 := by norm_num
      have hY_c : (skipY ω).card ≤ 2 := by
        calc (skipY ω).card
            ≤ ∑ γ ∈ (altPaths (toC ω.1) r z).filter (fun γ => y ∈ pathEndpoints (toC ω.1) r z γ),
                (pathEndpoints (toC ω.1) r z γ).card := Finset.card_biUnion_le
          _ = ∑ _γ ∈ (altPaths (toC ω.1) r z).filter (fun γ => y ∈ pathEndpoints (toC ω.1) r z γ), 2 :=
              Finset.sum_congr rfl fun γ hγ => pathEndpoints_card_eq_two _ hzr.symm (Finset.mem_filter.mp hγ).1
          _ ≤ 1 * 2 := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right 2 hY_le1
          _ = 2 := by norm_num
      exact (Finset.card_union_le _ _).trans (by omega)
    let φ : Ω_f → Fin N → Ω_f := fun ω v =>
      if hv_ok : v ∈ T ∧ v ∉ skip ω ∧ S.A ω.1 r v ≠ S.A ω.1 z v then
        have hv_act : v ∈ activeEndpoints (toC ω.1) r z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hrT (h ▸ hv_ok.1),
            fun h => hzT (h ▸ hv_ok.1), hv_ok.2.2⟩
        let γ := PartialInv.pathVerts (hatLink (toC ω.1) r z) (hatLink (toC ω.1) z r) (Sum.inl v)
        have hγ : γ ∈ altPaths (toC ω.1) r z := Finset.mem_image_of_mem _ hv_act
        let ω' := swapComponent (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
        have hx_not_γ : Sum.inl x ∉ γ := fun hxγ => hv_ok.2.1 (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, hxγ⟩,
            Finset.mem_filter.mpr ⟨hv_act, PartialInv.self_mem_pathVerts _ _ _⟩⟩))
        have hy_not_end : y ∉ pathEndpoints (toC ω.1) r z γ := fun hyγ => hv_ok.2.1 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, hyγ⟩,
            Finset.mem_filter.mpr ⟨hv_act, PartialInv.self_mem_pathVerts _ _ _⟩⟩))
        -- Because `inl x ∉ γ`, EVERY block containing `x` is untouched by `swapBlock r z γ`!
        have hx_blocks_iff : ∀ u w : Fin N, ({x, u, w} : Finset (Fin N)) ∈ ω'.P.1 ↔
            ({x, u, w} : Finset (Fin N)) ∈ ω.1.1 := by
          intro u w
          have hsw_x : ∀ B ∈ ω.1.1, x ∈ B → swapBlock r z γ B = B := by
            intro B hBP hxB
            by_cases hrzB : (r ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ r ∉ B)
            · rcases hrzB with ⟨hrB, hzB⟩ | ⟨hzB, hrB⟩
              · rcases swapBlock_iff_mem_C_y (toC ω.1) (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
                    hBP hrB hzB hxB hk.1.symm with ⟨_, hxC⟩ | ⟨hno, _⟩
                · exact (hx_not_γ hxC).elim
                · exact hno
              · rcases swapBlock_iff_mem_C_z (toC ω.1) (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
                    hBP hzB hrB hxB hzx.symm with ⟨_, hxC⟩ | ⟨hno, _⟩
                · exact (hx_not_γ hxC).elim
                · exact hno
            · unfold swapBlock; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hrzB h.1))]
          have hsw_x_back : ∀ B ∈ ω.1.1, x ∈ swapBlock r z γ B → x ∈ B := by
            intro B hBP hx'
            unfold swapBlock at hx'
            split_ifs at hx'
            · obtain ⟨a, haB, hax⟩ := Finset.mem_image.mp hx'
              have : a = x := by
                have hxr : x ≠ r := hk.1.symm
                have hxz : x ≠ z := hzx.symm
                have := congrArg (Equiv.swap r z) hax
                simpa [Equiv.swap_apply_of_ne_of_ne hxr hxz] using this
              exact this ▸ haB
            · exact hx'
          constructor
          · intro hmem
            obtain ⟨B, hBP, hBeq⟩ := Finset.mem_image.mp hmem
            have hxB : x ∈ B := hsw_x_back B hBP (by rw [hBeq]; simp)
            rw [hsw_x B hBP hxB] at hBeq; exact hBeq ▸ hBP
          · intro hmem
            have hno := hsw_x {x, u, w} hmem (by simp)
            rw [← hno]; exact Finset.mem_image_of_mem _ hmem
        have hmate_eq : mateOf ω'.P = mateOf ω.1 := by
          funext u; dsimp only [mateOf, stsLinkMate]
          have hex_iff : (∃ w : Fin N, w ≠ x ∧ w ≠ u ∧ ({x, u, w} : Finset (Fin N)) ∈ ω'.P.1) ↔
              (∃ w : Fin N, w ≠ x ∧ w ≠ u ∧ ({x, u, w} : Finset (Fin N)) ∈ ω.1.1) := by
            simp_rw [hx_blocks_iff]
          by_cases h1 : ∃ w : Fin N, w ≠ x ∧ w ≠ u ∧ ({x, u, w} : Finset (Fin N)) ∈ ω.1.1
          · have h1' := hex_iff.mpr h1
            rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h1)]
            have hs1 := h1.choose_spec; have hs1' := h1'.choose_spec
            have hux : x ≠ u := fun h => by
              have hc : ({u, u, h1.choose} : Finset (Fin N)).card = 3 := by
                simpa [h] using ω.1.2.1.1 _ hs1.2.2
              have : ({u, u, h1.choose} : Finset (Fin N)) = {u, h1.choose} := by ext a; simp
              rw [this] at hc; have := Finset.card_le_two (a := u) (b := h1.choose); omega
            have hBeq := isPartialSTS_unique_block ω.1.2.1 hux ((hx_blocks_iff _ _).mp hs1'.2.2)
              (by simp) (by simp) hs1.2.2 (by simp) (by simp)
            have hmem : h1'.choose ∈ ({x, u, h1.choose} : Finset (Fin N)) := by rw [← hBeq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with ha | hb | hc
            · exact (hs1'.1 ha).elim
            · exact (hs1'.2.1 hb).elim
            · exact hc
          · have h1' : ¬∃ w : Fin N, w ≠ x ∧ w ≠ u ∧ ({x, u, w} : Finset (Fin N)) ∈ ω'.P.1 :=
              fun h => h1 (hex_iff.mp h)
            rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1)]
        have hkey' : key ω'.P = k := by
          -- `leaveGraph` at `x` and `y` is unchanged (since `inl x ∉ γ` and `y ∉ pathEndpoints γ`)!
          have hx_adj_iff : ∀ u : Fin N, (leaveGraph N ω'.P.1).Adj x u ↔ (leaveGraph N ω.1.1).Adj x u := by
            intro u
            have h1 : (coloredLeaveGraph ω').Adj x u ↔ (leaveGraph N ω'.P.1).Adj x u := by
              simp [coloredLeaveGraph]
            have h2 : (coloredLeaveGraph (toC ω.1)).Adj x u ↔ (leaveGraph N ω.1.1).Adj x u := by
              simp [coloredLeaveGraph, toC, packingLevelEquivColoredZero]
            have hsw := swapComponent_leaveAdj_iff (toC ω.1) hzr.symm γ
              (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ) x u
            dsimp only at hsw
            rw [← h1, ← h2]; exact hsw.trans (by
            by_cases hu : u = r ∨ u = z
            · rcases hu with hu_r | hu_z
              · rw [hu_r]; simp [hrx.symm, hzx.symm, hzr.symm, hx_not_γ, SimpleGraph.adj_comm]
              · rw [hu_z]; simp [hrx.symm, hzx.symm, hzr, hx_not_γ, SimpleGraph.adj_comm]
            · push Not at hu; simp [hrx.symm, hzx.symm, hu.1, hu.2])
          have hy_adj_iff : ∀ u : Fin N, (leaveGraph N ω'.P.1).Adj y u ↔ (leaveGraph N ω.1.1).Adj y u := by
            intro u
            have h1 : (coloredLeaveGraph ω').Adj y u ↔ (leaveGraph N ω'.P.1).Adj y u := by
              simp [coloredLeaveGraph]
            have h2 : (coloredLeaveGraph (toC ω.1)).Adj y u ↔ (leaveGraph N ω.1.1).Adj y u := by
              simp [coloredLeaveGraph, toC, packingLevelEquivColoredZero]
            have hsw := swapComponent_leaveAdj_iff (toC ω.1) hzr.symm γ
              (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ) y u
            dsimp only at hsw
            rw [← h1, ← h2]; exact hsw.trans (by
            by_cases hu : u = r ∨ u = z
            · rcases hu with hu_r | hu_z
              · rw [hu_r]
                simp only [hry.symm, hzy.symm, hzr.symm, false_and, true_and, ↓reduceIte]
                by_cases hyγ : Sum.inl y ∈ γ
                · have hAeq : leaveAdjMat (toC ω.1) r y = leaveAdjMat (toC ω.1) z y := by
                    by_contra hne
                    exact hy_not_end (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry.symm, hzy.symm, hne⟩, hyγ⟩)
                  simp only [hyγ, ↓reduceIte, SimpleGraph.adj_comm (coloredLeaveGraph (toC ω.1)) y r]
                  simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply] at hAeq
                  by_cases h1 : (coloredLeaveGraph (toC ω.1)).Adj r y <;>
                  by_cases h2 : (coloredLeaveGraph (toC ω.1)).Adj z y <;> simp_all
                · simp [hyγ, SimpleGraph.adj_comm]
              · rw [hu_z]
                simp only [hry.symm, hzy.symm, hzr, false_and, true_and, ↓reduceIte]
                by_cases hyγ : Sum.inl y ∈ γ
                · have hAeq : leaveAdjMat (toC ω.1) r y = leaveAdjMat (toC ω.1) z y := by
                    by_contra hne
                    exact hy_not_end (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry.symm, hzy.symm, hne⟩, hyγ⟩)
                  simp only [hyγ, ↓reduceIte, SimpleGraph.adj_comm (coloredLeaveGraph (toC ω.1)) y z]
                  simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply] at hAeq
                  by_cases h1 : (coloredLeaveGraph (toC ω.1)).Adj r y <;>
                  by_cases h2 : (coloredLeaveGraph (toC ω.1)).Adj z y <;> simp_all
                · simp [hyγ, SimpleGraph.adj_comm]
            · push Not at hu; simp [hry.symm, hzy.symm, hu.1, hu.2])
          have hT_eq : Tof ω'.P = Tof ω.1 := by
            ext u; simp only [Tof, Finset.mem_filter, Finset.mem_univ, true_and]
            have hm_y : stsLinkMate ω'.P.1 x y = stsLinkMate ω.1.1 x y := congrFun hmate_eq y
            have hm_u : stsLinkMate ω'.P.1 x u = stsLinkMate ω.1.1 x u := congrFun hmate_eq u
            rw [hm_y, hm_u, hx_adj_iff u, hy_adj_iff]
          rw [← ω.2]; dsimp only [key]
          refine Prod.ext hmate_eq (Prod.ext hT_eq ?_)
          funext u; dsimp only; rw [hT_eq]
          split_ifs with hu
          · have huT : u ∈ T := by have h1 := congrArg (fun a => a.2.1) ω.2; dsimp only [key] at h1; rwa [h1] at hu
            have hur : u ≠ r := fun h => hrT (h ▸ huT)
            have huz : u ≠ z := fun h => hzT (h ▸ huT)
            have hdeg' := swapComponent_degree_off_anchors (toC ω.1) hzr.symm γ
              (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ) hur huz
            have h1 := coloredLeave_degree_eq ω' u
            have h2 := coloredLeave_degree_eq (toC ω.1) u
            rw [Nat.add_zero] at h1 h2
            rw [h1, h2] at hdeg'
            exact hdeg'
          · rfl
        ⟨ω'.P, hkey'⟩
      else ω
    refine ⟨skip, φ, hskip_card, fun ω v hvT hv_ns hneA => ?_⟩
    have hv_ok : v ∈ T ∧ v ∉ skip ω ∧ S.A ω.1 r v ≠ S.A ω.1 z v := ⟨hvT, hv_ns, hneA⟩
    have hv_act : v ∈ activeEndpoints (toC ω.1) r z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hrT (h ▸ hvT), fun h => hzT (h ▸ hvT), hneA⟩
    set γ := PartialInv.pathVerts (hatLink (toC ω.1) r z) (hatLink (toC ω.1) z r) (Sum.inl v)
    have hγ : γ ∈ altPaths (toC ω.1) r z := Finset.mem_image_of_mem _ hv_act
    set ω' := swapComponent (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
    have hφ_eq : (φ ω v).1 = ω'.P := by dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hv_ok)]
    have htoC' : toC (φ ω v).1 = ω' := by
      apply ColoredPacking.eq_of_P_M
      · exact congrArg Subtype.val hφ_eq
      · intro t; exact Fin.elim0 t
    have hA_flip : ∀ a b : Fin N, S.A (φ ω v).1 a b = leaveAdjMat ω' a b := fun a b => by
      change leaveAdjMat (toC (φ ω v).1) a b = leaveAdjMat ω' a b; rw [htoC']
    have hrv' : S.A (φ ω v).1 r v = S.A ω.1 z v := by
      rw [hA_flip, swapComponent_leaveAdjMat]
      have hvr : v ≠ r := fun h => hrT (h ▸ hvT)
      have hvz : v ≠ z := fun h => hzT (h ▸ hvT)
      simp [hvr, hvz, γ, PartialInv.self_mem_pathVerts]; rfl
    have hzv' : S.A (φ ω v).1 z v = S.A ω.1 r v := by
      rw [hA_flip, swapComponent_leaveAdjMat]
      have hvr : v ≠ r := fun h => hrT (h ▸ hvT)
      have hvz : v ≠ z := fun h => hzT (h ▸ hvT)
      simp [hvr, hvz, hzr, γ, PartialInv.self_mem_pathVerts]; rfl
    have hskip_eq : skip (φ ω v) = skip ω := by
      have hTsub : ({γ} : Finset (Finset (AugV N 0))) ⊆ altPaths (toC ω.1) r z := Finset.singleton_subset_iff.mpr hγ
      have hω'_eq : ω' = flipPathSubset (toC ω.1) hzr.symm {γ} hTsub := by
        apply ColoredPacking.eq_of_P_M
        · simp [ω', flipPathSubset, swapComponent]
        · intro t; exact Fin.elim0 t
      dsimp only [skip, skipX, skipY]
      rw [htoC', hω'_eq, flipPathSubset_altPaths]
      have hpe : pathEndpoints (flipPathSubset (toC ω.1) hzr.symm {γ} hTsub) r z =
          pathEndpoints (toC ω.1) r z := funext fun γ' => by
        unfold pathEndpoints; rw [flipPathSubset_activeEndpoints]
      rw [hpe]
    have hv_ns' : v ∉ skip (φ ω v) := by rw [hskip_eq]; exact hv_ns
    have hinv_eq : φ (φ ω v) v = ω := by
      apply Subtype.ext
      have hv_ok' : v ∈ T ∧ v ∉ skip (φ ω v) ∧ S.A (φ ω v).1 r v ≠ S.A (φ ω v).1 z v :=
        ⟨hvT, hv_ns', by rw [hrv', hzv']; exact hneA.symm⟩
      dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hv_ok')]
      have hγ_eq : PartialInv.pathVerts (hatLink (toC (φ ω v).1) r z) (hatLink (toC (φ ω v).1) z r) (Sum.inl v) = γ := by
        rw [htoC']
        have hd := (pairDeg_eq_one_iff_active (toC ω.1) hzr.symm (Sum.inl v)).mpr ⟨v, hv_act, rfl⟩
        exact swapComponent_pathVerts_eq (toC ω.1) hzr.symm γ _ (Sum.inl v) hd
      have hswap2 : ∀ hC', swapComponent (toC (φ ω v).1) hzr.symm
          (PartialInv.pathVerts (hatLink (toC (φ ω v).1) r z) (hatLink (toC (φ ω v).1) z r) (Sum.inl v)) hC' = toC ω.1 := by
        intro hC'
        have hback := swapComponent_involutive (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
        convert hback using 2
      have hC' : IsSwitchClosed (toC (φ ω v).1) r z
          (PartialInv.pathVerts (hatLink (toC (φ ω v).1) r z) (hatLink (toC (φ ω v).1) z r) (Sum.inl v)) := by
        rw [hγ_eq, htoC']
        exact swapComponent_isSwitchClosed (toC ω.1) hzr.symm γ (altPaths_isSwitchClosed (toC ω.1) hzr.symm hγ)
      exact congrArg ColoredPacking.P (hswap2 hC')
    have hdY : |(∑ u ∈ T, S.A ω.1 r u) - (∑ u ∈ T, S.A (φ ω v).1 r u)| ≤ 2 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ u ∈ T, (S.A ω.1 r u - S.A (φ ω v).1 r u)|
          ≤ ∑ u ∈ T, |S.A ω.1 r u - S.A (φ ω v).1 r u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ T, (if u ∈ pathEndpoints (toC ω.1) r z γ then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum; intro u huT
            have hur : u ≠ r := fun h => hrT (h ▸ huT)
            have huz : u ≠ z := fun h => hzT (h ▸ huT)
            rw [hA_flip]
            by_cases huC : Sum.inl u ∈ γ
            · have hsw_val : leaveAdjMat ω' r u = leaveAdjMat (toC ω.1) z u := by
                dsimp only [ω']; rw [swapComponent_leaveAdjMat]; simp [hur, huz, huC]
              rw [hsw_val]
              by_cases hA : leaveAdjMat (toC ω.1) r u = leaveAdjMat (toC ω.1) z u
              · change |leaveAdjMat (toC ω.1) r u - leaveAdjMat (toC ω.1) z u| ≤ _
                rw [hA, sub_self, abs_zero]; split_ifs <;> norm_num
              · have hu_end : u ∈ pathEndpoints (toC ω.1) r z γ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur, huz, hA⟩, huC⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hu_end)]
                rcases S.A_zero_one ω.1 r u with h1 | h1 <;> rcases S.A_zero_one ω.1 z u with h2 | h2 <;>
                  change |S.A ω.1 r u - S.A ω.1 z u| ≤ 1 <;> rw [h1, h2] <;> norm_num
            · have hsw_val : leaveAdjMat ω' r u = leaveAdjMat (toC ω.1) r u := by
                dsimp only [ω']; rw [swapComponent_leaveAdjMat]; simp [hur, huz, huC]
              rw [hsw_val]
              change |leaveAdjMat (toC ω.1) r u - leaveAdjMat (toC ω.1) r u| ≤ _
              rw [sub_self, abs_zero]; split_ifs <;> norm_num
        _ = ((T.filter (fun u => u ∈ pathEndpoints (toC ω.1) r z γ)).card : ℝ) := by
            simp [Finset.card_filter]
        _ ≤ ((pathEndpoints (toC ω.1) r z γ).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2)
        _ = 2 := by rw [pathEndpoints_card_eq_two (toC ω.1) hzr.symm hγ]; norm_num
    exact ⟨hinv_eq, hv_ns', hrv', hzv', hdY⟩
  have htail := conditional_anchor_tilt_tail hN (fun ω : Ω_f => S.A ω.1)
    (fun ω => S.A_zero_one ω.1) r T Z hZ_card (le_of_lt hh_pos) hdeg_sum hinv_B
  unfold unifProb at htail
  have hcard_f : (Fintype.card Ω_f : ℝ) = ((Finset.univ.filter (fun P : PackingLevel N i => key P = k)).card : ℝ) := by
    rw [Fintype.card_subtype]
  have hcard_bad : ((Finset.univ.filter (fun ω : Ω_f =>
      kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) ≤ ∑ v ∈ T, S.A ω.1 r v)).card : ℝ) =
      ((Finset.univ.filter (fun P : PackingLevel N i => key P = k ∧ bad P)).card : ℝ) := by
    norm_cast
    have hY_eq : ∀ ω : Ω_f, ∑ v ∈ T, S.A ω.1 r v =
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N ω.1.1).Adj (stsLinkMate ω.1.1 x y) v ∧
          v ≠ x ∧ ¬(leaveGraph N ω.1.1).Adj x v ∧
          (leaveGraph N ω.1.1).Adj y (stsLinkMate ω.1.1 x v))).card : ℝ) := by
      intro ω
      have hT_eq : T = Tof ω.1 := (congrArg (fun a => a.2.1) ω.2).symm
      have hr_eq : r = stsLinkMate ω.1.1 x y := (congrFun (congrArg Prod.fst ω.2) y).symm
      rw [hT_eq, hr_eq]
      have ht : ∀ v : Fin N, S.A ω.1 (stsLinkMate ω.1.1 x y) v =
          if (leaveGraph N ω.1.1).Adj (stsLinkMate ω.1.1 x y) v then 1 else 0 := by
        intro v; change leaveAdjMat ((packingLevelEquivColoredZero N i) ω.1) _ v = _
        simp [leaveAdjMat, graphAdjMat, coloredLeaveGraph, packingLevelEquivColoredZero]
      simp_rw [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast; congr 1; ext v
      simp only [Tof, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _, h3, h4⟩, hadj⟩; exact ⟨hadj, h1, h3, h4⟩
      · rintro ⟨hadj, h1, h3, h4⟩; exact ⟨⟨h1, ((leaveGraph N ω.1.1).ne_of_adj hadj).symm, h3, h4⟩, hadj⟩
    refine Finset.card_bij (fun ω _ => ω.1) (fun ω hω => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun P hP => ?_)
    · rcases Finset.mem_filter.mp hω with ⟨_, hle⟩
      rw [hY_eq ω] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2, hle⟩
    · rcases Finset.mem_filter.mp hP with ⟨_, hkP, hbadP⟩
      refine ⟨⟨P, hkP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hY_eq ⟨P, hkP⟩]; exact hbadP
  dsimp only at htail
  rw [hcard_f, hcard_bad] at htail
  have hf_pos : (0 : ℝ) < ((Finset.univ.filter (fun P : PackingLevel N i => key P = k)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  exact (div_le_iff₀ hf_pos).mp htail

/-- **Proposition A.7 (`prop:app-local` / Prop 4.1(iii)):**
    Under `Ω_i(N)` for `N ≥ 100`, `1 ≤ h ≤ (N - 1) / 8`, and `kDegConst * √(h log N) ≤ h`,
    simultaneously with degree and spectral concentration, both the common-neighbor count and the
    two-step link-return count are at most `K_loc * (log N + h^2 / N)` outside `8 * N^(-30)`! -/
theorem prop_A7_local {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hh_le : ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p ≤ ((N : ℝ) - 1) / 8)
    (hdeg_regime : kDegConst * Real.sqrt (((N : ℝ) - 1) *
        (ordinarySwitchSystem N i (by omega) hi).p * Real.log (N : ℝ)) ≤
      ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p) :
    let S := ordinarySwitchSystem N i (by omega) hi
    let h := ((N : ℝ) - 1) * S.p
    unifProb (fun P : PackingLevel N i => ¬(
      (∀ y r : Fin N, y ≠ r →
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ) ≤
          kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))) ∧
      (∀ x y : Fin N, y ≠ x → ¬(leaveGraph N P.1).Adj x y →
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj (stsLinkMate P.1 x y) v ∧
          v ≠ x ∧ ¬(leaveGraph N P.1).Adj x v ∧
          (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))).card : ℝ) ≤
          kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))))) ≤
      8 * (N : ℝ) ^ (-30 : ℤ) := by
  intro S h
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmean := fun (u v : Fin N) (huv : u ≠ v) => ordinarySwitchSystem_edge_mean N i (by omega) hi huv
  let goodDeg : PackingLevel N i → Prop := fun P =>
    ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h
  have hbadDeg_le : unifProb (fun P => ¬goodDeg P) ≤ 6 * (N : ℝ) ^ (-30 : ℤ) := by
    have hspec := prop_A6_degree_and_spectrum hN S hmean hh_ge1 (Or.inr hdeg_regime)
    refine (unifProb_mono ?_).trans hspec
    intro P hnot hgood
    apply hnot; intro v
    have hdv := hgood.1 v
    have hrow : ∑ w : Fin N, S.A P v w = ((leaveGraph N P.1).degree v : ℝ) := by
      have h1 := leaveAdjMat_row_sum ((packingLevelEquivColoredZero N i) P) v
      have h2 := coloredLeave_degree_eq ((packingLevelEquivColoredZero N i) P) v
      rw [Nat.add_zero] at h2
      change ∑ w : Fin N, leaveAdjMat ((packingLevelEquivColoredZero N i) P) v w =
        ((leaveGraph N ((packingLevelEquivColoredZero N i) P).P.1).degree v : ℝ)
      rw [← h2]; exact h1
    rw [hrow] at hdv
    have hle := (le_abs_self _).trans hdv
    clear hspec hgood hdv
    linarith
  have hpartA : ∀ y r : Fin N, y ≠ r →
      unifProb (fun P : PackingLevel N i => goodDeg P ∧
        kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
          ((Finset.univ.filter (fun v : Fin N =>
            (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ)) ≤
        (N : ℝ) ^ (-33 : ℤ) :=
    fun y r hyr => prop_A7_partA hN hi hh_ge1 hh_le y r hyr
  have hpartB : ∀ x y : Fin N, y ≠ x →
      unifProb (fun P : PackingLevel N i => goodDeg P ∧ ¬(leaveGraph N P.1).Adj x y ∧
        kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
          ((Finset.univ.filter (fun v : Fin N =>
            (leaveGraph N P.1).Adj (stsLinkMate P.1 x y) v ∧
            v ≠ x ∧ ¬(leaveGraph N P.1).Adj x v ∧
            (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))).card : ℝ)) ≤
        (N : ℝ) ^ (-33 : ℤ) :=
    fun x y hyx => prop_A7_partB hN hi hh_ge1 hh_le x y hyx
  -- Union bound over `goodDeg^c` (≤ 6 N^(-30)), `N^2` pairs for Part A (≤ N^(-31)), `N^2` pairs for Part B (≤ N^(-31))!
  let badAllA : PackingLevel N i → Prop := fun P =>
    ∃ p ∈ (Finset.univ : Finset (Fin N × Fin N)), p.1 ≠ p.2 ∧ goodDeg P ∧
      kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj p.1 v ∧ (leaveGraph N P.1).Adj p.2 v)).card : ℝ)
  let badAllB : PackingLevel N i → Prop := fun P =>
    ∃ p ∈ (Finset.univ : Finset (Fin N × Fin N)), p.2 ≠ p.1 ∧ goodDeg P ∧ ¬(leaveGraph N P.1).Adj p.1 p.2 ∧
      kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj (stsLinkMate P.1 p.1 p.2) v ∧
          v ≠ p.1 ∧ ¬(leaveGraph N P.1).Adj p.1 v ∧
          (leaveGraph N P.1).Adj p.2 (stsLinkMate P.1 p.1 v))).card : ℝ)
  have hPA : unifProb badAllA ≤ (N : ℝ) ^ (-31 : ℤ) := by
    refine (unifProb_exists_le (Finset.univ : Finset (Fin N × Fin N))
      (fun p P => p.1 ≠ p.2 ∧ goodDeg P ∧
        kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
          ((Finset.univ.filter (fun v : Fin N =>
            (leaveGraph N P.1).Adj p.1 v ∧ (leaveGraph N P.1).Adj p.2 v)).card : ℝ))).trans ?_
    calc ∑ p : Fin N × Fin N, unifProb (fun P => p.1 ≠ p.2 ∧ goodDeg P ∧ _)
        ≤ ∑ _p : Fin N × Fin N, (N : ℝ) ^ (-33 : ℤ) := by
          apply Finset.sum_le_sum; rintro ⟨y, r⟩ _
          by_cases hyr : y ≠ r
          · refine (unifProb_mono (fun P hP => hP.2)).trans (hpartA y r hyr)
          · rw [unifProb_eq_zero_of_forall_not (fun P hP => hyr hP.1)]; positivity
      _ = (N : ℝ) ^ 2 * (N : ℝ) ^ (-33 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (N : ℝ) ^ (-31 : ℤ) := by
          rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℤ) by norm_cast, ← zpow_add₀ (ne_of_gt hN_pos)]
          norm_num
  have hPB : unifProb badAllB ≤ (N : ℝ) ^ (-31 : ℤ) := by
    refine (unifProb_exists_le (Finset.univ : Finset (Fin N × Fin N))
      (fun p P => p.2 ≠ p.1 ∧ goodDeg P ∧ ¬(leaveGraph N P.1).Adj p.1 p.2 ∧
        kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) <
          ((Finset.univ.filter (fun v : Fin N =>
            (leaveGraph N P.1).Adj (stsLinkMate P.1 p.1 p.2) v ∧
            v ≠ p.1 ∧ ¬(leaveGraph N P.1).Adj p.1 v ∧
            (leaveGraph N P.1).Adj p.2 (stsLinkMate P.1 p.1 v))).card : ℝ))).trans ?_
    calc ∑ p : Fin N × Fin N, unifProb (fun P => p.2 ≠ p.1 ∧ goodDeg P ∧ _)
        ≤ ∑ _p : Fin N × Fin N, (N : ℝ) ^ (-33 : ℤ) := by
          apply Finset.sum_le_sum; rintro ⟨x, y⟩ _
          by_cases hyx : y ≠ x
          · refine (unifProb_mono (fun P hP => hP.2)).trans (hpartB x y hyx)
          · rw [unifProb_eq_zero_of_forall_not (fun P hP => hyx hP.1)]; positivity
      _ = (N : ℝ) ^ 2 * (N : ℝ) ^ (-33 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (N : ℝ) ^ (-31 : ℤ) := by
          rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℤ) by norm_cast, ← zpow_add₀ (ne_of_gt hN_pos)]
          norm_num
  have hsub : ∀ P : PackingLevel N i, ¬(
      (∀ y r : Fin N, y ≠ r →
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ) ≤
          kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))) ∧
      (∀ x y : Fin N, y ≠ x → ¬(leaveGraph N P.1).Adj x y →
        ((Finset.univ.filter (fun v : Fin N =>
          (leaveGraph N P.1).Adj (stsLinkMate P.1 x y) v ∧
          v ≠ x ∧ ¬(leaveGraph N P.1).Adj x v ∧
          (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))).card : ℝ) ≤
          kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)))) →
      (¬goodDeg P) ∨ (badAllA P ∨ badAllB P) := by
    intro P hnot
    by_cases hgd : goodDeg P
    · right; push Not at hnot
      by_cases h1 : ∀ y r : Fin N, y ≠ r →
          ((Finset.univ.filter (fun v : Fin N =>
            (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ) ≤
            kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
      · right; obtain ⟨x, y, hyx, hna, hlt⟩ := hnot h1
        exact ⟨(x, y), Finset.mem_univ _, hyx, hgd, hna, hlt⟩
      · left; push Not at h1; obtain ⟨y, r, hyr, hlt⟩ := h1
        exact ⟨(y, r), Finset.mem_univ _, hyr, hgd, hlt⟩
    · exact Or.inl hgd
  have hN31_le : (N : ℝ) ^ (-31 : ℤ) ≤ (N : ℝ) ^ (-30 : ℤ) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]
    apply inv_anti₀ (by positivity)
    exact_mod_cast (show (N : ℝ) ^ (30 : ℕ) ≤ (N : ℝ) ^ (31 : ℕ) from
      pow_le_pow_right₀ (le_trans (by norm_num : (1 : ℝ) ≤ 100) hN100) (by omega))
  have hm1 := unifProb_mono hsub
  have hm2 := unifProb_union_le (fun P => ¬goodDeg P) (fun P => badAllA P ∨ badAllB P)
  have hm3 := add_le_add (le_refl (unifProb (fun P => ¬goodDeg P))) (unifProb_union_le badAllA badAllB)
  have hm4 := add_le_add hbadDeg_le (add_le_add hPA hPB)
  have hm5 := add_le_add (le_refl (6 * (N : ℝ) ^ (-30 : ℤ))) (add_le_add hN31_le hN31_le)
  exact (((hm1.trans hm2).trans hm3).trans hm4).trans (hm5.trans_eq (by ring))

/-! ### Part 5: Definition A.8, Lemma A.9 (`lem:app-fibre-inv`) & Section 4 Proposition 4.1 -/

/-- Canonical typical event `T_i` (relative to mean `h` and multiplier `scale ≥ 1`, where
    `scale = 1` gives `T_i` on `Ω_i(N)` and `scale = 2` gives `T_{i+1}^+` on `Ω_{i+1}(N)`). -/
def TypicalEvent {N i : ℕ} (h scale : ℝ) (P : PackingLevel N i) : Prop :=
  let A := leaveAdjMat ((packingLevelEquivColoredZero N i) P)
  (∀ v : Fin N, |((leaveGraph N P.1).degree v : ℝ) - h| ≤ scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ))) ∧
  matOpNorm (A - h • uniformProj N) ≤ scale * cSpecConst * Real.sqrt h ∧
  ∑ v : Fin N, (((leaveGraph N P.1).degree v : ℝ) - h) ^ 2 ≤ (scale * cSpecConst) ^ 2 * (N : ℝ) * h ∧
  (∀ y r : Fin N, y ≠ r →
    ((Finset.univ.filter (fun v : Fin N =>
      (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ) ≤
      scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))) ∧
  (∀ x y : Fin N, y ≠ x → ¬(leaveGraph N P.1).Adj x y →
    ((Finset.univ.filter (fun v : Fin N =>
      (leaveGraph N P.1).Adj (stsLinkMate P.1 x y) v ∧
      v ≠ x ∧ ¬(leaveGraph N P.1).Adj x v ∧
      (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))).card : ℝ) ≤
      scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)))

/-- Principal submatrix `A'` of `A` on `[N] \ {y, z}` (zeroed on rows/columns `{y, z}`). -/
noncomputable def principalOffTwo {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (y z : Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u v => if u = y ∨ u = z ∨ v = y ∨ v = z then 0 else A u v

/-- Fibre-invariant event `E^{inv}_{y,z}` (Definition A.8(ii)). -/
def FibreInvEvent {N i : ℕ} (h scale : ℝ) (y z : Fin N) (P : PackingLevel N i) : Prop :=
  let A := leaveAdjMat ((packingLevelEquivColoredZero N i) P)
  let A' := principalOffTwo A y z
  let J' := principalOffTwo (Matrix.of fun _ _ => (1 : ℝ)) y z
  let d' : Fin N → ℝ := fun u => ∑ v : Fin N, A' u v
  matOpNorm (A' - (h / (N : ℝ)) • J') ≤ 2 * scale * cSpecConst * Real.sqrt h ∧
  (∀ u : Fin N, u ≠ y → u ≠ z → d' u ≤ 2 * h) ∧
  ((leaveGraph N P.1).degree y : ℝ) + ((leaveGraph N P.1).degree z : ℝ) ≤ 4 * h ∧
  ∑ u ∈ (Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z)), (d' u - h) ^ 2 ≤
    4 * (scale * cSpecConst) ^ 2 * (N : ℝ) * h ∧
  ((Finset.univ.filter (fun v : Fin N =>
    (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj z v)).card : ℝ) ≤
    scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))

/-- **Lemma A.9(i) (`lem:app-fibre-inv`):** `FibreInvEvent h scale y z` is strictly invariant
    under flipping ANY subset `T ⊆ altPaths` of alternating paths at `{y, z}`! -/
theorem lemma_A9_fibre_inv_measurable {N i : ℕ} {h scale : ℝ} {y z : Fin N} (hyz : y ≠ z)
    (P : PackingLevel N i) (T : Finset (Finset (AugV N 0)))
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) y z) :
    let P' : PackingLevel N i := (flipPathSubset ((packingLevelEquivColoredZero N i) P) hyz T hT).P
    FibreInvEvent h scale y z P' ↔ FibreInvEvent h scale y z P := by
  classical
  intro P'
  set ω := (packingLevelEquivColoredZero N i) P
  set ω' := flipPathSubset ω hyz T hT
  have htoC' : (packingLevelEquivColoredZero N i) P' = ω' := by
    apply ColoredPacking.eq_of_P_M
    · rfl
    · intro t; exact Fin.elim0 t
  -- Show `A'`, `d_y + d_z`, and `N_A(y) ∩ N_A(z)` are all IDENTICAL in `P'` and `P`!
  have hA'_eq : principalOffTwo (leaveAdjMat ω') y z = principalOffTwo (leaveAdjMat ω) y z := by
    ext u v; unfold principalOffTwo; simp only [Matrix.of_apply]
    split_ifs with h1
    · rfl
    · push Not at h1
      dsimp only [ω']; unfold flipPathSubset
      rw [swapComponent_leaveAdjMat]
      simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
  have hsum_deg_eq : ((leaveGraph N P'.1).degree y : ℝ) + ((leaveGraph N P'.1).degree z : ℝ) =
      ((leaveGraph N P.1).degree y : ℝ) + ((leaveGraph N P.1).degree z : ℝ) := by
    have ⟨hy, hz⟩ := swapComponent_degree_anchors ω hyz (T.biUnion id) (subset_biUnion_isSwitchClosed ω hyz hT)
    change ((coloredLeaveGraph ω').degree y : ℝ) - ((coloredLeaveGraph ω).degree y : ℝ) = _ at hy
    change ((coloredLeaveGraph ω').degree z : ℝ) - ((coloredLeaveGraph ω).degree z : ℝ) = _ at hz
    have h1y := coloredLeave_degree_eq ω' y; rw [Nat.add_zero] at h1y
    have h1z := coloredLeave_degree_eq ω' z; rw [Nat.add_zero] at h1z
    have h2y := coloredLeave_degree_eq ω y; rw [Nat.add_zero] at h2y
    have h2z := coloredLeave_degree_eq ω z; rw [Nat.add_zero] at h2z
    change ((leaveGraph N ω'.P.1).degree y : ℝ) + ((leaveGraph N ω'.P.1).degree z : ℝ) =
      ((leaveGraph N ω.P.1).degree y : ℝ) + ((leaveGraph N ω.P.1).degree z : ℝ)
    rw [← h1y, ← h1z, ← h2y, ← h2z]
    have hneg : ∑ w ∈ Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ T.biUnion id),
        (leaveAdjMat ω z w - leaveAdjMat ω y w) +
      ∑ w ∈ Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ T.biUnion id),
        (leaveAdjMat ω y w - leaveAdjMat ω z w) = 0 := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro w _; ring
    linarith
  have hcommon_eq : Finset.univ.filter (fun v : Fin N => (leaveGraph N P'.1).Adj y v ∧ (leaveGraph N P'.1).Adj z v) =
      Finset.univ.filter (fun v : Fin N => (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj z v) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : ∀ a b, (coloredLeaveGraph ω').Adj a b ↔ (leaveGraph N P'.1).Adj a b := fun a b => by
      dsimp only [P', ω', ω]; simp [coloredLeaveGraph]
    have h2 : ∀ a b, (coloredLeaveGraph ω).Adj a b ↔ (leaveGraph N P.1).Adj a b := fun a b => by
      simp [coloredLeaveGraph, ω, packingLevelEquivColoredZero]
    rw [← h1 y v, ← h1 z v, ← h2 y v, ← h2 z v]
    by_cases hvy : v = y
    · subst hvy; simp [SimpleGraph.irrefl]
    · by_cases hvz : v = z
      · subst hvz; simp [SimpleGraph.irrefl]
      · dsimp only [ω']; unfold flipPathSubset
        simp only [swapComponent_leaveAdj_iff, hyz, hyz.symm, hvy, hvz,
          false_and, true_and, ↓reduceIte]
        split_ifs <;> tauto
  dsimp only [FibreInvEvent]
  rw [htoC', hA'_eq, hsum_deg_eq, hcommon_eq]

/-- **Lemma A.9(ii) (`lem:app-fibre-inv`):** Inclusion `TypicalEvent ⊆ FibreInvEvent` whenever
    `scale * kDegConst * √(h log N) ≤ h` and `16 ≤ (scale * cSpecConst)^2 * N`! -/
theorem lemma_A9_typical_subset_fibre_inv {N i : ℕ} (hN : 16 ≤ N)
    {h scale : ℝ} (hh : 1 ≤ h) (hscale : 1 ≤ scale)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    {y z : Fin N} (hyz : y ≠ z) {P : PackingLevel N i}
    (hT : TypicalEvent h scale P) :
    FibreInvEvent h scale y z P := by
  classical
  set ω := (packingLevelEquivColoredZero N i) P
  set A := leaveAdjMat ω
  set A' := principalOffTwo A y z
  set J' := principalOffTwo (Matrix.of fun _ _ => (1 : ℝ)) y z
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- 1. Spectral bound: `A' - (h/N) J' = P_off (A - h Π) P_off` where `P_off` is orthogonal projection (`‖P_off‖ ≤ 1`)!
  have hspec' : matOpNorm (A' - (h / (N : ℝ)) • J') ≤ 2 * scale * cSpecConst * Real.sqrt h := by
    let D_off : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun u => if u = y ∨ u = z then 0 else 1
    have hD_op : matOpNorm D_off ≤ 1 := by
      have hsym : D_offᵀ = D_off := by
        ext a b; simp only [Matrix.transpose_apply, D_off, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      refine schur_test_symm_matOpNorm D_off hsym (R := 1) (by norm_num) (fun i => ?_)
      simp only [D_off, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · split_ifs <;> norm_num
      · intro j _ hne; simp [hne.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hfac : A' - (h / (N : ℝ)) • J' = D_off * (A - h • uniformProj N) * D_off := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        D_off, Matrix.diagonal_apply, A', J', principalOffTwo, uniformProj, Matrix.of_apply]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]
        · by_cases hu : u = y ∨ u = z
          · rcases hu with rfl | rfl <;> simp
          · by_cases hv : v = y ∨ v = z
            · rcases hv with rfl | rfl <;> simp [hu]
            · simp [hu, hv]; ring
        · intro k _ hku; simp [hku.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro j _ hjv; simp [hjv]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hfac]
    have h1 : matOpNorm (D_off * (A - h • uniformProj N) * D_off) ≤
        matOpNorm (D_off * (A - h • uniformProj N)) :=
      (matOpNorm_mul_le (D_off * (A - h • uniformProj N)) D_off).trans
        ((mul_le_mul_of_nonneg_left hD_op (matOpNorm_nonneg _)).trans_eq (mul_one _))
    have h2 : matOpNorm (D_off * (A - h • uniformProj N)) ≤
        matOpNorm (A - h • uniformProj N) :=
      (matOpNorm_mul_le D_off (A - h • uniformProj N)).trans
        ((mul_le_mul_of_nonneg_right hD_op (matOpNorm_nonneg _)).trans_eq (one_mul _))
    have hcs_nn : 0 ≤ scale * cSpecConst * Real.sqrt h := by positivity [cSpecConst_pos]
    linarith [hT.2.1]
  -- 2. Degree bounds: `d_u ≤ 2 h` on `T_i`, so `d'_u ≤ d_u ≤ 2 h` and `d_y + d_z ≤ 4 h`!
  have hdeg_le : ∀ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) ≤ 2 * h := by
    intro u; have := (le_abs_self _).trans (hT.1 u); linarith
  have hd'_le_d : ∀ u : Fin N, ∑ v : Fin N, A' u v ≤ ((leaveGraph N P.1).degree u : ℝ) := by
    intro u
    have hrow : ∑ v : Fin N, A u v = ((leaveGraph N P.1).degree u : ℝ) := by
      have h1 := leaveAdjMat_row_sum ω u
      have h2 := coloredLeave_degree_eq ω u
      rw [Nat.add_zero] at h2
      change ∑ v : Fin N, leaveAdjMat ω u v = ((leaveGraph N ω.P.1).degree u : ℝ)
      rw [← h2]; exact h1
    rw [← hrow]; apply Finset.sum_le_sum; intro v _
    dsimp only [A', principalOffTwo, A]; rw [Matrix.of_apply]; split_ifs
    · rcases leaveAdjMat_zero_or_one ω u v with hA | hA
      · rw [hA]
      · rw [hA]; norm_num
    · exact le_rfl
  -- 3. `∑_{u ∉ {y, z}} (d'_u - h)^2 ≤ 2 ∑ (d_u - h)^2 + 8 (d_y + d_z) ≤ 4 (scale C_spec)^2 N h`!
  have hd'_sq : ∑ u ∈ (Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z)),
      ((∑ v : Fin N, A' u v) - h) ^ 2 ≤ 4 * (scale * cSpecConst) ^ 2 * (N : ℝ) * h := by
    have hdiff_u : ∀ u : Fin N, u ≠ y → u ≠ z →
        ((leaveGraph N P.1).degree u : ℝ) - ∑ v : Fin N, A' u v = A u y + A u z := by
      intro u huy huz
      have hrow : ∑ v : Fin N, A u v = ((leaveGraph N P.1).degree u : ℝ) := by
        have h1 := leaveAdjMat_row_sum ω u; have h2 := coloredLeave_degree_eq ω u
        rw [Nat.add_zero] at h2
        change ∑ v : Fin N, leaveAdjMat ω u v = ((leaveGraph N ω.P.1).degree u : ℝ)
        rw [← h2]; exact h1
      rw [← hrow, ← Finset.sum_sub_distrib]
      have ht : ∀ v : Fin N, A u v - A' u v = if v = y ∨ v = z then A u v else 0 := by
        intro v; dsimp only [A', principalOffTwo]; simp [huy, huz]; split_ifs <;> ring
      simp_rw [ht]
      have hpair : ∑ v : Fin N, (if v = y ∨ v = z then A u v else 0) =
          ∑ v ∈ ({y, z} : Finset (Fin N)), A u v := by
        rw [← Finset.sum_filter]; congr 1; ext v; simp
      rw [hpair, Finset.sum_pair hyz]
    calc ∑ u ∈ Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z), ((∑ v : Fin N, A' u v) - h) ^ 2
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z),
            (2 * (((leaveGraph N P.1).degree u : ℝ) - h) ^ 2 + 4 * (A u y + A u z)) := by
          apply Finset.sum_le_sum; intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨huy, huz⟩
          have hd := hdiff_u u huy huz
          have hA_sq : (A u y + A u z) ^ 2 ≤ 2 * (A u y + A u z) := by
            dsimp only [A]
            rcases leaveAdjMat_zero_or_one ω u y with h1 | h1 <;>
            rcases leaveAdjMat_zero_or_one ω u z with h2 | h2 <;> (rw [h1, h2]; norm_num)
          have h2ab : ((∑ v : Fin N, A' u v) - h) ^ 2 ≤
              2 * (((leaveGraph N P.1).degree u : ℝ) - h) ^ 2 + 2 * (A u y + A u z) ^ 2 := by
            have h0 : 0 ≤ ((((leaveGraph N P.1).degree u : ℝ) - h) + (A u y + A u z)) ^ 2 := sq_nonneg _
            nlinarith
          linarith
      _ = 2 * ∑ u ∈ Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z), (((leaveGraph N P.1).degree u : ℝ) - h) ^ 2 +
          4 * ∑ u ∈ Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z), (A u y + A u z) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ((scale * cSpecConst) ^ 2 * (N : ℝ) * h) + 4 * (4 * h) := by
          have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z), (((leaveGraph N P.1).degree u : ℝ) - h) ^ 2 ≤
              (scale * cSpecConst) ^ 2 * (N : ℝ) * h :=
            (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hT.2.2.1
          have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z), (A u y + A u z) ≤ 4 * h := by
            have hle : ∑ u ∈ Finset.univ.filter (fun u : Fin N => u ≠ y ∧ u ≠ z), (A u y + A u z) ≤
                ∑ u : Fin N, (A u y + A u z) :=
              Finset.sum_le_univ_sum_of_nonneg fun u => by
                dsimp only [A]
                rcases leaveAdjMat_zero_or_one ω u y with h1 | h1 <;>
                rcases leaveAdjMat_zero_or_one ω u z with h2 | h2 <;> rw [h1, h2] <;> norm_num
            have hsum : ∑ u : Fin N, (A u y + A u z) =
                ((leaveGraph N P.1).degree y : ℝ) + ((leaveGraph N P.1).degree z : ℝ) := by
              rw [Finset.sum_add_distrib]
              have hy' : ∑ u : Fin N, A u y = ((leaveGraph N P.1).degree y : ℝ) := by
                dsimp only [A]
                simp_rw [leaveAdjMat_symm ω _ y]; rw [leaveAdjMat_row_sum]
                have := coloredLeave_degree_eq ω y; rw [Nat.add_zero] at this; rw [this]; rfl
              have hz' : ∑ u : Fin N, A u z = ((leaveGraph N P.1).degree z : ℝ) := by
                dsimp only [A]
                simp_rw [leaveAdjMat_symm ω _ z]; rw [leaveAdjMat_row_sum]
                have := coloredLeave_degree_eq ω z; rw [Nat.add_zero] at this; rw [this]; rfl
              rw [hy', hz']
            linarith [hle, hsum, hdeg_le y, hdeg_le z]
          linarith
      _ ≤ 4 * (scale * cSpecConst) ^ 2 * (N : ℝ) * h := by
          have hc_ge1 : 1 ≤ cSpecConst := by
            unfold cSpecConst alphaCGJ kLightConst
            have : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have : 0 < max (Real.exp 2) (Real.exp 1) := lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)
            have : 0 ≤ 2 * Real.sqrt 2 * (2 * (25 * max (Real.exp 2) (Real.exp 1) + 10 + 130 * 2560) + 1 +
              4 * (10 * Real.log 2 + 2) / bernsteinConst) := by positivity [bernsteinConst_pos]
            linarith
          have hsc1 : 1 ≤ scale * cSpecConst := one_le_mul_of_one_le_of_one_le hscale hc_ge1
          have hsc : 1 ≤ (scale * cSpecConst) ^ 2 := by nlinarith
          have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have h16_le : 16 ≤ (scale * cSpecConst) ^ 2 * (N : ℝ) := by nlinarith
          have h16h : 16 * h ≤ (scale * cSpecConst) ^ 2 * (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right h16_le (by linarith)
          linarith
  exact ⟨hspec', fun u _ _ => (hd'_le_d u).trans (hdeg_le u), by linarith [hdeg_le y, hdeg_le z],
    hd'_sq, hT.2.2.2.1 y z hyz⟩

/-- **Section 4, Proposition 4.1 (`prop:bernstein-spectrum`):**
    Complete bundled statement on `Ω_i(N)` (and `Ω^{reg}_{I,q}(N)` via `prop_A4_bernstein` +
    `prop_A6_degree_and_spectrum`): simultaneous typicality `P(¬TypicalEvent h 1) ≤ 14 * N^(-30)`! -/
theorem prop_4_1_typical_event_tail {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hh_le : ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p ≤ ((N : ℝ) - 1) / 8)
    (hdeg_regime : kDegConst * Real.sqrt (((N : ℝ) - 1) *
        (ordinarySwitchSystem N i (by omega) hi).p * Real.log (N : ℝ)) ≤
      ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p) :
    let h := ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p
    unifProb (fun P : PackingLevel N i => ¬TypicalEvent h 1 P) ≤ 14 * (N : ℝ) ^ (-30 : ℤ) := by
  classical
  intro h
  set S := ordinarySwitchSystem N i (by omega) hi
  have hmean := fun (u v : Fin N) (huv : u ≠ v) => ordinarySwitchSystem_edge_mean N i (by omega) hi huv
  have h1 := prop_A6_degree_and_spectrum hN S hmean hh_ge1 (Or.inr hdeg_regime)
  have h2 := prop_A7_local hN hi hh_ge1 hh_le hdeg_regime
  have hrow : ∀ (P : PackingLevel N i) (v : Fin N),
      ∑ w : Fin N, S.A P v w = ((leaveGraph N P.1).degree v : ℝ) := fun P v => by
    have ha := leaveAdjMat_row_sum ((packingLevelEquivColoredZero N i) P) v
    have hb := coloredLeave_degree_eq ((packingLevelEquivColoredZero N i) P) v
    rw [Nat.add_zero] at hb
    change ∑ w : Fin N, leaveAdjMat ((packingLevelEquivColoredZero N i) P) v w =
      ((leaveGraph N ((packingLevelEquivColoredZero N i) P).P.1).degree v : ℝ)
    rw [← hb]; exact ha
  have hsub : ∀ P : PackingLevel N i, ¬TypicalEvent h 1 P →
      (¬((∀ v : Fin N, |∑ w : Fin N, S.A P v w - h| ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ))) ∧
        matOpNorm (Matrix.of (S.A P) - h • uniformProj N) ≤ cSpecConst * Real.sqrt h ∧
        ∑ v : Fin N, (∑ w : Fin N, S.A P v w - h) ^ 2 ≤ cSpecConst ^ 2 * (N : ℝ) * h)) ∨
      (¬((∀ y r : Fin N, y ≠ r →
          ((Finset.univ.filter (fun v : Fin N =>
            (leaveGraph N P.1).Adj y v ∧ (leaveGraph N P.1).Adj r v)).card : ℝ) ≤
            kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))) ∧
        (∀ x y : Fin N, y ≠ x → ¬(leaveGraph N P.1).Adj x y →
          ((Finset.univ.filter (fun v : Fin N =>
            (leaveGraph N P.1).Adj (stsLinkMate P.1 x y) v ∧
            v ≠ x ∧ ¬(leaveGraph N P.1).Adj x v ∧
            (leaveGraph N P.1).Adj y (stsLinkMate P.1 x v))).card : ℝ) ≤
            kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))))) := by
    intro P hnot; by_contra hboth; push Not at hboth
    apply hnot; unfold TypicalEvent
    have hA_eq : Matrix.of (S.A P) = leaveAdjMat ((packingLevelEquivColoredZero N i) P) := by
      ext a b; rfl
    simp only [one_mul, ← hA_eq]
    refine ⟨fun v => by simpa [hrow P v] using hboth.1.1 v, hboth.1.2.1,
      by simpa [hrow P] using hboth.1.2.2, hboth.2.1, hboth.2.2⟩
  calc unifProb (fun P : PackingLevel N i => ¬TypicalEvent h 1 P)
      ≤ unifProb _ + unifProb _ := (unifProb_mono hsub).trans (unifProb_union_le _ _)
    _ ≤ 6 * (N : ℝ) ^ (-30 : ℤ) + 8 * (N : ℝ) ^ (-30 : ℤ) := add_le_add h1 h2
    _ = 14 * (N : ℝ) ^ (-30 : ℤ) := by ring

end StsE2E

