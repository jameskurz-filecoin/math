module

public import StsE2E.Defs
public import StsE2E.GaussianTakagiAndCluster
public import StsE2E.ComplexZeroFreeMatching
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multiplicative BBF Cluster Expansion & Zero-Free Disc for `R_B(z)` (`StsE2E.ComplexZeroFreeCluster`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Completes **Step 3** of **Theorem 3.2 (`thm:complex-zerofree`)** of Paper 18 (`v2`):
- Sub-cluster covariance invariance `complexGaussExp_sub_eq_of_eqOn`.
- Multiplicative Brydges–Battle–Federbush (BBF) cut-interpolation recursion with fixed shifts `μ_a`
  and exponential weight potential `Φ(C, deg, w) = (4 C_4)^{|C|} (√d)^{|C|+2} (∏_{x ∈ C} √(deg x)!) exp(∑_{x ∈ C} w_x (deg x + 1))`.
- Inductive single-vertex deletion ratio bound `|Z(U) / Z(U \ {u₀}) - 1| = O(d^{3/2}) = o(1)`.
- **`theorem_3_2_part_ii`**: on `|z| ≤ r^{2η}`, `R_B(z) ≠ 0` and the holomorphic branch `log R_B(z)`
  vanishing at `z = 0` satisfies `sup_{|z| ≤ r^{2η}} |log R_B(z)| = o(k)` uniformly over all
  matrices `B` obeying `IsComplexZeroFreeMat B r H C₀`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

namespace StsE2E

/-! ### Part 1: Sub-Cluster Covariance Invariance & Single-Cluster Derivative Bound -/

private lemma matLogOneAdd_zero (k : ℕ) : matLogOneAdd (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
  unfold matLogOneAdd
  have h0 : ∀ n : ℕ, (((-1 : ℂ) ^ n) / ((n + 1 : ℕ) : ℂ)) • (0 : Matrix (Fin k) (Fin k) ℂ) ^ (n + 1) = 0 :=
    fun n => by rw [zero_pow (Nat.succ_ne_zero n), smul_zero]
  simp_rw [h0]
  exact tsum_zero

private lemma gaussExp_const_one (k : ℕ) : gaussExp k (fun _ => (1 : ℂ)) = 1 := by
  have h := gaussExp_quad_real (0 : Matrix (Fin k) (Fin k) ℝ) Matrix.isHermitian_zero
    (by rw [matOpNorm_zero]; norm_num) (fun _ => 0)
  have h0 : (0 : Matrix (Fin k) (Fin k) ℝ).map Complex.ofReal = 0 := by ext i j; simp
  simpa [h0, detInvSqrtOneAdd, matLogOneAdd_zero] using h

private lemma continuousOn_finset_sum' {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs (hfa.trans hga)

/-- If two symmetric covariance matrices `Sig₁, Sig₂` have `cMatOpNorm ≤ d` and agree on `V × V`,
    then their complex Gaussian expectations of any product `∏ a ∈ V, h a (x a)` of sub-Gaussian
    entire functions are identical. -/
lemma complexGaussExp_sub_eq_of_eqOn {k : ℕ}
    (Sig₁ Sig₂ : Matrix (Fin k) (Fin k) ℂ) (hSig₁ : Sig₁ᵀ = Sig₁) (hSig₂ : Sig₂ᵀ = Sig₂)
    (V : Finset (Fin k)) (heq : ∀ a ∈ V, ∀ b ∈ V, Sig₁ a b = Sig₂ a b)
    {d c_f : ℝ} (hd_nn : 0 ≤ d) (hcf : 0 ≤ c_f) (hcfd : c_f * d ≤ 1 / 4)
    (hSig₁_op : cMatOpNorm Sig₁ ≤ d) (hSig₂_op : cMatOpNorm Sig₂ ≤ d)
    (h : Fin k → ℂ → ℂ) (hh_anal : ∀ a : Fin k, AnalyticOnNhd ℂ (h a) Set.univ)
    (K : Fin k → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hh_bd : ∀ (a : Fin k) (w : ℂ), ‖h a w‖ ≤ K a * Real.exp (c_f * ‖w‖ ^ 2)) :
    complexGaussExp Sig₁ hSig₁ (fun x => ∏ a ∈ V, h a (x a)) =
      complexGaussExp Sig₂ hSig₂ (fun x => ∏ a ∈ V, h a (x a)) := by
  let eV : Fin V.card ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let S₁ := (exists_takagi_factor Sig₁ hSig₁).choose
  have ⟨hS₁_cov, hS₁_op⟩ := takagiFactor_spec Sig₁ hSig₁
  let S₂ := (exists_takagi_factor Sig₂ hSig₂).choose
  have ⟨hS₂_cov, hS₂_op⟩ := takagiFactor_spec Sig₂ hSig₂
  let T₁ : Matrix (Fin V.card) (Fin k) ℂ := Matrix.of fun i l => S₁ (eV i).1 l
  let T₂ : Matrix (Fin V.card) (Fin k) ℂ := Matrix.of fun i l => S₂ (eV i).1 l
  have hcov : T₁ * T₁ᵀ = T₂ * T₂ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₁, T₂, Matrix.of_apply]
    have h1 : ∑ l : Fin k, S₁ (eV i).1 l * S₁ (eV j).1 l = Sig₁ (eV i).1 (eV j).1 := by
      have := congr_fun (congr_fun hS₁_cov (eV i).1) (eV j).1
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    have h2 : ∑ l : Fin k, S₂ (eV i).1 l * S₂ (eV j).1 l = Sig₂ (eV i).1 (eV j).1 := by
      have := congr_fun (congr_fun hS₂_cov (eV i).1) (eV j).1
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    rw [h1, h2]
    exact heq (eV i).1 (eV i).2 (eV j).1 (eV j).2
  have hT_bd : ∀ (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig) (hSig_op : cMatOpNorm Sig ≤ d)
      (W : Fin k → ℝ),
      let S := (exists_takagi_factor Sig hSig).choose
      let T : Matrix (Fin V.card) (Fin k) ℂ := Matrix.of fun i l => S (eV i).1 l
      cVecNormSq (T.mulVec (fun j => (W j : ℂ))) ≤ d * ∑ j : Fin k, (W j) ^ 2 := by
    intro Sig hSig hSig_op W S T
    have ⟨_, hS_op⟩ := takagiFactor_spec Sig hSig
    have hle : cVecNormSq (T.mulVec (fun j => (W j : ℂ))) ≤
        cVecNormSq (S.mulVec (fun j => (W j : ℂ))) := by
      unfold cVecNormSq
      have hrow : ∀ i : Fin V.card, T.mulVec (fun j => (W j : ℂ)) i = S.mulVec (fun j => (W j : ℂ)) (eV i).1 :=
        fun _ => rfl
      simp_rw [hrow]
      rw [Equiv.sum_comp eV (fun u : V => ‖S.mulVec (fun j => (W j : ℂ)) u.1‖ ^ 2),
        Finset.sum_coe_sort V (fun u => ‖S.mulVec (fun j => (W j : ℂ)) u‖ ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) fun _ _ _ => sq_nonneg _
    have h1 := cVecNormSq_mulVec_le S (fun j => (W j : ℂ))
    have h2 : cVecNormSq (fun j : Fin k => (W j : ℂ)) = ∑ j : Fin k, (W j) ^ 2 := by simp [cVecNormSq]
    rw [h2, hS_op] at h1
    exact hle.trans (h1.trans (mul_le_mul_of_nonneg_right hSig_op (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  let F_V : (Fin V.card → ℂ) → ℂ := fun z => ∏ i : Fin V.card, h (eV i).1 (z i)
  have hFV_anal : AnalyticOnNhd ℂ F_V Set.univ := by
    refine Finset.analyticOnNhd_fun_prod Finset.univ fun i _ => ?_
    intro z _
    have hproj : AnalyticAt ℂ (fun w : Fin V.card → ℂ => w i) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin V.card => ℂ) i).analyticAt z
    exact AnalyticAt.comp (g := h (eV i).1) (f := fun w : Fin V.card → ℂ => w i)
      (hh_anal (eV i).1 (z i) (Set.mem_univ _)) hproj
  have hFV_bd : ∀ z : Fin V.card → ℂ,
      ‖F_V z‖ ≤ (∏ i : Fin V.card, K (eV i).1) * Real.exp (c_f * cVecNormSq z) := by
    intro z; dsimp [F_V, cVecNormSq]; rw [norm_prod]
    calc ∏ i : Fin V.card, ‖h (eV i).1 (z i)‖
        ≤ ∏ i : Fin V.card, (K (eV i).1 * Real.exp (c_f * ‖z i‖ ^ 2)) := by
          gcongr with i _; exact hh_bd (eV i).1 (z i)
      _ = (∏ i : Fin V.card, K (eV i).1) * Real.exp (c_f * ∑ i : Fin V.card, ‖z i‖ ^ 2) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  have hEq := gaussExp_real_map_eq_of_cov T₁ T₂ hcov hd_nn hd_nn
    (hT_bd Sig₁ hSig₁ hSig₁_op) (hT_bd Sig₂ hSig₂ hSig₂_op)
    F_V hFV_anal (Finset.prod_nonneg fun i _ => hK (eV i).1) hcf (by linarith) (by linarith) hFV_bd
  have hrew : ∀ (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig),
      let S := (exists_takagi_factor Sig hSig).choose
      let T : Matrix (Fin V.card) (Fin k) ℂ := Matrix.of fun i l => S (eV i).1 l
      gaussExp k (fun W => F_V (T.mulVec (fun j => (W j : ℂ)))) =
        complexGaussExp Sig hSig (fun x => ∏ a ∈ V, h a (x a)) := by
    intro Sig hSig S T
    unfold complexGaussExp
    congr 1; funext W; dsimp [F_V]
    have hrow : ∀ i : Fin V.card, T.mulVec (fun j => (W j : ℂ)) i = S.mulVec (fun j => (W j : ℂ)) (eV i).1 :=
      fun _ => rfl
    simp_rw [hrow]
    rw [Equiv.prod_comp eV (fun u : V => h u.1 (S.mulVec (fun j => (W j : ℂ)) u.1)),
      Finset.prod_coe_sort V (fun u => h u (S.mulVec (fun j => (W j : ℂ)) u))]
  rw [← hrew Sig₁ hSig₁, ← hrew Sig₂ hSig₂]
  exact hEq

/-- Explicit absolute cluster constant `C_4 := 3 * 32^3 * 16384`. -/
def C4_cluster : ℝ := 3 * (32 : ℝ) ^ 3 * 16384

lemma C4_cluster_pos : 0 < C4_cluster := by unfold C4_cluster; norm_num

/-- **Sub-Gaussian Growth of `g_a^{(m)}` and `1 + g_a`**:
    for `0 < d ≤ 1/4` and `‖μ_a‖ ≤ √d`, every derivative `g_a^{(m)}(x)` satisfies
    `‖g_a^{(m)}(x)‖ ≤ K_m * exp(3 * ‖x‖^2)`, and `1 + g_a(x)` satisfies
    `‖1 + g_a(x)‖ ≤ 300 * exp(3 * ‖x‖^2)`. -/
lemma ga_deriv_subgaussian {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1 / 4)
    {μ_a : ℂ} (hμ : ‖μ_a‖ ≤ Real.sqrt d) (m : ℕ) :
    (∀ x : ℂ, ‖iteratedDeriv m (fun z : ℂ => gFunc (μ_a + z)) x‖ ≤
        ((32 : ℝ) ^ (m + 1) * Real.sqrt (m.factorial : ℝ) * 8) * Real.exp (3 * ‖x‖ ^ 2)) ∧
    (∀ x : ℂ, ‖1 + gFunc (μ_a + x)‖ ≤ 300 * Real.exp (3 * ‖x‖ ^ 2)) := by
  have hsd_le : Real.sqrt d ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hpoly : ∀ (q : ℕ) (x : ℂ), q ≤ 3 → (‖x‖ + Real.sqrt d) ^ q ≤ 8 * Real.exp (‖x‖ ^ 2) := by
    intro q x hq
    have h1 : ‖x‖ + Real.sqrt d ≤ 2 * Real.exp (‖x‖ ^ 2 / 3) := by
      have hquad : ‖x‖ + 1 / 2 ≤ 2 * (1 + ‖x‖ ^ 2 / 3) := by
        nlinarith [sq_nonneg (‖x‖ - 3 / 4)]
      have hexp := Real.add_one_le_exp (‖x‖ ^ 2 / 3)
      linarith
    have hge1 : (1 : ℝ) ≤ 2 * Real.exp (‖x‖ ^ 2 / 3) := by
      have := Real.one_le_exp (show 0 ≤ ‖x‖ ^ 2 / 3 by positivity); linarith
    calc (‖x‖ + Real.sqrt d) ^ q ≤ (2 * Real.exp (‖x‖ ^ 2 / 3)) ^ q :=
          pow_le_pow_left₀ (by positivity) h1 q
      _ ≤ (2 * Real.exp (‖x‖ ^ 2 / 3)) ^ 3 := pow_le_pow_right₀ hge1 hq
      _ = 8 * (Real.exp (‖x‖ ^ 2 / 3)) ^ 3 := by rw [mul_pow]; norm_num
      _ = 8 * Real.exp (‖x‖ ^ 2) := by rw [← Real.exp_natCast_mul]; congr 2; ring
  constructor
  · intro x
    have hga := ga_deriv_bound hd_pos hd_le hμ m x
    have hp := hpoly (3 - m) x (by omega)
    calc ‖iteratedDeriv m (fun z : ℂ => gFunc (μ_a + z)) x‖
        ≤ (32 : ℝ) ^ (m + 1) * Real.sqrt (m.factorial : ℝ) *
            ((‖x‖ + Real.sqrt d) ^ (3 - m) * Real.exp (2 * ‖x‖ ^ 2)) := by linarith
      _ ≤ (32 : ℝ) ^ (m + 1) * Real.sqrt (m.factorial : ℝ) *
            ((8 * Real.exp (‖x‖ ^ 2)) * Real.exp (2 * ‖x‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (by positivity)
      _ = ((32 : ℝ) ^ (m + 1) * Real.sqrt (m.factorial : ℝ) * 8) *
            (Real.exp (‖x‖ ^ 2) * Real.exp (2 * ‖x‖ ^ 2)) := by ring
      _ = ((32 : ℝ) ^ (m + 1) * Real.sqrt (m.factorial : ℝ) * 8) * Real.exp (3 * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  · intro x
    have h0 := ga_deriv_bound hd_pos hd_le hμ 0 x
    simp only [iteratedDeriv_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
      Real.sqrt_one, mul_one, tsub_zero] at h0
    have hp := hpoly 3 x le_rfl
    have hg : ‖gFunc (μ_a + x)‖ ≤ 256 * Real.exp (3 * ‖x‖ ^ 2) := by
      calc ‖gFunc (μ_a + x)‖ ≤ 32 * ((‖x‖ + Real.sqrt d) ^ 3 * Real.exp (2 * ‖x‖ ^ 2)) := by linarith
        _ ≤ 32 * ((8 * Real.exp (‖x‖ ^ 2)) * Real.exp (2 * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (by norm_num)
        _ = 256 * (Real.exp (‖x‖ ^ 2) * Real.exp (2 * ‖x‖ ^ 2)) := by ring
        _ = 256 * Real.exp (3 * ‖x‖ ^ 2) := by rw [← Real.exp_add]; congr 2; ring
    have h1e : (1 : ℝ) ≤ Real.exp (3 * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
    calc ‖1 + gFunc (μ_a + x)‖ ≤ ‖(1 : ℂ)‖ + ‖gFunc (μ_a + x)‖ := norm_add_le _ _
      _ = 1 + ‖gFunc (μ_a + x)‖ := by rw [norm_one]
      _ ≤ 300 * Real.exp (3 * ‖x‖ ^ 2) := by linarith

/-- **Single-Cluster Expectation Bound**:
    for any nonempty cluster `C : Finset (Fin k)`, any covariance `Sig` with `cMatOpNorm Sig ≤ d`
    (`0 < d ≤ 1/18`), shifts `‖μ a‖ ≤ √d`, and degree function `deg : Fin k → ℕ` with
    `∑ a ∈ C, deg a = 2 * C.card - 2`:
    `‖E_Sig[∏_{a ∈ C} g_a^{(deg a)}(x_a)]‖ ≤ C4_cluster^{|C|} * (√d)^{|C| + 2} * ∏_{a ∈ C} √((deg a)!)`. -/
lemma complexGaussExp_cluster_deriv_norm_le {k : ℕ}
    (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig)
    (C : Finset (Fin k)) (hC : C.Nonempty)
    {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1 / 18) (hSig_op : cMatOpNorm Sig ≤ d)
    (μ : Fin k → ℂ) (hμ : ∀ a, ‖μ a‖ ≤ Real.sqrt d)
    (deg : Fin k → ℕ) (hdeg_sum : ∑ a ∈ C, deg a = 2 * C.card - 2) :
    ‖complexGaussExp Sig hSig (fun x => ∏ a ∈ C, iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) (x a))‖ ≤
      C4_cluster ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
        ∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ) := by
  let h : Fin k → ℂ → ℂ := fun a => iteratedDeriv (deg a) (fun z : ℂ => gFunc (μ a + z))
  have hh_diff : ∀ a : Fin k, Differentiable ℂ (h a) := by
    intro a
    have hbase : Differentiable ℂ (fun z : ℂ => gFunc (μ a + z)) := fun z =>
      (differentiable_gFunc (μ a + z)).comp z (differentiableAt_const (μ a) |>.add differentiableAt_id)
    have hind : ∀ n : ℕ, Differentiable ℂ (iteratedDeriv n (fun z : ℂ => gFunc (μ a + z))) := by
      intro n; induction n with
      | zero => simpa only [iteratedDeriv_zero] using hbase
      | succ n ih =>
        rw [iteratedDeriv_succ]
        exact differentiableOn_univ.mp (ih.differentiableOn.deriv isOpen_univ)
    exact hind (deg a)
  have hh_anal : ∀ a : Fin k, AnalyticOnNhd ℂ (h a) Set.univ := fun a =>
    (hh_diff a).differentiableOn.analyticOnNhd isOpen_univ
  let K : Fin k → ℝ := fun a => (32 : ℝ) ^ (deg a + 1) * Real.sqrt ((deg a).factorial : ℝ) * 8
  have hK : ∀ a, 0 ≤ K a := fun a => by dsimp [K]; positivity
  have hh_bd : ∀ a w, ‖h a w‖ ≤ K a * Real.exp (3 * ‖w‖ ^ 2) := fun a w =>
    (ga_deriv_subgaussian hd_pos (by linarith) (hμ a) (deg a)).1 w
  have hsub := complexGaussExp_sub_norm_le Sig hSig C hd_pos (c_f := 3) (by norm_num) (by linarith) hSig_op
    h hh_anal K hK hh_bd
  -- Bound each 1D factor using ga_deriv_bound + complex_gaussian_1d_moment_le!
  have hfactor : ∀ a ∈ C,
      ((2 * Real.pi : ℝ)⁻¹ *
        ∫ p : ℝ × ℝ, ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) ≤
      ((32 : ℝ) ^ (deg a + 1) * Real.sqrt ((deg a).factorial : ℝ)) * (16384 * (Real.sqrt d) ^ (3 - deg a)) := by
    intro a _
    let c_a : ℝ := (32 : ℝ) ^ (deg a + 1) * Real.sqrt ((deg a).factorial : ℝ)
    have hca_nn : 0 ≤ c_a := by dsimp [c_a]; positivity
    let f_dom : ℝ × ℝ → ℝ := fun p =>
      (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ + Real.sqrt d) ^ (3 - deg a) *
      Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2) *
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
    have hpt : ∀ p : ℝ × ℝ,
        ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) ≤ c_a * f_dom p := fun p => by
      have hga := ga_deriv_bound hd_pos (by linarith) (hμ a) (deg a)
        (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))
      dsimp [h, c_a, f_dom]
      calc _ ≤ ((32 : ℝ) ^ (deg a + 1) * Real.sqrt ((deg a).factorial : ℝ) *
              (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ + Real.sqrt d) ^ (3 - deg a) *
              Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2)) *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := mul_le_mul_of_nonneg_right hga (Real.exp_pos _).le
        _ = _ := by ring
    have hfdom_int : Integrable f_dom volume := by
      have hcont : Continuous f_dom := by dsimp [f_dom]; fun_prop
      have hsc_nn : 0 ≤ Real.sqrt (3 * d / 2) := Real.sqrt_nonneg _
      have hsc_sq : Real.sqrt (3 * d / 2) ^ 2 = 3 * d / 2 := Real.sq_sqrt (by positivity)
      have hdom2 : ∀ p : ℝ × ℝ, f_dom p ≤
          8 * (Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2)) := fun p => by
        dsimp [f_dom]
        have hsd_le : Real.sqrt d ≤ 1 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith
        set w : ℂ := ((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))
        have hw_sq : ‖w‖ ^ 2 = (3 * d / 2) * (p.1 ^ 2 + p.2 ^ 2) := by
          dsimp [w]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hsc_nn, hsc_sq,
            Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        have h1 : ‖w‖ + Real.sqrt d ≤ 2 * Real.exp (‖w‖ ^ 2 / 3) := by
          have hq : ‖w‖ + 1 / 2 ≤ 2 * (1 + ‖w‖ ^ 2 / 3) := by nlinarith [sq_nonneg (‖w‖ - 3 / 4)]
          linarith [Real.add_one_le_exp (‖w‖ ^ 2 / 3)]
        have hge1 : (1 : ℝ) ≤ 2 * Real.exp (‖w‖ ^ 2 / 3) := by
          have := Real.one_le_exp (show 0 ≤ ‖w‖ ^ 2 / 3 by positivity); linarith
        have hp3 : (‖w‖ + Real.sqrt d) ^ (3 - deg a) ≤ 8 * Real.exp (‖w‖ ^ 2) :=
          (pow_le_pow_left₀ (by positivity) h1 _).trans
            ((pow_le_pow_right₀ hge1 (by omega : 3 - deg a ≤ 3)).trans
              (by rw [mul_pow, ← Real.exp_natCast_mul]; norm_num; ring_nf; rfl))
        calc (‖w‖ + Real.sqrt d) ^ (3 - deg a) * Real.exp (2 * ‖w‖ ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
            ≤ (8 * Real.exp (‖w‖ ^ 2)) * Real.exp (2 * ‖w‖ ^ 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
              gcongr
          _ = 8 * Real.exp ((3 * (3 * d / 2) - 1 / 2) * (p.1 ^ 2 + p.2 ^ 2)) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, hw_sq]; congr 2; ring
          _ ≤ 8 * (Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2)) := by
              rw [← Real.exp_add]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hg_int : Integrable (fun p : ℝ × ℝ => 8 * (Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2))) volume :=
        ((integrable_exp_neg_mul_sq (by norm_num)).mul_prod (integrable_exp_neg_mul_sq (by norm_num))).const_mul 8
      exact hg_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (by dsimp [f_dom]; positivity)]; exact hdom2 p)
    have hha_int : Integrable (fun p : ℝ × ℝ =>
        ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) volume := by
      have hcont : Continuous (fun p : ℝ × ℝ =>
          ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
        have hc : Continuous (h a) := (hh_diff a).continuous
        fun_prop
      exact (hfdom_int.const_mul c_a).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]; exact hpt p)
    have hmono := MeasureTheory.integral_mono hha_int (hfdom_int.const_mul c_a) hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have h1d := complex_gaussian_1d_moment_le hd_pos (by linarith) (q := 3 - deg a) (by omega)
    calc (2 * Real.pi : ℝ)⁻¹ * ∫ p, _ ≤ (2 * Real.pi : ℝ)⁻¹ * (c_a * ∫ p, f_dom p) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = c_a * ((2 * Real.pi : ℝ)⁻¹ * ∫ p, f_dom p) := by ring
      _ ≤ c_a * (16384 * (Real.sqrt d) ^ (3 - deg a)) := mul_le_mul_of_nonneg_left h1d hca_nn
  -- Combine all factors across C!
  have hprod_le :
      (∏ a ∈ C, ((2 * Real.pi : ℝ)⁻¹ *
        ∫ p : ℝ × ℝ, ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) ≤
      (∏ a ∈ C, (32 : ℝ) ^ (deg a + 1)) * (16384 : ℝ) ^ C.card *
        (Real.sqrt d) ^ (∑ a ∈ C, (3 - deg a)) * (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) := by
    calc _ ≤ ∏ a ∈ C, (((32 : ℝ) ^ (deg a + 1) * Real.sqrt ((deg a).factorial : ℝ)) *
              (16384 * (Real.sqrt d) ^ (3 - deg a))) :=
            finset_prod_le_prod_of_nonneg C _ _ (fun a _ => mul_nonneg (by positivity)
              (MeasureTheory.integral_nonneg fun p => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) hfactor
      _ = (∏ a ∈ C, (32 : ℝ) ^ (deg a + 1)) * (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) *
            ((∏ _a ∈ C, (16384 : ℝ)) * (∏ a ∈ C, (Real.sqrt d) ^ (3 - deg a))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (∏ a ∈ C, (32 : ℝ) ^ (deg a + 1)) * (16384 : ℝ) ^ C.card *
            (Real.sqrt d) ^ (∑ a ∈ C, (3 - deg a)) * (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) := by
            rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum (f := fun a => 3 - deg a)]; ring
  -- Bound ∏_{a ∈ C} 32^(deg a + 1) ≤ (32^3)^|C| and (√d)^(∑ (3 - deg a)) ≤ (√d)^(|C| + 2)!
  have h32_le : (∏ a ∈ C, (32 : ℝ) ^ (deg a + 1)) ≤ ((32 : ℝ) ^ 3) ^ C.card := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    have hsum_le : ∑ a ∈ C, (deg a + 1) ≤ 3 * C.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hdeg_sum]
      have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos hC
      omega
    exact pow_le_pow_right₀ (by norm_num) hsum_le
  have hpow_ge : C.card + 2 ≤ ∑ a ∈ C, (3 - deg a) := by
    have h1 : ∀ a ∈ C, 3 ≤ (3 - deg a) + deg a := fun _ _ => by omega
    have h2 : 3 * C.card ≤ (∑ a ∈ C, (3 - deg a)) + ∑ a ∈ C, deg a := by
      rw [← Finset.sum_add_distrib]
      calc 3 * C.card = ∑ _a ∈ C, (3 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ a ∈ C, ((3 - deg a) + deg a) := Finset.sum_le_sum h1
    have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos hC
    omega
  have hsd_le1 : Real.sqrt d ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hd_pow_le : (Real.sqrt d) ^ (∑ a ∈ C, (3 - deg a)) ≤ (Real.sqrt d) ^ (C.card + 2) :=
    pow_le_pow_of_le_one (Real.sqrt_nonneg d) hsd_le1 hpow_ge
  refine hsub.trans ?_
  calc (3 : ℝ) ^ C.card * (∏ a ∈ C, _)
      ≤ (3 : ℝ) ^ C.card * ((∏ a ∈ C, (32 : ℝ) ^ (deg a + 1)) * (16384 : ℝ) ^ C.card *
          (Real.sqrt d) ^ (∑ a ∈ C, (3 - deg a)) * (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ ≤ (3 : ℝ) ^ C.card * (((32 : ℝ) ^ 3) ^ C.card * (16384 : ℝ) ^ C.card *
          (Real.sqrt d) ^ (C.card + 2) * (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ))) := by
        gcongr
    _ = C4_cluster ^ C.card * (Real.sqrt d) ^ (C.card + 2) * ∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ) := by
        dsimp [C4_cluster]; rw [mul_pow, mul_pow]; ring

/-! ### Part 2: Zero-Tree Multiplicative BBF Cluster Ratio Bound -/

/-- **Multiplicative BBF Cluster Ratio Bound (`paper.tex` Step 3, lines 630–637)**:
    For any symmetric `A : Matrix (Fin k) (Fin k) ℂ` with `cMatOpNorm A ≤ d`, `0 < d ≤ 1/72`,
    row sums `∑ b, ‖A a b‖ ≤ R_inf`, shifts `‖μ a‖ ≤ √d`, and threshold conditions
    `4 * C4_cluster * exp 3 * R_inf * √d ≤ 1 / 2` and `4 * C4_cluster * exp 1 * (√d)^3 ≤ 1 / 2`:
    letting `Z U := complexGaussExp A hA (fun x => ∏ a ∈ U, (1 + gFunc (μ a + x a)))`,
    every subset `U : Finset (Fin k)` satisfies `Z U ≠ 0`, and for every `u₀ ∈ U`:
    `‖Z U / Z (U.erase u₀) - 1‖ ≤ (4 * C4_cluster * Real.exp 1) * (Real.sqrt d) ^ 3`
    (hence `‖Z (U.erase u₀) / Z U‖ ≤ 2`). -/
theorem bbf_cluster_ratio_bound {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : Aᵀ = A)
    {d R_inf : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1 / 72) (hRinf : 0 ≤ R_inf)
    (hA_op : cMatOpNorm A ≤ d) (hA_row : ∀ a : Fin k, ∑ b : Fin k, ‖A a b‖ ≤ R_inf)
    (μ : Fin k → ℂ) (hμ : ∀ a : Fin k, ‖μ a‖ ≤ Real.sqrt d)
    (hsmall_tree : 4 * C4_cluster * Real.exp 3 * R_inf * Real.sqrt d ≤ 1 / 2)
    (hsmall_root : 4 * C4_cluster * Real.exp 1 * (Real.sqrt d) ^ 3 ≤ 1 / 2) :
    let Z : Finset (Fin k) → ℂ :=
      fun U => complexGaussExp A hA (fun x => ∏ a ∈ U, (1 + gFunc (μ a + x a)))
    ∀ U : Finset (Fin k),
      Z U ≠ 0 ∧
      (∀ u₀ ∈ U, ‖Z U / Z (U.erase u₀) - 1‖ ≤ (4 * C4_cluster * Real.exp 1) * (Real.sqrt d) ^ 3) := by
  intro Z
  -- Base fact: Z ∅ = 1!
  have hZ_empty : Z ∅ = 1 := by
    dsimp [Z, complexGaussExp]
    exact gaussExp_const_one k
  -- Helper: strong induction on U.card!
  suffices hstrong : ∀ m : ℕ, ∀ U : Finset (Fin k), U.card = m →
      Z U ≠ 0 ∧
      (∀ u₀ ∈ U, ‖Z U / Z (U.erase u₀) - 1‖ ≤ (4 * C4_cluster * Real.exp 1) * (Real.sqrt d) ^ 3) by
    intro U; exact hstrong U.card U rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hUcard
    cases m with
    | zero =>
      have hUe : U = ∅ := Finset.card_eq_zero.mp hUcard
      subst hUe
      exact ⟨by rw [hZ_empty]; exact one_ne_zero, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | succ m' =>
      -- Helper from outer IH: for any V with V.card ≤ m' and any W ⊆ V, ‖Z W‖ ≤ 2^(V.card - W.card) * ‖Z V‖!
      have hsub_ratio' : ∀ (V W : Finset (Fin k)), V.card ≤ m' → W ⊆ V →
          ‖Z W‖ ≤ (2 : ℝ) ^ (V.card - W.card) * ‖Z V‖ := by
        intro V W hVm hWV
        revert W hVm
        induction hVc : V.card generalizing V with
        | zero =>
          intro W hVm hWV
          have hVe : V = ∅ := Finset.card_eq_zero.mp hVc
          subst hVe; have hWe : W = ∅ := Finset.subset_empty.mp hWV; subst hWe; simp
        | succ n' ihn =>
          intro W hVm hWV
          by_cases hEq : W = V
          · subst hEq; rw [hVc, Nat.sub_self, pow_zero, one_mul]
          · obtain ⟨v, hvV, hvW⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hWV, hEq⟩)
            have hWsub : W ⊆ V.erase v := Finset.subset_erase.mpr ⟨hWV, hvW⟩
            have hcard_er : (V.erase v).card = n' := by rw [Finset.card_erase_of_mem hvV, hVc]; omega
            have h1 := ihn (V.erase v) hcard_er W (by omega) hWsub
            have ⟨_, hZV_rat⟩ := ih V.card (by omega) V rfl
            have ⟨hZer_ne, _⟩ := ih (V.erase v).card (by omega) (V.erase v) rfl
            have hrat := (hZV_rat v hvV).trans hsmall_root
            have hge_half : (1 / 2 : ℝ) ≤ ‖Z V / Z (V.erase v)‖ := by
              have htri := norm_sub_norm_le (1 : ℂ) (Z V / Z (V.erase v))
              rw [norm_one, norm_sub_rev] at htri; linarith
            rw [norm_div] at hge_half
            have h2 : ‖Z (V.erase v)‖ ≤ 2 * ‖Z V‖ := by
              rw [le_div_iff₀ (norm_pos_iff.mpr hZer_ne)] at hge_half; linarith
            have hcard_W : W.card ≤ n' := by rw [← hcard_er]; exact Finset.card_le_card hWsub
            have hexp_eq : n' + 1 - W.card = (n' - W.card) + 1 := by omega
            rw [hexp_eq, pow_succ]
            calc ‖Z W‖ ≤ (2 : ℝ) ^ (n' - W.card) * ‖Z (V.erase v)‖ := h1
              _ ≤ (2 : ℝ) ^ (n' - W.card) * (2 * ‖Z V‖) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = (2 : ℝ) ^ (n' - W.card) * 2 * ‖Z V‖ := by ring
      -- Core claim: for EVERY u₀ ∈ U, ‖Z U / Z (U.erase u₀) - 1‖ ≤ (4 * C4_cluster * exp 1) * (√d)^3!
      have hratio_u0 : ∀ u₀ ∈ U,
          ‖Z U / Z (U.erase u₀) - 1‖ ≤ (4 * C4_cluster * Real.exp 1) * (Real.sqrt d) ^ 3 := by
        intro u₀ hu₀
        have ⟨hZer_ne, _⟩ := ih (U.erase u₀).card (by rw [Finset.card_erase_of_mem hu₀, hUcard]; omega)
          (U.erase u₀) rfl
        -- Inner BBF induction on r = (U \ C).card!
        have hBBF : ∀ (r : ℕ) (C : Finset (Fin k)), (U \ C).card = r →
            u₀ ∈ C → C ⊆ U →
            ∀ (deg : Fin k → ℕ), (∑ a ∈ C, deg a = 2 * C.card - 2) →
            ∀ (w : Fin k → ℝ), (∀ x ∈ C, 0 ≤ w x ∧ w x ≤ 1) →
            ∀ (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig),
              cMatOpNorm Sig ≤ d →
              (∀ x ∉ C, ∀ y ∉ C, Sig x y = A x y) →
              (∀ a ∈ C, ∀ b ∉ C, ‖Sig a b‖ ≤ w a * ‖A a b‖) →
              ‖complexGaussExp Sig hSig (fun x =>
                  (∏ a ∈ C, iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) (x a)) *
                  (∏ b ∈ U \ C, (1 + gFunc (μ b + x b))))‖ ≤
                (4 * C4_cluster) ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                  (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) *
                  Real.exp (∑ x ∈ C, w x * ((deg x : ℝ) + 1)) * ‖Z (U.erase u₀)‖ := by
          intro r
          induction r with
          | zero =>
            intro C hr hu₀C hCU deg hdeg_sum w hw Sig hSig hSig_op _ _
            have hdiff_empty : U \ C = ∅ := Finset.card_eq_zero.mp hr
            simp only [hdiff_empty, Finset.prod_empty, mul_one]
            have hC_eq_U : C = U := Finset.Subset.antisymm hCU (Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty)
            have hclust := complexGaussExp_cluster_deriv_norm_le Sig hSig C ⟨u₀, hu₀C⟩ hd_pos (by linarith) hSig_op
              μ hμ deg hdeg_sum
            -- Relate 1 = ‖Z ∅‖ ≤ 2^(U.card - 1) * ‖Z (U.erase u₀)‖!
            have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (C.card - 1) * ‖Z (U.erase u₀)‖ := by
              have h := hsub_ratio' (U.erase u₀) ∅ (by rw [Finset.card_erase_of_mem hu₀, hUcard]; omega)
                (Finset.empty_subset _)
              have hcard_er : (U.erase u₀).card = C.card - 1 := by rw [Finset.card_erase_of_mem hu₀, hC_eq_U]
              rw [hZ_empty, norm_one, Finset.card_empty, tsub_zero, hcard_er] at h
              exact h
            have h2C : (2 : ℝ) ^ (C.card - 1) ≤ (4 : ℝ) ^ C.card := by
              calc (2 : ℝ) ^ (C.card - 1) ≤ (2 : ℝ) ^ C.card := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
                _ ≤ (4 : ℝ) ^ C.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
            have hS_nn : 0 ≤ ∑ x ∈ C, w x * ((deg x : ℝ) + 1) :=
              Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx).1 (by positivity)
            have hexp1 : (1 : ℝ) ≤ Real.exp (∑ x ∈ C, w x * ((deg x : ℝ) + 1)) := Real.one_le_exp hS_nn
            have hC4p := C4_cluster_pos
            calc ‖complexGaussExp Sig hSig (fun x => ∏ a ∈ C, iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) (x a))‖
                ≤ (C4_cluster ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                    ∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) * 1 := by rw [mul_one]; exact hclust
              _ ≤ (C4_cluster ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                    ∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) *
                    ((2 : ℝ) ^ (C.card - 1) * ‖Z (U.erase u₀)‖) :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
              _ ≤ (C4_cluster ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                    ∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) *
                    ((4 : ℝ) ^ C.card * Real.exp (∑ x ∈ C, w x * ((deg x : ℝ) + 1)) * ‖Z (U.erase u₀)‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have h1 : (2 : ℝ) ^ (C.card - 1) ≤ (4 : ℝ) ^ C.card * Real.exp (∑ x ∈ C, w x * ((deg x : ℝ) + 1)) := by
                    calc (2 : ℝ) ^ (C.card - 1) ≤ (4 : ℝ) ^ C.card * 1 := by rw [mul_one]; exact h2C
                      _ ≤ (4 : ℝ) ^ C.card * Real.exp (∑ x ∈ C, w x * ((deg x : ℝ) + 1)) :=
                          mul_le_mul_of_nonneg_left hexp1 (by positivity)
                  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ = (4 * C4_cluster) ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                    (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) *
                    Real.exp (∑ x ∈ C, w x * ((deg x : ℝ) + 1)) * ‖Z (U.erase u₀)‖ := by rw [mul_pow]; ring
          | succ r' ihr =>
            intro C hr hu₀C hCU deg hdeg_sum w hw Sig hSig hSig_op hSig_out hSig_cut
            -- Define piecewise entire functions h_u on Fin k: g_u^{(deg u)} for u ∈ C, 1 + g_u for u ∉ C!
            let h_u : Fin k → ℂ → ℂ := fun u x =>
              if u ∈ C then iteratedDeriv (deg u) (fun z => gFunc (μ u + z)) x else 1 + gFunc (μ u + x)
            have hprod_eq : (fun x : Fin k → ℂ =>
                (∏ a ∈ C, iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) (x a)) *
                (∏ b ∈ U \ C, (1 + gFunc (μ b + x b)))) = fun x => ∏ u ∈ U, h_u u (x u) := funext fun x => by
              have hdisj : Disjoint C (U \ C) := disjoint_sdiff_self_right
              have hunion : C ∪ (U \ C) = U := Finset.union_sdiff_of_subset hCU
              have hsplit_U : ∏ u ∈ U, h_u u (x u) = (∏ a ∈ C, h_u a (x a)) * (∏ b ∈ U \ C, h_u b (x b)) := by
                conv_lhs => rw [← hunion]
                exact Finset.prod_union hdisj
              rw [hsplit_U]
              congr 1
              · refine Finset.prod_congr rfl fun a ha => by simp [h_u, ha]
              · refine Finset.prod_congr rfl fun b hb => by simp [h_u, (Finset.mem_sdiff.mp hb).2]
            have hbase_diff : ∀ u : Fin k, Differentiable ℂ (fun z : ℂ => gFunc (μ u + z)) := fun u z =>
              (differentiable_gFunc (μ u + z)).comp z ((differentiableAt_const (μ u)).add differentiableAt_id)
            have hiter_diff : ∀ (u : Fin k) (n : ℕ), Differentiable ℂ (iteratedDeriv n (fun z : ℂ => gFunc (μ u + z))) := by
              intro u n; induction n with
              | zero => simpa only [iteratedDeriv_zero] using hbase_diff u
              | succ n ih =>
                rw [iteratedDeriv_succ]
                exact differentiableOn_univ.mp (ih.differentiableOn.deriv isOpen_univ)
            have hhu_diff : ∀ u : Fin k, Differentiable ℂ (h_u u) := fun u => by
              dsimp [h_u]; split_ifs
              · exact hiter_diff u (deg u)
              · exact (differentiable_const (1 : ℂ)).add (hbase_diff u)
            have hhu_anal : ∀ u : Fin k, AnalyticOnNhd ℂ (h_u u) Set.univ := fun u =>
              (hhu_diff u).differentiableOn.analyticOnNhd isOpen_univ
            let K_u : Fin k → ℝ := fun u =>
              if u ∈ C then (32 : ℝ) ^ (deg u + 1) * Real.sqrt ((deg u).factorial : ℝ) * 8 else 300
            have hKu_nn : ∀ u, 0 ≤ K_u u := fun u => by dsimp [K_u]; split_ifs <;> positivity
            have hhu_bd : ∀ u x, ‖h_u u x‖ ≤ K_u u * Real.exp (3 * ‖x‖ ^ 2) := fun u x => by
              dsimp [h_u, K_u]; split_ifs
              · exact (ga_deriv_subgaussian hd_pos (by linarith) (hμ u) (deg u)).1 x
              · exact (ga_deriv_subgaussian hd_pos (by linarith) (hμ u) 0).2 x
            -- Apply complexGaussExp_interp_ibp across cut C | Cᶜ!
            have hIBP := complexGaussExp_interp_ibp Sig hSig C U hd_pos (c_f := 3) (by norm_num) (by linarith) hSig_op
              h_u hhu_diff K_u hKu_nn hhu_bd
            -- Also factor blockPinch term via complexGaussExp_blockPinch_factor_subset!
            have hfac := complexGaussExp_blockPinch_factor_subset Sig hSig C U hd_pos.le (c_f := 3) (by norm_num)
              (by linarith) hSig_op h_u hhu_anal K_u hKu_nn hhu_bd
            have hUC : U ∩ C = C := Finset.inter_eq_right.mpr hCU
            rw [hUC] at hfac hIBP
            -- Simplify the two factors of hfac:
            have hfac1 : complexGaussExp Sig hSig (fun x => ∏ a ∈ C, h_u a (x a)) =
                complexGaussExp Sig hSig (fun x => ∏ a ∈ C, iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) (x a)) := by
              congr 1; funext x; refine Finset.prod_congr rfl fun a ha => by simp [h_u, ha]
            have hfac2 : complexGaussExp Sig hSig (fun x => ∏ b ∈ U \ C, h_u b (x b)) = Z (U \ C) := by
              have hrew : (fun x : Fin k → ℂ => ∏ b ∈ U \ C, h_u b (x b)) =
                  fun x => ∏ b ∈ U \ C, (1 + gFunc (μ b + x b)) := funext fun x =>
                Finset.prod_congr rfl fun b hb => by simp [h_u, (Finset.mem_sdiff.mp hb).2]
              rw [hrew]
              exact complexGaussExp_sub_eq_of_eqOn Sig A hSig hA (U \ C)
                (fun a ha b hb => hSig_out a (Finset.mem_sdiff.mp ha).2 b (Finset.mem_sdiff.mp hb).2)
                hd_pos.le (c_f := 3) (by norm_num) (by linarith) hSig_op hA_op
                (fun b x => 1 + gFunc (μ b + x))
                (fun b => ((differentiable_const (1 : ℂ)).add (hbase_diff b)).differentiableOn.analyticOnNhd isOpen_univ)
                (fun _ => 300) (fun _ => by norm_num)
                (fun b x => (ga_deriv_subgaussian hd_pos (by linarith) (hμ b) 0).2 x)
            -- Rewrite target = blockPinch term + integral term!
            have hsplit : complexGaussExp Sig hSig (fun x => ∏ u ∈ U, h_u u (x u)) =
                complexGaussExp Sig hSig (fun x => ∏ a ∈ C, iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) (x a)) *
                  Z (U \ C) +
                ∫ s in (0 : ℝ)..1, ∑ a ∈ C, ∑ b ∈ U \ C, Sig a b *
                  complexGaussExp (interpCov C s Sig) (interpCov_symm C s hSig)
                    (fun x => deriv (h_u a) (x a) * deriv (h_u b) (x b) * ∏ u ∈ (U.erase a).erase b, h_u u (x u)) := by
              rw [← hfac1, ← hfac2, ← hfac]
              exact eq_add_of_sub_eq' hIBP
            rw [hprod_eq, hsplit]
            refine (norm_add_le _ _).trans ?_
            set S_val : ℝ := ∑ x ∈ C, w x * ((deg x : ℝ) + 1)
            have hS_nn : 0 ≤ S_val := Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx).1 (by positivity)
            set Φ_val : ℝ := (4 * C4_cluster) ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
              (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) * Real.exp S_val * ‖Z (U.erase u₀)‖
            -- Bound Term 1 ≤ (1/2) * Φ_val!
            have hT1 : ‖complexGaussExp Sig hSig (fun x => ∏ a ∈ C, iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) (x a)) *
                Z (U \ C)‖ ≤ (1 / 2 : ℝ) * Φ_val := by
              rw [norm_mul]
              have hcl := complexGaussExp_cluster_deriv_norm_le Sig hSig C ⟨u₀, hu₀C⟩ hd_pos (by linarith) hSig_op
                μ hμ deg hdeg_sum
              have hUC_sub : U \ C ⊆ U.erase u₀ := by
                intro x hx; rw [Finset.mem_erase]
                exact ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hu₀C), (Finset.mem_sdiff.mp hx).1⟩
              have hZ_bd := hsub_ratio' (U.erase u₀) (U \ C)
                (by rw [Finset.card_erase_of_mem hu₀, hUcard]; omega) hUC_sub
              have hcard_diff : (U.erase u₀).card - (U \ C).card = C.card - 1 := by
                have h1 : (U \ C).card + C.card = U.card := Finset.card_sdiff_add_card_eq_card hCU
                rw [Finset.card_erase_of_mem hu₀]
                have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos ⟨u₀, hu₀C⟩
                have hle : C.card ≤ U.card := Finset.card_le_card hCU
                omega
              rw [hcard_diff] at hZ_bd
              have h2C : (2 : ℝ) ^ (C.card - 1) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ C.card := by
                have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos ⟨u₀, hu₀C⟩
                have h1 : (2 : ℝ) ^ (C.card - 1) * 2 = (2 : ℝ) ^ C.card := by
                  rw [← pow_succ]; congr 1; omega
                have h2 : (2 : ℝ) ^ C.card ≤ (4 : ℝ) ^ C.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
                linarith
              have hexp1 : (1 : ℝ) ≤ Real.exp S_val := Real.one_le_exp hS_nn
              have hC4p := C4_cluster_pos
              calc _ ≤ (C4_cluster ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                      ∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) *
                      ((2 : ℝ) ^ (C.card - 1) * ‖Z (U.erase u₀)‖) :=
                    mul_le_mul hcl hZ_bd (norm_nonneg _) (by positivity)
                _ ≤ (C4_cluster ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                      ∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) *
                      (((1 / 2 : ℝ) * (4 : ℝ) ^ C.card * Real.exp S_val) * ‖Z (U.erase u₀)‖) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
                    calc (2 : ℝ) ^ (C.card - 1) ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ C.card) * 1 := by rw [mul_one]; exact h2C
                      _ ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ C.card) * Real.exp S_val :=
                          mul_le_mul_of_nonneg_left hexp1 (by positivity)
                _ = (1 / 2 : ℝ) * Φ_val := by dsimp [Φ_val]; rw [mul_pow]; ring
            -- Bound Term 2 ≤ (1/2) * Φ_val via inner IH + ∫₀¹ S_val * exp(s * S_val) ds ≤ exp(S_val)!
            let K_step : ℝ := (4 * C4_cluster * Real.exp 3 * R_inf * Real.sqrt d) *
              ((4 * C4_cluster) ^ C.card * (Real.sqrt d) ^ (C.card + 2) *
                (∏ a ∈ C, Real.sqrt ((deg a).factorial : ℝ)) * ‖Z (U.erase u₀)‖)
            have hT2_pt : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
                ‖∑ a ∈ C, ∑ b ∈ U \ C, Sig a b *
                  complexGaussExp (interpCov C s Sig) (interpCov_symm C s hSig)
                    (fun x => deriv (h_u a) (x a) * deriv (h_u b) (x b) * ∏ u ∈ (U.erase a).erase b, h_u u (x u))‖ ≤
                K_step * (S_val * Real.exp (s * S_val)) := by
              intro s hs
              have hs0 : 0 ≤ s := hs.1.le
              have hs1 : s ≤ 1 := hs.2
              refine (norm_sum_le _ _).trans ?_
              have hterm_ab : ∀ a ∈ C, ∀ b ∈ U \ C,
                  ‖Sig a b * complexGaussExp (interpCov C s Sig) (interpCov_symm C s hSig)
                    (fun x => deriv (h_u a) (x a) * deriv (h_u b) (x b) * ∏ u ∈ (U.erase a).erase b, h_u u (x u))‖ ≤
                  (w a * ‖A a b‖) * ((4 * C4_cluster) ^ (C.card + 1) * (Real.sqrt d) ^ (C.card + 3) *
                    (Real.sqrt ((deg a + 1 : ℕ) : ℝ) * ∏ x ∈ C, Real.sqrt ((deg x).factorial : ℝ)) *
                    Real.exp (3 + s * S_val) * ‖Z (U.erase u₀)‖) := by
                intro a ha b hb
                have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
                have hbC : b ∉ C := (Finset.mem_sdiff.mp hb).2
                have hab : a ≠ b := fun h => hbC (h ▸ ha)
                let C' : Finset (Fin k) := insert b C
                let deg' : Fin k → ℕ := fun u => if u = b then 1 else if u = a then deg a + 1 else deg u
                let w' : Fin k → ℝ := fun u => if u = b then 1 else s * w u
                have hC'_card : C'.card = C.card + 1 := Finset.card_insert_of_notMem hbC
                have hC'_sub : C' ⊆ U := Finset.insert_subset_iff.mpr ⟨hbU, hCU⟩
                have hdiff_card : (U \ C').card = r' := by
                  have h1 : U \ C' = (U \ C).erase b := by
                    ext u; simp [C', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
                  rw [h1, Finset.card_erase_of_mem hb, hr]; omega
                have hdeg'_sum : ∑ u ∈ C', deg' u = 2 * C'.card - 2 := by
                  rw [Finset.sum_insert hbC, hC'_card]
                  have hb_val : deg' b = 1 := by simp [deg']
                  have hC_sum : ∑ u ∈ C, deg' u = (∑ u ∈ C, deg u) + 1 := by
                    have hrew : ∀ u ∈ C, deg' u = deg u + if u = a then 1 else 0 := fun u hu => by
                      have hub : u ≠ b := fun h => hbC (h ▸ hu)
                      dsimp [deg']; simp [hub]; split_ifs with hua <;> [subst hua; skip] <;> omega
                    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq']
                    simp only [ha, ↓reduceIte]
                  rw [hb_val, hC_sum, hdeg_sum]
                  have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos ⟨u₀, hu₀C⟩
                  omega
                have hw'_bd : ∀ x ∈ C', 0 ≤ w' x ∧ w' x ≤ 1 := fun x hx => by
                  dsimp [w']; split_ifs with hxb
                  · exact ⟨zero_le_one, le_rfl⟩
                  · have hxC : x ∈ C := (Finset.mem_insert.mp hx).resolve_left hxb
                    exact ⟨mul_nonneg hs0 (hw x hxC).1, by nlinarith [(hw x hxC).1, (hw x hxC).2]⟩
                have hSig'_op : cMatOpNorm (interpCov C s Sig) ≤ d :=
                  (cMatOpNorm_interpCov_le C hs0 hs1 Sig).trans hSig_op
                have hSig'_out : ∀ x ∉ C', ∀ y ∉ C', interpCov C s Sig x y = A x y := fun x hx y hy => by
                  have hxC : x ∉ C := fun h => hx (Finset.mem_insert_of_mem h)
                  have hyC : y ∉ C := fun h => hy (Finset.mem_insert_of_mem h)
                  simp only [interpCov, blockPinch, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
                    smul_eq_mul, hxC, hyC, iff_self, ↓reduceIte]
                  have : (s : ℂ) * Sig x y + ((1 - s : ℝ) : ℂ) * Sig x y = Sig x y := by push_cast; ring
                  rw [this, hSig_out x hxC y hyC]
                have hSig'_cut : ∀ x ∈ C', ∀ y ∉ C', ‖interpCov C s Sig x y‖ ≤ w' x * ‖A x y‖ := fun x hx y hy => by
                  have hyC : y ∉ C := fun h => hy (Finset.mem_insert_of_mem h)
                  dsimp [w']; split_ifs with hxb
                  · subst hxb
                    simp only [interpCov, blockPinch, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
                      smul_eq_mul, hbC, hyC, iff_self, ↓reduceIte, one_mul]
                    have : (s : ℂ) * Sig x y + ((1 - s : ℝ) : ℂ) * Sig x y = Sig x y := by push_cast; ring
                    rw [this, hSig_out x hbC y hyC]
                  · have hxC : x ∈ C := (Finset.mem_insert.mp hx).resolve_left hxb
                    simp only [interpCov, blockPinch, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
                      smul_eq_mul, hxC, hyC, iff_false, not_true_eq_false, ↓reduceIte, mul_zero, add_zero,
                      norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
                    calc s * ‖Sig x y‖ ≤ s * (w x * ‖A x y‖) := mul_le_mul_of_nonneg_left (hSig_cut x hxC y hyC) hs0
                      _ = s * w x * ‖A x y‖ := by ring
                -- Match integrand with C', deg'!
                have hint_match : (fun x : Fin k → ℂ =>
                    deriv (h_u a) (x a) * deriv (h_u b) (x b) * ∏ u ∈ (U.erase a).erase b, h_u u (x u)) =
                  fun x => (∏ u ∈ C', iteratedDeriv (deg' u) (fun z => gFunc (μ u + z)) (x u)) *
                    (∏ u ∈ U \ C', (1 + gFunc (μ u + x u))) := by
                  funext x
                  have hda : deriv (h_u a) (x a) = iteratedDeriv (deg a + 1) (fun z => gFunc (μ a + z)) (x a) := by
                    have heq : h_u a = iteratedDeriv (deg a) (fun z => gFunc (μ a + z)) := funext fun z => by simp [h_u, ha]
                    rw [heq, iteratedDeriv_succ]
                  have hdb : deriv (h_u b) (x b) = iteratedDeriv 1 (fun z => gFunc (μ b + z)) (x b) := by
                    have heq : h_u b = fun z => 1 + gFunc (μ b + z) := funext fun z => by simp [h_u, hbC]
                    rw [heq, iteratedDeriv_one]
                    have hd1 := ((hasDerivAt_const (x b) (1 : ℂ)).add (hbase_diff b (x b)).hasDerivAt).deriv
                    rw [zero_add] at hd1; exact hd1
                  have hdisj : Disjoint (C.erase a) (U \ C') := by
                    rw [Finset.disjoint_left]; intro u hu1 hu2
                    exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_insert_of_mem (Finset.mem_erase.mp hu1).2)
                  have hunion : (C.erase a) ∪ (U \ C') = (U.erase a).erase b := by
                    ext u; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, C', Finset.mem_insert]
                    constructor
                    · rintro (⟨hua, huC⟩ | ⟨huU, hnot⟩)
                      · exact ⟨fun h => hbC (h ▸ huC), hua, hCU huC⟩
                      · push Not at hnot; exact ⟨hnot.1, fun h => hnot.2 (h ▸ ha), huU⟩
                    · rintro ⟨hub, hua, huU⟩
                      by_cases huC : u ∈ C
                      · exact Or.inl ⟨hua, huC⟩
                      · exact Or.inr ⟨huU, fun h => h.elim hub huC⟩
                  rw [← hunion, Finset.prod_union hdisj, Finset.prod_insert hbC, ← Finset.mul_prod_erase C _ ha]
                  have hb_eq : iteratedDeriv (deg' b) (fun z => gFunc (μ b + z)) (x b) = deriv (h_u b) (x b) := by
                    simp [deg', hdb]
                  have ha_eq : iteratedDeriv (deg' a) (fun z => gFunc (μ a + z)) (x a) = deriv (h_u a) (x a) := by
                    simp [deg', hab, hda]
                  have hCa_eq : ∏ u ∈ C.erase a, h_u u (x u) =
                      ∏ u ∈ C.erase a, iteratedDeriv (deg' u) (fun z => gFunc (μ u + z)) (x u) :=
                    Finset.prod_congr rfl fun u hu => by
                      have hua : u ≠ a := (Finset.mem_erase.mp hu).1
                      have huC : u ∈ C := (Finset.mem_erase.mp hu).2
                      have hub : u ≠ b := fun h => hbC (h ▸ huC)
                      simp [h_u, deg', huC, hua, hub]
                  have hUC'_eq : ∏ u ∈ U \ C', h_u u (x u) = ∏ u ∈ U \ C', (1 + gFunc (μ u + x u)) :=
                    Finset.prod_congr rfl fun u hu => by
                      have huC : u ∉ C := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem h)
                      simp [h_u, huC]
                  rw [hb_eq, ha_eq, hCa_eq, hUC'_eq]; ring
                rw [hint_match, norm_mul]
                have hIH := ihr C' hdiff_card (Finset.mem_insert_of_mem hu₀C) hC'_sub deg' hdeg'_sum w' hw'_bd
                  (interpCov C s Sig) (interpCov_symm C s hSig) hSig'_op hSig'_out hSig'_cut
                -- Simplify ∏_{u ∈ C'} √((deg' u)!) = √(deg a + 1) * ∏_{u ∈ C} √((deg u)!)!
                have hfac_prod : (∏ u ∈ C', Real.sqrt ((deg' u).factorial : ℝ)) =
                    Real.sqrt ((deg a + 1 : ℕ) : ℝ) * ∏ u ∈ C, Real.sqrt ((deg u).factorial : ℝ) := by
                  rw [Finset.prod_insert hbC, ← Finset.mul_prod_erase C _ ha, ← Finset.mul_prod_erase C _ ha]
                  have hb1 : Real.sqrt ((deg' b).factorial : ℝ) = 1 := by simp [deg']
                  have ha1 : Real.sqrt ((deg' a).factorial : ℝ) =
                      Real.sqrt ((deg a + 1 : ℕ) : ℝ) * Real.sqrt ((deg a).factorial : ℝ) := by
                    simp only [deg', hab, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul,
                      Real.sqrt_mul (Nat.cast_nonneg _)]
                  have hrest : ∏ u ∈ C.erase a, Real.sqrt ((deg' u).factorial : ℝ) =
                      ∏ u ∈ C.erase a, Real.sqrt ((deg u).factorial : ℝ) :=
                    Finset.prod_congr rfl fun u hu => by
                      have hua : u ≠ a := (Finset.mem_erase.mp hu).1
                      have hub : u ≠ b := fun h => hbC (h ▸ (Finset.mem_erase.mp hu).2)
                      simp [deg', hua, hub]
                  rw [hb1, one_mul, ha1, hrest]; ring
                -- Bound S(C', deg', w') ≤ 3 + s * S_val!
                have hS'_le : ∑ u ∈ C', w' u * ((deg' u : ℝ) + 1) ≤ 3 + s * S_val := by
                  rw [Finset.sum_insert hbC]
                  have hb_term : w' b * ((deg' b : ℝ) + 1) = 2 := by simp [w', deg']; norm_num
                  have hC_terms : ∑ u ∈ C, w' u * ((deg' u : ℝ) + 1) = s * S_val + s * w a := by
                    have hrew : ∀ u ∈ C, w' u * ((deg' u : ℝ) + 1) =
                        s * (w u * ((deg u : ℝ) + 1)) + if u = a then s * w a else 0 := fun u hu => by
                      have hub : u ≠ b := fun h => hbC (h ▸ hu)
                      dsimp [w', deg']; simp only [hub, ↓reduceIte]
                      split_ifs with hua
                      · subst hua; push_cast; ring
                      · ring
                    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
                      Finset.sum_ite_eq']
                    simp only [ha, ↓reduceIte]; rfl
                  rw [hb_term, hC_terms]
                  have hswa : s * w a ≤ 1 := by nlinarith [(hw a ha).1, (hw a ha).2]
                  linarith
                have hIH' : ‖complexGaussExp (interpCov C s Sig) (interpCov_symm C s hSig)
                    (fun x => (∏ u ∈ C', iteratedDeriv (deg' u) (fun z => gFunc (μ u + z)) (x u)) *
                      (∏ u ∈ U \ C', (1 + gFunc (μ u + x u))))‖ ≤
                    (4 * C4_cluster) ^ (C.card + 1) * (Real.sqrt d) ^ (C.card + 3) *
                      (Real.sqrt ((deg a + 1 : ℕ) : ℝ) * ∏ x ∈ C, Real.sqrt ((deg x).factorial : ℝ)) *
                      Real.exp (3 + s * S_val) * ‖Z (U.erase u₀)‖ := by
                  rw [hC'_card, hfac_prod] at hIH
                  have hC4p := C4_cluster_pos
                  refine hIH.trans ?_
                  gcongr
                exact mul_le_mul (hSig_cut a ha b hbC) hIH' (norm_nonneg _) (mul_nonneg (hw a ha).1 (norm_nonneg _))
              calc ∑ a ∈ C, ‖∑ b ∈ U \ C, _‖
                  ≤ ∑ a ∈ C, ∑ b ∈ U \ C, ‖Sig a b * _‖ := Finset.sum_le_sum fun a _ => norm_sum_le _ _
                _ ≤ ∑ a ∈ C, ∑ b ∈ U \ C, (w a * ‖A a b‖) *
                      ((4 * C4_cluster) ^ (C.card + 1) * (Real.sqrt d) ^ (C.card + 3) *
                        (Real.sqrt ((deg a + 1 : ℕ) : ℝ) * ∏ x ∈ C, Real.sqrt ((deg x).factorial : ℝ)) *
                        Real.exp (3 + s * S_val) * ‖Z (U.erase u₀)‖) :=
                    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm_ab a ha b hb
                _ = ∑ a ∈ C, (w a * (∑ b ∈ U \ C, ‖A a b‖)) *
                      ((4 * C4_cluster) ^ (C.card + 1) * (Real.sqrt d) ^ (C.card + 3) *
                        (Real.sqrt ((deg a + 1 : ℕ) : ℝ) * ∏ x ∈ C, Real.sqrt ((deg x).factorial : ℝ)) *
                        Real.exp (3 + s * S_val) * ‖Z (U.erase u₀)‖) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
                _ ≤ ∑ a ∈ C, (w a * R_inf) *
                      ((4 * C4_cluster) ^ (C.card + 1) * (Real.sqrt d) ^ (C.card + 3) *
                        (((deg a : ℝ) + 1) * ∏ x ∈ C, Real.sqrt ((deg x).factorial : ℝ)) *
                        Real.exp (3 + s * S_val) * ‖Z (U.erase u₀)‖) := by
                    refine Finset.sum_le_sum fun a ha => ?_
                    have hrow_a : ∑ b ∈ U \ C, ‖A a b‖ ≤ R_inf :=
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans (hA_row a)
                    have hsq_le : Real.sqrt ((deg a + 1 : ℕ) : ℝ) ≤ (deg a : ℝ) + 1 := by
                      rw [Real.sqrt_le_left (by positivity)]; push_cast; nlinarith
                    have hwa_nn : 0 ≤ w a := (hw a ha).1
                    have hC4p := C4_cluster_pos
                    gcongr
                _ = K_step * (S_val * Real.exp (s * S_val)) := by
                    rw [Real.exp_add]
                    have hR : K_step * (S_val * Real.exp (s * S_val)) =
                        ∑ a ∈ C, K_step * (w a * ((deg a : ℝ) + 1) * Real.exp (s * S_val)) := by
                      dsimp only [S_val]
                      rw [Finset.sum_mul, Finset.mul_sum]
                    rw [hR]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    dsimp [K_step]
                    rw [pow_succ, pow_succ]; ring
            have hT2 : ‖∫ s in (0 : ℝ)..1, ∑ a ∈ C, ∑ b ∈ U \ C, Sig a b *
                  complexGaussExp (interpCov C s Sig) (interpCov_symm C s hSig)
                    (fun x => deriv (h_u a) (x a) * deriv (h_u b) (x b) * ∏ u ∈ (U.erase a).erase b, h_u u (x u))‖ ≤
                (1 / 2 : ℝ) * Φ_val := by
              have hbound_int : IntervalIntegrable (fun s : ℝ => K_step * (S_val * Real.exp (s * S_val))) volume 0 1 :=
                (Continuous.mul continuous_const (Continuous.mul continuous_const
                  (Real.continuous_exp.comp (continuous_id.mul continuous_const)))).intervalIntegrable 0 1
              have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1) zero_le_one
                (Filter.Eventually.of_forall hT2_pt) hbound_int
              have hFTC_exp : ∫ s in (0 : ℝ)..1, S_val * Real.exp (s * S_val) = Real.exp S_val - 1 := by
                have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
                    HasDerivAt (fun t : ℝ => Real.exp (t * S_val)) (S_val * Real.exp (s * S_val)) s := fun s _ => by
                  have h1 : HasDerivAt (fun t : ℝ => t * S_val) S_val s := by
                    simpa using (hasDerivAt_id s).mul_const S_val
                  simpa [mul_comm] using h1.exp
                have hcont : Continuous (fun s : ℝ => S_val * Real.exp (s * S_val)) := by fun_prop
                rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
                simp
              rw [intervalIntegral.integral_const_mul, hFTC_exp] at hnorm_le
              have hKstep_nn : 0 ≤ K_step := by dsimp [K_step]; have := C4_cluster_pos; positivity
              calc _ ≤ K_step * (Real.exp S_val - 1) := hnorm_le
                _ ≤ K_step * Real.exp S_val := mul_le_mul_of_nonneg_left (by linarith) hKstep_nn
                _ = (4 * C4_cluster * Real.exp 3 * R_inf * Real.sqrt d) * Φ_val := by dsimp [K_step, Φ_val]; ring
                _ ≤ (1 / 2 : ℝ) * Φ_val := mul_le_mul_of_nonneg_right hsmall_tree (by dsimp [Φ_val]; have := C4_cluster_pos; positivity)
            linarith
        -- Specialize hBBF to C = {u₀}, deg = 0, w = 1, Sig = A!
        have hdiff_eq : Z U - Z (U.erase u₀) =
            complexGaussExp A hA (fun x =>
              (∏ a ∈ ({u₀} : Finset (Fin k)), iteratedDeriv 0 (fun z => gFunc (μ a + z)) (x a)) *
              (∏ b ∈ U \ {u₀}, (1 + gFunc (μ b + x b)))) := by
          have hsdiff : U \ {u₀} = U.erase u₀ := Finset.sdiff_singleton_eq_erase u₀ U
          rw [hsdiff]
          simp only [Finset.prod_singleton, iteratedDeriv_zero]
          have hsub_fun : (fun x : Fin k → ℂ => ∏ a ∈ U, (1 + gFunc (μ a + x a))) =
              fun x => (∏ b ∈ U.erase u₀, (1 + gFunc (μ b + x b))) +
                gFunc (μ u₀ + x u₀) * ∏ b ∈ U.erase u₀, (1 + gFunc (μ b + x b)) := funext fun x => by
            rw [← Finset.mul_prod_erase U _ hu₀]; ring
          -- Integrability for linearity of complexGaussExp!
          have hint_prod : ∀ (V : Finset (Fin k)) (f : Fin k → ℂ → ℂ) (M : Fin k → ℝ),
              (∀ u, 0 ≤ M u) → (∀ u, Continuous (f u)) →
              (∀ u w, ‖f u w‖ ≤ M u * Real.exp (3 * ‖w‖ ^ 2)) →
              Integrable (fun Z_r : Fin k → ℝ =>
                (∏ a ∈ V, f a ((exists_takagi_factor A hA).choose.mulVec (fun j => (Z_r j : ℂ)) a)) *
                (Real.exp (-(∑ j : Fin k, (Z_r j) ^ 2) / 2) : ℂ)) volume := by
            intro V f M hM hf_cont hf_bd
            let S := (exists_takagi_factor A hA).choose
            have ⟨_, hS_op⟩ := takagiFactor_spec A hA
            have hcont : Continuous (fun Z_r : Fin k → ℝ =>
                (∏ a ∈ V, f a (S.mulVec (fun j => (Z_r j : ℂ)) a)) *
                (Real.exp (-(∑ j : Fin k, (Z_r j) ^ 2) / 2) : ℂ)) := by
              have hprod_c : Continuous (fun Z_r : Fin k → ℝ => ∏ a ∈ V, f a (S.mulVec (fun j => (Z_r j : ℂ)) a)) := by
                induction V using Finset.induction_on with
                | empty => simp only [Finset.prod_empty]; exact continuous_const
                | insert a s ha ihs =>
                  simp_rw [Finset.prod_insert ha]
                  refine Continuous.mul ((hf_cont a).comp ?_) ihs
                  simp only [Matrix.mulVec, dotProduct]; fun_prop
              exact hprod_c.mul (by fun_prop)
            let g_d : (Fin k → ℝ) → ℝ := fun Z_r => (∏ a ∈ V, M a) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin k, (Z_r j) ^ 2)
            have hgd : Integrable g_d volume :=
              ((integrable_exp_neg_quad_add_lin (k := k) (c := 1 / 4) (L := 0) (by norm_num)).const_mul (∏ a ∈ V, M a)).congr
                (Filter.Eventually.of_forall fun _ => by simp [g_d])
            refine hgd.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun Z_r => ?_)
            rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hprod : ∏ a ∈ V, ‖f a (S.mulVec (fun j => (Z_r j : ℂ)) a)‖ ≤
                (∏ a ∈ V, M a) * Real.exp (3 * d * ∑ j : Fin k, (Z_r j) ^ 2) := by
              calc _ ≤ ∏ a ∈ V, (M a * Real.exp (3 * ‖S.mulVec (fun j => (Z_r j : ℂ)) a‖ ^ 2)) := by
                    gcongr with a _; exact hf_bd a _
                _ = (∏ a ∈ V, M a) * Real.exp (3 * ∑ a ∈ V, ‖S.mulVec (fun j => (Z_r j : ℂ)) a‖ ^ 2) := by
                    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
                _ ≤ (∏ a ∈ V, M a) * Real.exp (3 * (d * ∑ j : Fin k, (Z_r j) ^ 2)) := by
                    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
                      (Finset.prod_nonneg fun a _ => hM a)
                    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) fun _ _ _ => sq_nonneg _).trans
                      (cVecNormSq_mulVec_le S (fun j => (Z_r j : ℂ)))
                    have hZ : cVecNormSq (fun j : Fin k => (Z_r j : ℂ)) = ∑ j : Fin k, (Z_r j) ^ 2 := by simp [cVecNormSq]
                    rw [hZ, hS_op] at h1
                    exact h1.trans (mul_le_mul_of_nonneg_right hA_op (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                _ = _ := by ring_nf
            calc _ ≤ ((∏ a ∈ V, M a) * Real.exp (3 * d * ∑ j : Fin k, (Z_r j) ^ 2)) *
                  Real.exp (-(∑ j : Fin k, (Z_r j) ^ 2) / 2) := mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
              _ = (∏ a ∈ V, M a) * Real.exp ((3 * d - 1 / 2) * ∑ j : Fin k, (Z_r j) ^ 2) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
              _ ≤ g_d Z_r := by
                  dsimp [g_d]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun a _ => hM a)
                  nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (Z_r j)]
          have hbase_cont : ∀ a : Fin k, Continuous (fun z : ℂ => gFunc (μ a + z)) := fun a =>
            differentiable_gFunc.continuous.comp (continuous_const.add continuous_id)
          have hint1 := hint_prod (U.erase u₀) (fun a z => 1 + gFunc (μ a + z)) (fun _ => 300)
            (fun _ => by norm_num) (fun a => continuous_const.add (hbase_cont a))
            (fun a w => (ga_deriv_subgaussian hd_pos (by linarith) (hμ a) 0).2 w)
          have hint2 := hint_prod U (fun a z => if a = u₀ then gFunc (μ a + z) else 1 + gFunc (μ a + z))
            (fun _ => 300) (fun _ => by norm_num)
            (fun a => by split_ifs <;> [exact hbase_cont a; exact continuous_const.add (hbase_cont a)])
            (fun a w => by
              split_ifs
              · have h0 := (ga_deriv_subgaussian hd_pos (by linarith) (hμ a) 0).1 w
                simp only [iteratedDeriv_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
                  Real.sqrt_one, mul_one] at h0
                exact h0.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
              · exact (ga_deriv_subgaussian hd_pos (by linarith) (hμ a) 0).2 w)
          have hint2' : Integrable (fun Z_r : Fin k → ℝ =>
              (gFunc (μ u₀ + (exists_takagi_factor A hA).choose.mulVec (fun j => (Z_r j : ℂ)) u₀) *
                ∏ b ∈ U.erase u₀, (1 + gFunc (μ b + (exists_takagi_factor A hA).choose.mulVec (fun j => (Z_r j : ℂ)) b))) *
              (Real.exp (-(∑ j : Fin k, (Z_r j) ^ 2) / 2) : ℂ)) volume := by
            refine hint2.congr (Filter.Eventually.of_forall fun Z_r => ?_)
            dsimp only; congr 1; rw [← Finset.mul_prod_erase U _ hu₀]
            congr 1
            · simp
            · refine Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
          dsimp [Z, complexGaussExp, gaussExp]
          have hpt_fun : ∀ z : Fin k → ℝ,
              (∏ a ∈ U, (1 + gFunc (μ a + (exists_takagi_factor A hA).choose.mulVec (fun j => (z j : ℂ)) a))) =
              (∏ b ∈ U.erase u₀, (1 + gFunc (μ b + (exists_takagi_factor A hA).choose.mulVec (fun j => (z j : ℂ)) b))) +
              gFunc (μ u₀ + (exists_takagi_factor A hA).choose.mulVec (fun j => (z j : ℂ)) u₀) *
                ∏ b ∈ U.erase u₀, (1 + gFunc (μ b + (exists_takagi_factor A hA).choose.mulVec (fun j => (z j : ℂ)) b)) :=
            fun z => congr_fun hsub_fun _
          simp_rw [hpt_fun, add_mul]
          rw [MeasureTheory.integral_add hint1 hint2', mul_add]
          ring
        have hbd_root := hBBF (U \ {u₀}).card {u₀} rfl (Finset.mem_singleton_self u₀)
          (Finset.singleton_subset_iff.mpr hu₀) (fun _ => 0) (by simp) (fun _ => 1)
          (fun _ _ => ⟨zero_le_one, le_rfl⟩) A hA hA_op (fun _ _ _ _ => rfl) (fun _ _ _ _ => by simp)
        rw [← hdiff_eq] at hbd_root
        simp only [Finset.card_singleton, pow_one, Finset.prod_singleton, Nat.factorial_zero,
          Nat.cast_one, Real.sqrt_one, mul_one, Finset.sum_singleton, Nat.cast_zero, zero_add] at hbd_root
        have h12 : (1 : ℕ) + 2 = 3 := rfl
        rw [h12] at hbd_root
        have hdiv : Z U / Z (U.erase u₀) - 1 = (Z U - Z (U.erase u₀)) / Z (U.erase u₀) := by
          field_simp [hZer_ne]
        rw [hdiv, norm_div, div_le_iff₀ (norm_pos_iff.mpr hZer_ne)]
        linarith
      -- Deduce Z U ≠ 0 from hratio_u0 on any element u₀ ∈ U!
      have hU_nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hU_nonempty
      have ⟨hZer_ne, _⟩ := ih (U.erase u₀).card (by rw [Finset.card_erase_of_mem hu₀, hUcard]; omega)
        (U.erase u₀) rfl
      have hZU_ne : Z U ≠ 0 := by
        intro h0
        have h1 := (hratio_u0 u₀ hu₀).trans hsmall_root
        rw [h0, zero_div, zero_sub, norm_neg, norm_one] at h1
        linarith
      exact ⟨hZU_ne, hratio_u0⟩

/-! ### Part 3: Canonical Holomorphic Logarithm on Discs & Theorem 3.2(ii) -/

/-- For a polynomial (or any entire function) `f : ℂ → ℂ` with `f 0 = 1` that does not vanish on
    `Metric.closedBall 0 R` (`0 < R`), the radial line integral
    `L z := ∫ t in (0 : ℝ)..1, (deriv f (t * z) * z) / f (t * z)`
    is holomorphic on `Metric.ball 0 R`, continuous on `Metric.closedBall 0 R`, satisfies `L 0 = 0`,
    and `Complex.exp (L z) = f z` for all `z ∈ Metric.closedBall 0 R`.
    Moreover, if `M : ℂ → ℂ` is continuous along the ray `t ↦ M (t * z)` on `[0, 1]` with `M 0 = 0`
    and `Complex.exp (M (t * z)) = f (t * z)` for all `t ∈ [0, 1]`, then `L z = M z`! -/
lemma radial_log_spec (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 = 1)
    {R : ℝ} (hR : 0 < R) (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, f z ≠ 0) :
    let L : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, (deriv f ((t : ℂ) * z) * z) / f ((t : ℂ) * z)
    L 0 = 0 ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, Complex.exp (L z) = f z) ∧
    DifferentiableOn ℂ L (Metric.ball (0 : ℂ) R) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ M : ℝ → ℂ, ContinuousOn M (Set.Icc 0 1) → M 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (M t) = f ((t : ℂ) * z)) → L z = M 1) := by
  intro L
  have hL0 : L 0 = 0 := by simp [L]
  have hdf_cont : Continuous (deriv f) :=
    continuousOn_univ.mp (hf.differentiableOn.deriv isOpen_univ).continuousOn
  -- Helper: along any ray z ∈ closedBall 0 R, t ↦ ∫_0^t (f'(s z) z / f(s z)) ds has exp = f(t z) and is continuous on [0, 1]!
  have hray_all : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        Complex.exp (∫ t in (0 : ℝ)..u, (deriv f ((t : ℂ) * z) * z) / f ((t : ℂ) * z)) = f ((u : ℂ) * z)) ∧
      ContinuousOn (fun u : ℝ => ∫ t in (0 : ℝ)..u, (deriv f ((t : ℂ) * z) * z) / f ((t : ℂ) * z)) (Set.Icc 0 1) := by
    intro z hz
    let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
    have hcl_mem : ∀ t : ℝ, cl t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcl_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, cl t = t := fun t ht => by
      dsimp [cl]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    let g_cl : ℝ → ℂ := fun t => (deriv f ((cl t : ℂ) * z) * z) / f ((cl t : ℂ) * z)
    have hg_cont : Continuous g_cl := by
      refine Continuous.div ?_ (hf.continuous.comp ((Complex.continuous_ofReal.comp hcl_cont).mul continuous_const)) ?_
      · exact (hdf_cont.comp ((Complex.continuous_ofReal.comp hcl_cont).mul continuous_const)).mul continuous_const
      · intro t; refine hne _ ?_
        have ht := hcl_mem t
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        nlinarith [norm_nonneg z, ht.1, ht.2]
    let I_cl : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, g_cl t
    have hIcl_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        I_cl u = ∫ t in (0 : ℝ)..u, (deriv f ((t : ℂ) * z) * z) / f ((t : ℂ) * z) := fun u hu => by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hu.1] at ht; exact ⟨ht.1, ht.2.trans hu.2⟩
      dsimp [g_cl]; rw [hcl_eq t ht']
    have hIcl_deriv : ∀ s : ℝ, HasDerivAt I_cl (g_cl s) s := fun s =>
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
        (hg_cont.stronglyMeasurableAtFilter volume (nhds s)) hg_cont.continuousAt
    have hIu_cont : ContinuousOn (fun u : ℝ => ∫ t in (0 : ℝ)..u, (deriv f ((t : ℂ) * z) * z) / f ((t : ℂ) * z)) (Set.Icc 0 1) :=
      ((continuous_iff_continuousAt.mpr fun s => (hIcl_deriv s).continuousAt).continuousOn).congr
        fun u hu => (hIcl_eq u hu).symm
    refine ⟨fun u hu => ?_, hIu_cont⟩
    rw [← hIcl_eq u hu]
    let G : ℝ → ℂ := fun s => f ((s : ℂ) * z) * Complex.exp (-I_cl s)
    have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt G 0 (Set.Icc 0 1) s := by
      intro s hs
      have hfz_d : HasDerivAt (fun s : ℝ => f ((s : ℂ) * z)) (deriv f ((s : ℂ) * z) * z) s := by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
        exact (hf ((s : ℂ) * z)).hasDerivAt.comp s hlin
      have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp (-I_cl s))
          (Complex.exp (-I_cl s) * -g_cl s) s := ((hIcl_deriv s).neg).cexp
      have hprod := (hfz_d.mul hexp_d).hasDerivWithinAt (s := Set.Icc 0 1)
      convert hprod using 1
      have hne_s : f ((s : ℂ) * z) ≠ 0 := by
        refine hne _ ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        nlinarith [norm_nonneg z, hs.1, hs.2]
      dsimp [g_cl]; rw [hcl_eq s hs]
      field_simp [hne_s]; ring
    have hGu_eq : G u = G 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun s hs => (hG_deriv s hs).hasFDerivWithinAt.differentiableWithinAt)
        (fun s hs => by
          have h1 := (hG_deriv s hs).hasFDerivWithinAt
          have h2 : fderivWithin ℝ G (Set.Icc 0 1) s = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℂ)) :=
            h1.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
          rw [h2]; simp)
        hu ⟨le_rfl, zero_le_one⟩
    have hG0 : G 0 = 1 := by simp [G, I_cl, hf0]
    rw [hG0] at hGu_eq
    dsimp [G] at hGu_eq
    calc Complex.exp (I_cl u) = (f ((u : ℂ) * z) * Complex.exp (-I_cl u)) * Complex.exp (I_cl u) := by rw [hGu_eq, one_mul]
      _ = f ((u : ℂ) * z) * (Complex.exp (-I_cl u) * Complex.exp (I_cl u)) := mul_assoc _ _ _
      _ = f ((u : ℂ) * z) := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hray : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (∫ t in (0 : ℝ)..u, (deriv f ((t : ℂ) * z) * z) / f ((t : ℂ) * z)) = f ((u : ℂ) * z) :=
    fun z hz => (hray_all z hz).1
  have hexp_L : ∀ z ∈ Metric.closedBall (0 : ℂ) R, Complex.exp (L z) = f z := fun z hz => by
    have h := hray z hz 1 ⟨zero_le_one, le_rfl⟩
    simpa [L] using h
  -- Uniqueness along ray [0, 1]!
  have huniq : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ M : ℝ → ℂ, ContinuousOn M (Set.Icc 0 1) → M 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (M t) = f ((t : ℂ) * z)) → L z = M 1 := by
    intro z hz M hM_cont hM0 hM_exp
    let I_u : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, (deriv f ((t : ℂ) * z) * z) / f ((t : ℂ) * z)
    have hIu_cont : ContinuousOn I_u (Set.Icc 0 1) := (hray_all z hz).2
    -- D(u) = (I_u u - M u) / (2πi) is continuous on [0, 1], takes values in ℤ (via Complex.exp_eq_exp_iff_exists_int), D(0) = 0!
    let D : ℝ → ℂ := fun u => I_u u - M u
    have hD_cont : ContinuousOn D (Set.Icc 0 1) := hIu_cont.sub hM_cont
    have hD_int : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, D u = n * (2 * Real.pi * Complex.I) := by
      intro u hu
      have h1 : Complex.exp (I_u u) = Complex.exp (M u) := (hray z hz u hu).trans (hM_exp u hu).symm
      rw [Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨n, hn⟩ := h1
      exact ⟨n, by dsimp [D]; linear_combination hn⟩
    -- Take imaginary part divided by 2π: continuous function [0, 1] → ℝ landing in ℤ!
    let φ : ℝ → ℝ := fun u => (D u).im / (2 * Real.pi)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      (Complex.continuous_im.comp_continuousOn hD_cont).div_const _
    have hφ_int : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, φ u = (n : ℝ) := by
      intro u hu
      obtain ⟨n, hn⟩ := hD_int u hu
      refine ⟨n, ?_⟩
      dsimp [φ]; rw [hn]; simp [Complex.mul_im, Real.pi_ne_zero]
    have hφ0 : φ 0 = 0 := by simp [φ, D, I_u, hM0]
    have hφ1 : φ 1 = 0 := by
      by_contra hne1
      have hconn := isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      have himg := hconn.image φ hφ_cont
      have h0mem : (0 : ℝ) ∈ φ '' Set.Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hφ0⟩
      have h1mem : φ 1 ∈ φ '' Set.Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have hhalf : (if 0 < φ 1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ φ '' Set.Icc 0 1 := by
        obtain ⟨n1, hn1⟩ := hφ_int 1 ⟨zero_le_one, le_rfl⟩
        split_ifs with hpos
        · have hn1_ge : (1 : ℝ) ≤ φ 1 := by
            rw [hn1]; exact_mod_cast (show (1 : ℤ) ≤ n1 by
              have : (0 : ℤ) < n1 := by exact_mod_cast (by linarith : (0 : ℝ) < (n1 : ℝ))
              omega)
          exact himg.isPreconnected.Icc_subset h0mem h1mem ⟨by norm_num, by linarith⟩
        · have hn1_le : φ 1 ≤ -1 := by
            rw [hn1]; exact_mod_cast (show n1 ≤ (-1 : ℤ) by
              have : n1 < (0 : ℤ) := by
                have hlt : φ 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne1
                exact_mod_cast (by linarith : (n1 : ℝ) < 0)
              omega)
          exact himg.isPreconnected.Icc_subset h1mem h0mem ⟨by linarith, by norm_num⟩
      obtain ⟨u, hu, hfu⟩ := hhalf
      obtain ⟨nu, hnu⟩ := hφ_int u hu
      rw [hnu] at hfu
      split_ifs at hfu
      · have h2 : (2 * nu : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (nu : ℝ)) = 1)
        omega
      · have h2 : (2 * nu : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (nu : ℝ)) = -1)
        omega
    obtain ⟨n1, hn1⟩ := hD_int 1 ⟨zero_le_one, le_rfl⟩
    have hn1_zero : n1 = 0 := by
      have h1 : (n1 : ℝ) = 0 := by
        have : φ 1 = (n1 : ℝ) := by
          dsimp [φ]; rw [hn1]; simp [Complex.mul_im, Real.pi_ne_zero]
        linarith
      exact_mod_cast h1
    have hD1 : D 1 = 0 := by rw [hn1, hn1_zero]; simp
    exact sub_eq_zero.mp hD1
  -- Differentiability of L on Metric.ball 0 R: locally near z₀, L z = L z₀ + Complex.log (f z / f z₀)!
  have hL_diff : DifferentiableOn ℂ L (Metric.ball (0 : ℂ) R) := by
    intro z₀ hz₀
    have hz₀_cl : z₀ ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz₀
    have hf_ne0 : f z₀ ≠ 0 := hne z₀ hz₀_cl
    -- Pick δ > 0 so ball z₀ δ ⊆ ball 0 R and ‖f z / f z₀ - 1‖ < 1/2 on ball z₀ δ!
    have hcont_rat : ContinuousAt (fun z => f z / f z₀) z₀ := (hf.continuous.continuousAt).div_const _
    have hmem_nhds : {z : ℂ | ‖f z / f z₀ - 1‖ < 1 / 2} ∈ nhds z₀ := by
      have h1 : (fun z => f z / f z₀) ⁻¹' Metric.ball (1 : ℂ) (1 / 2) ∈ nhds z₀ :=
        hcont_rat.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [div_self hf_ne0]))
      exact Filter.mem_of_superset h1 fun z hz => by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hinter : Metric.ball (0 : ℂ) R ∩ {z : ℂ | ‖f z / f z₀ - 1‖ < 1 / 2} ∈ nhds z₀ :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₀) hmem_nhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hinter
    -- On ball z₀ δ, M_z(z) := L z₀ + Complex.log (f z / f z₀) is differentiable AND equals L z!
    have heq_ball : ∀ z ∈ Metric.ball z₀ δ, L z = L z₀ + Complex.log (f z / f z₀) := by
      intro z hz
      let γ : ℝ → ℂ := fun u => z₀ + (u : ℂ) * (z - z₀)
      have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ Metric.ball z₀ δ := fun u hu => by
        rw [Metric.mem_ball, dist_eq_norm]; dsimp [γ]; rw [add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hu.1]
        have hz_dist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        nlinarith [norm_nonneg (z - z₀), hu.1, hu.2]
      have hLγ_cont : ContinuousOn (fun u : ℝ => L (γ u)) (Set.Icc 0 1) := by
        -- L(γ u) = ∫_0^1 H(u, t) dt where H is continuous on [0, 1] × [0, 1]!
        let H : ℝ × ℝ → ℂ := fun p => (deriv f ((p.2 : ℂ) * γ p.1) * γ p.1) / f ((p.2 : ℂ) * γ p.1)
        have hH_cont : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
          refine ContinuousOn.div ?_ ?_ ?_
          · have hc : Continuous (fun p : ℝ × ℝ => deriv f ((p.2 : ℂ) * γ p.1) * γ p.1) := by
              dsimp [γ]; fun_prop
            exact hc.continuousOn
          · have hc : Continuous (fun p : ℝ × ℝ => f ((p.2 : ℂ) * γ p.1)) := by
              dsimp [γ]; exact hf.continuous.comp (by fun_prop)
            exact hc.continuousOn
          · rintro ⟨u, t⟩ ⟨hu, ht⟩
            refine hne _ ?_
            have hγR : γ u ∈ Metric.ball (0 : ℂ) R := (hδ_sub (hγ_mem u hu)).1
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            have h1 : ‖γ u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hγR
            nlinarith [norm_nonneg (γ u), ht.1, ht.2]
        -- Uniform continuity of H on compact [0, 1] × [0, 1]!
        intro u₀ hu₀
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (by positivity)
        refine ⟨η, hη_pos, fun u hu hdu => ?_⟩
        rw [dist_eq_norm]
        change ‖(∫ t in (0 : ℝ)..1, H (u, t)) - (∫ t in (0 : ℝ)..1, H (u₀, t))‖ < ε
        have hHu_int : IntervalIntegrable (fun t : ℝ => H (u, t)) volume 0 1 :=
          (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht => ⟨hu, by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht⟩)).intervalIntegrable
        have hHu0_int : IntervalIntegrable (fun t : ℝ => H (u₀, t)) volume 0 1 :=
          (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht => ⟨hu₀, by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hHu_int hHu0_int]
        have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖H (u, t) - H (u₀, t)‖ ≤ ε / 2 := fun t ht => by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
            have := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
            exact ⟨this.1.le, this.2⟩
          have hd_pair : dist (u, t) (u₀, t) < η := by simpa [Prod.dist_eq, dist_self] using hdu
          rw [← dist_eq_norm]
          exact (hη (u, t) ⟨hu, ht'⟩ (u₀, t) ⟨hu₀, ht'⟩ hd_pair).le
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε / 2) hpt
        have h1 : ε / 2 * |(1 : ℝ) - 0| = ε / 2 := by norm_num
        linarith
      let Mγ : ℝ → ℂ := fun u => L z₀ + Complex.log (f (γ u) / f z₀)
      have hMγ_cont : ContinuousOn Mγ (Set.Icc 0 1) := by
        refine continuousOn_const.add ?_
        intro u hu
        have hlt : ‖f (γ u) / f z₀ - 1‖ < 1 / 2 := (hδ_sub (hγ_mem u hu)).2
        have hslit : f (γ u) / f z₀ ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have hre := Complex.abs_re_le_norm (f (γ u) / f z₀ - 1)
          have hre2 : (f (γ u) / f z₀ - 1).re = (f (γ u) / f z₀).re - 1 := by simp
          rw [hre2] at hre
          linarith [(abs_le.mp (hre.trans hlt.le)).1]
        let q : ℝ → ℂ := fun v => f (γ v) / f z₀
        have hrat_cont : Continuous q := by
          dsimp [q, γ]; exact (hf.continuous.comp (by fun_prop)).div_const _
        have hclog : ContinuousAt Complex.log (q u) :=
          (Complex.hasDerivAt_log hslit).continuousAt
        exact (hclog.comp (hrat_cont.continuousAt (x := u))).continuousWithinAt
      have hD_int : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, L (γ u) - Mγ u = n * (2 * Real.pi * Complex.I) := by
        intro u hu
        have hlt : ‖f (γ u) / f z₀ - 1‖ < 1 / 2 := (hδ_sub (hγ_mem u hu)).2
        have hne_rat : f (γ u) / f z₀ ≠ 0 := by
          intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hlt; linarith
        have hexp_M : Complex.exp (Mγ u) = f (γ u) := by
          dsimp [Mγ]; rw [Complex.exp_add, hexp_L z₀ hz₀_cl, Complex.exp_log hne_rat, mul_div_cancel₀ _ hf_ne0]
        have hexp_Lγ : Complex.exp (L (γ u)) = f (γ u) :=
          hexp_L (γ u) (Metric.ball_subset_closedBall (hδ_sub (hγ_mem u hu)).1)
        have h1 : Complex.exp (L (γ u)) = Complex.exp (Mγ u) := hexp_Lγ.trans hexp_M.symm
        rw [Complex.exp_eq_exp_iff_exists_int] at h1
        obtain ⟨n, hn⟩ := h1; exact ⟨n, by linear_combination hn⟩
      -- Same connectedness argument as above: φ(u) = Im(L(γ u) - Mγ u) / (2π) = 0 at u = 0, so = 0 at u = 1!
      let φ : ℝ → ℝ := fun u => (L (γ u) - Mγ u).im / (2 * Real.pi)
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
        (Complex.continuous_im.comp_continuousOn (hLγ_cont.sub hMγ_cont)).div_const _
      have hφ_int : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, φ u = (n : ℝ) := fun u hu => by
        obtain ⟨n, hn⟩ := hD_int u hu; refine ⟨n, ?_⟩
        dsimp [φ]; rw [← Complex.sub_im, hn]; simp [Complex.mul_im, Real.pi_ne_zero]
      have hφ0 : φ 0 = 0 := by
        have hγ0 : γ 0 = z₀ := by simp [γ]
        simp [φ, Mγ, hγ0, div_self hf_ne0]
      have hφ1 : φ 1 = 0 := by
        by_contra hne1
        have himg := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image φ hφ_cont
        have h0mem : (0 : ℝ) ∈ φ '' Set.Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hφ0⟩
        have h1mem : φ 1 ∈ φ '' Set.Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        obtain ⟨n1, hn1⟩ := hφ_int 1 ⟨zero_le_one, le_rfl⟩
        have hhalf : (if 0 < φ 1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ φ '' Set.Icc 0 1 := by
          split_ifs with hpos
          · have hn1_ge : (1 : ℝ) ≤ φ 1 := by
              rw [hn1]; exact_mod_cast (show (1 : ℤ) ≤ n1 by
                have : (0 : ℤ) < n1 := by exact_mod_cast (by linarith : (0 : ℝ) < (n1 : ℝ))
                omega)
            exact himg.isPreconnected.Icc_subset h0mem h1mem ⟨by norm_num, by linarith⟩
          · have hn1_le : φ 1 ≤ -1 := by
              rw [hn1]; exact_mod_cast (show n1 ≤ (-1 : ℤ) by
                have : n1 < (0 : ℤ) := by
                  have hlt : φ 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne1
                  exact_mod_cast (by linarith : (n1 : ℝ) < 0)
                omega)
            exact himg.isPreconnected.Icc_subset h1mem h0mem ⟨by linarith, by norm_num⟩
        obtain ⟨u, hu, hfu⟩ := hhalf
        obtain ⟨nu, hnu⟩ := hφ_int u hu
        rw [hnu] at hfu
        split_ifs at hfu
        · have : (2 * nu : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (nu : ℝ)) = 1)
          omega
        · have : (2 * nu : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (nu : ℝ)) = -1)
          omega
      obtain ⟨n1, hn1⟩ := hD_int 1 ⟨zero_le_one, le_rfl⟩
      have hn1_zero : n1 = 0 := by
        have h1 : (n1 : ℝ) = 0 := by
          have : φ 1 = (n1 : ℝ) := by
            dsimp [φ]; rw [← Complex.sub_im, hn1]; simp [Complex.mul_im, Real.pi_ne_zero]
          linarith
        exact_mod_cast h1
      have hγ1 : γ 1 = z := by simp [γ]
      rw [hγ1, hn1_zero] at hn1; simp only [Int.cast_zero, zero_mul] at hn1
      simpa [Mγ, hγ1] using sub_eq_zero.mp hn1
    have hdiff_local : DifferentiableAt ℂ (fun z => L z₀ + Complex.log (f z / f z₀)) z₀ := by
      have hslit : f z₀ / f z₀ ∈ Complex.slitPlane := by rw [div_self hf_ne0]; exact Complex.one_mem_slitPlane
      exact (differentiableAt_const _).add
        (DifferentiableAt.comp (g := Complex.log) (f := fun z : ℂ => f z / f z₀) z₀
          (Complex.hasDerivAt_log hslit).differentiableAt ((hf z₀).div_const _))
    have hev : L =ᶠ[nhds z₀] fun z => L z₀ + Complex.log (f z / f z₀) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) heq_ball
    exact (hdiff_local.congr_of_eventuallyEq hev).differentiableWithinAt
  exact ⟨hL0, hexp_L, hL_diff, huniq⟩

private lemma continuousOn_trace_matLogOneAdd_smul {k : ℕ} (Ω_z : Matrix (Fin k) (Fin k) ℂ)
    {r₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hr₀_lt : r₀ < 1) (hΩ_op : cMatOpNorm Ω_z ≤ r₀) :
    ContinuousOn (fun t : ℝ => Matrix.trace (matLogOneAdd ((t : ℂ) • Ω_z))) (Set.Icc 0 1) := by
  have heq_tr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Matrix.trace (matLogOneAdd ((t : ℂ) • Ω_z)) =
      ∑' n : ℕ, (((-1 : ℂ) ^ n) / ((n + 1 : ℕ) : ℂ)) * (t : ℂ) ^ (n + 1) * Matrix.trace (Ω_z ^ (n + 1)) := by
    intro t ht
    have hnorm : cMatOpNorm ((t : ℂ) • Ω_z) < 1 := by
      rw [cMatOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h1 : t * cMatOpNorm Ω_z ≤ 1 * r₀ := mul_le_mul ht.2 hΩ_op (cMatOpNorm_nonneg _) zero_le_one
      linarith
    rw [trace_matLogOneAdd _ hnorm]
    congr 1; funext n; rw [smul_pow, Matrix.trace_smul, smul_eq_mul]; ring
  refine ContinuousOn.congr ?_ heq_tr
  have hsum : Summable (fun n : ℕ => (k : ℝ) * r₀ ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hr₀_nn hr₀_lt).mul_left ((k : ℝ) * r₀)).congr fun n => by rw [pow_succ']; ring
  refine continuousOn_tsum (u := fun n : ℕ => (k : ℝ) * r₀ ^ (n + 1)) (fun n => by fun_prop) hsum (fun n t ht => ?_)
  rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos n)
  have h2 : t ^ (n + 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h3 : ‖Matrix.trace (Ω_z ^ (n + 1))‖ ≤ (k : ℝ) * r₀ ^ (n + 1) := by
    unfold Matrix.trace Matrix.diag
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin k, ‖(Ω_z ^ (n + 1)) i i‖ ≤ ∑ _i : Fin k, cMatOpNorm (Ω_z ^ (n + 1)) :=
          Finset.sum_le_sum fun i _ => norm_entry_le_cMatOpNorm _ i i
      _ = (k : ℝ) * cMatOpNorm (Ω_z ^ (n + 1)) := by simp
      _ ≤ (k : ℝ) * r₀ ^ (n + 1) := mul_le_mul_of_nonneg_left
          ((cMatOpNorm_pow_le Ω_z (n + 1) (Nat.succ_pos n)).trans
            (pow_le_pow_left₀ (cMatOpNorm_nonneg _) hΩ_op _)) (Nat.cast_nonneg _)
  have ht_pow_nn : 0 ≤ t ^ (n + 1) := pow_nonneg ht.1 _
  calc 1 / ((n + 1 : ℕ) : ℝ) * t ^ (n + 1) * ‖Matrix.trace (Ω_z ^ (n + 1))‖
      ≤ 1 * 1 * ((k : ℝ) * r₀ ^ (n + 1)) := by gcongr
    _ = (k : ℝ) * r₀ ^ (n + 1) := by ring

private lemma continuousOn_inv_one_add_smul_entry {k : ℕ} (Ω_z : Matrix (Fin k) (Fin k) ℂ)
    {r₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hr₀_lt : r₀ < 1) (hΩ_op : cMatOpNorm Ω_z ≤ r₀) (i j : Fin k) :
    ContinuousOn (fun t : ℝ => (1 + (t : ℂ) • Ω_z)⁻¹ i j) (Set.Icc 0 1) := by
  have heq_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 + (t : ℂ) • Ω_z)⁻¹ i j = ∑' n : ℕ, ((-1 : ℂ) ^ n * (t : ℂ) ^ n) * (Ω_z ^ n) i j := by
    intro t ht
    have hnorm : cMatOpNorm ((t : ℂ) • Ω_z) < 1 := by
      rw [cMatOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h1 : t * cMatOpNorm Ω_z ≤ 1 * r₀ := mul_le_mul ht.2 hΩ_op (cMatOpNorm_nonneg _) zero_le_one
      linarith
    have hterm_bd : ∀ (a b : Fin k) (n : ℕ), ‖((-((t : ℂ) • Ω_z)) ^ n) a b‖ ≤ r₀ ^ n := fun a b n => by
      have h1 : ‖((-((t : ℂ) • Ω_z)) ^ n) a b‖ ≤ cMatOpNorm ((-((t : ℂ) • Ω_z)) ^ n) :=
        norm_entry_le_cMatOpNorm _ a b
      refine h1.trans ?_
      by_cases hn : n = 0
      · subst hn; simp only [pow_zero]; exact cMatOpNorm_one_le
      · refine (cMatOpNorm_pow_le _ n (by omega)).trans ?_
        rw [cMatOpNorm_neg, cMatOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hle : t * cMatOpNorm Ω_z ≤ r₀ := by
          have := mul_le_mul ht.2 hΩ_op (cMatOpNorm_nonneg _) zero_le_one; linarith
        exact pow_le_pow_left₀ (mul_nonneg ht.1 (cMatOpNorm_nonneg _)) hle n
    have hsumm : Summable (fun n : ℕ => (-((t : ℂ) • Ω_z)) ^ n) :=
      Pi.summable.mpr fun a => Pi.summable.mpr fun b =>
        Summable.of_norm_bounded (summable_geometric_of_lt_one hr₀_nn hr₀_lt) (hterm_bd a b)
    have hhas : HasSum (fun n : ℕ => ((-((t : ℂ) • Ω_z)) ^ n) i j) ((1 + (t : ℂ) • Ω_z)⁻¹ i j) := by
      rw [inv_one_add_eq_neumann _ hnorm]
      have h1 := ((Pi.hasSum (f := fun n : ℕ => (-((t : ℂ) • Ω_z)) ^ n)).mp hsumm.hasSum) i
      exact (Pi.hasSum.mp h1) j
    rw [← hhas.tsum_eq]
    congr 1; funext n
    rw [show -((t : ℂ) • Ω_z) = (-(t : ℂ)) • Ω_z by rw [neg_smul], smul_pow, neg_eq_neg_one_mul, mul_pow,
      Matrix.smul_apply, smul_eq_mul]
  refine ContinuousOn.congr ?_ heq_inv
  refine continuousOn_tsum (u := fun n : ℕ => r₀ ^ n) (fun n => by fun_prop)
    (summable_geometric_of_lt_one hr₀_nn hr₀_lt) (fun n t ht => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have h1 : t ^ n ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h2 : ‖(Ω_z ^ n) i j‖ ≤ r₀ ^ n := by
    by_cases hn : n = 0
    · subst hn; simp only [pow_zero]; exact (norm_entry_le_cMatOpNorm _ i j).trans cMatOpNorm_one_le
    · exact (norm_entry_le_cMatOpNorm _ i j).trans ((cMatOpNorm_pow_le Ω_z n (by omega)).trans
        (pow_le_pow_left₀ (cMatOpNorm_nonneg _) hΩ_op n))
  have ht_nn : 0 ≤ t ^ n := pow_nonneg ht.1 n
  calc t ^ n * ‖(Ω_z ^ n) i j‖ ≤ 1 * r₀ ^ n := by gcongr
    _ = r₀ ^ n := one_mul _

set_option maxHeartbeats 1200000 in
/-- **Theorem 3.2(ii) (`thm:complex-zerofree`, part (ii))**:
    Fix `κ ∈ (0, 1/2]`, `C₀ > 0`, `M := ⌈4 / κ⌉₊`, and `η ∈ (0, min(10⁻⁵, 1/(100 M))]`.
    For every `ε > 0`, there exists `N₀` such that for all `N ≥ N₀`, even `k` with `N/2 ≤ k ≤ 2N`,
    all `N^κ ≤ r ≤ √N`, all `0 ≤ H ≤ √N`, and every matrix `B` obeying `IsComplexZeroFreeMat B r H C₀`:
    - `matchingPoly B z ≠ 0` for all `‖z‖ ≤ r^{2η}`, and
    - the canonical holomorphic logarithm `logRB z := ∫ t in 0..1, (deriv (matchingPoly B) (t z) * z) / matchingPoly B (t z)`
      satisfies `logRB 0 = 0`, `Complex.exp (logRB z) = matchingPoly B z`, is holomorphic on `Metric.ball 0 (r^{2η})`,
      and satisfies `‖logRB z‖ ≤ ε * (k : ℝ)` uniformly for all `‖z‖ ≤ r^{2η}`! -/
theorem theorem_3_2_part_ii
    {κ C₀ η : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / 2) (hC₀ : 0 < C₀)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 100000)
    (hη_le2 : η ≤ 1 / (100 * (Nat.ceil (4 / κ) : ℝ))) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N k : ℕ) (r H : ℝ) (B : Matrix (Fin k) (Fin k) ℂ),
      N₀ ≤ N → Even k → (N : ℝ) / 2 ≤ (k : ℝ) → (k : ℝ) ≤ 2 * (N : ℝ) →
      (N : ℝ) ^ κ ≤ r → r ≤ Real.sqrt (N : ℝ) → 0 ≤ H → H ≤ Real.sqrt (N : ℝ) →
      IsComplexZeroFreeMat B r H C₀ →
      let R_rad : ℝ := r ^ (2 * η)
      let logRB : ℂ → ℂ := fun z =>
        ∫ t in (0 : ℝ)..1, (deriv (matchingPoly B) ((t : ℂ) * z) * z) / matchingPoly B ((t : ℂ) * z)
      (∀ z ∈ Metric.closedBall (0 : ℂ) R_rad, matchingPoly B z ≠ 0) ∧
      logRB 0 = 0 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R_rad, Complex.exp (logRB z) = matchingPoly B z) ∧
      DifferentiableOn ℂ logRB (Metric.ball (0 : ℂ) R_rad) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R_rad, ‖logRB z‖ ≤ ε * (k : ℝ)) := by
  intro ε hε
  set M : ℕ := Nat.ceil (4 / κ)
  have hM_ge : 4 / κ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 1 ≤ M := by
    have : (8 : ℝ) ≤ (M : ℝ) := by
      have : (8 : ℝ) ≤ 4 / κ := by rw [le_div_iff₀ hκ_pos]; linarith
      linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
  have hMη : (M : ℝ) * η ≤ 1 / 100 := by
    have hM_gt : (0 : ℝ) < (M : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hη_le2 hM_gt.le
    calc (M : ℝ) * η ≤ (M : ℝ) * (1 / (100 * (M : ℝ))) := h1
      _ = 1 / 100 := by field_simp [hM_gt.ne']
  -- Pick explicit large threshold N₀ so all asymptotic inequalities hold!
  -- Every smallness condition is of the form C * r^{-α} ≤ c where α ≥ 1/100 and r ≥ N^κ!
  let K_big : ℝ := max (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))) + 1000
  have hK_ge1000 : 1000 ≤ K_big := by
    dsimp [K_big]
    have h1 : 0 ≤ max (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) ((3 : ℝ) ^ M))) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  have hK_pos : 0 < K_big := by linarith
  -- Choose N₀ so that (N₀ : ℝ) ^ (κ / 100) ≥ (1000 * K_big) ^ 10!
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 100 ((1000 * K_big) ^ (1000 / κ)))
  refine ⟨N₀, fun N k r H B hN hk hk_lo hk_hi hr_lo hr_hi hH_lo hH_hi hB => ?_⟩
  intro R_rad logRB
  have hN_ge : (100 : ℝ) < (N : ℝ) := by
    have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [le_max_left (100 : ℝ) ((1000 * K_big) ^ (1000 / κ))]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos κ) hr_lo
  -- Key power inequality: r ^ (1/1000) ≥ 1000 * K_big!
  have hr_big : 1000 * K_big ≤ r ^ (1 / 1000 : ℝ) := by
    have hN_pow : ((1000 * K_big) ^ (1000 / κ)) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (by exact_mod_cast hN))
    have h1 : (1000 * K_big) ^ (1000 : ℝ) ≤ (N : ℝ) ^ κ := by
      have h2 := Real.rpow_le_rpow (by positivity) hN_pow.le hκ_pos.le
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (1000 / κ) * κ = 1000 := by field_simp [hκ_pos.ne']
      rwa [hexp] at h2
    have h2 : (1000 * K_big) ^ (1000 : ℝ) ≤ r := h1.trans hr_lo
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_mul (by positivity)] at h3
    norm_num at h3; exact h3
  have hr_ge1 : (1 : ℝ) ≤ r := by
    have h1 : (1 : ℝ) ≤ r ^ (1 / 1000 : ℝ) := by linarith
    by_contra hlt; push Not at hlt
    have := Real.rpow_lt_one hr_pos.le hlt (by norm_num : (0 : ℝ) < 1 / 1000)
    linarith
  -- Step 2 bounds for d := 6 * r ^ (2 * η - 1 / 3) and R_inf := r ^ (1 / 10)!
  let d : ℝ := 6 * r ^ (2 * η - 1 / 3 : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hr_pow_mono : ∀ {a b : ℝ}, a ≤ b → r ^ a ≤ r ^ b := fun h => Real.rpow_le_rpow_of_exponent_le hr_ge1 h
  -- Note: r ^ (-1/1000) ≤ (1000 * K_big)⁻¹!
  have hr_neg : r ^ (-(1 / 1000 : ℝ)) ≤ (1000 * K_big)⁻¹ := by
    rw [Real.rpow_neg hr_pos.le]
    exact inv_anti₀ (by positivity) hr_big
  have hd_le_72 : d ≤ 1 / 72 := by
    dsimp [d]
    have h1 : r ^ (2 * η - 1 / 3 : ℝ) ≤ r ^ (-(1 / 1000 : ℝ)) := hr_pow_mono (by linarith)
    have h2 : (1000 * K_big)⁻¹ ≤ 1 / 1000000 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  let R_inf : ℝ := r ^ (1 / 10 : ℝ)
  have hRinf_pos : 0 < R_inf := Real.rpow_pos_of_pos hr_pos _
  -- Check the two smallness conditions for bbf_cluster_ratio_bound!
  have hsqrt_d : Real.sqrt d ≤ 3 * r ^ (η - 1 / 6 : ℝ) := by
    dsimp [d]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (r ^ (2 * η - 1 / 3 : ℝ)), ← Real.rpow_mul hr_pos.le]
    have h6 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hexp : (2 * η - 1 / 3) * (1 / 2 : ℝ) = η - 1 / 6 := by ring
    rw [hexp]; exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hr_pos.le _)
  have hsmall_tree : 4 * C4_cluster * Real.exp 3 * R_inf * Real.sqrt d ≤ 1 / 2 := by
    have h1 : R_inf * Real.sqrt d ≤ 3 * r ^ (η - 1 / 15 : ℝ) := by
      dsimp [R_inf]
      calc r ^ (1 / 10 : ℝ) * Real.sqrt d ≤ r ^ (1 / 10 : ℝ) * (3 * r ^ (η - 1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_d (Real.rpow_nonneg hr_pos.le _)
        _ = 3 * (r ^ (1 / 10 : ℝ) * r ^ (η - 1 / 6 : ℝ)) := by ring
        _ = 3 * r ^ (η - 1 / 15 : ℝ) := by rw [← Real.rpow_add hr_pos]; congr 2; ring
    have h2 : r ^ (η - 1 / 15 : ℝ) ≤ (1000 * K_big)⁻¹ := (hr_pow_mono (by linarith)).trans hr_neg
    have hC_le : 4 * C4_cluster * Real.exp 3 ≤ K_big := by
      dsimp [K_big]; linarith [le_max_right (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))),
        le_max_right C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M)),
        le_max_left (4 * C4_cluster * Real.exp 3) ((3 : ℝ) ^ M)]
    have hKinv : K_big * (1000 * K_big)⁻¹ = 1 / 1000 := by field_simp [hK_pos.ne']
    calc 4 * C4_cluster * Real.exp 3 * R_inf * Real.sqrt d
        = (4 * C4_cluster * Real.exp 3) * (R_inf * Real.sqrt d) := by ring
      _ ≤ K_big * (3 * (1000 * K_big)⁻¹) := mul_le_mul hC_le (by linarith) (by positivity) hK_pos.le
      _ = 3 * (K_big * (1000 * K_big)⁻¹) := by ring
      _ = 3 / 1000 := by rw [hKinv]; ring
      _ ≤ 1 / 2 := by norm_num
  have hsmall_root : 4 * C4_cluster * Real.exp 1 * (Real.sqrt d) ^ 3 ≤ min (1 / 2) (ε / 12) := by
    have hsd3 : (Real.sqrt d) ^ 3 ≤ 27 * r ^ (3 * η - 1 / 2 : ℝ) := by
      calc (Real.sqrt d) ^ 3 ≤ (3 * r ^ (η - 1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_d 3
        _ = 27 * (r ^ (η - 1 / 6 : ℝ)) ^ (3 : ℕ) := by rw [mul_pow]; norm_num
        _ = 27 * r ^ (3 * η - 1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 2; push_cast; ring
    have hr3 : r ^ (3 * η - 1 / 2 : ℝ) ≤ (1000 * K_big)⁻¹ ^ 2 := by
      have h1 : r ^ (3 * η - 1 / 2 : ℝ) ≤ r ^ (-(2 / 1000 : ℝ)) := hr_pow_mono (by linarith)
      have h2 : r ^ (-(2 / 1000 : ℝ)) = (r ^ (-(1 / 1000 : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
      rw [h2] at h1
      exact h1.trans (pow_le_pow_left₀ (Real.rpow_nonneg hr_pos.le _) hr_neg 2)
    have hC_le : 4 * C4_cluster * Real.exp 1 ≤ K_big := by
      have he : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
      have h1 : 4 * C4_cluster * Real.exp 1 ≤ 4 * C4_cluster * Real.exp 3 := by
        have := C4_cluster_pos; nlinarith
      have h2 : 4 * C4_cluster * Real.exp 3 ≤ K_big := by
        dsimp [K_big]; linarith [le_max_right (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))),
          le_max_right C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M)),
          le_max_left (4 * C4_cluster * Real.exp 3) ((3 : ℝ) ^ M)]
      linarith
    have hε_le : 1 / ε ≤ K_big := by dsimp [K_big]; linarith [le_max_left (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M)))]
    have hbound : 4 * C4_cluster * Real.exp 1 * (Real.sqrt d) ^ 3 ≤ 27 / (1000000 * K_big) := by
      calc _ ≤ K_big * (27 * (1000 * K_big)⁻¹ ^ 2) :=
            mul_le_mul hC_le (hsd3.trans (mul_le_mul_of_nonneg_left hr3 (by norm_num))) (by positivity) hK_pos.le
        _ = 27 / (1000000 * K_big) := by field_simp [hK_pos.ne']; ring
    refine le_min ?_ ?_
    · calc _ ≤ 27 / (1000000 * K_big) := hbound
        _ ≤ 27 / 1000000 := by
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        _ ≤ 1 / 2 := by norm_num
    · have hKε : ε * K_big ≥ 1 := by rwa [ge_iff_le, ← div_le_iff₀' hε]
      calc _ ≤ 27 / (1000000 * K_big) := hbound
        _ ≤ ε / 12 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- Step 2: Check for every z ∈ closedBall 0 R_rad that Ω = z • B, Γ = (1 + Ω)⁻¹ Ω, μ = Γ 1 obey ALL BBF hypotheses!
  have hpointwise : ∀ z ∈ Metric.closedBall (0 : ℂ) R_rad,
      let Ω := z • B
      let Γ := (1 + Ω)⁻¹ * Ω
      let μ := Γ.mulVec (fun _ => 1)
      (Γᵀ = Γ) ∧ (cMatOpNorm Γ ≤ d) ∧
      (∀ a : Fin k, ∑ b : Fin k, ‖Γ a b‖ ≤ R_inf) ∧
      (∀ a : Fin k, ‖μ a‖ ≤ Real.sqrt d) ∧
      (‖(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ω)‖ ≤ (ε / 4) * (k : ℝ)) ∧
      (‖(1 / 2 : ℂ) * ∑ i : Fin k, Γ.mulVec (fun _ => 1) i‖ ≤ (ε / 4) * (k : ℝ)) := by
    intro z hz Ω Γ μ
    have hz_le : ‖z‖ ≤ r ^ (2 * η) := by simpa [Metric.mem_closedBall, dist_zero_right, R_rad] using hz
    have hΩ_op : cMatOpNorm Ω ≤ d / 2 := by
      dsimp [Ω, d]; rw [cMatOpNorm_smul]
      calc ‖z‖ * cMatOpNorm B ≤ r ^ (2 * η) * (3 * r ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul hz_le hB.opNorm_le (cMatOpNorm_nonneg _) (Real.rpow_nonneg hr_pos.le _)
        _ = 3 * (r ^ (2 * η) * r ^ (-(1 / 3 : ℝ))) := by ring
        _ = (6 * r ^ (2 * η - 1 / 3 : ℝ)) / 2 := by rw [← Real.rpow_add hr_pos]; ring_nf
    have ⟨hΓ_sym, hΓ_op, hμ_eq, htr_bd, hquad_bd⟩ := complex_zerofree_step2_algebra B z hB.symm hB.diag_zero
      hd_pos (by linarith) (div_nonneg hC₀.le hr_pos.le) hB.rowSum_inf_le hΩ_op
    -- Row sum bound for Γ via M-step Neumann expansion `gamma_neumann_trunc`!
    have hΓ_row : ∀ a : Fin k, ∑ b : Fin k, ‖Γ a b‖ ≤ R_inf := by
      intro a
      have hΩ_lt1 : cMatOpNorm Ω < 1 := by linarith
      have hΩ_row : ∀ u : Fin k, ∑ v : Fin k, ‖Ω u v‖ ≤ 3 * r ^ (2 * η) := fun u => by
        have h1 : ∑ v : Fin k, ‖Ω u v‖ = ‖z‖ * ∑ v : Fin k, ‖B u v‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          change ‖(z • B) u v‖ = ‖z‖ * ‖B u v‖
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
        rw [h1]
        exact (mul_le_mul hz_le (hB.rowSum_le u) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Real.rpow_nonneg hr_pos.le _)).trans_eq (mul_comm _ _)
      have htrunc := gamma_neumann_trunc Ω hΩ_lt1 M
      have hsplit_a : ∑ b : Fin k, ‖Γ a b‖ ≤
          (∑ m ∈ Finset.range M, ∑ b : Fin k, ‖((-Ω) ^ m * Ω) a b‖) +
          ∑ b : Fin k, ‖((-Ω) ^ M * Γ) a b‖ := by
        have h1 : ∑ b : Fin k, ‖Γ a b‖ ≤
            ∑ b : Fin k, (‖(∑ m ∈ Finset.range M, (-Ω) ^ m * Ω) a b‖ + ‖((-Ω) ^ M * Γ) a b‖) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hb := congr_fun (congr_fun htrunc a) b
          dsimp [Γ]; rw [hb, Matrix.add_apply]; exact norm_add_le _ _
        rw [Finset.sum_add_distrib] at h1
        refine h1.trans (add_le_add ?_ le_rfl)
        calc ∑ b : Fin k, ‖(∑ m ∈ Finset.range M, (-Ω) ^ m * Ω) a b‖
            ≤ ∑ b : Fin k, ∑ m ∈ Finset.range M, ‖((-Ω) ^ m * Ω) a b‖ := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [Matrix.sum_apply]; exact norm_sum_le _ _
          _ = ∑ m ∈ Finset.range M, ∑ b : Fin k, ‖((-Ω) ^ m * Ω) a b‖ := Finset.sum_comm
      -- Bound first M terms: ∑_{m < M} (3 r^{2η})^{m+1} ≤ M * (3 r^{2η})^M ≤ (1/2) * r^{1/10}!
      have hmain : ∑ m ∈ Finset.range M, ∑ b : Fin k, ‖((-Ω) ^ m * Ω) a b‖ ≤ (1 / 2 : ℝ) * R_inf := by
        have hterm : ∀ m ∈ Finset.range M, ∑ b : Fin k, ‖((-Ω) ^ m * Ω) a b‖ ≤ (3 * r ^ (2 * η)) ^ (m + 1) := by
          intro m _
          have hpow := rowSum_pow_le (-Ω) (R := 3 * r ^ (2 * η)) (by positivity)
            (fun u => by simpa [norm_neg] using hΩ_row u) m
          have hmul := rowSum_mul_le ((-Ω) ^ m) Ω (R₁ := (3 * r ^ (2 * η)) ^ m) (R₂ := 3 * r ^ (2 * η))
            (by positivity) hpow hΩ_row a
          simpa [pow_succ] using hmul
        have hge1 : 1 ≤ 3 * r ^ (2 * η) := by
          have : 1 ≤ r ^ (2 * η) := Real.one_le_rpow hr_ge1 (by positivity); linarith
        have hsum_le : ∑ m ∈ Finset.range M, (3 * r ^ (2 * η)) ^ (m + 1) ≤ (M : ℝ) * (3 * r ^ (2 * η)) ^ M := by
          calc _ ≤ ∑ _m ∈ Finset.range M, (3 * r ^ (2 * η)) ^ M :=
                Finset.sum_le_sum fun m hm => pow_le_pow_right₀ hge1 (by rw [Finset.mem_range] at hm; omega)
            _ = (M : ℝ) * (3 * r ^ (2 * η)) ^ M := by simp
        -- Show M * 3^M * r^{2 M η} ≤ (1/2) * r^{1/10}!
        have h3M_le : (M : ℝ) * (3 : ℝ) ^ M ≤ K_big * K_big := by
          have hM_le_3M : (M : ℝ) ≤ (3 : ℝ) ^ M := by
            have hnat : M ≤ 3 ^ M := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3))
            exact_mod_cast hnat
          have h3M_K : (3 : ℝ) ^ M ≤ K_big := by
            dsimp [K_big]; linarith [le_max_right (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))),
              le_max_right C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M)),
              le_max_right (4 * C4_cluster * Real.exp 3) ((3 : ℝ) ^ M)]
          nlinarith
        have h2Mη : r ^ (2 * (M : ℝ) * η) * (K_big * K_big) ≤ (1 / 2 : ℝ) * r ^ (1 / 10 : ℝ) := by
          have hgap : (K_big * K_big) * r ^ (2 * (M : ℝ) * η - 1 / 10 : ℝ) ≤ 1 / 2 := by
            have h1 : r ^ (2 * (M : ℝ) * η - 1 / 10 : ℝ) ≤ r ^ (-(2 / 1000 : ℝ)) := hr_pow_mono (by linarith)
            have h2 : r ^ (-(2 / 1000 : ℝ)) = (r ^ (-(1 / 1000 : ℝ))) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
            rw [h2] at h1
            have h3 := h1.trans (pow_le_pow_left₀ (Real.rpow_nonneg hr_pos.le _) hr_neg 2)
            calc (K_big * K_big) * r ^ (2 * (M : ℝ) * η - 1 / 10 : ℝ)
                ≤ (K_big * K_big) * (1000 * K_big)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = 1 / 1000000 := by field_simp [hK_pos.ne']; ring
              _ ≤ 1 / 2 := by norm_num
          have hmul := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hr_pos.le (1 / 10 : ℝ))
          rw [mul_assoc, ← Real.rpow_add hr_pos, sub_add_cancel] at hmul; linarith
        calc ∑ m ∈ Finset.range M, ∑ b : Fin k, ‖((-Ω) ^ m * Ω) a b‖
            ≤ (M : ℝ) * (3 * r ^ (2 * η)) ^ M := (Finset.sum_le_sum hterm).trans hsum_le
          _ = ((M : ℝ) * (3 : ℝ) ^ M) * r ^ (2 * (M : ℝ) * η) := by
              rw [mul_pow, ← Real.rpow_natCast (r ^ (2 * η)), ← Real.rpow_mul hr_pos.le]; ring_nf
          _ ≤ (K_big * K_big) * r ^ (2 * (M : ℝ) * η) := mul_le_mul_of_nonneg_right h3M_le (by positivity)
          _ ≤ (1 / 2 : ℝ) * R_inf := by dsimp [R_inf]; linarith
      -- Bound tail term: √k * ‖Ω‖^M * ‖Γ‖ ≤ 2 * √(2N) * (3 r^{2η - 1/3})^{M+1} ≤ 1/2 ≤ (1/2) * R_inf!
      have htail : ∑ b : Fin k, ‖((-Ω) ^ M * Γ) a b‖ ≤ (1 / 2 : ℝ) * R_inf := by
        have h1 := rowSum_le_sqrt_mul_cMatOpNorm ((-Ω) ^ M * Γ) a
        have h2 : cMatOpNorm ((-Ω) ^ M * Γ) ≤ (d / 2) ^ M * d := by
          have hM_gt0 : 0 < M := by omega
          calc cMatOpNorm ((-Ω) ^ M * Γ) ≤ cMatOpNorm ((-Ω) ^ M) * cMatOpNorm Γ := cMatOpNorm_mul_le _ _
            _ ≤ cMatOpNorm (-Ω) ^ M * d :=
                mul_le_mul (cMatOpNorm_pow_le (-Ω) M hM_gt0) hΓ_op (cMatOpNorm_nonneg _)
                  (pow_nonneg (cMatOpNorm_nonneg _) M)
            _ = cMatOpNorm Ω ^ M * d := by rw [cMatOpNorm_neg]
            _ ≤ (d / 2) ^ M * d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cMatOpNorm_nonneg _) hΩ_op M) hd_pos.le
        have hsk : Real.sqrt (k : ℝ) ≤ 2 * r ^ (1 / (2 * κ) : ℝ) := by
          have hkN : (k : ℝ) ≤ 2 * r ^ (1 / κ : ℝ) := by
            have hNr : (N : ℝ) ≤ r ^ (1 / κ : ℝ) := by
              have h := Real.rpow_le_rpow (by positivity) hr_lo (by positivity : (0 : ℝ) ≤ 1 / κ)
              rw [← Real.rpow_mul hN_pos.le, mul_one_div_cancel hκ_pos.ne', Real.rpow_one] at h
              exact h
            linarith
          have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          calc Real.sqrt (k : ℝ) ≤ Real.sqrt (4 * r ^ (1 / κ : ℝ)) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * r ^ (1 / (2 * κ) : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (r ^ (1 / κ : ℝ)),
                  ← Real.rpow_mul hr_pos.le]
                congr 2; field_simp [hκ_pos.ne']
        have htail_val : Real.sqrt (k : ℝ) * ((d / 2) ^ M * d) ≤ 1 / 2 := by
          have hdM : (d / 2) ^ M * d ≤ 6 * (3 : ℝ) ^ M * r ^ (((M : ℝ) + 1) * (2 * η - 1 / 3) : ℝ) := by
            refine le_of_eq ?_
            dsimp [d]
            have hdiv : 6 * r ^ (2 * η - 1 / 3 : ℝ) / 2 = 3 * r ^ (2 * η - 1 / 3 : ℝ) := by ring
            rw [hdiv, mul_pow, ← Real.rpow_natCast (r ^ (2 * η - 1 / 3 : ℝ)), ← Real.rpow_mul hr_pos.le]
            calc (3 : ℝ) ^ M * r ^ ((2 * η - 1 / 3) * (M : ℝ)) * (6 * r ^ (2 * η - 1 / 3 : ℝ))
                = 6 * (3 : ℝ) ^ M * (r ^ ((2 * η - 1 / 3) * (M : ℝ)) * r ^ (2 * η - 1 / 3 : ℝ)) := by ring
              _ = 6 * (3 : ℝ) ^ M * r ^ (((M : ℝ) + 1) * (2 * η - 1 / 3) : ℝ) := by
                  rw [← Real.rpow_add hr_pos]; congr 2; ring
          -- Exponent check: 1/(2κ) + (M + 1)(2η - 1/3) ≤ 1/(2κ) - M/4 ≤ 1/(2κ) - 1/κ = -1/(2κ) ≤ -1!
          have hexp_le : 1 / (2 * κ) + ((M : ℝ) + 1) * (2 * η - 1 / 3) ≤ -(1 / 1000 : ℝ) := by
            have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            have h1 : (M : ℝ) * (2 * η - 1 / 3) ≤ -(1 / 4 : ℝ) * (M : ℝ) := by nlinarith
            have h2 : 2 * η - 1 / 3 ≤ 0 := by linarith
            have h3 : (1 / 4 : ℝ) * (M : ℝ) ≥ 1 / κ := by linarith [show 4 / κ = 4 * (1 / κ) by ring]
            have h4 : 1 / (2 * κ) - 1 / κ = -(1 / (2 * κ)) := by field_simp [hκ_pos.ne']; ring
            have h5 : (1 : ℝ) ≤ 1 / (2 * κ) := by rw [le_div_iff₀ (by positivity)]; linarith
            linarith
          have h3M_K : (3 : ℝ) ^ M ≤ K_big := by
            dsimp [K_big]; linarith [le_max_right (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))),
              le_max_right C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M)),
              le_max_right (4 * C4_cluster * Real.exp 3) ((3 : ℝ) ^ M)]
          calc Real.sqrt (k : ℝ) * ((d / 2) ^ M * d)
              ≤ (2 * r ^ (1 / (2 * κ) : ℝ)) * (6 * (3 : ℝ) ^ M * r ^ (((M : ℝ) + 1) * (2 * η - 1 / 3) : ℝ)) :=
                mul_le_mul hsk hdM (by positivity) (by positivity)
            _ = 12 * (3 : ℝ) ^ M * (r ^ (1 / (2 * κ) : ℝ) * r ^ (((M : ℝ) + 1) * (2 * η - 1 / 3) : ℝ)) := by ring
            _ = 12 * (3 : ℝ) ^ M * r ^ (1 / (2 * κ) + ((M : ℝ) + 1) * (2 * η - 1 / 3) : ℝ) := by
                rw [← Real.rpow_add hr_pos]
            _ ≤ 12 * K_big * (1000 * K_big)⁻¹ :=
                mul_le_mul (by linarith) ((hr_pow_mono hexp_le).trans hr_neg) (by positivity) (by positivity)
            _ = 12 / 1000 := by field_simp [hK_pos.ne']
            _ ≤ 1 / 2 := by norm_num
        have hR1 : (1 : ℝ) ≤ R_inf := Real.one_le_rpow hr_ge1 (by norm_num)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))).trans (htail_val.trans (by linarith))
      linarith
    -- Shift bound ‖μ a‖ ≤ (1 + R_inf) * ‖z‖ * (C₀ / r) ≤ √d!
    have hμ_bd : ∀ a : Fin k, ‖μ a‖ ≤ Real.sqrt d := by
      intro a
      change ‖(((1 + z • B)⁻¹ * (z • B)).mulVec (fun _ => 1)) a‖ ≤ Real.sqrt d
      rw [hμ_eq]
      have hΩ1 : ∀ b : Fin k, ‖Ω.mulVec (fun _ => 1) b‖ ≤ r ^ (2 * η) * (C₀ / r) := fun b => by
        have h1 : Ω.mulVec (fun _ => 1) b = z * ∑ c : Fin k, B b c := by
          simp [Ω, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [h1, norm_mul]
        exact mul_le_mul hz_le (hB.rowSum_inf_le b) (norm_nonneg _) (Real.rpow_nonneg hr_pos.le _)
      have hrow_sub : ‖(1 - Γ).mulVec (Ω.mulVec (fun _ => 1)) a‖ ≤ (1 + R_inf) * (r ^ (2 * η) * (C₀ / r)) := by
        have hmul1 : (1 - Γ).mulVec (Ω.mulVec (fun _ => 1)) a =
            Ω.mulVec (fun _ => 1) a - ∑ b : Fin k, Γ a b * Ω.mulVec (fun _ => 1) b := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; rfl
        rw [hmul1]
        refine (norm_sub_le _ _).trans ?_
        have h2 : ‖∑ b : Fin k, Γ a b * Ω.mulVec (fun _ => 1) b‖ ≤ R_inf * (r ^ (2 * η) * (C₀ / r)) := by
          calc _ ≤ ∑ b : Fin k, ‖Γ a b * Ω.mulVec (fun _ => 1) b‖ := norm_sum_le _ _
            _ ≤ ∑ b : Fin k, ‖Γ a b‖ * (r ^ (2 * η) * (C₀ / r)) :=
                Finset.sum_le_sum fun b _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hΩ1 b) (norm_nonneg _)
            _ = (∑ b : Fin k, ‖Γ a b‖) * (r ^ (2 * η) * (C₀ / r)) := (Finset.sum_mul _ _ _).symm
            _ ≤ R_inf * (r ^ (2 * η) * (C₀ / r)) := mul_le_mul_of_nonneg_right (hΓ_row a) (by positivity)
        have h3 := hΩ1 a
        linarith
      refine hrow_sub.trans ?_
      have hR1 : (1 : ℝ) ≤ R_inf := Real.one_le_rpow hr_ge1 (by norm_num)
      have hC₀_K : C₀ ≤ K_big := by
        dsimp [K_big]; linarith [le_max_right (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))),
          le_max_left C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))]
      have hsd_lo : r ^ (η - 1 / 6 : ℝ) ≤ Real.sqrt d := by
        dsimp [d]; rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (r ^ (2 * η - 1 / 3 : ℝ)), ← Real.rpow_mul hr_pos.le]
        have h6 : (1 : ℝ) ≤ Real.sqrt 6 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hexp : (2 * η - 1 / 3) * (1 / 2 : ℝ) = η - 1 / 6 := by ring
        rw [hexp]; nlinarith [Real.rpow_nonneg hr_pos.le (η - 1 / 6 : ℝ)]
      calc (1 + R_inf) * (r ^ (2 * η) * (C₀ / r))
          ≤ (2 * R_inf) * (r ^ (2 * η) * (K_big / r)) := by
            have h1 : 1 + R_inf ≤ 2 * R_inf := by linarith
            gcongr
        _ = (2 * K_big * r ^ (η - 22 / 30 : ℝ)) * r ^ (η - 1 / 6 : ℝ) := by
            dsimp [R_inf]
            calc (2 * r ^ (1 / 10 : ℝ)) * (r ^ (2 * η) * (K_big / r))
                = 2 * K_big * (r ^ (1 / 10 : ℝ) * r ^ (2 * η) * r ^ (-1 : ℝ)) := by
                    rw [div_eq_mul_inv K_big r, ← Real.rpow_neg_one r]; ring
              _ = 2 * K_big * r ^ (η - 22 / 30 + (η - 1 / 6) : ℝ) := by
                    rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 2; ring
              _ = (2 * K_big * r ^ (η - 22 / 30 : ℝ)) * r ^ (η - 1 / 6 : ℝ) := by
                    rw [Real.rpow_add hr_pos]; ring
        _ ≤ 1 * Real.sqrt d := by
            refine mul_le_mul ?_ hsd_lo (Real.rpow_nonneg hr_pos.le _) zero_le_one
            calc 2 * K_big * r ^ (η - 22 / 30 : ℝ) ≤ 2 * K_big * (1000 * K_big)⁻¹ :=
                  mul_le_mul_of_nonneg_left ((hr_pow_mono (by linarith)).trans hr_neg) (by positivity)
              _ = 2 / 1000 := by field_simp [hK_pos.ne']
              _ ≤ 1 := by norm_num
        _ = Real.sqrt d := one_mul _
    -- Scalar prefactor bounds ≤ (ε / 4) * k!
    have htr_eps : ‖(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ω)‖ ≤ (ε / 4) * (k : ℝ) := by
      have h1 : cMatOpNorm Ω ^ 2 ≤ (d / 2) ^ 2 := pow_le_pow_left₀ (cMatOpNorm_nonneg _) hΩ_op 2
      have h2 : (d / 2) ^ 2 ≤ ε / 4 := by
        have hε_le : 1 / ε ≤ K_big := by dsimp [K_big]; linarith [le_max_left (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M)))]
        have hKε : 1 ≤ ε * K_big := by rwa [← div_le_iff₀' hε]
        have hd_sm : d ≤ 6 * (1000 * K_big)⁻¹ := by
          dsimp [d]; exact mul_le_mul_of_nonneg_left ((hr_pow_mono (by linarith)).trans hr_neg) (by norm_num)
        calc (d / 2) ^ 2 ≤ (3 * (1000 * K_big)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 9 / (1000000 * K_big ^ 2) := by field_simp [hK_pos.ne']; ring
          _ ≤ ε / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      exact htr_bd.trans (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg k) |>.trans (by ring_nf; rfl))
    have hquad_eps : ‖(1 / 2 : ℂ) * ∑ i : Fin k, Γ.mulVec (fun _ => 1) i‖ ≤ (ε / 4) * (k : ℝ) := by
      have hC₀_K : C₀ ≤ K_big := by
        dsimp [K_big]; linarith [le_max_right (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))),
          le_max_left C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M))]
      have hε_le : 1 / ε ≤ K_big := by dsimp [K_big]; linarith [le_max_left (1 / ε) (max C₀ (max (4 * C4_cluster * Real.exp 3) (3 ^ M)))]
      have hKε : 1 ≤ ε * K_big := by rwa [← div_le_iff₀' hε]
      have hH1 : H + 1 ≤ 2 * Real.sqrt (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hB1_l1 : ∑ a : Fin k, ‖∑ b : Fin k, B a b‖ ≤ 2 * K_big * Real.sqrt (N : ℝ) :=
        hB.rowSum_l1_le.trans (mul_le_mul hC₀_K hH1 (by linarith) hK_pos.le |>.trans (by ring_nf; rfl))
      have hterm2 : ‖z‖ * (C₀ / r) ≤ 1 := by
        calc ‖z‖ * (C₀ / r) ≤ r ^ (2 * η) * (K_big / r) :=
              mul_le_mul hz_le (div_le_div_of_nonneg_right hC₀_K hr_pos.le) (by positivity) (Real.rpow_nonneg hr_pos.le _)
          _ = K_big * r ^ (2 * η - 1 : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one r]
              calc r ^ (2 * η) * (K_big * r ^ (-1 : ℝ)) = K_big * (r ^ (2 * η) * r ^ (-1 : ℝ)) := by ring
                _ = K_big * r ^ (2 * η - 1 : ℝ) := by rw [← Real.rpow_add hr_pos]; congr 2
          _ ≤ K_big * (1000 * K_big)⁻¹ := mul_le_mul_of_nonneg_left ((hr_pow_mono (by linarith)).trans hr_neg) hK_pos.le
          _ = 1 / 1000 := by field_simp [hK_pos.ne']
          _ ≤ 1 := by norm_num
      have hN_pow_r : Real.sqrt (N : ℝ) * r ^ (2 * η) ≤ (N : ℝ) * r ^ (-(1 / 4 : ℝ)) := by
        -- Since r ≤ √N, r^{1/4 + 2η} ≤ (√N)^{1/4 + 2η} ≤ √N!
        have hr_le_N : r ^ (2 * η + 1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          calc r ^ (2 * η + 1 / 4 : ℝ) ≤ r ^ (1 : ℝ) := hr_pow_mono (by linarith)
            _ = r := Real.rpow_one r
            _ ≤ Real.sqrt (N : ℝ) := hr_hi
        have h1 := mul_le_mul_of_nonneg_left hr_le_N (Real.sqrt_nonneg (N : ℝ))
        rw [Real.mul_self_sqrt hN_pos.le] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le (-(1 / 4 : ℝ)))
        rw [mul_assoc, ← Real.rpow_add hr_pos] at h2
        simpa [add_neg_cancel_right] using h2
      have hquad_step : ‖z‖ * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) +
          ‖z‖ ^ 2 * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * (C₀ / r) ≤
          2 * (r ^ (2 * η) * (2 * K_big * Real.sqrt (N : ℝ))) := by
        have hrew : ‖z‖ ^ 2 * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * (C₀ / r) =
            (‖z‖ * (C₀ / r)) * (‖z‖ * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖)) := by ring
        rw [hrew]
        have hA1 : ‖z‖ * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) ≤ r ^ (2 * η) * (2 * K_big * Real.sqrt (N : ℝ)) :=
          mul_le_mul hz_le hB1_l1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.rpow_nonneg hr_pos.le _)
        have hA1_nn : 0 ≤ ‖z‖ * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) :=
          mul_nonneg (norm_nonneg z) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        nlinarith
      refine hquad_bd.trans (hquad_step.trans ?_)
      have hr2 : r ^ (-(1 / 4 : ℝ)) ≤ (1000 * K_big)⁻¹ ^ 2 := by
        have h1 : r ^ (-(1 / 4 : ℝ)) ≤ r ^ (-(2 / 1000 : ℝ)) := hr_pow_mono (by norm_num)
        have h2 : r ^ (-(2 / 1000 : ℝ)) = (r ^ (-(1 / 1000 : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
        rw [h2] at h1
        exact h1.trans (pow_le_pow_left₀ (Real.rpow_nonneg hr_pos.le _) hr_neg 2)
      calc 2 * (r ^ (2 * η) * (2 * K_big * Real.sqrt (N : ℝ)))
          = 4 * K_big * (Real.sqrt (N : ℝ) * r ^ (2 * η)) := by ring
        _ ≤ 4 * K_big * ((N : ℝ) * r ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hN_pow_r (by positivity)
        _ ≤ 4 * K_big * ((2 * (k : ℝ)) * (1000 * K_big)⁻¹ ^ 2) := by
            gcongr; linarith
        _ = (8 / (1000000 * K_big)) * (k : ℝ) := by field_simp [hK_pos.ne']; ring
        _ ≤ (ε / 4) * (k : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact ⟨hΓ_sym, hΓ_op, hΓ_row, hμ_bd, htr_eps, hquad_eps⟩
  -- Step 3: For every z ∈ closedBall 0 R_rad, R_B(z) ≠ 0 and telescoping log bound ≤ ε * k!
  have hRB_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R_rad, matchingPoly B z ≠ 0 := by
    intro z hz
    have ⟨hΓ_sym, hΓ_op, hΓ_row, hμ_bd, _, _⟩ := hpointwise z hz
    set Ω := z • B
    set Γ := (1 + Ω)⁻¹ * Ω
    set μ := Γ.mulVec (fun _ => 1)
    have hΩ_lt : cMatOpNorm Ω < 1 / 16 := by
      have hz_le : ‖z‖ ≤ r ^ (2 * η) := by simpa [Metric.mem_closedBall, dist_zero_right, R_rad] using hz
      have h1 : cMatOpNorm Ω ≤ d / 2 := by
        dsimp [Ω, d]; rw [cMatOpNorm_smul]
        calc ‖z‖ * cMatOpNorm B ≤ r ^ (2 * η) * (3 * r ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul hz_le hB.opNorm_le (cMatOpNorm_nonneg _) (Real.rpow_nonneg hr_pos.le _)
          _ = 3 * (r ^ (2 * η) * r ^ (-(1 / 3 : ℝ))) := by ring
          _ = (6 * r ^ (2 * η - 1 / 3 : ℝ)) / 2 := by rw [← Real.rpow_add hr_pos]; ring_nf
      linarith
    have ⟨hZ_ne, _⟩ := bbf_cluster_ratio_bound Γ hΓ_sym hd_pos hd_le_72 hRinf_pos.le hΓ_op hΓ_row
      μ hμ_bd hsmall_tree (hsmall_root.trans (min_le_left _ _)) Finset.univ
    let A_T := (exists_takagi_factor Γ hΓ_sym).choose
    have ⟨hAT_cov, hAT_op⟩ := takagiFactor_spec Γ hΓ_sym
    have hrep := theorem_3_2_part_i B z hB.symm hB.diag_zero hΩ_lt A_T hAT_cov hAT_op
    rw [hrep]
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) hZ_ne
    dsimp [detInvSqrtOneAdd]; exact Complex.exp_ne_zero _
  -- Apply radial_log_spec to matchingPoly B!
  have hRB_diff : Differentiable ℂ (matchingPoly B) := by
    unfold matchingPoly; fun_prop
  have hRB_0 : matchingPoly B 0 = 1 := by
    unfold matchingPoly
    have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter IsMatching,
        (∏ e ∈ S, ((0 : ℂ) * symMatEntry B e)) = if S = ∅ then 1 else 0 := fun S _ => by
      by_cases hS : S = ∅
      · subst hS; simp
      · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hS
        simp only [hS, ↓reduceIte]
        rw [Finset.prod_eq_zero he]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    have hmem : (∅ : Finset (Sym2 (Fin k))) ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter IsMatching := by
      simp [IsMatching]
    simp only [hmem, ↓reduceIte]
  have hR_pos : 0 < R_rad := Real.rpow_pos_of_pos hr_pos _
  have ⟨hL0, hLexp, hLdiff, hLuniq⟩ := radial_log_spec (matchingPoly B) hRB_diff hRB_0 hR_pos hRB_ne
  refine ⟨hRB_ne, hL0, hLexp, hLdiff, fun z hz => ?_⟩
  -- Build continuous logarithm M(t) along the radial ray t ∈ [0, 1] for z_t = t * z!
  -- Specifically, for each U ⊆ Fin k, Z_t(U) := complexGaussExp (Γ(t*z)) (∏ a ∈ U, (1 + g(μ(t*z)_a + x_a)))
  -- is continuous in t ∈ [0, 1] by reversing Lemma 3.1 onto a fixed Takagi factor C_Ω of Ω = z • B!
  let Ω_z : Matrix (Fin k) (Fin k) ℂ := z • B
  have hΩz_sym : Ω_zᵀ = Ω_z := by dsimp [Ω_z]; rw [hB.symm]
  let C_Ω := (exists_takagi_factor Ω_z hΩz_sym).choose
  have ⟨hCΩ_cov, hCΩ_op⟩ := takagiFactor_spec Ω_z hΩz_sym
  change C_Ω * C_Ωᵀ = Ω_z at hCΩ_cov
  change cMatOpNorm C_Ω ^ 2 = cMatOpNorm Ω_z at hCΩ_op
  have hΩz_op : cMatOpNorm Ω_z ≤ d / 2 := by
    have hz_le : ‖z‖ ≤ r ^ (2 * η) := by simpa [Metric.mem_closedBall, dist_zero_right, R_rad] using hz
    dsimp [Ω_z, d]; rw [cMatOpNorm_smul]
    calc ‖z‖ * cMatOpNorm B ≤ r ^ (2 * η) * (3 * r ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul hz_le hB.opNorm_le (cMatOpNorm_nonneg _) (Real.rpow_nonneg hr_pos.le _)
      _ = 3 * (r ^ (2 * η) * r ^ (-(1 / 3 : ℝ))) := by ring
      _ = (6 * r ^ (2 * η - 1 / 3 : ℝ)) / 2 := by rw [← Real.rpow_add hr_pos]; ring_nf
  let Z_t : Finset (Fin k) → ℝ → ℂ := fun U t =>
    let Ωt := ((t : ℂ) * z) • B
    let Γt := (1 + Ωt)⁻¹ * Ωt
    let μt := Γt.mulVec (fun _ => 1)
    if h : Γtᵀ = Γt then complexGaussExp Γt h (fun x => ∏ a ∈ U, (1 + gFunc (μt a + x a))) else 1
  -- Show t ↦ Z_t U t is continuous on [0, 1] for EVERY U : Finset (Fin k)!
  have hZt_cont : ∀ U : Finset (Fin k), ContinuousOn (Z_t U) (Set.Icc 0 1) := by
    intro U
    -- Express Z_t U t on [0, 1] using Lemma 3.1 applied to f_U(x) = (∏ a ∈ U, (1 + x a)) * (∏ a ∉ U, exp(x a - x a^2 / 2))!
    let f_U : (Fin k → ℂ) → ℂ := fun x =>
      (∏ a ∈ U, (1 + x a)) * (∏ a ∈ Uᶜ, Complex.exp (x a - x a ^ 2 / 2))
    have hfU_anal : AnalyticOnNhd ℂ f_U Set.univ := by
      have h1 : AnalyticOnNhd ℂ (fun x : Fin k → ℂ => ∏ a ∈ U, (1 + x a)) Set.univ :=
        Finset.analyticOnNhd_fun_prod U fun a _ => fun x _ =>
          analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) a).analyticAt x)
      have h2 : AnalyticOnNhd ℂ (fun x : Fin k → ℂ => ∏ a ∈ Uᶜ, Complex.exp (x a - x a ^ 2 / 2)) Set.univ :=
        Finset.analyticOnNhd_fun_prod Uᶜ fun a _ => by
          intro x _
          have hc : AnalyticAt ℂ (fun y : Fin k → ℂ => y a) x :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) a).analyticAt x
          exact (Complex.differentiable_exp.analyticAt _).comp
            (hc.sub ((hc.pow 2).div analyticAt_const (by norm_num)))
      exact h1.mul h2
    have hfU_bd : ∀ x : Fin k → ℂ, ‖f_U x‖ ≤ Real.exp (k : ℝ) * Real.exp (1 * cVecNormSq x) := by
      intro x; dsimp [f_U]; rw [norm_mul, norm_prod, norm_prod]
      have h1 : ∀ a ∈ U, ‖1 + x a‖ ≤ Real.exp (1 + ‖x a‖ ^ 2) := fun a _ => by
        have ha : ‖1 + x a‖ ≤ 1 + ‖x a‖ := by simpa using norm_add_le (1 : ℂ) (x a)
        have hb : 1 + ‖x a‖ ≤ Real.exp ‖x a‖ := by linarith [Real.add_one_le_exp ‖x a‖]
        have hc : ‖x a‖ ≤ 1 + ‖x a‖ ^ 2 := by nlinarith [sq_nonneg (‖x a‖ - 1 / 2)]
        exact (ha.trans hb).trans (Real.exp_le_exp.mpr hc)
      have h2 : ∀ a ∈ Uᶜ, ‖Complex.exp (x a - x a ^ 2 / 2)‖ ≤ Real.exp (1 + ‖x a‖ ^ 2) := fun a _ => by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have ha : (x a - x a ^ 2 / 2).re ≤ ‖x a‖ + ‖x a‖ ^ 2 / 2 :=
          (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (by
            rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]))
        have hb : ‖x a‖ ≤ 1 + ‖x a‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖x a‖ - 1)]
        linarith
      calc (∏ a ∈ U, ‖1 + x a‖) * (∏ a ∈ Uᶜ, ‖Complex.exp (x a - x a ^ 2 / 2)‖)
          ≤ (∏ a ∈ U, Real.exp (1 + ‖x a‖ ^ 2)) * (∏ a ∈ Uᶜ, Real.exp (1 + ‖x a‖ ^ 2)) :=
            mul_le_mul (by gcongr with a ha; exact h1 a ha)
              (by gcongr with a ha; exact h2 a ha) (by positivity) (by positivity)
        _ = ∏ a : Fin k, Real.exp (1 + ‖x a‖ ^ 2) := Finset.prod_mul_prod_compl U _
        _ = Real.exp (∑ a : Fin k, (1 + ‖x a‖ ^ 2)) := (Real.exp_sum _ _).symm
        _ = Real.exp (k : ℝ) * Real.exp (1 * cVecNormSq x) := by
            rw [one_mul, ← Real.exp_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]; rfl
    have hZt_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Z_t U t =
          Complex.exp ((1 / 2 : ℂ) * Matrix.trace (matLogOneAdd (((t : ℂ) * z) • B)) -
            (1 / 2 : ℂ) * ∑ i : Fin k, (((1 + ((t : ℂ) * z) • B)⁻¹ * (((t : ℂ) * z) • B)).mulVec (fun _ => 1)) i) *
          gaussExp k (fun Z => f_U ((((Real.sqrt t : ℝ) : ℂ) • C_Ω).mulVec (fun j => (Z j : ℂ)))) := by
      intro t ht
      have htz_mem : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) R_rad := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hzR : ‖z‖ ≤ R_rad := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        nlinarith [norm_nonneg z, ht.1, ht.2]
      have ⟨hΓt_sym, _, _, _, _, _⟩ := hpointwise ((t : ℂ) * z) htz_mem
      set Ωt := ((t : ℂ) * z) • B
      set Γt := (1 + Ωt)⁻¹ * Ωt
      set μt := Γt.mulVec (fun _ => 1)
      have hΩt_eq : Ωt = (t : ℂ) • Ω_z := by
        ext a b; simp [Ωt, Ω_z, Matrix.smul_apply, mul_assoc]
      have hΩt_sym : Ωtᵀ = Ωt := by rw [hΩt_eq, Matrix.transpose_smul, hΩz_sym]
      have hΩt_op : cMatOpNorm Ωt ≤ d / 2 := by
        rw [hΩt_eq, cMatOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have h1 : t * cMatOpNorm Ω_z ≤ 1 * (d / 2) := mul_le_mul ht.2 hΩz_op (cMatOpNorm_nonneg _) zero_le_one
        linarith
      let c_rt : ℂ := ((Real.sqrt t : ℝ) : ℂ)
      let Ct : Matrix (Fin k) (Fin k) ℂ := c_rt • C_Ω
      have hCt_cov : Ct * Ctᵀ = Ωt := by
        dsimp [Ct]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCΩ_cov, hΩt_eq]
        congr 1; dsimp [c_rt]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.1]
      have hCt_op : cMatOpNorm Ct ^ 2 = cMatOpNorm Ωt := by
        have h1 : cMatOpNorm Ct ^ 2 = t * cMatOpNorm Ω_z := by
          dsimp [Ct]
          rw [cMatOpNorm_smul, show ‖c_rt‖ = Real.sqrt t by
            dsimp [c_rt]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)],
            mul_pow, Real.sq_sqrt ht.1, hCΩ_op]
        have h2 : cMatOpNorm Ωt = t * cMatOpNorm Ω_z := by
          rw [hΩt_eq, cMatOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        rw [h1, h2]
      let AT := (exists_takagi_factor Γt hΓt_sym).choose
      have ⟨hAT_cov, hAT_op⟩ := takagiFactor_spec Γt hΓt_sym
      have hlem := lemma_3_1_gaussian_completion Ωt Ct AT hΩt_sym hCt_cov (δ_cut := d / 2) (by linarith)
        (by linarith) hΩt_op hCt_op (fun _ => 1) (fun _ => by norm_num)
        (by simpa [Γt, Matrix.diagonal_one, Matrix.mul_one] using hAT_cov)
        (by simpa [Γt, Matrix.diagonal_one, Matrix.mul_one] using hAT_op)
        f_U hfU_anal (C_f := Real.exp (k : ℝ)) (c_f := 1) (Real.exp_pos _).le zero_le_one
        (by linarith) hfU_bd
      have hprod_id : ∀ x : Fin k → ℂ,
          f_U x * Complex.exp (-(∑ i : Fin k, (1 : ℂ) * x i) + (1 / 2 : ℂ) * ∑ i : Fin k, x i * x i) =
          ∏ a ∈ U, (1 + gFunc (x a)) := fun x => by
        dsimp [f_U]
        have hexp_prod : Complex.exp (-(∑ i : Fin k, (1 : ℂ) * x i) + (1 / 2 : ℂ) * ∑ i : Fin k, x i * x i) =
            (∏ a ∈ U, Complex.exp (-x a + x a ^ 2 / 2)) * (∏ a ∈ Uᶜ, Complex.exp (-x a + x a ^ 2 / 2)) := by
          rw [Finset.prod_mul_prod_compl U, ← Complex.exp_sum]
          congr 1; rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun i _ => one_mul _
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp_prod]
        have hcancel : (∏ a ∈ Uᶜ, Complex.exp (x a - x a ^ 2 / 2)) * (∏ a ∈ Uᶜ, Complex.exp (-x a + x a ^ 2 / 2)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun a _ => by rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
        calc (∏ a ∈ U, (1 + x a)) * (∏ a ∈ Uᶜ, Complex.exp (x a - x a ^ 2 / 2)) *
              ((∏ a ∈ U, Complex.exp (-x a + x a ^ 2 / 2)) * (∏ a ∈ Uᶜ, Complex.exp (-x a + x a ^ 2 / 2)))
            = ((∏ a ∈ U, (1 + x a)) * (∏ a ∈ U, Complex.exp (-x a + x a ^ 2 / 2))) *
              ((∏ a ∈ Uᶜ, Complex.exp (x a - x a ^ 2 / 2)) * (∏ a ∈ Uᶜ, Complex.exp (-x a + x a ^ 2 / 2))) := by ring
          _ = ∏ a ∈ U, ((1 + x a) * Complex.exp (-x a + x a ^ 2 / 2)) := by rw [hcancel, mul_one, ← Finset.prod_mul_distrib]
          _ = ∏ a ∈ U, (1 + gFunc (x a)) := Finset.prod_congr rfl fun a _ => by dsimp [gFunc]; ring
      have hlem' : gaussExp k (fun Z => f_U (Ct.mulVec (fun j => (Z j : ℂ)))) =
          detInvSqrtOneAdd Ωt * Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, Γt.mulVec (fun _ => 1) i) *
            gaussExp k (fun Z => ∏ a ∈ U, (1 + gFunc (μt a + AT.mulVec (fun j => (Z j : ℂ)) a))) := by
        dsimp only at hlem
        have hD1 : Matrix.diagonal (fun _ : Fin k => (1 : ℂ) ^ 2) = 1 := by simp [Matrix.diagonal_one]
        rw [hD1, Matrix.mul_one] at hlem
        simp only [one_mul, Matrix.one_mulVec] at hlem
        have h2 : (fun Z : Fin k → ℝ =>
            f_U (fun i => μt i + AT.mulVec (fun j => (Z j : ℂ)) i) *
            Complex.exp (-(∑ i : Fin k, (μt i + AT.mulVec (fun j => (Z j : ℂ)) i)) +
              (1 / 2 : ℂ) * ∑ i : Fin k, (μt i + AT.mulVec (fun j => (Z j : ℂ)) i) *
                (μt i + AT.mulVec (fun j => (Z j : ℂ)) i))) =
            fun Z => ∏ a ∈ U, (1 + gFunc (μt a + AT.mulVec (fun j => (Z j : ℂ)) a)) := funext fun Z => by
          simpa only [one_mul] using hprod_id (fun i => μt i + AT.mulVec (fun j => (Z j : ℂ)) i)
        simpa only [Γt, μt] using hlem.trans (by rw [h2])
      -- Extract Z_t U t from hlem'!
      have hZt_val : Z_t U t = gaussExp k (fun Z => ∏ a ∈ U, (1 + gFunc (μt a + AT.mulVec (fun j => (Z j : ℂ)) a))) := by
        change (if h : Γtᵀ = Γt then complexGaussExp Γt h (fun x => ∏ a ∈ U, (1 + gFunc (μt a + x a))) else 1) = _
        simp only [hΓt_sym, ↓reduceDIte]; rfl
      rw [hZt_val]
      have hmul := congrArg (fun v : ℂ =>
        Complex.exp ((1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ωt) -
          (1 / 2 : ℂ) * ∑ i : Fin k, Γt.mulVec (fun _ => 1) i) * v) hlem'.symm
      dsimp [detInvSqrtOneAdd] at hmul
      have hinv : Complex.exp ((1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ωt) -
            (1 / 2 : ℂ) * ∑ i : Fin k, Γt.mulVec (fun _ => 1) i) *
          (Complex.exp (-(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ωt)) *
            Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, Γt.mulVec (fun _ => 1) i)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      rw [← mul_assoc, hinv, one_mul] at hmul
      exact hmul
    -- Prove continuity of the RHS on [0, 1]!
    refine ContinuousOn.congr ?_ hZt_eq
    refine ContinuousOn.mul ?_ ?_
    · -- Continuity of exp(½ tr Log(I + t Ω_z) - ½ 1ᵀ Γ(t) 1) on [0, 1]!
      have hcont_tr := continuousOn_trace_matLogOneAdd_smul Ω_z (r₀ := d / 2) (by positivity) (by linarith) hΩz_op
      have hcont_inv := fun i j => continuousOn_inv_one_add_smul_entry Ω_z (r₀ := d / 2) (by positivity) (by linarith) hΩz_op i j
      refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.mul (hcont_tr.congr fun t _ => by
          have hsm : ((t : ℂ) * z) • B = (t : ℂ) • Ω_z := by ext a b; simp [Ω_z, Matrix.smul_apply, mul_assoc]
          rw [hsm])
      · refine continuousOn_const.mul (continuousOn_finset_sum' _ fun i _ => ?_)
        have hrew : (fun t : ℝ => (((1 + ((t : ℂ) * z) • B)⁻¹ * (((t : ℂ) * z) • B)).mulVec (fun _ => 1)) i) =
            fun t : ℝ => ∑ j : Fin k, ∑ l : Fin k, (1 + (t : ℂ) • Ω_z)⁻¹ i l * ((t : ℂ) * Ω_z l j) := funext fun t => by
          have hsm : ((t : ℂ) * z) • B = (t : ℂ) • Ω_z := by ext a b; simp [Ω_z, Matrix.smul_apply, mul_assoc]
          rw [hsm]
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
        rw [hrew]
        exact continuousOn_finset_sum' _ fun j _ => continuousOn_finset_sum' _ fun l _ =>
          (hcont_inv i l).mul (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    · -- Continuity of t ↦ gaussExp k (fun Z => f_U ((√t • C_Ω) Z)) on [0, 1] by dominated convergence!
      dsimp [gaussExp]
      refine continuousOn_const.mul ?_
      have hdom : Integrable (fun Z : Fin k → ℝ => Real.exp (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin k, (Z j) ^ 2)) volume :=
        ((integrable_exp_neg_quad_add_lin (k := k) (c := 1 / 4) (L := 0) (by norm_num)).const_mul (Real.exp (k : ℝ))).congr
          (Filter.Eventually.of_forall fun _ => by simp)
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      refine MeasureTheory.continuous_of_dominated (bound := fun Z : Fin k → ℝ =>
          Real.exp (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin k, (Z j) ^ 2)) ?_ ?_ hdom ?_
      · intro ⟨t, ht⟩
        have hcont : Continuous (fun Z : Fin k → ℝ =>
            f_U ((((Real.sqrt t : ℝ) : ℂ) • C_Ω).mulVec (fun j => (Z j : ℂ))) *
              (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) := by
          have hfU_c : Continuous f_U := continuousOn_univ.mp hfU_anal.continuousOn
          have hmv_c : Continuous (fun Z : Fin k → ℝ => (((Real.sqrt t : ℝ) : ℂ) • C_Ω).mulVec (fun j => (Z j : ℂ))) :=
            continuous_pi fun i => by
              change Continuous (fun Z : Fin k → ℝ => ∑ j : Fin k, ((((Real.sqrt t : ℝ) : ℂ) • C_Ω) i j) * (Z j : ℂ))
              fun_prop
          exact (hfU_c.comp hmv_c).mul (by fun_prop)
        exact hcont.aestronglyMeasurable
      · intro ⟨t, ht⟩
        refine Filter.Eventually.of_forall fun Z => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 := hfU_bd ((((Real.sqrt t : ℝ) : ℂ) • C_Ω).mulVec (fun j => (Z j : ℂ)))
        have hsq : cVecNormSq ((((Real.sqrt t : ℝ) : ℂ) • C_Ω).mulVec (fun j => (Z j : ℂ))) ≤
            (d / 2) * ∑ j : Fin k, (Z j) ^ 2 := by
          have ha := cVecNormSq_mulVec_le (((Real.sqrt t : ℝ) : ℂ) • C_Ω) (fun j => (Z j : ℂ))
          have hZ : cVecNormSq (fun j : Fin k => (Z j : ℂ)) = ∑ j : Fin k, (Z j) ^ 2 := by simp [cVecNormSq]
          rw [hZ, cMatOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t),
            mul_pow, Real.sq_sqrt ht.1, hCΩ_op] at ha
          have ht1 : t * cMatOpNorm Ω_z ≤ d / 2 := by nlinarith [cMatOpNorm_nonneg Ω_z, ht.1, ht.2]
          exact ha.trans (mul_le_mul_of_nonneg_right ht1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        calc ‖f_U _‖ * Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2)
            ≤ (Real.exp (k : ℝ) * Real.exp (1 * ((d / 2) * ∑ j : Fin k, (Z j) ^ 2))) *
                Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
                (Real.exp_pos _).le)) (Real.exp_pos _).le
          _ = Real.exp (k : ℝ) * Real.exp ((d / 2 - 1 / 2) * ∑ j : Fin k, (Z j) ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin k, (Z j) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (Z j)]
      · refine Filter.Eventually.of_forall fun Z => ?_
        have hfU_c : Continuous f_U := continuousOn_univ.mp hfU_anal.continuousOn
        have hlin : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
            (((Real.sqrt t.1 : ℝ) : ℂ) • C_Ω).mulVec (fun j => (Z j : ℂ))) :=
          continuous_pi fun i => by
            change Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
              ∑ j : Fin k, (((Real.sqrt t.1 : ℝ) : ℂ) * C_Ω i j) * (Z j : ℂ))
            fun_prop
        exact (hfU_c.comp hlin).mul continuous_const
  -- Build telescoping sets S_i := Finset.univ.filter (·.1 < i) for i = 0..k!
  let S_pref : ℕ → Finset (Fin k) := fun i => Finset.univ.filter fun u : Fin k => u.1 < i
  have hS0 : S_pref 0 = ∅ := by ext u; simp [S_pref]
  have hSk : S_pref k = Finset.univ := by ext u; simp [S_pref]
  have hS_step : ∀ i : Fin k, (S_pref (i.1 + 1)).erase i = S_pref i.1 ∧ i ∈ S_pref (i.1 + 1) := by
    intro i; constructor
    · ext u; simp only [S_pref, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hlt⟩; have : u.1 ≠ i.1 := fun h => hne (Fin.ext h); omega
      · intro hlt; exact ⟨fun h => by rw [h] at hlt; omega, by omega⟩
    · simp [S_pref]
  -- Define continuous radial logarithm M(t) := -½ tr Log(I + t Ω_z) + ½ 1ᵀ Γ(t) 1 + ∑ i : Fin k, log(Z_t (S_{i+1}) t / Z_t (S_i) t)!
  let M_rad : ℝ → ℂ := fun t =>
    -(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd ((t : ℂ) • Ω_z)) +
    (1 / 2 : ℂ) * ∑ i : Fin k, (((1 + (t : ℂ) • Ω_z)⁻¹ * ((t : ℂ) • Ω_z)).mulVec (fun _ => 1)) i +
    ∑ i : Fin k, Complex.log (Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t)
  -- Check BBF ratio bound for every t ∈ [0, 1] and i : Fin k!
  have hrat_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin k,
      Z_t (S_pref i.1) t ≠ 0 ∧
      ‖Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t - 1‖ ≤ (4 * C4_cluster * Real.exp 1) * (Real.sqrt d) ^ 3 := by
    intro t ht i
    have htz_mem : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) R_rad := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hzR : ‖z‖ ≤ R_rad := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      nlinarith [norm_nonneg z, ht.1, ht.2]
    have ⟨hΓt_sym, hΓt_op, hΓt_row, hμt_bd, _, _⟩ := hpointwise ((t : ℂ) * z) htz_mem
    let Γt := (1 + ((t : ℂ) * z) • B)⁻¹ * (((t : ℂ) * z) • B)
    let μt := Γt.mulVec (fun _ => 1)
    have hbbf1 := bbf_cluster_ratio_bound Γt hΓt_sym hd_pos hd_le_72 hRinf_pos.le hΓt_op hΓt_row
      μt hμt_bd hsmall_tree (hsmall_root.trans (min_le_left _ _)) (S_pref i.1)
    have hbbf2 := bbf_cluster_ratio_bound Γt hΓt_sym hd_pos hd_le_72 hRinf_pos.le hΓt_op hΓt_row
      μt hμt_bd hsmall_tree (hsmall_root.trans (min_le_left _ _)) (S_pref (i.1 + 1))
    have hZ1 : Z_t (S_pref i.1) t = complexGaussExp Γt hΓt_sym (fun x => ∏ a ∈ S_pref i.1, (1 + gFunc (μt a + x a))) := by
      simp only [Z_t, Γt, μt, hΓt_sym, ↓reduceDIte]
    have hZ2 : Z_t (S_pref (i.1 + 1)) t = complexGaussExp Γt hΓt_sym (fun x => ∏ a ∈ S_pref (i.1 + 1), (1 + gFunc (μt a + x a))) := by
      simp only [Z_t, Γt, μt, hΓt_sym, ↓reduceDIte]
    rw [hZ1, hZ2]
    refine ⟨hbbf1.1, ?_⟩
    have h := hbbf2.2 i (hS_step i).2
    rwa [(hS_step i).1] at h
  -- Continuity of M_rad on [0, 1], M_rad 0 = 0, exp(M_rad t) = matchingPoly B (t * z)!
  have hM_cont : ContinuousOn M_rad (Set.Icc 0 1) := by
    have htr_c := continuousOn_trace_matLogOneAdd_smul Ω_z (r₀ := d / 2) (by positivity) (by linarith) hΩz_op
    have hinv_c := fun i j => continuousOn_inv_one_add_smul_entry Ω_z (r₀ := d / 2) (by positivity) (by linarith) hΩz_op i j
    refine ContinuousOn.add (ContinuousOn.add (continuousOn_const.mul htr_c) ?_) ?_
    · refine continuousOn_const.mul (continuousOn_finset_sum' _ fun i _ => ?_)
      have hrew : (fun t : ℝ => (((1 + (t : ℂ) • Ω_z)⁻¹ * ((t : ℂ) • Ω_z)).mulVec (fun _ => 1)) i) =
          fun t : ℝ => ∑ j : Fin k, ∑ l : Fin k, (1 + (t : ℂ) • Ω_z)⁻¹ i l * ((t : ℂ) * Ω_z l j) := funext fun t => by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
      rw [hrew]
      exact continuousOn_finset_sum' _ fun j _ => continuousOn_finset_sum' _ fun l _ =>
        (hinv_c i l).mul (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    · refine continuousOn_finset_sum' _ fun i _ => fun t ht => ?_
      have ⟨hne_i, hrat_i⟩ := hrat_t t ht i
      have hle_half : ‖Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t - 1‖ ≤ 1 / 2 :=
        hrat_i.trans (hsmall_root.trans (min_le_left _ _))
      have hslit : Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        have hre := Complex.abs_re_le_norm (Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t - 1)
        simp only [Complex.sub_re, Complex.one_re] at hre
        linarith [(abs_le.mp (hre.trans hle_half)).1]
      let q : ℝ → ℂ := fun s => Z_t (S_pref (i.1 + 1)) s / Z_t (S_pref i.1) s
      have hc_div : ContinuousWithinAt q (Set.Icc 0 1) t :=
        (hZt_cont _ t ht).div (hZt_cont _ t ht) hne_i
      have hclog : ContinuousAt Complex.log (q t) :=
        (Complex.hasDerivAt_log hslit).continuousAt
      exact hclog.comp_continuousWithinAt hc_div
  have hM0 : M_rad 0 = 0 := by
    have hZt0 : ∀ U : Finset (Fin k), Z_t U 0 = 1 := fun U => by
      have hsym0 : ((0 : Matrix (Fin k) (Fin k) ℂ)ᵀ = 0) := Matrix.transpose_zero
      dsimp only [Z_t]
      simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero, Matrix.mul_zero,
        Matrix.zero_mulVec, hsym0, ↓reduceDIte]
      unfold complexGaussExp
      let S0 := (exists_takagi_factor (0 : Matrix (Fin k) (Fin k) ℂ) hsym0).choose
      have ⟨_, hS0_op⟩ := takagiFactor_spec (0 : Matrix (Fin k) (Fin k) ℂ) hsym0
      change cMatOpNorm S0 ^ 2 = cMatOpNorm 0 at hS0_op
      have hS0_zero : S0 = 0 := by
        have h1 : cMatOpNorm S0 = 0 := by
          rw [cMatOpNorm_zero] at hS0_op; exact sq_eq_zero_iff.mp hS0_op
        ext a b
        exact norm_le_zero_iff.mp ((norm_entry_le_cMatOpNorm S0 a b).trans_eq h1)
      have hprod1 : (fun Z : Fin k → ℝ => ∏ a ∈ U, (1 + gFunc ((0 : Fin k → ℂ) a + S0.mulVec (fun j => (Z j : ℂ)) a))) =
          fun _ => (1 : ℂ) := funext fun Z => Finset.prod_eq_one fun a _ => by simp [hS0_zero, gFunc]
      change gaussExp k (fun Z => ∏ a ∈ U, (1 + gFunc ((0 : Fin k → ℂ) a + S0.mulVec (fun j => (Z j : ℂ)) a))) = 1
      rw [hprod1]
      exact gaussExp_const_one k
    simp [M_rad, matLogOneAdd_zero, hZt0]
  have hM_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (M_rad t) = matchingPoly B ((t : ℂ) * z) := by
    intro t ht
    have htz_mem : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) R_rad := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hzR : ‖z‖ ≤ R_rad := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      nlinarith [norm_nonneg z, ht.1, ht.2]
    have ⟨hΓt_sym, _, _, _, _, _⟩ := hpointwise ((t : ℂ) * z) htz_mem
    have hΩt_lt : cMatOpNorm (((t : ℂ) * z) • B) < 1 / 16 := by
      have h1 : ((t : ℂ) * z) • B = (t : ℂ) • Ω_z := by ext a b; simp [Ω_z, Matrix.smul_apply, mul_assoc]
      rw [h1, cMatOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h2 : t * cMatOpNorm Ω_z ≤ 1 * (d / 2) := mul_le_mul ht.2 hΩz_op (cMatOpNorm_nonneg _) zero_le_one
      linarith
    set Ωt := ((t : ℂ) * z) • B
    set Γt := (1 + Ωt)⁻¹ * Ωt
    let AT := (exists_takagi_factor Γt hΓt_sym).choose
    have ⟨hAT_cov, hAT_op⟩ := takagiFactor_spec Γt hΓt_sym
    have hrep := theorem_3_2_part_i B ((t : ℂ) * z) hB.symm hB.diag_zero hΩt_lt AT hAT_cov hAT_op
    rw [hrep]
    dsimp [M_rad, detInvSqrtOneAdd]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_sum]
    have hΩt_eq' : t • Ω_z = Ωt := by ext a b; simp [Ωt, Ω_z, Matrix.smul_apply, Complex.real_smul, mul_assoc]
    rw [hΩt_eq']
    congr 1
    -- Telescoping product ∏ i : Fin k, exp(log(Z_t (S_{i+1}) t / Z_t (S_i) t)) = Z_t univ t!
    have hexp_term : ∀ i : Fin k,
        Complex.exp (Complex.log (Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t)) =
          Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t := fun i => by
      have ⟨_, hrat⟩ := hrat_t t ht i
      have hle_half : ‖Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t - 1‖ ≤ 1 / 2 :=
        hrat.trans (hsmall_root.trans (min_le_left _ _))
      have hne_q : Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hle_half; linarith
      exact Complex.exp_log hne_q
    simp_rw [hexp_term]
    have hZ0 : Z_t ∅ t = 1 := by
      change (if h : Γtᵀ = Γt then complexGaussExp Γt h
        (fun x => ∏ a ∈ (∅ : Finset (Fin k)), (1 + gFunc ((Γt.mulVec (fun _ => 1)) a + x a))) else 1) = 1
      simp only [hΓt_sym, ↓reduceDIte, Finset.prod_empty]
      exact gaussExp_const_one k
    have htele : ∏ i : Fin k, (Z_t (S_pref (i.1 + 1)) t / Z_t (S_pref i.1) t) = Z_t (S_pref k) t / Z_t (S_pref 0) t := by
      have hgen : ∀ n : ℕ, n ≤ k →
          ∏ i ∈ Finset.range n, (Z_t (S_pref (i + 1)) t / Z_t (S_pref i) t) =
            Z_t (S_pref n) t / Z_t (S_pref 0) t := by
        intro n
        induction n with
        | zero =>
          intro _; simp only [Finset.range_zero, Finset.prod_empty, hS0, hZ0, div_one]
        | succ n ihn =>
          intro hnk
          rw [Finset.prod_range_succ, ihn (by omega)]
          have ⟨hne_n, _⟩ := hrat_t t ht ⟨n, by omega⟩
          field_simp [hne_n]
      rw [← hgen k le_rfl]
      exact (Fin.prod_univ_eq_prod_range (fun i => Z_t (S_pref (i + 1)) t / Z_t (S_pref i) t) k)
    rw [htele, hSk, hS0, hZ0, div_one]
    change (if h : Γtᵀ = Γt then complexGaussExp Γt h (fun x => ∏ a : Fin k, (1 + gFunc ((Γt.mulVec (fun _ => 1)) a + x a))) else 1) = _
    simp only [hΓt_sym, ↓reduceDIte]; rfl
  -- By uniqueness along the radial ray, logRB z = M_rad 1!
  have hlog_eq : logRB z = M_rad 1 := hLuniq z hz M_rad hM_cont hM0 hM_exp
  rw [hlog_eq]
  -- Bound ‖M_rad 1‖ ≤ (ε/4) k + (ε/4) k + k * (2 * (ε/12)) ≤ ε * k!
  have ⟨_, _, _, _, htr_eps, hquad_eps⟩ := hpointwise z hz
  have hlog_1p : ∀ w : ℂ, ‖w - 1‖ ≤ 1 / 2 → ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by
    intro w hw
    -- Use Complex.norm_log_one_add_le or radial integral of (1 + s (w - 1))⁻¹!
    set u := w - 1
    have hw_eq : w = 1 + u := by dsimp [u]; ring
    rw [hw_eq]
    have hu : ‖u‖ ≤ 1 / 2 := hw
    have hlog_int : Complex.log (1 + u) = ∫ s in (0 : ℝ)..1, u / (1 + (s : ℂ) * u) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Complex.log (1 + (t : ℂ) * u)) (u / (1 + (s : ℂ) * u)) s := fun s hs => by
        have hs0 : 0 ≤ s := (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs : s ∈ Set.Icc (0 : ℝ) 1).1
        have hs1 : s ≤ 1 := (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs : s ∈ Set.Icc (0 : ℝ) 1).2
        have hslit : 1 + (s : ℂ) * u ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]; nlinarith [norm_nonneg u]
          have hre := Complex.abs_re_le_norm ((s : ℂ) * u)
          simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp (hre.trans h1)).1]
        have hlin : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * u) u s := by
          have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * u) u s := by
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
              (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u
          exact h0.const_add (1 : ℂ)
        exact ((Complex.hasDerivAt_log hslit).comp s hlin).congr_deriv (by rw [mul_comm, ← div_eq_mul_inv])
      have hcont : ContinuousOn (fun s : ℝ => u / (1 + (s : ℂ) * u)) (Set.Icc 0 1) := by
        refine continuousOn_const.div (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
        intro s hs h0
        have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [norm_nonneg u, hs.1, hs.2]
        have h2 : ‖1 + (s : ℂ) * u‖ ≥ 1 / 2 := by
          have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
          rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
        rw [h0, norm_zero] at h2; linarith
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      simpa using hFTC.symm
    rw [hlog_int]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖u / (1 + (s : ℂ) * u)‖ ≤ 2 * ‖u‖ := fun s hs => by
      have hs0 : 0 ≤ s := (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs : s ∈ Set.Ioc (0 : ℝ) 1).1.le
      have hs1 : s ≤ 1 := (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs : s ∈ Set.Ioc (0 : ℝ) 1).2
      have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]; nlinarith [norm_nonneg u]
      have h2 : (1 / 2 : ℝ) ≤ ‖1 + (s : ℂ) * u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
        rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
      rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2 * ‖u‖) hpt
    simpa using hle
  dsimp [M_rad]
  simp only [one_smul]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_sum_le _ _)).trans ?_
  have h1 : ‖-(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ω_z)‖ ≤ (ε / 4) * (k : ℝ) := by
    rw [neg_mul, norm_neg]; exact htr_eps
  have h2 : ‖(1 / 2 : ℂ) * ∑ i : Fin k, (((1 + Ω_z)⁻¹ * Ω_z).mulVec (fun _ => 1)) i‖ ≤ (ε / 4) * (k : ℝ) :=
    hquad_eps
  have h3 : ∑ i : Fin k, ‖Complex.log (Z_t (S_pref (i.1 + 1)) 1 / Z_t (S_pref i.1) 1)‖ ≤ (ε / 6) * (k : ℝ) := by
    calc ∑ i : Fin k, ‖Complex.log (Z_t (S_pref (i.1 + 1)) 1 / Z_t (S_pref i.1) 1)‖
        ≤ ∑ _i : Fin k, (ε / 6) := Finset.sum_le_sum fun i _ => by
          have ⟨_, hrat⟩ := hrat_t 1 ⟨zero_le_one, le_rfl⟩ i
          have hle1 : ‖Z_t (S_pref (i.1 + 1)) 1 / Z_t (S_pref i.1) 1 - 1‖ ≤ 1 / 2 :=
            hrat.trans (hsmall_root.trans (min_le_left _ _))
          have hle2 : ‖Z_t (S_pref (i.1 + 1)) 1 / Z_t (S_pref i.1) 1 - 1‖ ≤ ε / 12 :=
            hrat.trans (hsmall_root.trans (min_le_right _ _))
          exact (hlog_1p _ hle1).trans (by linarith)
      _ = (ε / 6) * (k : ℝ) := by simp [mul_comm]
  have hεk : 0 ≤ ε * (k : ℝ) := by positivity
  linarith

end StsE2E
