module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Permanent Inequalities & Birkhoff–von Neumann Decomposition (`StsE2E.PermanentAndBregman`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves all three foundational inequalities from first principles (zero external hypotheses):
1. **Carlen–Lieb–Loss Permanent Inequality** (`carlen_lieb_loss_permanent`,
   `carlen_lieb_loss_permanent_complex`): for every `n × n` real or complex matrix `A`,
   `|perm(A)| ≤ (n! / n^{n/2}) · ∏_i ‖row_i(A)‖₂`, proved via compactness + two-row symmetrization.
2. **Shannon Entropy Chain Rule, Rank Uniformity, Brégman's Permanent Inequality, and
   Kahn–Lovász Matching Bound** (`master_weighted_entropy_chain_rule`, `sum_perm_afterCount`,
   `sum_perm_beforeCount`, `bregman_permanent_log_ineq`, `bregman_permanent_ineq`,
   `kahn_lovasz_pm_log_ineq`, `kahn_lovasz_pm_ineq`).
3. **Birkhoff–von Neumann Theorem & Substochastic Completion** (`birkhoff_von_neumann_scaled`,
   `birkhoff_substochastic_decomp`): every zero-diagonal doubly substochastic matrix is a convex
   combination of fixed-point-free partial permutation matrices, proved via Hall's Marriage Theorem.
-/

@[expose] public section

namespace StsE2E

open Finset

/-! ### Part 1: Permanent & Carlen–Lieb–Loss Permanent Inequality (Theorem 1.1 of math/0508096) -/

/-- The matrix permanent `perm(A) = ∑_{σ ∈ S_n} ∏_{i=1}^n A_{i, σ(i)}`. -/
def perm {n : ℕ} {R : Type*} [CommSemiring R] (A : Fin n → Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)

theorem perm_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ perm A :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hA i _

theorem abs_perm_le_perm_abs {n : ℕ} (A : Fin n → Fin n → ℝ) :
    |perm A| ≤ perm (fun i j => |A i j|) := by
  unfold perm
  calc
    |∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)|
        ≤ ∑ σ : Equiv.Perm (Fin n), |∏ i : Fin n, A i (σ i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |A i (σ i)| := by
          apply Finset.sum_congr rfl; intro σ _; exact Finset.abs_prod _ _

theorem norm_perm_le_perm_norm {n : ℕ} (A : Fin n → Fin n → ℂ) :
    ‖perm A‖ ≤ perm (fun i j => ‖A i j‖) := by
  unfold perm
  calc
    ‖∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖∏ i : Fin n, A i (σ i)‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ‖A i (σ i)‖ := by
          apply Finset.sum_congr rfl; intro σ _; exact norm_prod _ _

theorem perm_row_scale {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → R) (A : Fin n → Fin n → R) :
    perm (fun i j => c i * A i j) = (∏ i : Fin n, c i) * perm A := by
  unfold perm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib]

theorem perm_const_rows {n : ℕ} (v : Fin n → ℝ) :
    perm (fun _ j => v j) = (Nat.factorial n : ℝ) * ∏ j : Fin n, v j := by
  unfold perm
  have hterm : ∀ σ : Equiv.Perm (Fin n), (∏ i : Fin n, v (σ i)) = ∏ j : Fin n, v j := fun σ =>
    Equiv.prod_comp σ v
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private theorem continuous_perm (n : ℕ) : Continuous (perm (n := n) (R := ℝ)) := by
  unfold perm
  fun_prop

private def replaceTwo {n : ℕ} (U : Fin n → Fin n → ℝ) (p q : Fin n) (u v : Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun r => if r = p then u else if r = q then v else U r

private theorem perm_replaceTwo_bilinear {n : ℕ} (U : Fin n → Fin n → ℝ)
    {p q : Fin n} (hpq : p ≠ q) (u v : Fin n → ℝ) :
    let B : Fin n → Fin n → ℝ := fun a b =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ p = a ∧ σ q = b),
        ∏ r ∈ (Finset.univ.erase p).erase q, U r (σ r)
    perm (replaceTwo U p q u v) = ∑ a : Fin n, ∑ b : Fin n, u a * B a b * v b := by
  intro B
  unfold perm
  have hgroup :
      (∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, replaceTwo U p q u v r (σ r)) =
        ∑ ab : Fin n × Fin n,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ p, σ q) = ab),
            ∏ r : Fin n, replaceTwo U p q u v r (σ r) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => (σ p, σ q))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hgroup, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ p, σ q) = (a, b)) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ p = a ∧ σ q = b) := by
    ext σ; simp [Prod.mk.injEq]
  rw [hfilt]
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ p = a ∧ σ q = b),
      (∏ r : Fin n, replaceTwo U p q u v r (σ r)) =
        u a * (∏ r ∈ (Finset.univ.erase p).erase q, U r (σ r)) * v b := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hsp, hsq⟩
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    rw [← Finset.mul_prod_erase _ _ hq_mem]
    have hp_val : replaceTwo U p q u v p (σ p) = u a := by simp [replaceTwo, hsp]
    have hq_val : replaceTwo U p q u v q (σ q) = v b := by simp [replaceTwo, hpq.symm, hsq]
    have hrest : (∏ r ∈ (Finset.univ.erase p).erase q, replaceTwo U p q u v r (σ r)) =
        ∏ r ∈ (Finset.univ.erase p).erase q, U r (σ r) := by
      apply Finset.prod_congr rfl
      intro r hr
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [replaceTwo, hrp, hrq]
    rw [hp_val, hq_val, hrest]; ring
  rw [Finset.sum_congr rfl hterm]
  dsimp only [B]
  rw [Finset.mul_sum, Finset.sum_mul]

private theorem perm_replaceTwo_B_symm {n : ℕ} (U : Fin n → Fin n → ℝ)
    {p q : Fin n} (_hpq : p ≠ q) (a b : Fin n) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ p = a ∧ σ q = b),
        ∏ r ∈ (Finset.univ.erase p).erase q, U r (σ r)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ p = b ∧ σ q = a),
        ∏ r ∈ (Finset.univ.erase p).erase q, U r (σ r) := by
  let sw : Equiv.Perm (Fin n) := Equiv.swap p q
  refine Finset.sum_bij (fun σ _ => σ * sw) ?_ ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hsp, hsq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [sw, Equiv.Perm.mul_apply, hsq]
    · simp [sw, Equiv.Perm.mul_apply, hsp]
  · intro σ₁ _ σ₂ _ h
    exact mul_right_cancel h
  · intro τ hτ
    rcases (Finset.mem_filter.mp hτ).2 with ⟨htp, htq⟩
    refine ⟨τ * sw, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [sw, Equiv.Perm.mul_apply, htq]
      · simp [sw, Equiv.Perm.mul_apply, htp]
    · simp [sw, mul_assoc]
  · intro σ _
    apply Finset.prod_congr rfl
    intro r hr
    have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [sw, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrp hrq]

private theorem sqrt_pow_eq_rpow_half (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x) ^ n = x ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; ring

/-- Equality in Cauchy–Schwarz on the unit sphere: if `‖x‖ = 1`, `⟨x, v⟩ = m > 0`, and
    `⟨u, v⟩ ≤ m` for every unit vector `u`, then `v = m • x`. -/
private theorem unit_max_linear_eq {n : ℕ} (m : ℝ) (hm : 0 < m)
    (x v : Fin n → ℝ) (hx : ∑ a : Fin n, (x a) ^ 2 = 1)
    (hxv : ∑ a : Fin n, x a * v a = m)
    (hbound : ∀ u : Fin n → ℝ, (∑ a : Fin n, (u a) ^ 2 = 1) → ∑ a : Fin n, u a * v a ≤ m) :
    ∀ a : Fin n, v a = m * x a := by
  set R : ℝ := Real.sqrt (∑ a : Fin n, (v a) ^ 2)
  have hCS : (∑ a : Fin n, x a * v a) ^ 2 ≤
      (∑ a : Fin n, (x a) ^ 2) * (∑ a : Fin n, (v a) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v
  rw [hxv, hx, one_mul] at hCS
  have hR_ge : m ≤ R := by
    rw [← Real.sqrt_sq (le_of_lt hm)]
    exact Real.sqrt_le_sqrt hCS
  have hR_pos : 0 < R := lt_of_lt_of_le hm hR_ge
  have hR_sq : ∑ a : Fin n, (v a) ^ 2 = R ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg (v a))).symm
  let u : Fin n → ℝ := fun a => v a / R
  have hu_unit : ∑ a : Fin n, (u a) ^ 2 = 1 := by
    dsimp only [u]
    have : ∑ a : Fin n, (v a / R) ^ 2 = (∑ a : Fin n, (v a) ^ 2) / R ^ 2 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
    rw [this, hR_sq, div_self (ne_of_gt (sq_pos_of_pos hR_pos))]
  have hR_le : R ≤ m := by
    have h1 : ∑ a : Fin n, u a * v a = R := by
      dsimp only [u]
      have : ∑ a : Fin n, (v a / R) * v a = (∑ a : Fin n, (v a) ^ 2) / R := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
      rw [this, hR_sq, sq, mul_div_cancel_right₀ _ (ne_of_gt hR_pos)]
    rw [← h1]
    exact hbound u hu_unit
  have hR_eq : R = m := le_antisymm hR_le hR_ge
  have hdiff_zero : ∑ a : Fin n, (v a - m * x a) ^ 2 = 0 := by
    have hexp : ∀ a : Fin n, (v a - m * x a) ^ 2 =
        (v a) ^ 2 - 2 * m * (x a * v a) + m ^ 2 * (x a) ^ 2 := fun a => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hR_sq, hR_eq, hxv, hx]
    ring
  intro a
  have hsq0 : (v a - m * x a) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hdiff_zero a (Finset.mem_univ a)
  linarith [sq_eq_zero_iff.mp hsq0]

/-- Carlen–Lieb–Loss permanent inequality on nonnegative unit-row matrices (Theorem 1.1 of
    `math/0508096`), proved from first principles via compactness and two-row symmetrization. -/
theorem carlen_lieb_loss_unit_nonneg {n : ℕ} (hn : 1 ≤ n) (U : Fin n → Fin n → ℝ)
    (hnonneg : ∀ i j, 0 ≤ U i j) (hunit : ∀ i, ∑ j : Fin n, (U i j) ^ 2 = 1) :
    perm U ≤ (Nat.factorial n : ℝ) / ((n : ℝ) ^ ((n : ℝ) / 2)) := by
  let S : Set (Fin n → Fin n → ℝ) :=
    { M | (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j : Fin n, (M i j) ^ 2 = 1) }
  have hU_mem : U ∈ S := ⟨hnonneg, hunit⟩
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) := by
    intro M hM i _ j _
    refine ⟨hM.1 i j, ?_⟩
    have hsq : (M i j) ^ 2 ≤ 1 := by
      rw [← hM.2 i]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (M i k)) (Finset.mem_univ j)
    nlinarith [hM.1 i j]
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { M : Fin n → Fin n → ℝ | ∀ i j, 0 ≤ M i j } := by
      have : { M : Fin n → Fin n → ℝ | ∀ i j, 0 ≤ M i j } =
          ⋂ i : Fin n, ⋂ j : Fin n, { M | (0 : ℝ) ≤ M i j } := by ext M; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed { M : Fin n → Fin n → ℝ | ∀ i, ∑ j : Fin n, (M i j) ^ 2 = 1 } := by
      have : { M : Fin n → Fin n → ℝ | ∀ i, ∑ j : Fin n, (M i j) ^ 2 = 1 } =
          ⋂ i : Fin n, { M | ∑ j : Fin n, (M i j) ^ 2 = 1 } := by ext M; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
      fun_prop
    exact h1.inter h2
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      hS_closed hS_sub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let U_unif : Fin n → Fin n → ℝ := fun _ _ => 1 / Real.sqrt (n : ℝ)
  have hUnif_mem : U_unif ∈ S := by
    refine ⟨fun _ _ => by positivity, fun _ => ?_⟩
    simp only [U_unif, one_div, inv_pow, Real.sq_sqrt (le_of_lt hn_pos),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hn_pos)
  have hUnif_perm : perm U_unif = (Nat.factorial n : ℝ) / ((n : ℝ) ^ ((n : ℝ) / 2)) := by
    change perm (fun _ j => 1 / Real.sqrt (n : ℝ)) = _
    rw [perm_const_rows, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_div, inv_pow, sqrt_pow_eq_rpow_half (n : ℝ) (le_of_lt hn_pos) n, ← div_eq_mul_inv]
  have hUnif_pos : 0 < perm U_unif := by
    rw [hUnif_perm]
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpow : (0 : ℝ) < (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    exact div_pos hfac hpow
  obtain ⟨U₀, hU₀_mem, hU₀_max⟩ :=
    hS_compact.exists_isMaxOn ⟨U_unif, hUnif_mem⟩ (continuous_perm n).continuousOn
  set m : ℝ := perm U₀
  have hm_ge : ∀ M ∈ S, perm M ≤ m := fun M hM => hU₀_max hM
  have hm_pos : 0 < m := lt_of_lt_of_le hUnif_pos (hm_ge U_unif hUnif_mem)
  let S_max : Set (Fin n → Fin n → ℝ) := S ∩ { M | perm M = m }
  have hSmax_closed : IsClosed S_max :=
    hS_closed.inter (isClosed_eq (continuous_perm n) continuous_const)
  have hSmax_compact : IsCompact S_max :=
    hS_compact.of_isClosed_subset hSmax_closed Set.inter_subset_left
  let entrySum : (Fin n → Fin n → ℝ) → ℝ := fun M => ∑ i : Fin n, ∑ j : Fin n, M i j
  have hcont_es : Continuous entrySum := by
    dsimp only [entrySum]; fun_prop
  obtain ⟨Ustar, hUstar_mem, hUstar_max⟩ :=
    hSmax_compact.exists_isMaxOn ⟨U₀, hU₀_mem, rfl⟩ hcont_es.continuousOn
  rcases hUstar_mem with ⟨hUstar_S, hUstar_perm⟩
  have hrows_eq : ∀ p q : Fin n, Ustar p = Ustar q := by
    intro p q
    by_cases hpq : p = q
    · rw [hpq]
    let B : Fin n → Fin n → ℝ := fun a b =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ p = a ∧ σ q = b),
        ∏ r ∈ (Finset.univ.erase p).erase q, Ustar r (σ r)
    have hB_nonneg : ∀ a b, 0 ≤ B a b := fun a b =>
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun r _ => hUstar_S.1 r _
    have hB_symm : ∀ a b, B a b = B b a := fun a b => perm_replaceTwo_B_symm Ustar hpq a b
    have hbilin : ∀ u v : Fin n → ℝ,
        perm (replaceTwo Ustar p q u v) = ∑ a : Fin n, ∑ b : Fin n, u a * B a b * v b :=
      fun u v => perm_replaceTwo_bilinear Ustar hpq u v
    have hB_le_m : ∀ u v : Fin n → ℝ,
        (∑ a : Fin n, (u a) ^ 2 = 1) → (∑ b : Fin n, (v b) ^ 2 = 1) →
        ∑ a : Fin n, ∑ b : Fin n, u a * B a b * v b ≤ m := by
      intro u v hu hv
      have hmem : replaceTwo Ustar p q (fun a => |u a|) (fun b => |v b|) ∈ S := by
        refine ⟨?_, ?_⟩
        · intro r j
          dsimp only [replaceTwo]
          split_ifs
          · exact abs_nonneg _
          · exact abs_nonneg _
          · exact hUstar_S.1 r j
        · intro r
          dsimp only [replaceTwo]
          split_ifs
          · simp only [sq_abs]; exact hu
          · simp only [sq_abs]; exact hv
          · exact hUstar_S.2 r
      have hbound : perm (replaceTwo Ustar p q (fun a => |u a|) (fun b => |v b|)) ≤ m :=
        hm_ge _ hmem
      rw [hbilin] at hbound
      calc
        ∑ a : Fin n, ∑ b : Fin n, u a * B a b * v b
            ≤ ∑ a : Fin n, ∑ b : Fin n, |u a| * B a b * |v b| := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              have h1 : u a * v b ≤ |u a| * |v b| := by
                rw [← abs_mul]; exact le_abs_self _
              have h2 := mul_le_mul_of_nonneg_left h1 (hB_nonneg a b)
              linarith
        _ ≤ m := hbound
    set x : Fin n → ℝ := Ustar p
    set y : Fin n → ℝ := Ustar q
    have hx_unit : ∑ a : Fin n, (x a) ^ 2 = 1 := hUstar_S.2 p
    have hy_unit : ∑ b : Fin n, (y b) ^ 2 = 1 := hUstar_S.2 q
    have hx_nonneg : ∀ a, 0 ≤ x a := hUstar_S.1 p
    have hy_nonneg : ∀ b, 0 ≤ y b := hUstar_S.1 q
    have hrep_self : replaceTwo Ustar p q x y = Ustar := by
      funext r j
      dsimp only [replaceTwo, x, y]
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; rfl
      · rfl
    let By : Fin n → ℝ := fun a => ∑ b : Fin n, B a b * y b
    let Bx : Fin n → ℝ := fun b => ∑ a : Fin n, B a b * x a
    have hBy_dot : ∀ u : Fin n → ℝ,
        ∑ a : Fin n, u a * By a = ∑ a : Fin n, ∑ b : Fin n, u a * B a b * y b := by
      intro u
      apply Finset.sum_congr rfl; intro a _
      dsimp only [By]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
    have hBx_dot : ∀ v : Fin n → ℝ,
        ∑ b : Fin n, v b * Bx b = ∑ a : Fin n, ∑ b : Fin n, x a * B a b * v b := by
      intro v
      have h1 : ∑ b : Fin n, v b * Bx b = ∑ b : Fin n, ∑ a : Fin n, x a * B a b * v b := by
        apply Finset.sum_congr rfl; intro b _
        dsimp only [Bx]; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [h1, Finset.sum_comm]
    have hxBy : ∑ a : Fin n, x a * By a = m := by
      rw [hBy_dot, ← hbilin x y, hrep_self, hUstar_perm]
    have hyBx : ∑ b : Fin n, y b * Bx b = m := by
      rw [hBx_dot, ← hbilin x y, hrep_self, hUstar_perm]
    have hBy_eq : ∀ a : Fin n, By a = m * x a :=
      unit_max_linear_eq m hm_pos x By hx_unit hxBy
        (fun u hu => by rw [hBy_dot]; exact hB_le_m u y hu hy_unit)
    have hBx_eq : ∀ b : Fin n, Bx b = m * y b :=
      unit_max_linear_eq m hm_pos y Bx hy_unit hyBx
        (fun v hv => by rw [hBx_dot]; exact hB_le_m x v hx_unit hv)
    -- Two-row symmetrization z = (x + y) / ‖x + y‖
    have hxy_nonneg : 0 ≤ ∑ a : Fin n, x a * y a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hx_nonneg a) (hy_nonneg a)
    have hsum_sq_xy : ∑ a : Fin n, (x a + y a) ^ 2 = 2 + 2 * ∑ a : Fin n, x a * y a := by
      have hexp : ∀ a : Fin n, (x a + y a) ^ 2 = (x a) ^ 2 + (y a) ^ 2 + 2 * (x a * y a) :=
        fun a => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hx_unit, hy_unit]; ring
    set s_norm : ℝ := Real.sqrt (∑ a : Fin n, (x a + y a) ^ 2)
    have hsnorm_sq : s_norm ^ 2 = ∑ a : Fin n, (x a + y a) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have hsnorm_pos : 0 < s_norm := Real.sqrt_pos.mpr (by linarith)
    let z : Fin n → ℝ := fun a => (x a + y a) / s_norm
    have hz_nonneg : ∀ a, 0 ≤ z a := fun a =>
      div_nonneg (add_nonneg (hx_nonneg a) (hy_nonneg a)) (le_of_lt hsnorm_pos)
    have hz_unit : ∑ a : Fin n, (z a) ^ 2 = 1 := by
      dsimp only [z]
      have : ∑ a : Fin n, ((x a + y a) / s_norm) ^ 2 =
          (∑ a : Fin n, (x a + y a) ^ 2) / s_norm ^ 2 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
      rw [this, ← hsnorm_sq, div_self (ne_of_gt (sq_pos_of_pos hsnorm_pos))]
    let Unew := replaceTwo Ustar p q z z
    have hUnew_S : Unew ∈ S := by
      refine ⟨?_, ?_⟩
      · intro r j
        dsimp only [Unew, replaceTwo]
        split_ifs
        · exact hz_nonneg j
        · exact hz_nonneg j
        · exact hUstar_S.1 r j
      · intro r
        dsimp only [Unew, replaceTwo]
        split_ifs
        · exact hz_unit
        · exact hz_unit
        · exact hUstar_S.2 r
    have hUnew_perm : perm Unew = m := by
      dsimp only [Unew]
      rw [hbilin z z]
      have h1 : ∑ a : Fin n, ∑ b : Fin n, z a * B a b * z b =
          (∑ a : Fin n, (x a + y a) * (∑ b : Fin n, B a b * (x b + y b))) / s_norm ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro b _
        dsimp only [z]; ring
      rw [h1]
      have hinner : ∀ a : Fin n, ∑ b : Fin n, B a b * (x b + y b) = m * (x a + y a) := by
        intro a
        have hsplit : ∑ b : Fin n, B a b * (x b + y b) =
            (∑ b : Fin n, B b a * x b) + (∑ b : Fin n, B a b * y b) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro b _
          rw [hB_symm b a]; ring
        rw [hsplit]
        change Bx a + By a = m * (x a + y a)
        rw [hBx_eq a, hBy_eq a]; ring
      simp_rw [hinner]
      have hnum : ∑ a : Fin n, (x a + y a) * (m * (x a + y a)) =
          m * ∑ a : Fin n, (x a + y a) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hnum, ← hsnorm_sq, mul_div_cancel_right₀ _ (ne_of_gt (sq_pos_of_pos hsnorm_pos))]
    have hUnew_max : entrySum Unew ≤ entrySum Ustar := hUstar_max ⟨hUnew_S, hUnew_perm⟩
    have hes_diff :
        entrySum Unew - entrySum Ustar =
          2 * (∑ a : Fin n, z a) - ((∑ a : Fin n, x a) + ∑ a : Fin n, y a) := by
      dsimp only [entrySum, Unew]
      have hq_mem : q ∈ Finset.univ.erase p :=
        Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ hq_mem]
      conv_lhs =>
        arg 2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ hq_mem]
      have hrest :
          (∑ r ∈ (Finset.univ.erase p).erase q, ∑ j : Fin n, replaceTwo Ustar p q z z r j) =
            ∑ r ∈ (Finset.univ.erase p).erase q, ∑ j : Fin n, Ustar r j := by
        apply Finset.sum_congr rfl; intro r hr
        have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
        have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        apply Finset.sum_congr rfl; intro j _
        simp [replaceTwo, hrp, hrq]
      have hp_new : ∑ j : Fin n, replaceTwo Ustar p q z z p j = ∑ j : Fin n, z j := by
        simp [replaceTwo]
      have hq_new : ∑ j : Fin n, replaceTwo Ustar p q z z q j = ∑ j : Fin n, z j := by
        simp [replaceTwo, Ne.symm hpq]
      rw [hrest, hp_new, hq_new]
      change (∑ j : Fin n, z j) + ((∑ j : Fin n, z j) + _) -
        ((∑ j : Fin n, x j) + ((∑ j : Fin n, y j) + _)) = _
      ring
    have hz_sum : ∑ a : Fin n, z a = (∑ a : Fin n, (x a + y a)) / s_norm := by
      dsimp only [z]; rw [Finset.sum_div]
    have hsum_xy_pos : 0 < ∑ a : Fin n, (x a + y a) := by
      have hx1 : 1 ≤ ∑ a : Fin n, x a := by
        rw [← hx_unit]
        refine Finset.sum_le_sum fun a _ => ?_
        have hle1 : x a ≤ 1 := (hS_sub hUstar_S p (Set.mem_univ p) a (Set.mem_univ a)).2
        nlinarith [hx_nonneg a]
      have hy0 : 0 ≤ ∑ a : Fin n, y a := Finset.sum_nonneg fun a _ => hy_nonneg a
      rw [Finset.sum_add_distrib]
      linarith
    have h2_le_snorm : 2 ≤ s_norm := by
      have hle0 : 2 * ((∑ a : Fin n, (x a + y a)) / s_norm) ≤ ∑ a : Fin n, (x a + y a) := by
        have h1 : 2 * (∑ a : Fin n, z a) ≤ (∑ a : Fin n, x a) + ∑ a : Fin n, y a := by
          linarith [hes_diff, hUnew_max]
        rwa [hz_sum, ← Finset.sum_add_distrib] at h1
      have hle1 : (2 * ∑ a : Fin n, (x a + y a)) / s_norm ≤ ∑ a : Fin n, (x a + y a) := by
        linarith [mul_div_assoc (2 : ℝ) (∑ a : Fin n, (x a + y a)) s_norm]
      have hmul := (div_le_iff₀ hsnorm_pos).mp hle1
      nlinarith
    have hdot_ge : 1 ≤ ∑ a : Fin n, x a * y a := by
      have h4 : 4 ≤ s_norm ^ 2 := by nlinarith
      linarith [hsnorm_sq, hsum_sq_xy]
    have hdiff_le : ∑ a : Fin n, (x a - y a) ^ 2 ≤ 0 := by
      have hexp : ∀ a : Fin n, (x a - y a) ^ 2 = (x a) ^ 2 + (y a) ^ 2 - 2 * (x a * y a) :=
        fun a => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hx_unit, hy_unit]
      linarith
    have hdiff_eq : ∑ a : Fin n, (x a - y a) ^ 2 = 0 :=
      le_antisymm hdiff_le (Finset.sum_nonneg fun a _ => sq_nonneg _)
    funext a
    have hsq0 : (x a - y a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hdiff_eq a (Finset.mem_univ a)
    linarith [sq_eq_zero_iff.mp hsq0]
  -- All rows of Ustar equal v := Ustar ⟨0, hn⟩
  let i0 : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Ustar i0
  have hUstar_const : Ustar = fun _ j => v j := by
    funext i j
    exact congrFun (hrows_eq i i0) j
  have hv_nonneg : ∀ j, 0 ≤ v j := hUstar_S.1 i0
  have hv_unit : ∑ j : Fin n, (v j) ^ 2 = 1 := hUstar_S.2 i0
  have hm_eq : m = (Nat.factorial n : ℝ) * ∏ j : Fin n, v j := by
    rw [← hUstar_perm, hUstar_const, perm_const_rows]
  -- AM-GM on (v j)^2 gives (∏ j, v j)^2 ≤ (1/n)^n
  have hamgm : ∏ j : Fin n, ((v j) ^ 2) ^ (1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n => (1 : ℝ) / (n : ℝ)) (fun j : Fin n => (v j) ^ 2)
      (fun _ _ => by positivity)
      (by simp [div_eq_mul_inv, mul_inv_cancel₀ (ne_of_gt hn_pos)])
      (fun j _ => sq_nonneg (v j))
    have hrhs : ∑ j : Fin n, (1 / (n : ℝ)) * (v j) ^ 2 = 1 / (n : ℝ) := by
      rw [← Finset.mul_sum, hv_unit, mul_one]
    rwa [hrhs] at h
  have hprod_sq_le : (∏ j : Fin n, v j) ^ 2 ≤ (1 / (n : ℝ)) ^ n := by
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (sq_nonneg (v j)) _) hamgm n
    rw [← Finset.prod_pow] at hpow
    have hsimp : ∀ j : Fin n, (((v j) ^ 2) ^ (1 / (n : ℝ))) ^ n = (v j) ^ 2 := by
      intro j
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg (v j)),
        one_div, inv_mul_cancel₀ (ne_of_gt hn_pos), Real.rpow_one]
    simp_rw [hsimp] at hpow
    rwa [Finset.prod_pow] at hpow
  have hprod_le : ∏ j : Fin n, v j ≤ 1 / ((n : ℝ) ^ ((n : ℝ) / 2)) := by
    have hnonneg_prod : 0 ≤ ∏ j : Fin n, v j := Finset.prod_nonneg fun j _ => hv_nonneg j
    have hsq_rhs : (1 / ((n : ℝ) ^ ((n : ℝ) / 2))) ^ 2 = (1 / (n : ℝ)) ^ n := by
      rw [one_div, inv_pow, ← sqrt_pow_eq_rpow_half (n : ℝ) (le_of_lt hn_pos) n,
        ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (le_of_lt hn_pos), one_div, inv_pow]
    have hsqrt := Real.sqrt_le_sqrt (hsq_rhs ▸ hprod_sq_le)
    rwa [Real.sqrt_sq hnonneg_prod,
      Real.sqrt_sq (div_nonneg zero_le_one (Real.rpow_nonneg (le_of_lt hn_pos) _))] at hsqrt
  have hU_le_m : perm U ≤ m := hm_ge U hU_mem
  have hfac_nonneg : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := by positivity
  calc
    perm U ≤ m := hU_le_m
    _ = (Nat.factorial n : ℝ) * ∏ j : Fin n, v j := hm_eq
    _ ≤ (Nat.factorial n : ℝ) * (1 / ((n : ℝ) ^ ((n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hprod_le hfac_nonneg
    _ = (Nat.factorial n : ℝ) / ((n : ℝ) ^ ((n : ℝ) / 2)) := by ring

/-- **Carlen–Lieb–Loss Permanent Inequality (real matrices, all `n : ℕ`):**
    `|perm(A)| ≤ (n! / n^{n/2}) · ∏_i √(∑_j A_{ij}²)`. -/
theorem carlen_lieb_loss_permanent {n : ℕ} (A : Fin n → Fin n → ℝ) :
    |perm A| ≤
      ((Nat.factorial n : ℝ) / ((n : ℝ) ^ ((n : ℝ) / 2))) *
        ∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2) := by
  by_cases hn : n = 0
  · subst hn
    simp [perm]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  let r : Fin n → ℝ := fun i => Real.sqrt (∑ j : Fin n, (A i j) ^ 2)
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => Real.sqrt_nonneg _
  by_cases hzero : ∃ i : Fin n, r i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hsq_zero : ∑ j : Fin n, (A i₀ j) ^ 2 = 0 := by
      have h := congrArg (fun x => x ^ 2) hi₀
      dsimp only [r] at h
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h
      linarith
    have hrow_zero : ∀ j : Fin n, A i₀ j = 0 := fun j => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsq_zero j
        (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp h
    have hperm_zero : perm A = 0 := by
      unfold perm
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hrow_zero (σ i₀))
    rw [hperm_zero, abs_zero]
    have hprod0 : ∏ i : Fin n, r i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    change 0 ≤ _ * ∏ i : Fin n, r i
    rw [hprod0, mul_zero]
  · push Not at hzero
    have hr_pos : ∀ i, 0 < r i := fun i => lt_of_le_of_ne (hr_nonneg i) (Ne.symm (hzero i))
    let U : Fin n → Fin n → ℝ := fun i j => |A i j| / r i
    have hU_nonneg : ∀ i j, 0 ≤ U i j := fun i j => div_nonneg (abs_nonneg _) (le_of_lt (hr_pos i))
    have hU_unit : ∀ i, ∑ j : Fin n, (U i j) ^ 2 = 1 := fun i => by
      dsimp only [U]
      have h1 : ∑ j : Fin n, (|A i j| / r i) ^ 2 = (∑ j : Fin n, (A i j) ^ 2) / (r i) ^ 2 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _
        rw [div_pow, sq_abs]
      have h2 : (r i) ^ 2 = ∑ j : Fin n, (A i j) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      rw [h1, ← h2, div_self (ne_of_gt (sq_pos_of_pos (hr_pos i)))]
    have hscale : perm (fun i j => |A i j|) = (∏ i : Fin n, r i) * perm U := by
      have hrew : (fun i j => |A i j|) = (fun i j => r i * U i j) := by
        funext i j; dsimp only [U]
        exact (mul_div_cancel₀ _ (ne_of_gt (hr_pos i))).symm
      rw [hrew, perm_row_scale]
    have hcll := carlen_lieb_loss_unit_nonneg hn1 U hU_nonneg hU_unit
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, r i := Finset.prod_nonneg fun i _ => hr_nonneg i
    calc
      |perm A| ≤ perm (fun i j => |A i j|) := abs_perm_le_perm_abs A
      _ = (∏ i : Fin n, r i) * perm U := hscale
      _ ≤ (∏ i : Fin n, r i) * ((Nat.factorial n : ℝ) / ((n : ℝ) ^ ((n : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hcll hprod_nonneg
      _ = ((Nat.factorial n : ℝ) / ((n : ℝ) ^ ((n : ℝ) / 2))) *
            ∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2) := by ring

/-- **Carlen–Lieb–Loss Permanent Inequality (complex matrices, Theorem 1.1 of `math/0508096`):**
    `‖perm(A)‖ ≤ (n! / n^{n/2}) · ∏_i √(∑_j ‖A_{ij}‖²)`. -/
theorem carlen_lieb_loss_permanent_complex {n : ℕ} (A : Fin n → Fin n → ℂ) :
    ‖perm A‖ ≤
      ((Nat.factorial n : ℝ) / ((n : ℝ) ^ ((n : ℝ) / 2))) *
        ∏ i : Fin n, Real.sqrt (∑ j : Fin n, ‖A i j‖ ^ 2) := by
  have h1 := norm_perm_le_perm_norm A
  have h2 := carlen_lieb_loss_permanent (fun i j => ‖A i j‖)
  have hnonneg : 0 ≤ perm (fun i j => ‖A i j‖) := perm_nonneg _ (fun _ _ => norm_nonneg _)
  rw [abs_of_nonneg hnonneg] at h2
  exact h1.trans h2

/-! ### Part 2: Shannon Entropy, Weighted Chain Rule, Rank Uniformity, Brégman & Kahn–Lovász -/

/-- Discrete Shannon entropy in nats: `H(p) = -∑_x p(x) log p(x)` (with `0 log 0 = 0`). -/
noncomputable def shannonEntropy {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  -∑ x : Ω, p x * Real.log (p x)

/-- Single-step Gibbs inequality: for any probability distribution `p` supported on `S` and positive
    weights `w` on `S`, `H(p) + ∑_x p(x) log w(x) ≤ log(∑_{x ∈ S} w(x))`. -/
theorem gibbs_weighted_step_ineq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hS : S.Nonempty) (p w : Ω → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : Ω, p x = 1)
    (hp_supp : ∀ x, 0 < p x → x ∈ S)
    (hw_pos : ∀ x ∈ S, 0 < w x) :
    shannonEntropy p + ∑ x : Ω, p x * Real.log (w x) ≤ Real.log (∑ x ∈ S, w x) := by
  set Z : ℝ := ∑ x ∈ S, w x
  have hZ_pos : 0 < Z := Finset.sum_pos hw_pos hS
  have hterm : ∀ x : Ω,
      p x * (-Real.log (p x) + Real.log (w x) - Real.log Z) ≤
        (if x ∈ S then w x / Z else 0) - p x := by
    intro x
    rcases (hp_nonneg x).eq_or_lt with hz | hp_pos
    · rw [← hz, zero_mul, sub_zero]
      split_ifs with hxS
      · exact (div_pos (hw_pos x hxS) hZ_pos).le
      · exact le_rfl
    · have hxS : x ∈ S := hp_supp x hp_pos
      simp only [hxS, ↓reduceIte]
      have hwx : 0 < w x := hw_pos x hxS
      have hratio_pos : 0 < w x / (p x * Z) := div_pos hwx (mul_pos hp_pos hZ_pos)
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div (ne_of_gt hwx) (ne_of_gt (mul_pos hp_pos hZ_pos)),
        Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hZ_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hsimp : p x * (w x / (p x * Z) - 1) = w x / Z - p x := by
        have hp0 : p x ≠ 0 := ne_of_gt hp_pos
        field_simp [hp0]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
  have hrhs : ∑ x : Ω, ((if x ∈ S then w x / Z else 0) - p x) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum]
    have h1 : ∑ x : Ω, (if x ∈ S then w x / Z else 0) = (∑ x ∈ S, w x) / Z := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]
    rw [h1, div_self (ne_of_gt hZ_pos), sub_self]
  have hlhs : ∑ x : Ω, p x * (-Real.log (p x) + Real.log (w x) - Real.log Z) =
      shannonEntropy p + (∑ x : Ω, p x * Real.log (w x)) - Real.log Z := by
    unfold shannonEntropy
    have h1 : ∀ x : Ω, p x * (-Real.log (p x) + Real.log (w x) - Real.log Z) =
        -(p x * Real.log (p x)) + p x * Real.log (w x) - p x * Real.log Z := fun x => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hp_sum, one_mul]
  linarith

/-- Support-size bound for Shannon entropy: `H(p) ≤ log |S|`. -/
theorem shannonEntropy_le_log_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hS : S.Nonempty) (p : Ω → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : Ω, p x = 1)
    (hp_supp : ∀ x, 0 < p x → x ∈ S) :
    shannonEntropy p ≤ Real.log (S.card : ℝ) := by
  have h := gibbs_weighted_step_ineq S hS p (fun _ => 1) hp_nonneg hp_sum hp_supp
    (fun _ _ => by norm_num)
  simp only [Real.log_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  exact h

/-- Shannon entropy of the uniform distribution on a nonempty `Finset S` equals `log |S|`. -/
theorem shannonEntropy_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hS : S.Nonempty) :
    shannonEntropy (fun x : Ω => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
      Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  unfold shannonEntropy
  have hterm : ∀ x : Ω,
      (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) *
        Real.log (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
      if x ∈ S then -((1 : ℝ) / (S.card : ℝ) * Real.log (S.card : ℝ)) else 0 := by
    intro x
    split_ifs with hx
    · rw [one_div, Real.log_inv]; ring
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  have hcard0 : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  field_simp [hcard0]

/-- Product-space Shannon entropy chain rule:
    `H(q) = H(q_A) + ∑_a q_A(a) · H(q(a, ·) / q_A(a))`. -/
theorem shannonEntropy_prod_chain_rule {α β : Type*} [Fintype α] [Fintype β]
    (q : α × β → ℝ) (hq_nonneg : ∀ x, 0 ≤ q x) :
    let qA : α → ℝ := fun a => ∑ b : β, q (a, b)
    let qCond : α → β → ℝ := fun a b => if qA a = 0 then 0 else q (a, b) / qA a
    shannonEntropy q = shannonEntropy qA + ∑ a : α, qA a * shannonEntropy (qCond a) := by
  intro qA qCond
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : α,
      (-∑ b : β, q (a, b) * Real.log (q (a, b))) =
        -(qA a * Real.log (qA a)) + qA a * (-∑ b : β, qCond a b * Real.log (qCond a b)) := by
    intro a
    have hqA_nonneg : 0 ≤ qA a := Finset.sum_nonneg fun b _ => hq_nonneg (a, b)
    rcases hqA_nonneg.eq_or_lt with hza | hpos
    · have hza' : qA a = 0 := hza.symm
      have hqb0 : ∀ b : β, q (a, b) = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hq_nonneg (a, k))).mp hza' b
          (Finset.mem_univ b)
      simp [hza', hqb0]
    · have hne : qA a ≠ 0 := ne_of_gt hpos
      have hinner : ∀ b : β,
          qA a * (qCond a b * Real.log (qCond a b)) =
            q (a, b) * Real.log (q (a, b)) - q (a, b) * Real.log (qA a) := by
        intro b
        dsimp only [qCond]
        simp only [hne, ↓reduceIte]
        rcases (hq_nonneg (a, b)).eq_or_lt with hzb | hbp
        · rw [← hzb]; simp
        · rw [Real.log_div (ne_of_gt hbp) hne]
          field_simp [hne]
      have hsum_inner : qA a * (-∑ b : β, qCond a b * Real.log (qCond a b)) =
          -(∑ b : β, q (a, b) * Real.log (q (a, b))) + qA a * Real.log (qA a) := by
        rw [mul_neg, Finset.mul_sum]
        simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul]
        change -(∑ b : β, q (a, b) * Real.log (q (a, b)) - qA a * Real.log (qA a)) = _
        ring
      linarith
  have hneg_sum : -(∑ a : α, ∑ b : β, q (a, b) * Real.log (q (a, b))) =
      ∑ a : α, (-∑ b : β, q (a, b) * Real.log (q (a, b))) := by
    rw [Finset.sum_neg_distrib]
  rw [hneg_sum]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Prefix of a tuple `x : Fin k → α` before coordinate `t : Fin k`. -/
def tuplePrefix {k : ℕ} {α : Type*} (x : Fin k → α) (t : Fin k) : Fin t.1 → α :=
  fun j => x ⟨j.1, lt_trans j.2 t.2⟩

/-- Master weighted entropy chain rule on tuples `Fin k → α`:
    for any distribution `q` on `Fin k → α`, any step-available sets `Avail` containing every
    positive-mass coordinate, and positive step weights `W`,
    `H(q) + E_q[∑_t log W_t(pref_t, x_t)] ≤ E_q[∑_t log(∑_{j ∈ Avail_t(pref_t)} W_t(pref_t, j))]`. -/
theorem master_weighted_entropy_chain_rule_fn {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (q : (Fin k → α) → ℝ),
      (∀ x, 0 ≤ q x) → (∑ x : Fin k → α, q x = 1) →
      ∀ (Avail : ∀ t : Fin k, (Fin t.1 → α) → Finset α)
        (W : ∀ t : Fin k, (Fin t.1 → α) → α → ℝ),
      (∀ x, 0 < q x → ∀ t : Fin k, x t ∈ Avail t (tuplePrefix x t)) →
      (∀ t pref j, j ∈ Avail t pref → 0 < W t pref j) →
      shannonEntropy q +
          ∑ x : Fin k → α, q x * ∑ t : Fin k, Real.log (W t (tuplePrefix x t) (x t)) ≤
        ∑ x : Fin k → α, q x *
          ∑ t : Fin k, Real.log (∑ j ∈ Avail t (tuplePrefix x t), W t (tuplePrefix x t) j)
  | 0, q, _, hq_sum, _, _, _, _ => by
    have hq0 : q Fin.elim0 = 1 := by
      have : ∑ x : Fin 0 → α, q x = q Fin.elim0 := by
        rw [Finset.sum_eq_single Fin.elim0]
        · intro x _ hx; exact (hx (Subsingleton.elim x Fin.elim0)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      linarith
    have hH : shannonEntropy q = 0 := by
      unfold shannonEntropy
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [hq0]
      · intro x _ hx; exact (hx (Subsingleton.elim x Fin.elim0)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp [hH]
  | k + 1, q, hq_nonneg, hq_sum, Avail, W, hSupp, hWpos => by
    let e : (Fin (k + 1) → α) ≃ (Fin k → α) × α :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last k))
        invFun := fun p => Fin.snoc (α := fun _ => α) p.1 p.2
        left_inv := fun x => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun p => by
          ext i <;> simp }
    let q' : (Fin k → α) × α → ℝ := fun p => q (e.symm p)
    have hq'_nonneg : ∀ p, 0 ≤ q' p := fun p => hq_nonneg (e.symm p)
    have hq'_sum : ∑ p : (Fin k → α) × α, q' p = 1 := by
      dsimp only [q']; rw [Equiv.sum_comp e.symm q]; exact hq_sum
    have hH_eq : shannonEntropy q = shannonEntropy q' := by
      unfold shannonEntropy
      congr 1
      exact (Equiv.sum_comp e.symm (fun x => q x * Real.log (q x))).symm
    let qP : (Fin k → α) → ℝ := fun pref => ∑ a : α, q' (pref, a)
    let qC : (Fin k → α) → α → ℝ := fun pref a => if qP pref = 0 then 0 else q' (pref, a) / qP pref
    have hqP_nonneg : ∀ pref, 0 ≤ qP pref := fun pref =>
      Finset.sum_nonneg fun a _ => hq'_nonneg (pref, a)
    have hqP_sum : ∑ pref : Fin k → α, qP pref = 1 := by
      dsimp only [qP]; rw [← Fintype.sum_prod_type]; exact hq'_sum
    have hchain := shannonEntropy_prod_chain_rule q' hq'_nonneg
    have hpref_cast : ∀ (pref : Fin k → α) (a : α) (t : Fin k),
        tuplePrefix (e.symm (pref, a)) t.castSucc = tuplePrefix pref t := by
      intro pref a t; funext j
      change Fin.snoc (α := fun _ => α) pref a ⟨j.1, _⟩ = pref ⟨j.1, _⟩
      have hj : (⟨j.1, lt_trans j.2 t.castSucc.2⟩ : Fin (k + 1)) =
          (⟨j.1, lt_trans j.2 t.2⟩ : Fin k).castSucc := rfl
      rw [hj, Fin.snoc_castSucc]
    have hval_cast : ∀ (pref : Fin k → α) (a : α) (t : Fin k),
        e.symm (pref, a) t.castSucc = pref t := fun pref a t => by
      change Fin.snoc (α := fun _ => α) pref a t.castSucc = pref t; simp
    have hpref_last : ∀ (pref : Fin k → α) (a : α),
        tuplePrefix (e.symm (pref, a)) (Fin.last k) = pref := by
      intro pref a; funext j
      change Fin.snoc (α := fun _ => α) pref a ⟨j.1, _⟩ = pref j
      have hj : (⟨j.1, lt_trans j.2 (Fin.last k).2⟩ : Fin (k + 1)) = j.castSucc := rfl
      rw [hj, Fin.snoc_castSucc]
    have hval_last : ∀ (pref : Fin k → α) (a : α),
        e.symm (pref, a) (Fin.last k) = a := fun pref a => by
      change Fin.snoc (α := fun _ => α) pref a (Fin.last k) = a; simp
    -- Apply IH on the first k coordinates
    have hIH := master_weighted_entropy_chain_rule_fn k qP hqP_nonneg hqP_sum
      (fun t => Avail t.castSucc) (fun t => W t.castSucc)
      (fun pref hpos t => by
        have hex : ∃ a : α, 0 < q' (pref, a) := by
          by_contra hall; push Not at hall
          have h0 : qP pref = 0 := Finset.sum_eq_zero fun a _ =>
            le_antisymm (hall a) (hq'_nonneg (pref, a))
          linarith
        obtain ⟨a, ha⟩ := hex
        have hs := hSupp (e.symm (pref, a)) ha t.castSucc
        rwa [hpref_cast, hval_cast] at hs)
      (fun t => hWpos t.castSucc)
    -- Apply single-step Gibbs at Fin.last k for every pref
    have hlast_step : ∀ pref : Fin k → α,
        qP pref * shannonEntropy (qC pref) +
          ∑ a : α, q' (pref, a) * Real.log (W (Fin.last k) pref a) ≤
        qP pref * Real.log (∑ j ∈ Avail (Fin.last k) pref, W (Fin.last k) pref j) := by
      intro pref
      rcases (hqP_nonneg pref).eq_or_lt with hz | hpos
      · have hz' : qP pref = 0 := hz.symm
        have hq0 : ∀ a : α, q' (pref, a) = 0 := fun a =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hq'_nonneg (pref, b))).mp hz' a
            (Finset.mem_univ a)
        simp [hz', hq0]
      · have hne : qP pref ≠ 0 := ne_of_gt hpos
        have hex : ∃ a : α, 0 < q' (pref, a) := by
          by_contra hall; push Not at hall
          have h0 : qP pref = 0 := Finset.sum_eq_zero fun a _ =>
            le_antisymm (hall a) (hq'_nonneg (pref, a))
          linarith
        obtain ⟨a₀, ha₀⟩ := hex
        have hS_ne : (Avail (Fin.last k) pref).Nonempty := by
          refine ⟨a₀, ?_⟩
          have hs := hSupp (e.symm (pref, a₀)) ha₀ (Fin.last k)
          rwa [hpref_last, hval_last] at hs
        have hqC_nn : ∀ a, 0 ≤ qC pref a := fun a => by
          dsimp only [qC]; simp only [hne, ↓reduceIte]; exact div_nonneg (hq'_nonneg _) (le_of_lt hpos)
        have hqC_sum : ∑ a : α, qC pref a = 1 := by
          dsimp only [qC]; simp only [hne, ↓reduceIte]; rw [← Finset.sum_div]
          exact div_self hne
        have hqC_supp : ∀ a, 0 < qC pref a → a ∈ Avail (Fin.last k) pref := by
          intro a ha
          dsimp only [qC] at ha; simp only [hne, ↓reduceIte] at ha
          have ha' : 0 < q' (pref, a) := by
            by_contra hle; push Not at hle
            have hdiv : q' (pref, a) / qP pref ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hpos)
            linarith
          have hs := hSupp (e.symm (pref, a)) ha' (Fin.last k)
          rwa [hpref_last, hval_last] at hs
        have hgibbs := gibbs_weighted_step_ineq (Avail (Fin.last k) pref) hS_ne
          (qC pref) (W (Fin.last k) pref) hqC_nn hqC_sum hqC_supp (hWpos (Fin.last k) pref)
        have hmul := mul_le_mul_of_nonneg_left hgibbs (le_of_lt hpos)
        rw [mul_add, Finset.mul_sum] at hmul
        have hrew : ∀ a : α,
            qP pref * (qC pref a * Real.log (W (Fin.last k) pref a)) =
              q' (pref, a) * Real.log (W (Fin.last k) pref a) := by
          intro a; dsimp only [qC]; simp only [hne, ↓reduceIte]; field_simp [hne]
        simp_rw [hrew] at hmul
        exact hmul
    have hsum_last := Finset.sum_le_sum (s := Finset.univ) (fun pref _ => hlast_step pref)
    rw [Finset.sum_add_distrib] at hsum_last
    -- Reassemble LHS and RHS sums via Equiv e
    have hlhs_w :
        (∑ x : Fin (k + 1) → α, q x * ∑ t : Fin (k + 1), Real.log (W t (tuplePrefix x t) (x t))) =
          (∑ pref : Fin k → α, qP pref *
            ∑ t : Fin k, Real.log (W t.castSucc (tuplePrefix pref t) (pref t))) +
          ∑ pref : Fin k → α, ∑ a : α, q' (pref, a) * Real.log (W (Fin.last k) pref a) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ pref a,
          q (e.symm (pref, a)) *
            ∑ t : Fin (k + 1), Real.log (W t (tuplePrefix (e.symm (pref, a)) t) (e.symm (pref, a) t)) =
          q' (pref, a) * (∑ t : Fin k, Real.log (W t.castSucc (tuplePrefix pref t) (pref t))) +
          q' (pref, a) * Real.log (W (Fin.last k) pref a) := by
        intro pref a
        rw [Fin.sum_univ_castSucc]
        simp_rw [hpref_cast, hval_cast, hpref_last, hval_last]
        dsimp only [q']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      rfl
    have hrhs_w :
        (∑ x : Fin (k + 1) → α, q x *
            ∑ t : Fin (k + 1), Real.log (∑ j ∈ Avail t (tuplePrefix x t), W t (tuplePrefix x t) j)) =
          (∑ pref : Fin k → α, qP pref *
            ∑ t : Fin k, Real.log (∑ j ∈ Avail t.castSucc (tuplePrefix pref t),
              W t.castSucc (tuplePrefix pref t) j)) +
          ∑ pref : Fin k → α, qP pref *
            Real.log (∑ j ∈ Avail (Fin.last k) pref, W (Fin.last k) pref j) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ pref a,
          q (e.symm (pref, a)) *
            ∑ t : Fin (k + 1), Real.log (∑ j ∈ Avail t (tuplePrefix (e.symm (pref, a)) t),
              W t (tuplePrefix (e.symm (pref, a)) t) j) =
          q' (pref, a) * (∑ t : Fin k, Real.log (∑ j ∈ Avail t.castSucc (tuplePrefix pref t),
              W t.castSucc (tuplePrefix pref t) j)) +
          q' (pref, a) * Real.log (∑ j ∈ Avail (Fin.last k) pref, W (Fin.last k) pref j) := by
        intro pref a
        rw [Fin.sum_univ_castSucc]
        simp_rw [hpref_cast, hpref_last]
        dsimp only [q']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      rfl
    linarith [hH_eq, hchain, hIH, hsum_last, hlhs_w, hrhs_w]

/-- Prefix of a permutation `σ` revealed in row order `τ` before step `t`. -/
def prefixOfPerm {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (t : Fin n) : Fin t.1 → Fin n :=
  fun j => σ (τ ⟨j.1, lt_trans j.2 t.2⟩)

/-- **Master weighted entropy chain rule on `Equiv.Perm (Fin n)`:**
    for any distribution `p` on `Equiv.Perm (Fin n)` and any row ordering `τ`,
    exposing `σ(τ 0), ..., σ(τ (n-1))` sequentially satisfies the weighted Gibbs chain inequality. -/
theorem master_weighted_entropy_chain_rule {n : ℕ}
    (p : Equiv.Perm (Fin n) → ℝ)
    (hp_nonneg : ∀ σ, 0 ≤ p σ) (hp_sum : ∑ σ : Equiv.Perm (Fin n), p σ = 1)
    (τ : Equiv.Perm (Fin n))
    (Avail : ∀ t : Fin n, (Fin t.1 → Fin n) → Finset (Fin n))
    (W : ∀ t : Fin n, (Fin t.1 → Fin n) → Fin n → ℝ)
    (hSupp : ∀ σ, 0 < p σ → ∀ t : Fin n, σ (τ t) ∈ Avail t (prefixOfPerm τ σ t))
    (hWpos : ∀ t pref j, j ∈ Avail t pref → 0 < W t pref j) :
    shannonEntropy p +
        ∑ σ : Equiv.Perm (Fin n), p σ *
          ∑ t : Fin n, Real.log (W t (prefixOfPerm τ σ t) (σ (τ t))) ≤
      ∑ σ : Equiv.Perm (Fin n), p σ *
        ∑ t : Fin n, Real.log (∑ j ∈ Avail t (prefixOfPerm τ σ t), W t (prefixOfPerm τ σ t) j) := by
  let emb : Equiv.Perm (Fin n) → (Fin n → Fin n) := fun σ t => σ (τ t)
  have hemb_inj : Function.Injective emb := by
    intro σ₁ σ₂ h
    apply Equiv.ext
    intro v
    have := congrFun h (τ.symm v)
    simpa [emb] using this
  let q : (Fin n → Fin n) → ℝ := fun x =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => emb σ = x), p σ
  have hq_emb : ∀ σ : Equiv.Perm (Fin n), q (emb σ) = p σ := fun σ => by
    dsimp only [q]
    rw [Finset.sum_eq_single σ]
    · intro σ' hσ' hne
      have heq := (Finset.mem_filter.mp hσ').2
      exact (hne (hemb_inj heq)).elim
    · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩)).elim
  have hq_zero : ∀ x : Fin n → Fin n, (∀ σ, emb σ ≠ x) → q x = 0 := fun x hx => by
    dsimp only [q]
    apply Finset.sum_eq_zero
    intro σ hσ
    exact (hx σ (Finset.mem_filter.mp hσ).2).elim
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x => Finset.sum_nonneg fun σ _ => hp_nonneg σ
  have hq_sum_fn : ∀ (F : (Fin n → Fin n) → ℝ),
      (∑ x : Fin n → Fin n, q x * F x) = ∑ σ : Equiv.Perm (Fin n), p σ * F (emb σ) := by
    intro F
    have hsplit : ∑ x : Fin n → Fin n, q x * F x =
        ∑ x ∈ Finset.univ.image emb, q x * F x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot => ?_
      have h0 : q x = 0 := hq_zero x fun σ h => hxnot (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, h⟩)
      rw [h0, zero_mul]
    rw [hsplit, Finset.sum_image (fun σ₁ _ σ₂ _ h => hemb_inj h)]
    apply Finset.sum_congr rfl; intro σ _; rw [hq_emb σ]
  have hq_sum : ∑ x : Fin n → Fin n, q x = 1 := by
    have h1 := hq_sum_fn (fun _ => 1)
    simp only [mul_one] at h1
    exact h1.trans hp_sum
  have hH_eq : shannonEntropy q = shannonEntropy p := by
    unfold shannonEntropy
    congr 1
    have h1 := hq_sum_fn (fun x => Real.log (q x))
    rw [h1]
    apply Finset.sum_congr rfl; intro σ _; rw [hq_emb σ]
  have hq_supp : ∀ x, 0 < q x → ∀ t : Fin n, x t ∈ Avail t (tuplePrefix x t) := by
    intro x hpos t
    have hex : ∃ σ : Equiv.Perm (Fin n), emb σ = x := by
      by_contra h; push Not at h
      linarith [hq_zero x h]
    obtain ⟨σ, rfl⟩ := hex
    rw [hq_emb σ] at hpos
    exact hSupp σ hpos t
  have hmain := master_weighted_entropy_chain_rule_fn n q hq_nonneg hq_sum Avail W hq_supp hWpos
  rw [hH_eq] at hmain
  rw [hq_sum_fn (fun x => ∑ t : Fin n, Real.log (W t (tuplePrefix x t) (x t))),
      hq_sum_fn (fun x => ∑ t : Fin n, Real.log (∑ j ∈ Avail t (tuplePrefix x t),
        W t (tuplePrefix x t) j))] at hmain
  exact hmain

/-- Number of elements `w ∈ T` with `τ v ≤ τ w`. -/
def afterCount {n : ℕ} (T : Finset (Fin n)) (v : Fin n) (τ : Equiv.Perm (Fin n)) : ℕ :=
  (T.filter (fun w => τ v ≤ τ w)).card

/-- Number of elements `w ∈ T` with `τ w < τ v`. -/
def beforeCount {n : ℕ} (T : Finset (Fin n)) (v : Fin n) (τ : Equiv.Perm (Fin n)) : ℕ :=
  (T.filter (fun w => τ w < τ v)).card

/-- **Rank Uniformity Lemma (after-count):** for any `T : Finset (Fin n)` and `v ∈ T`, as `τ`
    ranges over `Equiv.Perm (Fin n)`, `afterCount T v τ` is uniformly distributed on `{1, ..., |T|}`. -/
theorem sum_perm_afterCount {n : ℕ} (T : Finset (Fin n)) {v : Fin n} (hv : v ∈ T) (f : ℕ → ℝ) :
    ∑ τ : Equiv.Perm (Fin n), f (afterCount T v τ) =
      ((Nat.factorial n : ℝ) / (T.card : ℝ)) * ∑ k ∈ Finset.Icc 1 T.card, f k := by
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hTposR : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTpos
  -- Step 1: swap invariance shows ∑_τ f(afterCount T v τ) = ∑_τ f(afterCount T u τ) for all u ∈ T
  have hswap_eq : ∀ u ∈ T,
      ∑ τ : Equiv.Perm (Fin n), f (afterCount T v τ) =
        ∑ τ : Equiv.Perm (Fin n), f (afterCount T u τ) := by
    intro u hu
    let sw : Equiv.Perm (Fin n) := Equiv.swap v u
    have hbij : ∀ τ : Equiv.Perm (Fin n), afterCount T v (τ * sw) = afterCount T u τ := by
      intro τ
      unfold afterCount
      refine Finset.card_bij (fun w _ => sw w) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwT, hle⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · dsimp only [sw]
          by_cases h1 : w = v
          · subst h1; simpa using hu
          · by_cases h2 : w = u
            · subst h2; simpa using hv
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hwT
        · simpa [sw, Equiv.Perm.mul_apply] using hle
      · intro w₁ _ w₂ _ h; exact sw.injective h
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwT, hle⟩
        refine ⟨sw w, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only [sw]
          by_cases h1 : w = v
          · subst h1; simpa using hu
          · by_cases h2 : w = u
            · subst h2; simpa using hv
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hwT
        · simpa [sw, Equiv.Perm.mul_apply] using hle
        · simp [sw]
    calc
      ∑ τ : Equiv.Perm (Fin n), f (afterCount T v τ)
          = ∑ τ : Equiv.Perm (Fin n), f (afterCount T v (τ * sw)) :=
              (Equiv.sum_comp (Equiv.mulRight sw) (fun τ => f (afterCount T v τ))).symm
      _ = ∑ τ : Equiv.Perm (Fin n), f (afterCount T u τ) := by
              apply Finset.sum_congr rfl; intro τ _; rw [hbij τ]
  -- Step 2: for each fixed τ, u ↦ afterCount T u τ is a bijection T → Icc 1 T.card
  have hfixed_tau : ∀ τ : Equiv.Perm (Fin n),
      ∑ u ∈ T, f (afterCount T u τ) = ∑ k ∈ Finset.Icc 1 T.card, f k := by
    intro τ
    have hinj : ∀ u₁ ∈ T, ∀ u₂ ∈ T, afterCount T u₁ τ = afterCount T u₂ τ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      have hne_tau : τ u₁ ≠ τ u₂ := fun h => hne (τ.injective h)
      rcases lt_or_gt_of_ne hne_tau with hlt | hgt
      · have hss : T.filter (fun w => τ u₂ ≤ τ w) ⊂ T.filter (fun w => τ u₁ ≤ τ w) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u₁, Finset.mem_filter.mpr ⟨hu₁, le_rfl⟩, fun h => not_le_of_gt hlt (Finset.mem_filter.mp h).2⟩
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwT, hw2⟩
            exact Finset.mem_filter.mpr ⟨hwT, le_trans (le_of_lt hlt) hw2⟩
        have hlt_c := Finset.card_lt_card hss
        unfold afterCount at heq; omega
      · have hss : T.filter (fun w => τ u₁ ≤ τ w) ⊂ T.filter (fun w => τ u₂ ≤ τ w) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u₂, Finset.mem_filter.mpr ⟨hu₂, le_rfl⟩, fun h => not_le_of_gt hgt (Finset.mem_filter.mp h).2⟩
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwT, hw1⟩
            exact Finset.mem_filter.mpr ⟨hwT, le_trans (le_of_lt hgt) hw1⟩
        have hlt_c := Finset.card_lt_card hss
        unfold afterCount at heq; omega
    have hmaps : ∀ u ∈ T, afterCount T u τ ∈ Finset.Icc 1 T.card := by
      intro u hu
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩⟩
      · exact Finset.card_filter_le T _
    have himg_eq : T.image (fun u => afterCount T u τ) = Finset.Icc 1 T.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
        exact hmaps u hu
      · rw [Finset.card_image_of_injOn (fun u₁ hu₁ u₂ hu₂ h => hinj u₁ hu₁ u₂ hu₂ h),
          Nat.card_Icc]
        omega
    rw [← himg_eq, Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h => hinj u₁ hu₁ u₂ hu₂ h)]
  -- Step 3: average over u ∈ T
  have hmul : (T.card : ℝ) * ∑ τ : Equiv.Perm (Fin n), f (afterCount T v τ) =
      (Nat.factorial n : ℝ) * ∑ k ∈ Finset.Icc 1 T.card, f k := by
    calc
      (T.card : ℝ) * ∑ τ : Equiv.Perm (Fin n), f (afterCount T v τ)
          = ∑ _u ∈ T, ∑ τ : Equiv.Perm (Fin n), f (afterCount T v τ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ u ∈ T, ∑ τ : Equiv.Perm (Fin n), f (afterCount T u τ) :=
              Finset.sum_congr rfl fun u hu => hswap_eq u hu
      _ = ∑ τ : Equiv.Perm (Fin n), ∑ u ∈ T, f (afterCount T u τ) := Finset.sum_comm
      _ = ∑ _τ : Equiv.Perm (Fin n), ∑ k ∈ Finset.Icc 1 T.card, f k :=
              Finset.sum_congr rfl fun τ _ => hfixed_tau τ
      _ = (Nat.factorial n : ℝ) * ∑ k ∈ Finset.Icc 1 T.card, f k := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul]
  have hTne : (T.card : ℝ) ≠ 0 := ne_of_gt hTposR
  rw [div_mul_eq_mul_div, eq_div_iff hTne, mul_comm]
  exact hmul

/-- **Rank Uniformity Lemma (before-count):** for any `T : Finset (Fin n)` and `v ∉ T`, as `τ`
    ranges over `Equiv.Perm (Fin n)`, `beforeCount T v τ` is uniformly distributed on
    `{0, 1, ..., |T|}`. -/
theorem sum_perm_beforeCount {n : ℕ} (T : Finset (Fin n)) {v : Fin n} (hv : v ∉ T) (f : ℕ → ℝ) :
    ∑ τ : Equiv.Perm (Fin n), f (beforeCount T v τ) =
      ((Nat.factorial n : ℝ) / ((T.card + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (T.card + 1), f k := by
  let T' : Finset (Fin n) := insert v T
  have hv' : v ∈ T' := Finset.mem_insert_self v T
  have hcard' : T'.card = T.card + 1 := Finset.card_insert_of_notMem hv
  have hcomp : ∀ τ : Equiv.Perm (Fin n),
      beforeCount T v τ = T'.card - afterCount T' v τ := by
    intro τ
    have hpart : (T'.filter (fun w => τ w < τ v)).card +
        (T'.filter (fun w => τ v ≤ τ w)).card = T'.card := by
      have hdisj : Disjoint (T'.filter (fun w => τ w < τ v)) (T'.filter (fun w => τ v ≤ τ w)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw; rcases lt_or_ge (τ w) (τ v) with hlt | hge
        · exact Or.inl ⟨hw, hlt⟩
        · exact Or.inr ⟨hw, hge⟩
    have hlt_eq : T'.filter (fun w => τ w < τ v) = T.filter (fun w => τ w < τ v) := by
      ext w
      simp only [T', Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hw, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact ⟨hw, hlt⟩
      · rintro ⟨hw, hlt⟩; exact ⟨Or.inr hw, hlt⟩
    unfold beforeCount afterCount
    rw [← hlt_eq]; omega
  simp_rw [hcomp]
  rw [sum_perm_afterCount T' hv' (fun k => f (T'.card - k)), hcard']
  congr 1
  refine Finset.sum_bij (fun k _ => T.card + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_Icc.mp hk₁ with ⟨_, h12⟩
    rcases Finset.mem_Icc.mp hk₂ with ⟨_, h22⟩
    omega
  · intro m hm
    have hm' := Finset.mem_range.mp hm
    refine ⟨T.card + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Brégman factorial mean `log(d!) / d` (with convention `0` at `d = 0`). -/
noncomputable def bregmanMean (d : ℕ) : ℝ :=
  if d = 0 then 0 else Real.log (Nat.factorial d : ℝ) / (d : ℝ)

theorem bregmanMean_nonneg (d : ℕ) : 0 ≤ bregmanMean d := by
  unfold bregmanMean
  split_ifs with h0
  · exact le_rfl
  · apply div_nonneg
    · apply Real.log_nonneg
      exact_mod_cast Nat.factorial_pos d
    · positivity

private theorem factorial_le_pow_succ (d : ℕ) : Nat.factorial d ≤ (d + 1) ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h1 : k + 1 ≤ k + 2 := Nat.le_succ (k + 1)
    have h2 : (k + 1) ^ k ≤ (k + 2) ^ k := Nat.pow_le_pow_left h1 k
    calc
      (k + 1) * Nat.factorial k ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 2) * (k + 2) ^ k := Nat.mul_le_mul h1 h2
      _ = (k + 2) ^ k * (k + 2) := Nat.mul_comm _ _

theorem bregmanMean_step_le (d : ℕ) : bregmanMean d ≤ bregmanMean (d + 1) := by
  cases d with
  | zero => unfold bregmanMean; simp
  | succ k =>
    unfold bregmanMean
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    rw [div_le_div_iff₀ hk1 hk2]
    have hfac : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    rw [hfac, Real.log_mul (ne_of_gt hk2) (ne_of_gt hfac_pos)]
    have hpow : (Nat.factorial (k + 1) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ (k + 1) := by
      exact_mod_cast factorial_le_pow_succ (k + 1)
    have hlog : Real.log (Nat.factorial (k + 1) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) := by
      calc
        Real.log (Nat.factorial (k + 1) : ℝ)
            ≤ Real.log (((k + 2 : ℕ) : ℝ) ^ (k + 1)) := Real.log_le_log hfac_pos hpow
        _ = ((k + 1 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) := by rw [Real.log_pow]
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (rfl : k + 2 = (k + 1) + 1)
    calc
      Real.log (Nat.factorial (k + 1) : ℝ) * ((k + 2 : ℕ) : ℝ)
          = Real.log (Nat.factorial (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by rw [hcast]
      _ = Real.log (Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) +
            Real.log (Nat.factorial (k + 1) : ℝ) := by ring
      _ ≤ Real.log (Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) +
            ((k + 1 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) := by linarith
      _ = (Real.log ((k + 2 : ℕ) : ℝ) + Real.log (Nat.factorial (k + 1) : ℝ)) *
            ((k + 1 : ℕ) : ℝ) := by ring

theorem bregmanMean_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) : bregmanMean d₁ ≤ bregmanMean d₂ := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (bregmanMean_step_le _)

private theorem sum_Icc_log_eq_log_factorial (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, Real.log (k : ℝ) = Real.log (Nat.factorial d : ℝ) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ]
    push_cast
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfm : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [Real.log_mul (ne_of_gt hm1) (ne_of_gt hfm)]

/-- **Brégman's Permanent Inequality (logarithmic form, proved from first principles):**
    For any `{0, 1}` board `B` on `Fin n × Fin n` admitting at least one supported permutation,
    `log |{σ ∈ S_n : ∀ i, B i (σ i)}| ≤ ∑_i log(r_i!) / r_i`. -/
theorem bregman_permanent_log_ineq {n : ℕ} (B : Fin n → Fin n → Prop) [DecidableRel B]
    (hNonempty : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i))).Nonempty) :
    Real.log ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i))).card : ℝ) ≤
      ∑ i : Fin n, bregmanMean ((Finset.univ.filter (fun j : Fin n => B i j)).card) := by
  let Ω := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i))
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hNonempty)
  let p : Equiv.Perm (Fin n) → ℝ := fun σ => if σ ∈ Ω then (1 : ℝ) / (Ω.card : ℝ) else 0
  have hp_nonneg : ∀ σ, 0 ≤ p σ := fun σ => by
    dsimp only [p]; split_ifs <;> positivity
  have hp_sum : ∑ σ : Equiv.Perm (Fin n), p σ = 1 := by
    dsimp only [p]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hΩ_pos)]
  have hHp : shannonEntropy p = Real.log (Ω.card : ℝ) := shannonEntropy_uniform Ω hNonempty
  -- For every fixed row ordering τ, apply master_weighted_entropy_chain_rule with W ≡ 1
  have hfixed : ∀ τ : Equiv.Perm (Fin n),
      Real.log (Ω.card : ℝ) ≤
        ∑ σ : Equiv.Perm (Fin n), p σ *
          ∑ i : Fin n,
            Real.log (afterCount (Finset.univ.filter (fun w : Fin n => B i (σ w))) i τ.symm : ℝ) := by
    intro τ
    let Avail : ∀ t : Fin n, (Fin t.1 → Fin n) → Finset (Fin n) := fun t pref =>
      Finset.univ.filter (fun j : Fin n => B (τ t) j ∧ ∀ s : Fin t.1, j ≠ pref s)
    have hstep := master_weighted_entropy_chain_rule p hp_nonneg hp_sum τ Avail
      (fun _ _ _ => (1 : ℝ))
      (fun σ hpos t => by
        have hσΩ : σ ∈ Ω := by
          by_contra hnot
          dsimp only [p] at hpos; simp only [hnot, ↓reduceIte] at hpos; linarith
        have hBσ := (Finset.mem_filter.mp hσΩ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBσ (τ t), fun s heq => ?_⟩
        have h1 : τ t = τ ⟨s.1, lt_trans s.2 t.2⟩ := σ.injective heq
        have h2 : t = ⟨s.1, lt_trans s.2 t.2⟩ := τ.injective h1
        have h3 : t.1 = s.1 := congrArg Fin.val h2
        omega)
      (fun _ _ _ _ => by norm_num)
    rw [hHp] at hstep
    simp only [Real.log_one, Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one] at hstep
    refine hstep.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro σ _
    congr 1
    -- Reindex t : Fin n via i = τ t and identify Avail.card = afterCount
    rw [← Equiv.sum_comp τ.symm]
    apply Finset.sum_congr rfl; intro i _
    congr 1; congr 1
    -- Bijection j ↦ σ.symm j between Avail (τ.symm i) (prefixOfPerm τ σ (τ.symm i)) and filter
    refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hBij, hnotprev⟩
      simp only [Equiv.apply_symm_apply] at hBij
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hBij⟩, ?_⟩
      by_contra hlt
      push Not at hlt
      have hs : (τ.symm (σ.symm j)).1 < (τ.symm i).1 := hlt
      have heq := hnotprev ⟨(τ.symm (σ.symm j)).1, hs⟩
      apply heq
      change j = σ (τ (τ.symm (σ.symm j)))
      simp
    · intro j₁ _ j₂ _ h; exact σ.symm.injective h
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwB, hge⟩
      have hBw := (Finset.mem_filter.mp hwB).2
      refine ⟨σ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hBw, fun s heq => ?_⟩,
        by simp⟩
      have hw_eq : w = τ ⟨s.1, lt_trans s.2 (τ.symm i).2⟩ := σ.injective heq
      have hts : τ.symm w = ⟨s.1, lt_trans s.2 (τ.symm i).2⟩ := by rw [hw_eq, Equiv.symm_apply_apply]
      have hle : (τ.symm i).1 ≤ (τ.symm w).1 := hge
      rw [hts] at hle
      exact not_lt_of_ge hle s.2
  -- Average hfixed over all τ : Equiv.Perm (Fin n)
  have hsum_tau := Finset.sum_le_sum (s := Finset.univ) (fun τ _ => hfixed τ)
  have hlhs_tau : ∑ _τ : Equiv.Perm (Fin n), Real.log (Ω.card : ℝ) =
      (Nat.factorial n : ℝ) * Real.log (Ω.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs_tau] at hsum_tau
  have hrhs_tau :
      (∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), p σ *
          ∑ i : Fin n,
            Real.log (afterCount (Finset.univ.filter (fun w : Fin n => B i (σ w))) i τ.symm : ℝ)) =
        (Nat.factorial n : ℝ) *
          ∑ i : Fin n, bregmanMean ((Finset.univ.filter (fun j : Fin n => B i j)).card) := by
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∑ τ : Equiv.Perm (Fin n), p σ *
            ∑ i : Fin n,
              Real.log (afterCount (Finset.univ.filter (fun w : Fin n => B i (σ w))) i τ.symm : ℝ) =
          p σ * ((Nat.factorial n : ℝ) *
            ∑ i : Fin n, bregmanMean ((Finset.univ.filter (fun j : Fin n => B i j)).card)) := by
      intro σ
      by_cases hσΩ : σ ∈ Ω
      · rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hBi : B i (σ i) := (Finset.mem_filter.mp hσΩ).2 i
        let T := Finset.univ.filter (fun w : Fin n => B i (σ w))
        have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hBi⟩
        have hTcard : T.card = (Finset.univ.filter (fun j : Fin n => B i j)).card := by
          refine Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_
          · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          · intro w₁ _ w₂ _ h; exact σ.injective h
          · intro j hj
            refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
        have hsymm : (∑ τ : Equiv.Perm (Fin n), Real.log (afterCount T i τ.symm : ℝ)) =
            ∑ τ : Equiv.Perm (Fin n), Real.log (afterCount T i τ : ℝ) :=
          Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun τ => Real.log (afterCount T i τ : ℝ))
        rw [hsymm, sum_perm_afterCount T hiT (fun k => Real.log (k : ℝ)),
          sum_Icc_log_eq_log_factorial, hTcard]
        have hcard_ne : (Finset.univ.filter (fun j : Fin n => B i j)).card ≠ 0 := by
          rw [← hTcard]; exact Finset.card_ne_zero.mpr ⟨i, hiT⟩
        unfold bregmanMean
        simp only [hcard_ne, ↓reduceIte]
        ring
      · have hp0 : p σ = 0 := by dsimp only [p]; simp only [hσΩ, ↓reduceIte]
        simp [hp0]
    simp_rw [hinner, ← Finset.sum_mul, hp_sum, one_mul]
  rw [hrhs_tau] at hsum_tau
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact le_of_mul_le_mul_left hsum_tau hfac_pos

/-- **Brégman's Permanent Inequality (product form, all `{0, 1}` boards):**
    `per(B) ≤ ∏_i (r_i!)^{1/r_i}` (with convention `(0!)^{1/0} = 1` via `Real.exp (bregmanMean 0)`). -/
theorem bregman_permanent_ineq {n : ℕ} (B : Fin n → Fin n → Prop) [DecidableRel B] :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i))).card : ℝ) ≤
      ∏ i : Fin n, Real.exp (bregmanMean ((Finset.univ.filter (fun j : Fin n => B i j)).card)) := by
  let Ω := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i))
  by_cases hne : Ω.Nonempty
  · have hlog := bregman_permanent_log_ineq B hne
    have hpos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [← Real.exp_log hpos, ← Real.exp_sum]
    exact Real.exp_le_exp.mpr hlog
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change (Ω.card : ℝ) ≤ _
    rw [hne, Finset.card_empty, Nat.cast_zero]
    exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _

/-- A perfect matching of a simple graph `G` represented as an involution `m` supported on `G`. -/
def IsPerfectMatching {V : Type*} (G : SimpleGraph V) (m : Equiv.Perm V) : Prop :=
  (∀ v : V, m (m v) = v) ∧ (∀ v : V, G.Adj v (m v))

instance decidableIsPerfectMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : Equiv.Perm V) :
    Decidable (IsPerfectMatching G m) := by
  unfold IsPerfectMatching
  infer_instance

/-- Exact number `pm(G)` of perfect matchings of a simple graph `G` on `Fin n`
    (with `pm(empty) = 1`). -/
def pmCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun m : Equiv.Perm (Fin n) => IsPerfectMatching G m)).card

/-- Orbit of `v` under a permutation `g` on `Fin n` as a `Finset`. -/
def permOrbit {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Finset.range n).image (fun k => (g ^ k) v)

theorem pow_apply_mem_permOrbit {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) (k : ℕ) :
    (g ^ k) v ∈ permOrbit g v := by
  by_cases hn : n = 0
  · exact Fin.elim0 (hn ▸ v)
  have hnotinj : ¬Set.InjOn (fun j : ℕ => (g ^ j) v) (Finset.range (n + 1) : Set ℕ) := by
    intro hinj
    have hle := Finset.card_le_card (Finset.subset_univ ((Finset.range (n + 1)).image (fun j => (g ^ j) v)))
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_univ, Fintype.card_fin] at hle
    omega
  unfold Set.InjOn at hnotinj
  push Not at hnotinj
  obtain ⟨i, hi, j, hj, hij_eq, hij_ne⟩ := hnotinj
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  -- Obtain a positive period p ≤ n with (g ^ p) v = v
  have hper : ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ (g ^ p) v = v := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · refine ⟨j - i, by omega, by omega, ?_⟩
      have h1 : (g ^ i) ((g ^ (j - i)) v) = (g ^ i) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hij_eq.symm
      exact (g ^ i).injective h1
    · refine ⟨i - j, by omega, by omega, ?_⟩
      have h1 : (g ^ j) ((g ^ (i - j)) v) = (g ^ j) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        exact hij_eq
      exact (g ^ j).injective h1
  obtain ⟨p, hp_pos, hp_le, hp_eq⟩ := hper
  have hmod : ∀ q : ℕ, (g ^ (p * q)) v = v := by
    intro q
    induction q with
    | zero => simp
    | succ r ih =>
      rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hp_eq, ih]
  have hred : (g ^ k) v = (g ^ (k % p)) v := by
    conv_lhs => rw [← Nat.mod_add_div k p]
    rw [pow_add, Equiv.Perm.mul_apply, hmod]
  rw [hred]
  exact Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt k hp_pos) hp_le), rfl⟩

theorem mem_permOrbit_self {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) :
    v ∈ permOrbit g v := by
  simpa using pow_apply_mem_permOrbit g v 0

theorem permOrbit_nonempty {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) :
    (permOrbit g v).Nonempty := ⟨v, mem_permOrbit_self g v⟩

/-- Canonical minimum element of the orbit of `v` under `g`. -/
def permOrbitMin {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) : Fin n :=
  (permOrbit g v).min' (permOrbit_nonempty g v)

theorem permOrbitMin_congr {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n)} {v₁ v₂ : Fin n}
    (h : permOrbit g₁ v₁ = permOrbit g₂ v₂) :
    permOrbitMin g₁ v₁ = permOrbitMin g₂ v₂ := by
  unfold permOrbitMin
  congr 1

theorem permOrbit_inv_apply_mem {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) :
    g⁻¹ v ∈ permOrbit g v := by
  by_cases hn : n = 0
  · exact Fin.elim0 (hn ▸ v)
  have hnotinj : ¬Set.InjOn (fun j : ℕ => (g ^ j) v) (Finset.range (n + 1) : Set ℕ) := by
    intro hinj
    have hle := Finset.card_le_card (Finset.subset_univ ((Finset.range (n + 1)).image (fun j => (g ^ j) v)))
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_univ, Fintype.card_fin] at hle
    omega
  unfold Set.InjOn at hnotinj; push Not at hnotinj
  obtain ⟨i, hi, j, hj, hij_eq, hij_ne⟩ := hnotinj
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  have hper : ∃ p : ℕ, 0 < p ∧ (g ^ p) v = v := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · refine ⟨j - i, by omega, ?_⟩
      have h1 : (g ^ i) ((g ^ (j - i)) v) = (g ^ i) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hij_eq.symm
      exact (g ^ i).injective h1
    · refine ⟨i - j, by omega, ?_⟩
      have h1 : (g ^ j) ((g ^ (i - j)) v) = (g ^ j) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        exact hij_eq
      exact (g ^ j).injective h1
  obtain ⟨p, hp_pos, hp_eq⟩ := hper
  have heq : g⁻¹ v = (g ^ (p - 1)) v := by
    apply g.injective
    have h1 : g ((g ^ (p - 1)) v) = (g ^ p) v := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp_pos]
    rw [h1, hp_eq]
    simp
  rw [heq]
  exact pow_apply_mem_permOrbit g v (p - 1)

theorem permOrbit_eq_of_apply {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) :
    permOrbit g (g v) = permOrbit g v := by
  ext w
  constructor
  · intro hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    have : (g ^ k) (g v) = (g ^ (k + 1)) v := by rw [← Equiv.Perm.mul_apply, ← pow_succ]
    rw [this]
    exact pow_apply_mem_permOrbit g v (k + 1)
  · intro hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    cases k with
    | zero =>
      simpa using permOrbit_inv_apply_mem g (g v)
    | succ m =>
      have : (g ^ (m + 1)) v = (g ^ m) (g v) := by rw [pow_succ, Equiv.Perm.mul_apply]
      rw [this]
      exact pow_apply_mem_permOrbit g (g v) m

theorem permOrbit_eq_of_mem {n : ℕ} (g : Equiv.Perm (Fin n)) {v w : Fin n}
    (hw : w ∈ permOrbit g v) : permOrbit g w = permOrbit g v := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
  clear hk hw
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, permOrbit_eq_of_apply, ih]

theorem permOrbit_inv_eq {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n) :
    permOrbit g⁻¹ v = permOrbit g v := by
  have hsub : ∀ (h : Equiv.Perm (Fin n)), permOrbit h⁻¹ v ⊆ permOrbit h v := by
    intro h w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    clear hk hw
    induction k with
    | zero => simpa using mem_permOrbit_self h v
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rw [← permOrbit_eq_of_mem h ih]
      exact permOrbit_inv_apply_mem h ((h⁻¹ ^ m) v)
  exact Finset.Subset.antisymm (hsub g) (by simpa using hsub g⁻¹)

/-- Key 4-line orbit disjointness for two fixed-point-free involutions `m₁, m₂`:
    for `g = m₂ * m₁`, `m₁ v ∉ permOrbit g v`, so `permOrbit g v` and `permOrbit g (m₁ v)` are
    always disjoint. -/
private theorem inv_conj_pow {n : ℕ} (m₁ m₂ : Equiv.Perm (Fin n))
    (hm1 : ∀ v, m₁ (m₁ v) = v) (hm2 : ∀ v, m₂ (m₂ v) = v) (k : ℕ) (v : Fin n) :
    m₁ (((m₂ * m₁) ^ k) v) = (((m₂ * m₁)⁻¹) ^ k) (m₁ v) := by
  have hinv : (m₂ * m₁)⁻¹ = m₁ * m₂ := by
    apply Equiv.ext; intro x
    apply (m₂ * m₁).injective
    simp [Equiv.Perm.mul_apply, hm1, hm2]
  rw [hinv]
  induction k with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]

private theorem permOrbit_disjoint_of_fpf_involutions {n : ℕ} (m₁ m₂ : Equiv.Perm (Fin n))
    (hm1 : ∀ v, m₁ (m₁ v) = v) (hm2 : ∀ v, m₂ (m₂ v) = v)
    (hf1 : ∀ v, m₁ v ≠ v) (hf2 : ∀ v, m₂ v ≠ v) (v : Fin n) :
    Disjoint (permOrbit (m₂ * m₁) v) (permOrbit (m₂ * m₁) (m₁ v)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have heq : permOrbit (m₂ * m₁) (m₁ v) = permOrbit (m₂ * m₁) v :=
    (permOrbit_eq_of_mem (m₂ * m₁) hw2).symm.trans (permOrbit_eq_of_mem (m₂ * m₁) hw1)
  have hm1_mem : m₁ v ∈ permOrbit (m₂ * m₁) v := by
    rw [← heq]; exact mem_permOrbit_self _ _
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm1_mem
  set g := m₂ * m₁
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · -- k = r + r: u = (g ^ r) v is fixed by m₁
    set u := (g ^ r) v
    have hfix : m₁ u = u := by
      have h1 : m₁ u = (g⁻¹ ^ r) (m₁ v) := inv_conj_pow m₁ m₂ hm1 hm2 r v
      rw [h1, ← hk, pow_add, ← Equiv.Perm.mul_apply, inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hf1 u hfix
  · -- k = 2 * r + 1: u = m₁ ((g ^ r) v) is fixed by m₂
    set u := m₁ ((g ^ r) v)
    have h1 : m₂ u = (g ^ (r + 1)) v := by
      change m₂ (m₁ ((g ^ r) v)) = (g ^ (r + 1)) v
      rw [pow_succ', Equiv.Perm.mul_apply]; rfl
    have h2 : u = (g ^ (r + 1)) v := by
      have ha : u = (g⁻¹ ^ r) (m₁ v) := inv_conj_pow m₁ m₂ hm1 hm2 r v
      rw [ha, ← hk]
      have hsplit : 2 * r + 1 = r + (r + 1) := by omega
      rw [hsplit, pow_add, ← Equiv.Perm.mul_apply, inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hf2 u (h1.trans h2.symm)

/-- Explicit Kahn–Lovász encoding of an ordered pair of perfect matchings `(m₁, m₂)` of `G` into a
    permutation `σ` supported on `G`:
    `σ v = if min(Orb_{m₂ m₁}(v)) ≤ min(Orb_{m₂ m₁}(m₁ v)) then m₁ v else m₂ v`. -/
def kahnLovaszEncodeFun {n : ℕ} (m₁ m₂ : Equiv.Perm (Fin n)) (v : Fin n) : Fin n :=
  if permOrbitMin (m₂ * m₁) v ≤ permOrbitMin (m₂ * m₁) (m₁ v)
  then m₁ v else m₂ v

/-- **Kahn–Lovász Matching Bound (logarithmic form, proved from Brégman):**
    For every simple graph `G` on `Fin n` admitting a perfect matching (`pm(G) ≥ 1`),
    `2 log pm(G) ≤ ∑_v log(deg_G(v)!) / deg_G(v)`. -/
theorem kahn_lovasz_pm_log_ineq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpm : 0 < pmCount G) :
    2 * Real.log (pmCount G : ℝ) ≤ ∑ v : Fin n, bregmanMean (G.degree v) := by
  let PM := Finset.univ.filter (fun m : Equiv.Perm (Fin n) => IsPerfectMatching G m)
  let Supp := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ v : Fin n, G.Adj v (σ v))
  have hex_enc : ∀ p ∈ PM ×ˢ PM,
      ∃ σ : Equiv.Perm (Fin n),
        (∀ v : Fin n, σ v = kahnLovaszEncodeFun p.1 p.2 v) ∧
        σ ∈ Supp ∧
        (∀ v : Fin n, permOrbit (σ ^ 2) v = permOrbit (p.2 * p.1) v) ∧
        (∀ v : Fin n, p.1 v =
          if permOrbitMin (σ ^ 2) v ≤ permOrbitMin (σ ^ 2) (σ v)
          then σ v else σ⁻¹ v) ∧
        (∀ v : Fin n, p.2 v =
          if permOrbitMin (σ ^ 2) v ≤ permOrbitMin (σ ^ 2) (σ v)
          then σ⁻¹ v else σ v) := by
    intro ⟨m₁, m₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hm1 := (Finset.mem_filter.mp hp1).2
    have hm2 := (Finset.mem_filter.mp hp2).2
    have hf1 : ∀ v, m₁ v ≠ v := fun v h => (G.ne_of_adj (hm1.2 v)).symm h
    have hf2 : ∀ v, m₂ v ≠ v := fun v h => (G.ne_of_adj (hm2.2 v)).symm h
    set g := m₂ * m₁
    have hm2_orb : ∀ v, permOrbit g (m₂ v) = permOrbit g (m₁ v) := fun v => by
      have h1 : m₂ v = g (m₁ v) := by simp [g, Equiv.Perm.mul_apply, hm1.1]
      rw [h1, permOrbit_eq_of_apply]
    have hdisj : ∀ v, Disjoint (permOrbit g v) (permOrbit g (m₁ v)) :=
      permOrbit_disjoint_of_fpf_involutions m₁ m₂ hm1.1 hm2.1 hf1 hf2
    have hmin_ne : ∀ v, permOrbitMin g v ≠ permOrbitMin g (m₁ v) := fun v h => by
      have h1 := Finset.min'_mem (permOrbit g v) (permOrbit_nonempty _ _)
      have h2 := Finset.min'_mem (permOrbit g (m₁ v)) (permOrbit_nonempty _ _)
      change permOrbitMin g v ∈ permOrbit g v at h1
      change permOrbitMin g (m₁ v) ∈ permOrbit g (m₁ v) at h2
      rw [← h] at h2
      exact Finset.disjoint_left.mp (hdisj v) h1 h2
    let f : Fin n → Fin n := kahnLovaszEncodeFun m₁ m₂
    let fInv : Fin n → Fin n := fun v =>
      if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₂ v else m₁ v
    have hflip : ∀ v,
        (permOrbitMin g (m₁ v) ≤ permOrbitMin g (m₁ (m₁ v))) ↔
        ¬ (permOrbitMin g v ≤ permOrbitMin g (m₁ v)) := fun v => by
      rw [hm1.1 v]
      have hne := hmin_ne v
      exact ⟨fun h1 h2 => hne (le_antisymm h2 h1), fun h => le_of_lt (lt_of_not_ge h)⟩
    have hflip2 : ∀ v,
        (permOrbitMin g (m₂ v) ≤ permOrbitMin g (m₁ (m₂ v))) ↔
        ¬ (permOrbitMin g v ≤ permOrbitMin g (m₁ v)) := fun v => by
      have hm12 : permOrbit g (m₁ (m₂ v)) = permOrbit g v := by
        have : m₁ (m₂ v) = g⁻¹ v := by
          apply g.injective; simp [g, Equiv.Perm.mul_apply, hm1.1, hm2.1]
        rw [this, permOrbit_eq_of_mem g (permOrbit_inv_apply_mem g v)]
      rw [permOrbitMin_congr (hm2_orb v), permOrbitMin_congr hm12]
      have hne := hmin_ne v
      exact ⟨fun h1 h2 => hne (le_antisymm h2 h1), fun h => le_of_lt (lt_of_not_ge h)⟩
    have hleft : Function.LeftInverse fInv f := by
      intro v
      dsimp only [f, fInv, kahnLovaszEncodeFun]
      change (if permOrbitMin g (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v) ≤
          permOrbitMin g (m₁ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v))
        then m₂ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v)
        else m₁ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v)) = v
      by_cases h : permOrbitMin g v ≤ permOrbitMin g (m₁ v)
      · have h' : ¬ (permOrbitMin g (m₁ v) ≤ permOrbitMin g v) := by
          simpa [hm1.1 v] using (hflip v).not.mpr (not_not.mpr h)
        simp only [h, ↓reduceIte, hm1.1 v, h']
      · have h' : permOrbitMin g (m₂ v) ≤ permOrbitMin g (m₁ (m₂ v)) := (hflip2 v).mpr h
        simp only [h, h', ↓reduceIte, hm2.1 v]
    have hright : Function.RightInverse fInv f := by
      intro v
      dsimp only [f, fInv, kahnLovaszEncodeFun]
      change (if permOrbitMin g (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₂ v else m₁ v) ≤
          permOrbitMin g (m₁ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₂ v else m₁ v))
        then m₁ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₂ v else m₁ v)
        else m₂ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₂ v else m₁ v)) = v
      by_cases h : permOrbitMin g v ≤ permOrbitMin g (m₁ v)
      · have h' : ¬ (permOrbitMin g (m₂ v) ≤ permOrbitMin g (m₁ (m₂ v))) :=
          (hflip2 v).not.mpr (not_not.mpr h)
        simp only [h, h', ↓reduceIte, hm2.1 v]
      · have h' : permOrbitMin g (m₁ v) ≤ permOrbitMin g v := by
          simpa [hm1.1 v] using (hflip v).mpr h
        simp only [h, ↓reduceIte, hm1.1 v, h']
    let σ : Equiv.Perm (Fin n) := ⟨f, fInv, hleft, hright⟩
    have hσ_val : ∀ v, σ v = f v := fun _ => rfl
    have hσinv_val : ∀ v, σ⁻¹ v = fInv v := fun _ => rfl
    have hσ_supp : σ ∈ Supp := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
      change G.Adj v (kahnLovaszEncodeFun m₁ m₂ v)
      unfold kahnLovaszEncodeFun
      split_ifs
      · exact hm1.2 v
      · exact hm2.2 v
    have hσ2_step : ∀ v,
        (σ ^ 2) v = if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then g v else g⁻¹ v := by
      intro v
      have hsq : (σ ^ 2) v = f (f v) := by
        rw [sq, Equiv.Perm.mul_apply]; rfl
      rw [hsq]
      dsimp only [f, kahnLovaszEncodeFun]
      change (if permOrbitMin g (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v) ≤
          permOrbitMin g (m₁ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v))
        then m₁ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v)
        else m₂ (if permOrbitMin g v ≤ permOrbitMin g (m₁ v) then m₁ v else m₂ v)) = _
      by_cases h : permOrbitMin g v ≤ permOrbitMin g (m₁ v)
      · have h' : ¬ (permOrbitMin g (m₁ v) ≤ permOrbitMin g (m₁ (m₁ v))) :=
          (hflip v).not.mpr (not_not.mpr h)
        simp only [h, h', ↓reduceIte]; rfl
      · have h' : permOrbitMin g (m₂ v) ≤ permOrbitMin g (m₁ (m₂ v)) := (hflip2 v).mpr h
        simp only [h, h', ↓reduceIte]
        apply g.injective; simp [g, Equiv.Perm.mul_apply, hm1.1, hm2.1]
    have hside_inv : ∀ v (w : Fin n), w ∈ permOrbit g v →
        ((permOrbitMin g w ≤ permOrbitMin g (m₁ w)) ↔
         (permOrbitMin g v ≤ permOrbitMin g (m₁ v))) := by
      intro v w hw
      have h1 : permOrbit g w = permOrbit g v := permOrbit_eq_of_mem g hw
      have h2 : permOrbit g (m₁ w) = permOrbit g (m₁ v) := by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
        have hm1k : m₁ ((g ^ k) v) = (g⁻¹ ^ k) (m₁ v) := inv_conj_pow m₁ m₂ hm1.1 hm2.1 k v
        rw [hm1k]
        have hmem : (g⁻¹ ^ k) (m₁ v) ∈ permOrbit g (m₁ v) := by
          rw [← permOrbit_inv_eq g (m₁ v)]
          exact pow_apply_mem_permOrbit g⁻¹ (m₁ v) k
        exact permOrbit_eq_of_mem g hmem
      rw [permOrbitMin_congr h1, permOrbitMin_congr h2]
    have hσ2_pow : ∀ v (k : ℕ),
        ((σ ^ 2) ^ k) v =
          if permOrbitMin g v ≤ permOrbitMin g (m₁ v)
          then (g ^ k) v else (g⁻¹ ^ k) v := by
      intro v k
      induction k with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        by_cases h : permOrbitMin g v ≤ permOrbitMin g (m₁ v)
        · have hmem := pow_apply_mem_permOrbit g v r
          have h' : permOrbitMin g ((g ^ r) v) ≤ permOrbitMin g (m₁ ((g ^ r) v)) :=
            (hside_inv v _ hmem).mpr h
          simp only [h, ↓reduceIte]
          rw [hσ2_step, pow_succ', Equiv.Perm.mul_apply]
          simp only [h', ↓reduceIte]; rfl
        · have hmem : (g⁻¹ ^ r) v ∈ permOrbit g v := by
            rw [← permOrbit_inv_eq]; exact pow_apply_mem_permOrbit g⁻¹ v r
          have h' : ¬ (permOrbitMin g ((g⁻¹ ^ r) v) ≤ permOrbitMin g (m₁ ((g⁻¹ ^ r) v))) :=
            (hside_inv v _ hmem).not.mpr h
          simp only [h, ↓reduceIte]
          rw [hσ2_step, pow_succ', Equiv.Perm.mul_apply]
          simp only [h', ↓reduceIte]; rfl
    have hσ2_orb : ∀ v, permOrbit (σ ^ 2) v = permOrbit g v := by
      intro v
      by_cases h : permOrbitMin g v ≤ permOrbitMin g (m₁ v)
      · unfold permOrbit
        congr 1; funext k; rw [hσ2_pow v k]; simp only [h, ↓reduceIte]
      · rw [← permOrbit_inv_eq g v]
        unfold permOrbit
        congr 1; funext k; rw [hσ2_pow v k]; simp only [h, ↓reduceIte]
    have hσ_orb_swap : ∀ v, permOrbit (σ ^ 2) (σ v) = permOrbit g (m₁ v) := by
      intro v
      rw [hσ2_orb (σ v), hσ_val]
      dsimp only [f, kahnLovaszEncodeFun]
      split_ifs
      · rfl
      · exact hm2_orb v
    refine ⟨σ, hσ_val, hσ_supp, hσ2_orb, ?_, ?_⟩
    · intro v
      rw [permOrbitMin_congr (hσ2_orb v), permOrbitMin_congr (hσ_orb_swap v), hσ_val, hσinv_val]
      dsimp only [f, fInv, kahnLovaszEncodeFun]
      split_ifs <;> rfl
    · intro v
      rw [permOrbitMin_congr (hσ2_orb v), permOrbitMin_congr (hσ_orb_swap v), hσ_val, hσinv_val]
      dsimp only [f, fInv, kahnLovaszEncodeFun]
      split_ifs <;> rfl
  have hcard_le : (pmCount G) ^ 2 ≤ Supp.card := by
    have hprod_card : (PM ×ˢ PM).card = (pmCount G) ^ 2 := by
      rw [Finset.card_product, sq]; rfl
    rw [← hprod_card]
    let enc : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun p =>
      if h : p ∈ PM ×ˢ PM then Classical.choose (hex_enc p h) else 1
    have hmaps : ∀ p ∈ PM ×ˢ PM, enc p ∈ Supp := fun p hp => by
      dsimp only [enc]; simp only [hp, ↓reduceDIte]
      exact (Classical.choose_spec (hex_enc p hp)).2.1
    have hinj : Set.InjOn enc ((PM ×ˢ PM : Finset _) : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ PM ×ˢ PM := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ PM ×ˢ PM := Finset.mem_coe.mp hp₂
      dsimp only [enc] at heq
      simp only [hp₁', hp₂', ↓reduceDIte] at heq
      have hspec₁ := Classical.choose_spec (hex_enc p₁ hp₁')
      have hspec₂ := Classical.choose_spec (hex_enc p₂ hp₂')
      apply Prod.ext
      · apply Equiv.ext; intro v
        rw [hspec₁.2.2.2.1 v, hspec₂.2.2.2.1 v, heq]
      · apply Equiv.ext; intro v
        rw [hspec₁.2.2.2.2 v, hspec₂.2.2.2.2 v, heq]
    calc
      (PM ×ˢ PM).card = ((PM ×ˢ PM).image enc).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Supp.card := Finset.card_le_card fun σ hσ => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hσ
            exact hmaps p hp
  have hSupp_ne : Supp.Nonempty := Finset.card_pos.mp (by
    have hsq : 0 < (pmCount G) ^ 2 := sq_pos_of_pos hpm
    omega)
  have hbreg := bregman_permanent_log_ineq G.Adj hSupp_ne
  have hdeg_eq : ∀ v : Fin n,
      (Finset.univ.filter (fun j : Fin n => G.Adj v j)).card = G.degree v := fun v => by
    rw [SimpleGraph.degree]
    congr 1; ext j
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg_eq] at hbreg
  have hpm_pos : (0 : ℝ) < (pmCount G : ℝ) := Nat.cast_pos.mpr hpm
  have hlog_sq : 2 * Real.log (pmCount G : ℝ) ≤ Real.log (Supp.card : ℝ) := by
    have hcast : ((pmCount G : ℝ) ^ 2) ≤ (Supp.card : ℝ) := by exact_mod_cast hcard_le
    have hlog := Real.log_le_log (sq_pos_of_pos hpm_pos) hcast
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  exact hlog_sq.trans hbreg

/-- **Kahn–Lovász Matching Bound (exponential form, holds for ALL simple graphs `G`):**
    `pm(G) ≤ exp((1/2) ∑_v bregmanMean (deg_G v))`. -/
theorem kahn_lovasz_pm_ineq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (pmCount G : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * ∑ v : Fin n, bregmanMean (G.degree v)) := by
  by_cases h0 : pmCount G = 0
  · rw [h0, Nat.cast_zero]; exact Real.exp_nonneg _
  · have hpos : 0 < pmCount G := Nat.pos_of_ne_zero h0
    have hlog := kahn_lovasz_pm_log_ineq G hpos
    have hpm_pos : (0 : ℝ) < (pmCount G : ℝ) := Nat.cast_pos.mpr hpos
    rw [← Real.exp_log hpm_pos]
    exact Real.exp_le_exp.mpr (by linarith)

/-! ### Part 3: Birkhoff–von Neumann Theorem & Substochastic Completion -/

/-- A finite set of directed arcs `E ⊆ V × V` is a fixed-point-free partial permutation if it has
    no loops (`x ≠ y`), out-degree at most `1`, and in-degree at most `1`. -/
def IsPartialPerm {V : Type*} (E : Finset (V × V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → e₁ = e₂)

/-- Two directed arcs conflict if their endpoint sets `{e₁.1, e₁.2}` and `{e₂.1, e₂.2}` intersect. -/
def ArcsConflict {V : Type*} (e₁ e₂ : V × V) : Prop :=
  e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2

instance decidableArcsConflict {V : Type*} [DecidableEq V] : DecidableRel (@ArcsConflict V) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- A finite set of directed arcs `M` is pairwise vertex-disjoint if it has no loops and no two
    distinct arcs share any endpoint. -/
def IsVertexDisjoint {V : Type*} (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ ArcsConflict e₁ e₂)

/-- Positive support of a real matrix on `V × V`. -/
noncomputable def matSupport {V : Type*} [Fintype V] (M : V → V → ℝ) : Finset (V × V) :=
  by classical exact Finset.univ.filter (fun p : V × V => 0 < M p.1 p.2)

/-- **Birkhoff–von Neumann Theorem (scaled, with support preservation):**
    Every nonnegative square matrix `M` on a finite type `V` with all row and column sums equal to
    `c ≥ 0` decomposes as `M_{ij} = ∑_σ w(σ) · 1_{σ(i)=j}` with `w(σ) ≥ 0`, `∑_σ w(σ) = c`, and
    every `σ` with `w(σ) > 0` supported on positive entries of `M`. -/
theorem birkhoff_von_neumann_scaled {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (M : V → V → ℝ) (c : ℝ),
      (matSupport M).card ≤ k →
      (∀ i j, 0 ≤ M i j) →
      0 ≤ c →
      (∀ i, ∑ j : V, M i j = c) →
      (∀ j, ∑ i : V, M i j = c) →
      ∃ w : Equiv.Perm V → ℝ,
        (∀ σ, 0 ≤ w σ) ∧
        (∑ σ : Equiv.Perm V, w σ = c) ∧
        (∀ i j, M i j = ∑ σ : Equiv.Perm V, w σ * (if σ i = j then (1 : ℝ) else 0)) ∧
        (∀ σ, 0 < w σ → ∀ i, 0 < M i (σ i)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro M c hcard hnn hc hrow _
    have hempty : matSupport M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hM0 : ∀ i j, M i j = 0 := fun i j => by
      have hnot : (i, j) ∉ matSupport M := by rw [hempty]; exact Finset.notMem_empty _
      simp only [matSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hnn i j)
    by_cases hV : Nonempty V
    · obtain ⟨i₀⟩ := hV
      have hc0 : c = 0 := by rw [← hrow i₀]; simp [hM0]
      refine ⟨fun _ => 0, fun _ => le_rfl, by simp [hc0], fun i j => by simp [hM0 i j],
        fun _ h => (lt_irrefl 0 h).elim⟩
    · refine ⟨fun _ => c, fun _ => hc, ?_, fun i => (hV ⟨i⟩).elim, fun _ _ i => (hV ⟨i⟩).elim⟩
      have : Unique (Equiv.Perm V) :=
        { default := 1, uniq := fun σ => Equiv.ext fun i => (hV ⟨i⟩).elim }
      have hcard1 : Fintype.card (Equiv.Perm V) = 1 := Fintype.card_unique
      rw [Finset.sum_const, Finset.card_univ, hcard1, one_smul]
  | succ k ih =>
    intro M c hcard hnn hc hrow hcol
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hM0 : ∀ i j, M i j = 0 := fun i j => by
        have hsum0 : ∑ j' : V, M i j' = 0 := hrow i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hnn i j')).mp hsum0 j (Finset.mem_univ j)
      refine ⟨fun _ => 0, fun _ => le_rfl, by simp, fun i j => by simp [hM0 i j],
        fun _ h => (lt_irrefl 0 h).elim⟩
    · -- Check Hall's marriage condition on the positive support
      by_cases hV : Nonempty V
      · let t : V → Finset V := fun i => Finset.univ.filter (fun j : V => 0 < M i j)
        have hHall : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := by
          intro S
          have h1 : c * (S.card : ℝ) ≤ c * ((S.biUnion t).card : ℝ) := by
            have hlhs : c * (S.card : ℝ) = ∑ i ∈ S, ∑ j ∈ S.biUnion t, M i j := by
              have hS : c * (S.card : ℝ) = ∑ i ∈ S, ∑ j : V, M i j := by
                simp_rw [hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
              rw [hS]
              apply Finset.sum_congr rfl; intro i hi
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot => ?_
              by_contra hne
              have hpos : 0 < M i j := lt_of_le_of_ne (hnn i j) (Ne.symm hne)
              exact hjnot (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩)
            have hrhs : ∑ i ∈ S, ∑ j ∈ S.biUnion t, M i j ≤ c * ((S.biUnion t).card : ℝ) := by
              rw [Finset.sum_comm]
              calc
                ∑ j ∈ S.biUnion t, ∑ i ∈ S, M i j
                    ≤ ∑ j ∈ S.biUnion t, ∑ i : V, M i j :=
                      Finset.sum_le_sum fun j _ => Finset.sum_le_univ_sum_of_nonneg (fun i => hnn i j)
                _ = ∑ _j ∈ S.biUnion t, c := Finset.sum_congr rfl fun j _ => hcol j
                _ = c * ((S.biUnion t).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            linarith
          have hleR : (S.card : ℝ) ≤ ((S.biUnion t).card : ℝ) := le_of_mul_le_mul_left h1 hc_pos
          exact_mod_cast hleR
        obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
        let σ₀ : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hσ₀_pos : ∀ i : V, 0 < M i (σ₀ i) := fun i =>
          (Finset.mem_filter.mp (hf_mem i)).2
        -- Minimum entry α > 0 along σ₀
        have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hV
        obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => M i (σ₀ i)) huniv_ne
        set α : ℝ := M i₀ (σ₀ i₀)
        have hα_pos : 0 < α := hσ₀_pos i₀
        have hα_le_c : α ≤ c := by
          rw [← hrow i₀]
          exact Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ (σ₀ i₀))
        let M' : V → V → ℝ := fun i j => M i j - if σ₀ i = j then α else 0
        have hM'_nn : ∀ i j, 0 ≤ M' i j := fun i j => by
          dsimp only [M']
          split_ifs with h
          · subst h; linarith [hi₀_min i (Finset.mem_univ i)]
          · linarith [hnn i j]
        have hM'_row : ∀ i, ∑ j : V, M' i j = c - α := fun i => by
          dsimp only [M']
          rw [Finset.sum_sub_distrib, hrow i]
          simp
        have hM'_col : ∀ j, ∑ i : V, M' i j = c - α := fun j => by
          dsimp only [M']
          rw [Finset.sum_sub_distrib, hcol j]
          have h1 : (∑ i : V, if σ₀ i = j then α else 0) = α := by
            rw [Finset.sum_eq_single (σ₀.symm j)]
            · simp
            · intro i _ hne
              have : σ₀ i ≠ j := fun heq => hne (by rw [← heq, Equiv.symm_apply_apply])
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [h1]
        have hsupp_ss : matSupport M' ⊂ matSupport M := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(i₀, σ₀ i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_pos⟩, ?_⟩
            simp [matSupport, M', α]
          · intro p hp
            have hpos := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [M'] at hpos
            split_ifs at hpos <;> linarith
        have hcard' : (matSupport M').card ≤ k := by
          have hlt := Finset.card_lt_card hsupp_ss
          omega
        obtain ⟨w', hw'_nn, hw'_sum, hw'_eq, hw'_supp⟩ :=
          ih M' (c - α) hcard' hM'_nn (by linarith) hM'_row hM'_col
        let w : Equiv.Perm V → ℝ := fun σ => w' σ + if σ = σ₀ then α else 0
        refine ⟨w, ?_, ?_, ?_, ?_⟩
        · intro σ; dsimp only [w]; split_ifs <;> linarith [hw'_nn σ]
        · dsimp only [w]
          rw [Finset.sum_add_distrib, hw'_sum]
          simp
        · intro i j
          dsimp only [w]
          have h1 : ∑ σ : Equiv.Perm V, (w' σ + if σ = σ₀ then α else 0) *
              (if σ i = j then (1 : ℝ) else 0) =
            (∑ σ : Equiv.Perm V, w' σ * (if σ i = j then (1 : ℝ) else 0)) +
              if σ₀ i = j then α else 0 := by
            have hterm : ∀ σ : Equiv.Perm V,
                (w' σ + if σ = σ₀ then α else 0) * (if σ i = j then (1 : ℝ) else 0) =
                  w' σ * (if σ i = j then (1 : ℝ) else 0) +
                  (if σ = σ₀ then (if σ₀ i = j then α else 0) else 0) := fun σ => by
              by_cases h1 : σ = σ₀
              · subst h1; split_ifs <;> ring
              · simp only [h1, ↓reduceIte]; split_ifs <;> ring
            simp_rw [hterm, Finset.sum_add_distrib]
            simp
          rw [h1, ← hw'_eq i j]
          dsimp only [M']; ring
        · intro σ hpos i
          dsimp only [w] at hpos
          by_cases hσ : σ = σ₀
          · subst hσ; exact hσ₀_pos i
          · simp only [hσ, ↓reduceIte, add_zero] at hpos
            have h1 := hw'_supp σ hpos i
            dsimp only [M'] at h1
            split_ifs at h1 <;> linarith
      · refine ⟨fun _ => c, fun _ => le_of_lt hc_pos, ?_, fun i => (hV ⟨i⟩).elim,
          fun _ _ i => (hV ⟨i⟩).elim⟩
        have : Unique (Equiv.Perm V) :=
          { default := 1, uniq := fun σ => Equiv.ext fun i => (hV ⟨i⟩).elim }
        have hcard1 : Fintype.card (Equiv.Perm V) = 1 := Fintype.card_unique
        rw [Finset.sum_const, Finset.card_univ, hcard1, one_smul]

/-- **Birkhoff–von Neumann Substochastic Completion (zero-diagonal → fixed-point-free partial
    permutations):**
    Every nonnegative matrix `Q` on `V × V` with `Q i i = 0`, all row sums `≤ 1`, and all column
    sums `≤ 1` is a convex combination of fixed-point-free partial permutation matrices. -/
theorem birkhoff_substochastic_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ)
    (hnn : ∀ i j, 0 ≤ Q i j)
    (hdiag : ∀ i, Q i i = 0)
    (hrow : ∀ i, ∑ j : V, Q i j ≤ 1)
    (hcol : ∀ j, ∑ i : V, Q i j ≤ 1) :
    ∃ (w : Equiv.Perm (V ⊕ V) → ℝ) (E : Equiv.Perm (V ⊕ V) → Finset (V × V)),
      (∀ t, 0 ≤ w t) ∧
      (∑ t : Equiv.Perm (V ⊕ V), w t = 1) ∧
      (∀ t, IsPartialPerm (E t)) ∧
      (∀ i j : V, Q i j = ∑ t : Equiv.Perm (V ⊕ V), w t * (if (i, j) ∈ E t then (1 : ℝ) else 0)) := by
  -- Construct the 2|V| × 2|V| doubly stochastic completion M on V ⊕ V
  let M : (V ⊕ V) → (V ⊕ V) → ℝ := fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => Q i j
    | Sum.inl i, Sum.inr j => if i = j then 1 - ∑ k : V, Q i k else 0
    | Sum.inr i, Sum.inl j => if i = j then 1 - ∑ k : V, Q k j else 0
    | Sum.inr i, Sum.inr j => Q j i
  have hM_nn : ∀ x y, 0 ≤ M x y := by
    rintro (i | i) (j | j)
    · exact hnn i j
    · dsimp only [M]; split_ifs <;> linarith [hrow i]
    · dsimp only [M]; split_ifs <;> linarith [hcol j]
    · exact hnn j i
  have hM_row : ∀ x, ∑ y : V ⊕ V, M x y = 1 := by
    rintro (i | i)
    · rw [Fintype.sum_sum_type]
      dsimp only [M]
      have h2 : (∑ j : V, if i = j then 1 - ∑ k : V, Q i k else 0) = 1 - ∑ k : V, Q i k := by
        simp
      rw [h2]; ring
    · rw [Fintype.sum_sum_type]
      dsimp only [M]
      have h1 : (∑ j : V, if i = j then 1 - ∑ k : V, Q k j else 0) = 1 - ∑ k : V, Q k i := by
        simp
      rw [h1]; ring
  have hM_col : ∀ y, ∑ x : V ⊕ V, M x y = 1 := by
    rintro (j | j)
    · rw [Fintype.sum_sum_type]
      dsimp only [M]
      have h2 : (∑ i : V, if i = j then 1 - ∑ k : V, Q k j else 0) = 1 - ∑ k : V, Q k j := by
        simp
      rw [h2]; ring
    · rw [Fintype.sum_sum_type]
      dsimp only [M]
      have h1 : (∑ i : V, if i = j then 1 - ∑ k : V, Q i k else 0) = 1 - ∑ k : V, Q j k := by
        simp
      rw [h1]; ring
  obtain ⟨w, hw_nn, hw_sum, hw_eq, hw_supp⟩ :=
    birkhoff_von_neumann_scaled (matSupport M).card M 1 le_rfl hM_nn (by norm_num) hM_row hM_col
  -- Restrict each permutation t to off-diagonal top-left arcs
  let E : Equiv.Perm (V ⊕ V) → Finset (V × V) := fun t =>
    Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ t (Sum.inl p.1) = Sum.inl p.2)
  refine ⟨w, E, hw_nn, hw_sum, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · intro e he; exact (Finset.mem_filter.mp he).2.1
    · intro e₁ he₁ e₂ he₂ h1
      have ht1 := (Finset.mem_filter.mp he₁).2.2
      have ht2 := (Finset.mem_filter.mp he₂).2.2
      rw [h1] at ht1
      have h2 : Sum.inl e₁.2 = (Sum.inl e₂.2 : V ⊕ V) := ht1.symm.trans ht2
      exact Prod.ext h1 (Sum.inl.inj h2)
    · intro e₁ he₁ e₂ he₂ h2
      have ht1 := (Finset.mem_filter.mp he₁).2.2
      have ht2 := (Finset.mem_filter.mp he₂).2.2
      rw [h2] at ht1
      have h1 : Sum.inl e₁.1 = (Sum.inl e₂.1 : V ⊕ V) := t.injective (ht1.trans ht2.symm)
      exact Prod.ext (Sum.inl.inj h1) h2
  · intro i j
    have hMij := hw_eq (Sum.inl i) (Sum.inl j)
    change Q i j = _ at hMij
    rw [hMij]
    apply Finset.sum_congr rfl; intro t _
    by_cases hij : i = j
    · subst hij
      have hnotE : (i, i) ∉ E t := by simp [E]
      simp only [hnotE, ↓reduceIte]
      by_cases ht : t (Sum.inl i) = Sum.inl i
      · simp only [ht, ↓reduceIte]
        have hw0 : w t = 0 := by
          by_contra hne
          have hpos : 0 < w t := lt_of_le_of_ne (hw_nn t) (Ne.symm hne)
          have hMpos := hw_supp t hpos (Sum.inl i)
          rw [ht] at hMpos
          change 0 < Q i i at hMpos
          linarith [hdiag i]
        rw [hw0, zero_mul, zero_mul]
      · simp only [ht, ↓reduceIte]
    · have hiff : (i, j) ∈ E t ↔ t (Sum.inl i) = Sum.inl j := by
        simp [E, hij]
      by_cases ht : t (Sum.inl i) = Sum.inl j
      · have hmem : (i, j) ∈ E t := hiff.mpr ht
        simp only [ht, hmem, ↓reduceIte]
      · have hnot : (i, j) ∉ E t := fun h => ht (hiff.mp h)
        simp only [ht, hnot, ↓reduceIte]

end StsE2E

