module

public import StsE2E.PermanentAndBregman
public import StsE2E.LinearAlgebraAndReserveBijection
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unconditional Finite Coloring, Exchangeability, Cycle-Closure & Trace-Transfer Theorems

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves all four core finite inequalities of Section 2 of Paper 18 (`v2`) **UNCONDITIONALLY**
(zero external hypotheses — Carlen–Lieb–Loss, Brégman, Kahn–Lovász, and Birkhoff–von Neumann
are all proved in `StsE2E.PermanentAndBregman`):

1. **Theorem 2.1 (`log_sum_recoloring_ineq`, `theorem_2_1_second_moment_bound`):**
   Two-coloring second-moment bound `∑_U c(U)^2 ≤ exp(N g(s) + (1/2) N s A(R, s))` for every
   `N`-vertex simple graph of max degree `≤ R`, `s ≥ 1`, and arbitrary masks `V₁, …, V_s`.
2. **Theorem 2.2 (`theorem_2_2_two_end_exchangeability`):**
   Full random-order two-end exchangeability and entropy inequality over uniform `π ∈ S_R`,
   with exact cancellation of `E[log c(U_last)] - E[log c(U_first)] = 0`.
3. **Lemma 2.3 (`lemma_2_3_cycle_closure_entropy`):**
   Full cycle-closure entropy inequality over uniform row orderings `τ ∈ S_N`:
   `H(p) + (log u) E_p[Z₁(σ)] ≤ (N / h) ∑_{k=1}^h log(k - 1 + u) ≤ (N / h) log(h!) + N u (1 + log h) / h`.
4. **Theorem 2.4 (`theorem_2_4_bipartite_trace_transfer`, `theorem_2_4_trace_A4`):**
   Unconditional bipartite trace-transfer 3-matching split on every `H`-regular simple graph
   (zero convex-decomposition hypothesis — powered by `birkhoff_substochastic_decomp`).
-/

@[expose] public section

namespace StsE2E

open Finset

/-! ### Shared Analytic Helpers: Log-Sum-Exp Jensen & Fibre Recoloring -/

/-- Fibre size `c(u) = |{x : U(x) = u}|` for a map `U : Ω → Γ`. -/
def fibreCard {Ω Γ : Type*} [Fintype Ω] [DecidableEq Γ] (U : Ω → Γ) (u : Γ) : ℕ :=
  (Finset.univ.filter (fun x : Ω => U x = u)).card

/-- Exact second-moment fibre identity: `∑_{x : Ω} c(U(x)) = ∑_{u : Γ} c(u)^2`. -/
theorem sum_fibreCard_eq_sum_sq {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (U : Ω → Γ) :
    ∑ x : Ω, (fibreCard U (U x) : ℝ) = ∑ u : Γ, ((fibreCard U u : ℝ) ^ 2) := by
  have h : ∑ x : Ω, fibreCard U (U x) = ∑ u : Γ, fibreCard U u ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro u _
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Ω => U x = u), fibreCard U (U x) =
        ∑ _x ∈ Finset.univ.filter (fun x : Ω => U x = u), fibreCard U u := by
      apply Finset.sum_congr rfl; intro x hx; rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, sq]; rfl
  exact_mod_cast h

/-- **Theorem 2.1(i):** Two-end log-sum recoloring inequality (equation (2.3)):
    `H(p) + E_p[log c(U)] ≤ log(∑_u c(u)^2)`. -/
theorem log_sum_recoloring_ineq {Ω Γ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Γ] [DecidableEq Γ]
    [Nonempty Ω] (U : Ω → Γ) (p : Ω → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : Ω, p x = 1) :
    shannonEntropy p + ∑ x : Ω, p x * Real.log (fibreCard U (U x) : ℝ) ≤
      Real.log (∑ u : Γ, ((fibreCard U u : ℝ) ^ 2)) := by
  have hc_pos : ∀ x : Ω, (0 : ℝ) < (fibreCard U (U x) : ℝ) := fun x => by
    have hmem : x ∈ Finset.univ.filter (fun y : Ω => U y = U x) := by simp
    exact_mod_cast Finset.card_pos.mpr ⟨x, hmem⟩
  have hgibbs := gibbs_weighted_step_ineq Finset.univ Finset.univ_nonempty p
    (fun x => (fibreCard U (U x) : ℝ)) hp_nonneg hp_sum (fun x _ => Finset.mem_univ x)
    (fun x _ => hc_pos x)
  rwa [sum_fibreCard_eq_sum_sq U] at hgibbs

/-- Finite Jensen / Hölder inequality for log-sum-exp:
    `log(∑_a exp(avg_{i ∈ I} y(i, a))) ≤ avg_{i ∈ I} log(∑_a exp(y(i, a)))`. -/
theorem log_sum_exp_avg_le {ι α : Type*} [Fintype α] [Nonempty α]
    (I : Finset ι) (hI : I.Nonempty) (y : ι → α → ℝ) :
    Real.log (∑ a : α, Real.exp (((I.card : ℝ)⁻¹) * ∑ i ∈ I, y i a)) ≤
      ((I.card : ℝ)⁻¹) * ∑ i ∈ I, Real.log (∑ a : α, Real.exp (y i a)) := by
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hI_ne : (I.card : ℝ) ≠ 0 := ne_of_gt hI_pos
  let Z : ι → ℝ := fun i => ∑ a : α, Real.exp (y i a)
  have hZ_pos : ∀ i, 0 < Z i := fun i => by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨a₀, Finset.mem_univ a₀⟩
  have hZ_prod_pos : 0 < ∏ i ∈ I, (Z i) ^ ((I.card : ℝ)⁻¹) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hZ_pos i) _
  -- Pointwise AM-GM: ∏_i (exp(y i a) / Z i)^(1/|I|) ≤ (1/|I|) ∑_i exp(y i a) / Z i
  have hpt : ∀ a : α,
      Real.exp (((I.card : ℝ)⁻¹) * ∑ i ∈ I, y i a) / (∏ i ∈ I, (Z i) ^ ((I.card : ℝ)⁻¹)) ≤
        ((I.card : ℝ)⁻¹) * ∑ i ∈ I, Real.exp (y i a) / Z i := by
    intro a
    have hlhs : Real.exp (((I.card : ℝ)⁻¹) * ∑ i ∈ I, y i a) / (∏ i ∈ I, (Z i) ^ ((I.card : ℝ)⁻¹)) =
        ∏ i ∈ I, (Real.exp (y i a) / Z i) ^ ((I.card : ℝ)⁻¹) := by
      have hnum : Real.exp (((I.card : ℝ)⁻¹) * ∑ i ∈ I, y i a) =
          ∏ i ∈ I, (Real.exp (y i a)) ^ ((I.card : ℝ)⁻¹) := by
        rw [Finset.mul_sum, Real.exp_sum]
        apply Finset.prod_congr rfl; intro i _
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
      rw [hnum, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl; intro i _
      rw [Real.div_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt (hZ_pos i))]
    rw [hlhs]
    have ham := Real.geom_mean_le_arith_mean_weighted I
      (fun _ => (I.card : ℝ)⁻¹) (fun i => Real.exp (y i a) / Z i)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hI_ne])
      (fun i _ => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hZ_pos i)))
    rwa [← Finset.mul_sum] at ham
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpt a)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm] at hsum
  have hrhs1 : ∑ i ∈ I, ∑ a : α, Real.exp (y i a) / Z i = (I.card : ℝ) := by
    have hinner : ∀ i ∈ I, ∑ a : α, Real.exp (y i a) / Z i = 1 := fun i _ => by
      rw [← Finset.sum_div]; exact div_self (ne_of_gt (hZ_pos i))
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrhs1, inv_mul_cancel₀ hI_ne, div_le_one hZ_prod_pos] at hsum
  have hsum_pos : 0 < ∑ a : α, Real.exp (((I.card : ℝ)⁻¹) * ∑ i ∈ I, y i a) := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨a₀, Finset.mem_univ a₀⟩
  have hlog := Real.log_le_log hsum_pos hsum
  have hlog_prod : Real.log (∏ i ∈ I, (Z i) ^ ((I.card : ℝ)⁻¹)) =
      ((I.card : ℝ)⁻¹) * ∑ i ∈ I, Real.log (Z i) := by
    rw [Real.log_prod (fun i _ => ne_of_gt (Real.rpow_pos_of_pos (hZ_pos i) _)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Real.log_rpow (hZ_pos i), mul_comm]
  rwa [hlog_prod] at hlog

/-! ### Part 1: Unconditional Theorem 2.1 (Two-Coloring Second-Moment Bound) -/

/-- `A(R, s) = (1 / (R + 1)) ∑_{j=0}^R log(j + s)` (equation (2.1)). -/
noncomputable def A_val (R s : ℕ) : ℝ :=
  ((R + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (R + 1), Real.log ((j + s : ℕ) : ℝ)

/-- Monotonicity of `A(R, s)` in `R`: for `s ≥ 1` and `d ≤ R`, `A(d, s) ≤ A(R, s)`. -/
theorem A_val_mono {d R s : ℕ} (hs : 1 ≤ s) (hle : d ≤ R) : A_val d s ≤ A_val R s := by
  have hstep : ∀ k : ℕ, A_val k s ≤ A_val (k + 1) s := by
    intro k
    unfold A_val
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hk1 hk2]
    conv_rhs => rw [Finset.sum_range_succ]
    have hmono : ∀ j ∈ Finset.range (k + 1),
        Real.log ((j + s : ℕ) : ℝ) ≤ Real.log ((k + 1 + s : ℕ) : ℝ) := by
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hpos : (0 : ℝ) < ((j + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + s by omega)
      exact Real.log_le_log hpos (by exact_mod_cast (show j + s ≤ k + 1 + s by omega))
    have hsum_le : ∑ j ∈ Finset.range (k + 1), Real.log ((j + s : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 + s : ℕ) : ℝ) := by
      calc
        ∑ j ∈ Finset.range (k + 1), Real.log ((j + s : ℕ) : ℝ)
            ≤ ∑ _j ∈ Finset.range (k + 1), Real.log ((k + 1 + s : ℕ) : ℝ) :=
              Finset.sum_le_sum hmono
        _ = ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 + s : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

/-- Count of earlier neighbors `w ∈ S` whose color bijection `π w` sends `i` to `j`. -/
def earlierColorCount {V : Type*} {s : ℕ} (S : Finset V) (π : V → Equiv.Perm (Fin s))
    (i j : Fin s) : ℕ :=
  (S.filter (fun w => π w i = j)).card

/-- Constant squared-row-norm identity: `∑_j (1 + a_{ij}) = s + |S|`. -/
theorem identity_extension_row_sum_eq {V : Type*} [DecidableEq V] {s : ℕ}
    (S : Finset V) (π : V → Equiv.Perm (Fin s)) (i : Fin s) :
    ∑ j : Fin s, (1 + earlierColorCount S π i j) = s + S.card := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ _j : Fin s, (1 : ℕ)) = s := by simp
  have h2 : ∑ j : Fin s, earlierColorCount S π i j = S.card := by
    unfold earlierColorCount
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro j₁ _ j₂ _ hne
      change Disjoint (S.filter (fun w => π w i = j₁)) (S.filter (fun w => π w i = j₂))
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter] at hw₁ hw₂
      exact hne (hw₁.2.symm.trans hw₂.2)
  rw [h1, h2]

/-- Reverse-order summation lemma over arrays `Fin n → α`. -/
theorem reverse_sum_factorized_bound {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (n : ℕ) (W : ∀ t : Fin n, (Fin t.1 → α) → α → ℝ) (B : Fin n → ℝ),
      (∀ t p x, 0 ≤ W t p x) →
      (∀ t p, ∑ x : α, W t p x ≤ B t) →
      ∑ π : Fin n → α, ∏ t : Fin n, W t (tuplePrefix π t) (π t) ≤ ∏ t : Fin n, B t
  | 0, _, _, _, _ => by simp
  | n + 1, W, B, hW_nonneg, hStep => by
    let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
      { toFun := fun π => (fun i => π i.castSucc, π (Fin.last n))
        invFun := fun q => Fin.snoc (α := fun _ => α) q.1 q.2
        left_inv := fun π => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun q => by ext i <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hprod_split : ∀ (p : Fin n → α) (x : α),
        (∏ t : Fin (n + 1), W t (tuplePrefix (e.symm (p, x)) t) (e.symm (p, x) t)) =
          (∏ t : Fin n, W t.castSucc (tuplePrefix p t) (p t)) * W (Fin.last n) p x := by
      intro p x
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl; intro t _
        have hpref : tuplePrefix (e.symm (p, x)) t.castSucc = tuplePrefix p t := by
          funext j
          change Fin.snoc (α := fun _ => α) p x ⟨j.1, _⟩ = p ⟨j.1, _⟩
          have hj : (⟨j.1, lt_trans j.2 t.castSucc.2⟩ : Fin (n + 1)) =
              (⟨j.1, lt_trans j.2 t.2⟩ : Fin n).castSucc := rfl
          rw [hj, Fin.snoc_castSucc]
        have hval : e.symm (p, x) t.castSucc = p t := by
          change Fin.snoc (α := fun _ => α) p x t.castSucc = p t; simp
        rw [hpref, hval]
      · have hpref : tuplePrefix (e.symm (p, x)) (Fin.last n) = p := by
          funext j
          change Fin.snoc (α := fun _ => α) p x ⟨j.1, _⟩ = p j
          have hj : (⟨j.1, lt_trans j.2 (Fin.last n).2⟩ : Fin (n + 1)) = j.castSucc := rfl
          rw [hj, Fin.snoc_castSucc]
        have hval : e.symm (p, x) (Fin.last n) = x := by
          change Fin.snoc (α := fun _ => α) p x (Fin.last n) = x; simp
        rw [hpref, hval]
    simp_rw [hprod_split, ← Finset.mul_sum]
    have hstep_last :
        ∑ p : Fin n → α, (∏ t : Fin n, W t.castSucc (tuplePrefix p t) (p t)) *
            ∑ x : α, W (Fin.last n) p x ≤
          ∑ p : Fin n → α, (∏ t : Fin n, W t.castSucc (tuplePrefix p t) (p t)) * B (Fin.last n) := by
      apply Finset.sum_le_sum; intro p _
      exact mul_le_mul_of_nonneg_left (hStep (Fin.last n) p)
        (Finset.prod_nonneg fun t _ => hW_nonneg t.castSucc _ _)
    rw [← Finset.sum_mul] at hstep_last
    have hIH := reverse_sum_factorized_bound n
      (fun t => W t.castSucc) (fun t => B t.castSucc)
      (fun t p x => hW_nonneg t.castSucc p x)
      (fun t p => hStep t.castSucc p)
    have hBlast : 0 ≤ B (Fin.last n) := by
      obtain ⟨a₀⟩ := ‹Nonempty α›
      exact (Finset.sum_nonneg fun x _ => hW_nonneg (Fin.last n) (fun _ => a₀) x).trans
        (hStep (Fin.last n) (fun _ => a₀))
    rw [Fin.prod_univ_castSucc]
    exact hstep_last.trans (mul_le_mul_of_nonneg_right hIH hBlast)

/-- **UNCONDITIONAL fixed-order partition-sum bound (2.10)** — zero CLL hypothesis!
    Directly invokes our proved `carlen_lieb_loss_permanent` at every vertex step. -/
theorem two_coloring_weighted_sum_bound_unconditional
    (n s : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj] :
    ∑ π : Fin n → Equiv.Perm (Fin s),
      ∏ t : Fin n,
        ∏ i : Fin s,
          Real.sqrt ((1 + earlierColorCount
            (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t))
            (tuplePrefix π t) i (π t i) : ℕ) : ℝ) ≤
    ∏ t : Fin n,
      (((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
        (((s + (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) ^
          ((s : ℝ) / 2))) := by
  refine reverse_sum_factorized_bound n
    (fun t p σ => ∏ i : Fin s, Real.sqrt ((1 + earlierColorCount
      (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t)) p i (σ i) : ℕ) : ℝ))
    (fun t => ((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
      (((s + (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) ^
        ((s : ℝ) / 2)))
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    (fun t p => ?_)
  let prevNb : Finset (Fin t.1) := Finset.univ.filter (fun w => adj ⟨w.1, lt_trans w.2 t.2⟩ t)
  let A : Fin s → Fin s → ℝ := fun i j => Real.sqrt ((1 + earlierColorCount prevNb p i j : ℕ) : ℝ)
  have hcll := carlen_lieb_loss_permanent A
  have hnonneg : 0 ≤ perm A := perm_nonneg A fun _ _ => Real.sqrt_nonneg _
  rw [abs_of_nonneg hnonneg] at hcll
  have hrow : ∀ i : Fin s,
      Real.sqrt (∑ j : Fin s, (A i j) ^ 2) = Real.sqrt ((s + prevNb.card : ℕ) : ℝ) := fun i => by
    congr 1
    have hsq : ∀ j : Fin s, (A i j) ^ 2 = ((1 + earlierColorCount prevNb p i j : ℕ) : ℝ) := fun j =>
      Real.sq_sqrt (by positivity)
    simp_rw [hsq]
    exact_mod_cast identity_extension_row_sum_eq prevNb p i
  simp_rw [hrow] at hcll
  have hprod : (∏ _i : Fin s, Real.sqrt ((s + prevNb.card : ℕ) : ℝ)) =
      ((s + prevNb.card : ℕ) : ℝ) ^ ((s : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hprod] at hcll
  exact hcll

/-- A masked perfect matching of `G[V]` represented as an involution on `Fin N` fixing `Vᶜ`. -/
def IsMaskedMatching {N : ℕ} (G : SimpleGraph (Fin N)) (V : Finset (Fin N))
    (M : Equiv.Perm (Fin N)) : Prop :=
  (∀ v : Fin N, M (M v) = v) ∧
  (∀ v : Fin N, v ∉ V → M v = v) ∧
  (∀ v ∈ V, M v ∈ V ∧ G.Adj v (M v))

instance decidableIsMaskedMatching {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (M : Equiv.Perm (Fin N)) : Decidable (IsMaskedMatching G V M) := by
  unfold IsMaskedMatching; infer_instance

/-- An ordered `s`-tuple of pairwise edge-disjoint masked matchings in `G`. -/
def IsColorBlock {N s : ℕ} (G : SimpleGraph (Fin N)) (V : Fin s → Finset (Fin N))
    (X : Fin s → Equiv.Perm (Fin N)) : Prop :=
  (∀ i : Fin s, IsMaskedMatching G (V i) (X i)) ∧
  (∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → ∀ v : Fin N, X i₁ v ≠ v → X i₁ v ≠ X i₂ v)

instance decidableIsColorBlock {N s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin s → Finset (Fin N)) (X : Fin s → Equiv.Perm (Fin N)) :
    Decidable (IsColorBlock G V X) := by
  unfold IsColorBlock; infer_instance

/-- Edge-union adjacency indicator of a color block `X`. -/
def unionAdj {N s : ℕ} (X : Fin s → Equiv.Perm (Fin N)) : Fin N → Fin N → Bool :=
  fun u v => decide (∃ i : Fin s, u ≠ v ∧ X i u = v)

/-- Number `c(U)` of valid color blocks with edge union `U`. -/
def recolorCount {N s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin s → Finset (Fin N)) (U : Fin N → Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun X : Fin s → Equiv.Perm (Fin N) =>
    IsColorBlock G V X ∧ unionAdj X = U)).card

/-- Induced cell graph `G[V_{ij}(π)]` on `Fin (V_{ij}(π)).card`. -/
def cellSubgraph {N s : ℕ} (G : SimpleGraph (Fin N)) (V : Fin s → Finset (Fin N))
    (π : Fin N → Equiv.Perm (Fin s)) (i j : Fin s) :
    SimpleGraph (Fin ((V i).filter (fun v => π v i = j)).card) where
  Adj a b :=
    let e := ((V i).filter (fun v => π v i = j)).orderIsoOfFin rfl
    G.Adj (e a).1 (e b).1
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

instance decidableCellSubgraphAdj {N s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin s → Finset (Fin N)) (π : Fin N → Equiv.Perm (Fin s)) (i j : Fin s) :
    DecidableRel (cellSubgraph G V π i j).Adj := fun a b => by
  unfold cellSubgraph; dsimp only; infer_instance

private theorem finset_prod_le_prod_of_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- **UNCONDITIONAL Theorem 2.1(ii) (equation (2.4)):**
    For every `N`-vertex simple graph `G` of maximum degree at most `R`, every `s ≥ 1`, and
    arbitrary masks `V₁, …, V_s ⊆ Fin N`,
    `∑_U c(U)^2 ≤ exp(N g(s) + (1/2) N s A(R, s))`. -/
theorem theorem_2_1_second_moment_bound {N R s : ℕ} (hs : 1 ≤ s)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hDeg : ∀ v : Fin N, G.degree v ≤ R)
    (V : Fin s → Finset (Fin N)) :
    (∑ U : Fin N → Fin N → Bool, ((recolorCount G V U : ℝ) ^ 2)) ≤
      Real.exp ((N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s) := by
  let CB := Finset.univ.filter (fun X : Fin s → Equiv.Perm (Fin N) => IsColorBlock G V X)
  let Pairs := (CB ×ˢ CB).filter (fun p => unionAdj p.1 = unionAdj p.2)
  -- Step 1: ∑_U c(U)^2 = Pairs.card
  have hPairs_card : (∑ U : Fin N → Fin N → Bool, (recolorCount G V U : ℝ) ^ 2) = (Pairs.card : ℝ) := by
    have hnat : ∑ U : Fin N → Fin N → Bool, (recolorCount G V U) ^ 2 = Pairs.card := by
      have h1 : Pairs.card = ∑ U : Fin N → Fin N → Bool,
          (Pairs.filter (fun p => unionAdj p.1 = U)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro U₁ _ U₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [h1]
      apply Finset.sum_congr rfl; intro U _
      rw [sq]
      unfold recolorCount
      rw [← Finset.card_product]
      congr 1; ext ⟨X₁, X₂⟩
      simp only [Pairs, CB, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, rfl⟩, ⟨h2, h2U⟩⟩; exact ⟨⟨⟨h1, h2⟩, h2U.symm⟩, rfl⟩
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩
    exact_mod_cast hnat
  -- Step 2: Cell-product upper bound (2.5): Pairs.card ≤ ∑_π ∏_{i,j} pmCount (cellSubgraph G V π i j)
  have hcell_bound : (Pairs.card : ℝ) ≤
      ∑ π : Fin N → Equiv.Perm (Fin s),
        ∏ i : Fin s, ∏ j : Fin s, (pmCount (cellSubgraph G V π i j) : ℝ) := by
    -- Helper: for any pair (X₁, X₂) ∈ Pairs, construct the vertex color-permutation array π
    have hex_pi : ∀ p ∈ Pairs,
        ∃ π : Fin N → Equiv.Perm (Fin s),
          (∀ v i, v ∉ V i → π v i = i) ∧
          (∀ v i, v ∈ V i → p.2 (π v i) v = p.1 i v ∧ v ∈ V (π v i)) := by
      intro ⟨X₁, X₂⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hpCB, hUeq⟩
      rcases Finset.mem_product.mp hpCB with ⟨h1, h2⟩
      have hCB1 := (Finset.mem_filter.mp h1).2
      have hCB2 := (Finset.mem_filter.mp h2).2
      have hstep : ∀ (Y₁ Y₂ : Fin s → Equiv.Perm (Fin N)),
          IsColorBlock G V Y₁ → IsColorBlock G V Y₂ → unionAdj Y₁ = unionAdj Y₂ →
          ∀ (v : Fin N) (i : Fin s), v ∈ V i → ∃ j : Fin s, Y₂ j v = Y₁ i v ∧ v ∈ V j := by
        intro Y₁ Y₂ hY1 hY2 hYe v i hv
        have hadj := (hY1.1 i).2.2 v hv
        have hne : v ≠ Y₁ i v := G.ne_of_adj hadj.2
        have htrue : unionAdj Y₁ v (Y₁ i v) = true := by
          simp only [unionAdj, decide_eq_true_eq]
          exact ⟨i, hne, rfl⟩
        rw [hYe] at htrue
        simp only [unionAdj, decide_eq_true_eq] at htrue
        obtain ⟨j, _, hj⟩ := htrue
        refine ⟨j, hj, ?_⟩
        by_contra hnot
        have hfix := (hY2.1 j).2.1 v hnot
        exact hne (hj.symm.trans hfix).symm
      have huniq : ∀ (Y : Fin s → Equiv.Perm (Fin N)), IsColorBlock G V Y →
          ∀ (v : Fin N) (j₁ j₂ : Fin s), Y j₁ v ≠ v → Y j₁ v = Y j₂ v → j₁ = j₂ := by
        intro Y hY v j₁ j₂ hne heq
        by_contra hjne
        exact hY.2 j₁ j₂ hjne v hne heq
      let fwd : Fin N → Fin s → Fin s := fun v i =>
        if h : v ∈ V i then Classical.choose (hstep X₁ X₂ hCB1 hCB2 hUeq v i h) else i
      let bwd : Fin N → Fin s → Fin s := fun v j =>
        if h : v ∈ V j then Classical.choose (hstep X₂ X₁ hCB2 hCB1 hUeq.symm v j h) else j
      have hfwd_spec : ∀ v i (h : v ∈ V i), X₂ (fwd v i) v = X₁ i v ∧ v ∈ V (fwd v i) := by
        intro v i h; dsimp only [fwd]; simp only [h, ↓reduceDIte]
        exact Classical.choose_spec (hstep X₁ X₂ hCB1 hCB2 hUeq v i h)
      have hbwd_spec : ∀ v j (h : v ∈ V j), X₁ (bwd v j) v = X₂ j v ∧ v ∈ V (bwd v j) := by
        intro v j h; dsimp only [bwd]; simp only [h, ↓reduceDIte]
        exact Classical.choose_spec (hstep X₂ X₁ hCB2 hCB1 hUeq.symm v j h)
      refine ⟨fun v => ⟨fwd v, bwd v, ?_, ?_⟩, ?_, ?_⟩
      · intro i
        by_cases h : v ∈ V i
        · have ⟨hfeq, hfv⟩ := hfwd_spec v i h
          have ⟨hbeq, _⟩ := hbwd_spec v (fwd v i) hfv
          have hne : X₁ i v ≠ v := (G.ne_of_adj ((hCB1.1 i).2.2 v h).2).symm
          exact (huniq X₁ hCB1 v i (bwd v (fwd v i)) hne (hfeq.symm.trans hbeq.symm)).symm
        · dsimp only [fwd, bwd]; simp only [h, ↓reduceDIte]
      · intro j
        by_cases h : v ∈ V j
        · have ⟨hbeq, hbv⟩ := hbwd_spec v j h
          have ⟨hfeq, _⟩ := hfwd_spec v (bwd v j) hbv
          have hne : X₂ j v ≠ v := (G.ne_of_adj ((hCB2.1 j).2.2 v h).2).symm
          exact (huniq X₂ hCB2 v j (fwd v (bwd v j)) hne (hbeq.symm.trans hfeq.symm)).symm
        · dsimp only [fwd, bwd]; simp only [h, ↓reduceDIte]
      · intro v i h; change fwd v i = i; dsimp only [fwd]; simp only [h, ↓reduceDIte]
      · intro v i h; exact hfwd_spec v i h
    -- Choose π(p) for each p ∈ Pairs and sum over fibers by π
    let piOf : (Fin s → Equiv.Perm (Fin N)) × (Fin s → Equiv.Perm (Fin N)) →
        (Fin N → Equiv.Perm (Fin s)) := fun p =>
      if h : p ∈ Pairs then Classical.choose (hex_pi p h) else fun _ => 1
    have hnat : Pairs.card ≤
        ∑ π : Fin N → Equiv.Perm (Fin s),
          ∏ i : Fin s, ∏ j : Fin s, pmCount (cellSubgraph G V π i j) := by
      have hfib : Pairs.card = ∑ π : Fin N → Equiv.Perm (Fin s),
          (Pairs.filter (fun p => piOf p = π)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro π₁ _ π₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      apply Finset.sum_le_sum; intro π _
      -- On the fiber Pairs_π, inject each (X₁, X₂) into the product of cell perfect matchings
      let PMType := ∀ (p : Fin s × Fin s),
        { m : Equiv.Perm (Fin ((V p.1).filter (fun v => π v p.1 = p.2)).card) //
          IsPerfectMatching (cellSubgraph G V π p.1 p.2) m }
      have hcard_PM : Fintype.card PMType =
          ∏ i : Fin s, ∏ j : Fin s, pmCount (cellSubgraph G V π i j) := by
        rw [Fintype.card_pi, Fintype.prod_prod_type]
        apply Finset.prod_congr rfl; intro i _
        apply Finset.prod_congr rfl; intro j _
        rw [Fintype.card_subtype]; rfl
      rw [← hcard_PM]
      -- Construct the cell-matching tuple for each p in the fiber
      have hex_cell : ∀ p ∈ Pairs.filter (fun p => piOf p = π),
          ∃ m : PMType,
            ∀ (i j : Fin s) (a : Fin ((V i).filter (fun v => π v i = j)).card),
              let e := ((V i).filter (fun v => π v i = j)).orderIsoOfFin rfl
              (e ((m (i, j)).1 a)).1 = p.1 i (e a).1 := by
        intro ⟨X₁, X₂⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpi_eq⟩
        have hspec := Classical.choose_spec (hex_pi (X₁, X₂) hpP)
        have hpi_def : piOf (X₁, X₂) = Classical.choose (hex_pi (X₁, X₂) hpP) := by
          dsimp only [piOf]; simp only [hpP, ↓reduceDIte]
        rw [← hpi_def, hpi_eq] at hspec
        rcases Finset.mem_filter.mp hpP with ⟨hpCB, _⟩
        rcases Finset.mem_product.mp hpCB with ⟨h1, h2⟩
        have hCB1 := (Finset.mem_filter.mp h1).2
        have hCB2 := (Finset.mem_filter.mp h2).2
        -- For each (i, j), X₁ i maps V_{ij}(π) to itself as a perfect matching
        have hcell_closed : ∀ (i j : Fin s) (v : Fin N),
            v ∈ (V i).filter (fun v => π v i = j) →
            X₁ i v ∈ (V i).filter (fun v => π v i = j) := by
          intro i j v hv
          rcases Finset.mem_filter.mp hv with ⟨hvV, hpiv⟩
          have hwV : X₁ i v ∈ V i := ((hCB1.1 i).2.2 v hvV).1
          have h2v : X₂ j v = X₁ i v := by rw [← hpiv]; exact (hspec.2 v i hvV).1
          have h2w : X₂ j (X₁ i v) = v := by rw [← h2v, (hCB2.1 j).1 v]
          have h1w : X₁ i (X₁ i v) = v := (hCB1.1 i).1 v
          have hne : X₂ j (X₁ i v) ≠ X₁ i v := by
            rw [h2w]; exact G.ne_of_adj ((hCB1.1 i).2.2 v hvV).2
          have hpiw_eq : X₂ (π (X₁ i v) i) (X₁ i v) = X₁ i (X₁ i v) := (hspec.2 (X₁ i v) i hwV).1
          have hpiw : π (X₁ i v) i = j := by
            by_contra hne_j
            exact hCB2.2 j (π (X₁ i v) i) (Ne.symm hne_j) (X₁ i v) hne (h2w.trans (h1w.symm.trans hpiw_eq.symm))
          exact Finset.mem_filter.mpr ⟨hwV, hpiw⟩
        let buildM : ∀ (ij : Fin s × Fin s),
            { m : Equiv.Perm (Fin ((V ij.1).filter (fun v => π v ij.1 = ij.2)).card) //
              IsPerfectMatching (cellSubgraph G V π ij.1 ij.2) m } := fun ⟨i, j⟩ => by
          let Sij := (V i).filter (fun v => π v i = j)
          let e := Sij.orderIsoOfFin rfl
          let f : Fin Sij.card → Fin Sij.card := fun a =>
            e.symm ⟨X₁ i (e a).1, hcell_closed i j (e a).1 (e a).2⟩
          have hf_inv : Function.Involutive f := fun a => by
            dsimp only [f]
            apply e.injective
            apply Subtype.ext
            simp only [OrderIso.apply_symm_apply]
            exact (hCB1.1 i).1 (e a).1
          refine ⟨⟨f, f, hf_inv.leftInverse, hf_inv.rightInverse⟩, hf_inv, fun a => ?_⟩
          change G.Adj (e a).1 (e (f a)).1
          dsimp only [f]
          simp only [OrderIso.apply_symm_apply]
          exact ((hCB1.1 i).2.2 (e a).1 (Finset.mem_filter.mp (e a).2).1).2
        refine ⟨buildM, fun i j a => ?_⟩
        dsimp only [buildM]
        simp only [Equiv.coe_fn_mk, OrderIso.apply_symm_apply]
      by_cases hfib_ne : (Pairs.filter (fun p => piOf p = π)).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hfib_ne
        have hPM_ne : Nonempty PMType := ⟨Classical.choose (hex_cell p₀ hp₀)⟩
        let enc : (Fin s → Equiv.Perm (Fin N)) × (Fin s → Equiv.Perm (Fin N)) → PMType := fun p =>
          if h : p ∈ Pairs.filter (fun p => piOf p = π) then Classical.choose (hex_cell p h)
          else Classical.choice hPM_ne
        have hinj : Set.InjOn enc ((Pairs.filter (fun p => piOf p = π) : Finset _) : Set _) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' : p₁ ∈ Pairs.filter (fun p => piOf p = π) := Finset.mem_coe.mp hp₁
          have hp₂' : p₂ ∈ Pairs.filter (fun p => piOf p = π) := Finset.mem_coe.mp hp₂
          dsimp only [enc] at heq
          simp only [hp₁', hp₂', ↓reduceDIte] at heq
          have hm₁ := Classical.choose_spec (hex_cell p₁ hp₁')
          have hm₂ := Classical.choose_spec (hex_cell p₂ hp₂')
          rcases Finset.mem_filter.mp hp₁' with ⟨hp₁P, hpi₁⟩
          rcases Finset.mem_filter.mp hp₂' with ⟨hp₂P, hpi₂⟩
          have hs₁ := Classical.choose_spec (hex_pi p₁ hp₁P)
          have hs₂ := Classical.choose_spec (hex_pi p₂ hp₂P)
          have hpi₁_def : piOf p₁ = Classical.choose (hex_pi p₁ hp₁P) := by
            dsimp only [piOf]; simp only [hp₁P, ↓reduceDIte]
          have hpi₂_def : piOf p₂ = Classical.choose (hex_pi p₂ hp₂P) := by
            dsimp only [piOf]; simp only [hp₂P, ↓reduceDIte]
          rw [← hpi₁_def, hpi₁] at hs₁
          rw [← hpi₂_def, hpi₂] at hs₂
          have hCB1_1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁P).1).1).2
          have hCB1_2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁P).1).2).2
          have hCB2_1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂P).1).1).2
          have hCB2_2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂P).1).2).2
          have hX1_eq : p₁.1 = p₂.1 := by
            funext i; apply Equiv.ext; intro v
            by_cases hv : v ∈ V i
            · set j := π v i
              have hv_cell : v ∈ (V i).filter (fun w => π w i = j) :=
                Finset.mem_filter.mpr ⟨hv, rfl⟩
              let e := ((V i).filter (fun w => π w i = j)).orderIsoOfFin rfl
              let a := e.symm ⟨v, hv_cell⟩
              have hea : (e a).1 = v := by simp [a]
              have h1 := hm₁ i j a
              have h2 := hm₂ i j a
              rw [heq] at h1
              rw [← hea, ← h1, h2]
            · rw [(hCB1_1.1 i).2.1 v hv, (hCB2_1.1 i).2.1 v hv]
          have hX2_eq : p₁.2 = p₂.2 := by
            funext j; apply Equiv.ext; intro v
            by_cases hv : v ∈ V j
            · set i := (π v).symm j
              have hpi_i : π v i = j := by simp [i]
              have hv_i : v ∈ V i := by
                by_contra hnot
                have hfix := hs₁.1 v i hnot
                have : j = i := hpi_i.symm.trans hfix
                exact hnot (this ▸ hv)
              have h1 := (hs₁.2 v i hv_i).1
              have h2 := (hs₂.2 v i hv_i).1
              rw [hpi_i] at h1 h2
              rw [h1, h2, hX1_eq]
            · rw [(hCB1_2.1 j).2.1 v hv, (hCB2_2.1 j).2.1 v hv]
          exact Prod.ext hX1_eq hX2_eq
        calc
          (Pairs.filter (fun p => piOf p = π)).card
              = ((Pairs.filter (fun p => piOf p = π)).image enc).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card PMType := Finset.card_le_univ _
      · rw [Finset.not_nonempty_iff_eq_empty] at hfib_ne
        rw [hfib_ne, Finset.card_empty]
        exact Nat.zero_le _
    exact_mod_cast hnat
  -- Step 3: Kahn–Lovász per cell + degree domination (2.7)
  let localDeg : (Fin N → Equiv.Perm (Fin s)) → Fin N → Fin s → ℕ :=
    fun π v i => (Finset.univ.filter (fun w : Fin N => G.Adj v w ∧ π w i = π v i)).card
  have hkl_bound :
      (∑ π : Fin N → Equiv.Perm (Fin s),
        ∏ i : Fin s, ∏ j : Fin s, (pmCount (cellSubgraph G V π i j) : ℝ)) ≤
      ∑ π : Fin N → Equiv.Perm (Fin s),
        Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i)) := by
    apply Finset.sum_le_sum; intro π _
    calc
      ∏ i : Fin s, ∏ j : Fin s, (pmCount (cellSubgraph G V π i j) : ℝ)
          ≤ ∏ i : Fin s, ∏ j : Fin s,
              Real.exp ((1 / 2 : ℝ) * ∑ a : Fin ((V i).filter (fun v => π v i = j)).card,
                bregmanMean ((cellSubgraph G V π i j).degree a)) := by
            refine finset_prod_le_prod_of_nonneg Finset.univ _ _
              (fun i _ => Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
              (fun i _ => finset_prod_le_prod_of_nonneg Finset.univ _ _
                (fun j _ => Nat.cast_nonneg _)
                (fun j _ => kahn_lovasz_pm_ineq (cellSubgraph G V π i j)))
      _ = Real.exp ((1 / 2 : ℝ) *
            ∑ i : Fin s, ∑ j : Fin s,
              ∑ a : Fin ((V i).filter (fun v => π v i = j)).card,
                bregmanMean ((cellSubgraph G V π i j).degree a)) := by
            simp_rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i)) := by
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            conv_rhs => rw [Finset.sum_comm]
            apply Finset.sum_le_sum; intro i _
            -- Sum over j and cell vertices a ≤ sum over v : Fin N of bregmanMean (localDeg π v i)
            have hcell_le : ∀ j : Fin s,
                (∑ a : Fin ((V i).filter (fun v => π v i = j)).card,
                  bregmanMean ((cellSubgraph G V π i j).degree a)) ≤
                ∑ v ∈ (V i).filter (fun v => π v i = j), bregmanMean (localDeg π v i) := by
              intro j
              let Sij := (V i).filter (fun v => π v i = j)
              let e := Sij.orderIsoOfFin rfl
              have hsum_eq : ∑ v ∈ Sij, bregmanMean (localDeg π v i) =
                  ∑ a : Fin Sij.card, bregmanMean (localDeg π (e a).1 i) := by
                rw [← Finset.sum_coe_sort Sij (fun v => bregmanMean (localDeg π v i))]
                exact (Equiv.sum_comp e.toEquiv (fun x : Sij => bregmanMean (localDeg π x.1 i))).symm
              rw [hsum_eq]
              apply Finset.sum_le_sum; intro a _
              apply bregmanMean_mono
              -- cellSubgraph degree ≤ localDeg π (e a).1 i
              rw [SimpleGraph.degree]
              have hcard_le : ((cellSubgraph G V π i j).neighborFinset a).card ≤
                  (Finset.univ.filter (fun w : Fin N => G.Adj (e a).1 w ∧ π w i = π (e a).1 i)).card := by
                have hinj : Set.InjOn (fun b : Fin Sij.card => (e b).1)
                    (((cellSubgraph G V π i j).neighborFinset a : Finset _) : Set _) := by
                  intro b₁ _ b₂ _ h
                  exact e.injective (Subtype.ext h)
                rw [← Finset.card_image_of_injOn hinj]
                apply Finset.card_le_card
                intro w hw
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
                have hadj : G.Adj (e a).1 (e b).1 :=
                  (SimpleGraph.mem_neighborFinset (cellSubgraph G V π i j) a b).mp hb
                have hpa : π (e a).1 i = j := (Finset.mem_filter.mp (e a).2).2
                have hpb : π (e b).1 i = j := (Finset.mem_filter.mp (e b).2).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hpb.trans hpa.symm⟩
              exact hcard_le
            calc
              ∑ j : Fin s, ∑ a : Fin ((V i).filter (fun v => π v i = j)).card,
                  bregmanMean ((cellSubgraph G V π i j).degree a)
                  ≤ ∑ j : Fin s, ∑ v ∈ (V i).filter (fun v => π v i = j),
                      bregmanMean (localDeg π v i) := Finset.sum_le_sum fun j _ => hcell_le j
              _ = ∑ v ∈ V i, bregmanMean (localDeg π v i) := by
                    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => π v i) (t := Finset.univ)
                      (fun _ _ => Finset.mem_univ _)]
              _ ≤ ∑ v : Fin N, bregmanMean (localDeg π v i) :=
                    Finset.sum_le_univ_sum_of_nonneg fun v => bregmanMean_nonneg _
  -- Step 4: Average over uniform vertex orderings τ ∈ S_N using Rank Uniformity + Log-Sum-Exp Jensen + CLL!
  have hmain_log :
      Real.log (∑ π : Fin N → Equiv.Perm (Fin s),
        Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i))) ≤
      (N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s := by
    let y : Equiv.Perm (Fin N) → (Fin N → Equiv.Perm (Fin s)) → ℝ := fun τ π =>
      (1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s,
        Real.log ((1 + beforeCount
          (Finset.univ.filter (fun w : Fin N => G.Adj v w ∧ π w i = π v i)) v τ : ℕ) : ℝ)
    -- Step 4a: For every π, exponent ≤ avg_τ y τ π
    have hdom : ∀ π : Fin N → Equiv.Perm (Fin s),
        (1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i) ≤
          ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹) * ∑ τ : Equiv.Perm (Fin N), y τ π := by
      intro π
      have hcardN : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = (Nat.factorial N : ℝ) := by
        rw [Fintype.card_perm, Fintype.card_fin]
      have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
      have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := ne_of_gt hfac_pos
      rw [hcardN]
      dsimp only [y]
      conv_rhs => rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap : ∀ v : Fin N,
          ∑ τ : Equiv.Perm (Fin N), ∑ i : Fin s,
              Real.log ((1 + beforeCount
                (Finset.univ.filter (fun w : Fin N => G.Adj v w ∧ π w i = π v i)) v τ : ℕ) : ℝ) =
            (Nat.factorial N : ℝ) * ∑ i : Fin s, bregmanMean (localDeg π v i + 1) := by
        intro v
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        let T := Finset.univ.filter (fun w : Fin N => G.Adj v w ∧ π w i = π v i)
        have hvnot : v ∉ T := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2.1
        rw [sum_perm_beforeCount T hvnot (fun k => Real.log ((1 + k : ℕ) : ℝ))]
        have hsum_fac : ∑ k ∈ Finset.range (T.card + 1), Real.log ((1 + k : ℕ) : ℝ) =
            Real.log (Nat.factorial (T.card + 1) : ℝ) := by
          have hbij : ∑ k ∈ Finset.range (T.card + 1), Real.log ((1 + k : ℕ) : ℝ) =
              ∑ m ∈ Finset.Icc 1 (T.card + 1), Real.log (m : ℝ) := by
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
            · intro k₁ _ k₂ _ h; omega
            · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
              exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; congr 1; push_cast; ring
          rw [hbij]
          -- sum_{m=1}^{d} log m = log(d!)
          have hlogfac : ∀ d : ℕ, ∑ m ∈ Finset.Icc 1 d, Real.log (m : ℝ) = Real.log (Nat.factorial d : ℝ) := by
            intro d; induction d with
            | zero => simp
            | succ r ih =>
              have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ]
              push_cast
              have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
              have hfr : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
              rw [Real.log_mul (ne_of_gt hr1) (ne_of_gt hfr)]
          exact hlogfac (T.card + 1)
        rw [hsum_fac]
        have hTdef : T.card = localDeg π v i := rfl
        rw [hTdef]
        unfold bregmanMean
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        ring
      simp_rw [hswap, ← Finset.mul_sum]
      have hcancel : (Nat.factorial N : ℝ)⁻¹ * ((1 / 2 : ℝ) * ((Nat.factorial N : ℝ) *
          ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i + 1))) =
          (1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i + 1) := by
        field_simp [hfac_ne]
      rw [hcancel]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => bregmanMean_step_le _
    -- Step 4b: Monotonicity + Log-Sum-Exp Jensen over τ
    have hsum_le :
        (∑ π : Fin N → Equiv.Perm (Fin s),
          Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i))) ≤
        ∑ π : Fin N → Equiv.Perm (Fin s),
          Real.exp (((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin N), y τ π) :=
      Finset.sum_le_sum fun π _ => Real.exp_le_exp.mpr (hdom π)
    have hpos_lhs : 0 < ∑ π : Fin N → Equiv.Perm (Fin s),
        Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i)) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 1, Finset.mem_univ _⟩
    have hjensen := (Real.log_le_log hpos_lhs hsum_le).trans
      (log_sum_exp_avg_le (Finset.univ : Finset (Equiv.Perm (Fin N))) Finset.univ_nonempty y)
    -- Step 4c: For each fixed τ, apply unconditional CLL bound (2.10)
    have hfixed_tau : ∀ τ : Equiv.Perm (Fin N),
        Real.log (∑ π : Fin N → Equiv.Perm (Fin s), Real.exp (y τ π)) ≤
          (N : ℝ) * gRate s +
            ((s : ℝ) / 2) * ∑ v : Fin N, Real.log ((s + beforeCount (G.neighborFinset v) v τ : ℕ) : ℝ) := by
      intro τ
      -- Reindex vertices via t ↦ τ.symm t so vertex v sits at position τ v
      let adj' : Fin N → Fin N → Prop := fun t₁ t₂ => G.Adj (τ.symm t₁) (τ.symm t₂)
      let : DecidableRel adj' := fun t₁ t₂ => inferInstanceAs (Decidable (G.Adj (τ.symm t₁) (τ.symm t₂)))
      let reidx : (Fin N → Equiv.Perm (Fin s)) ≃ (Fin N → Equiv.Perm (Fin s)) :=
        Equiv.arrowCongr τ (Equiv.refl _)
      have hreidx_sum :
          (∑ π : Fin N → Equiv.Perm (Fin s), Real.exp (y τ π)) =
            ∑ π' : Fin N → Equiv.Perm (Fin s),
              ∏ t : Fin N, ∏ i : Fin s,
                Real.sqrt ((1 + earlierColorCount
                  (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t))
                  (tuplePrefix π' t) i (π' t i) : ℕ) : ℝ) := by
        rw [← Equiv.sum_comp reidx.symm]
        apply Finset.sum_congr rfl; intro π' _
        dsimp only [y]
        rw [Finset.mul_sum, Real.exp_sum, ← Equiv.prod_comp τ.symm]
        apply Finset.prod_congr rfl; intro t _
        rw [Finset.mul_sum, Real.exp_sum]
        apply Finset.prod_congr rfl; intro i _
        have hcnt : beforeCount
            (Finset.univ.filter (fun w : Fin N => G.Adj (τ.symm t) w ∧
              reidx.symm π' w i = reidx.symm π' (τ.symm t) i)) (τ.symm t) τ =
            earlierColorCount
              (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t))
              (tuplePrefix π' t) i (π' t i) := by
          unfold beforeCount earlierColorCount
          refine Finset.card_bij (fun w hw => ⟨(τ w).1, by
            have hlt := (Finset.mem_filter.mp hw).2
            simpa using hlt⟩) ?_ ?_ ?_
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hw1, hlt⟩
            rcases Finset.mem_filter.mp hw1 with ⟨_, hadj, hpieq⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change G.Adj (τ.symm ⟨(τ w).1, _⟩) (τ.symm t)
              have hfin : (⟨(τ w).1, lt_trans (by simpa using hlt) t.2⟩ : Fin N) = τ w := Fin.ext rfl
              rw [hfin, Equiv.symm_apply_apply]
              exact G.adj_symm hadj
            · change π' ⟨(τ w).1, _⟩ i = π' t i
              have hfin : (⟨(τ w).1, lt_trans (by simpa using hlt) t.2⟩ : Fin N) = τ w := Fin.ext rfl
              rw [hfin]
              simpa [reidx] using hpieq
          · intro w₁ _ w₂ _ h
            have hval : (τ w₁).1 = (τ w₂).1 := congrArg (Fin.val : Fin t.1 → ℕ) h
            exact τ.injective (Fin.ext hval)
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hu1, hpieq⟩
            have hadj : G.Adj (τ.symm ⟨u.1, lt_trans u.2 t.2⟩) (τ.symm t) :=
              (Finset.mem_filter.mp hu1).2
            refine ⟨τ.symm ⟨u.1, lt_trans u.2 t.2⟩, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm hadj, ?_⟩, ?_⟩
              · simpa [reidx, tuplePrefix] using hpieq
              · simp [Fin.lt_def, u.2]
            · apply Fin.ext; simp
        rw [hcnt]
        have hpos : (0 : ℝ) < ((1 + earlierColorCount
            (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t))
            (tuplePrefix π' t) i (π' t i) : ℕ) : ℝ) := by positivity
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
      rw [hreidx_sum]
      have hcll_prod := two_coloring_weighted_sum_bound_unconditional N s adj'
      have hsum_pos : 0 < ∑ π' : Fin N → Equiv.Perm (Fin s),
          ∏ t : Fin N, ∏ i : Fin s,
            Real.sqrt ((1 + earlierColorCount
              (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t))
              (tuplePrefix π' t) i (π' t i) : ℕ) : ℝ) := by
        refine Finset.sum_pos (fun π' _ => Finset.prod_pos fun t _ => Finset.prod_pos fun i _ =>
          Real.sqrt_pos.mpr (by positivity)) ⟨fun _ => 1, Finset.mem_univ _⟩
      have hlog_cll := Real.log_le_log hsum_pos hcll_prod
      have hs0 : s ≠ 0 := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
      have hfactor_pos : ∀ t : Fin N,
          0 < ((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
            (((s + (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) ^
              ((s : ℝ) / 2)) := fun t => by
        have hsp : (0 : ℝ) < ((s + (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < s + _ by omega)
        exact mul_pos (div_pos hfac_pos (Real.rpow_pos_of_pos hs_pos _)) (Real.rpow_pos_of_pos hsp _)
      rw [Real.log_prod (fun t _ => ne_of_gt (hfactor_pos t))] at hlog_cll
      refine hlog_cll.trans (le_of_eq ?_)
      have hterm_log : ∀ t : Fin N,
          Real.log (((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
            (((s + (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) ^
              ((s : ℝ) / 2))) =
          gRate s + ((s : ℝ) / 2) *
            Real.log ((s + beforeCount (G.neighborFinset (τ.symm t)) (τ.symm t) τ : ℕ) : ℝ) := by
        intro t
        have hnb_eq : (Finset.univ.filter (fun w : Fin t.1 => adj' ⟨w.1, lt_trans w.2 t.2⟩ t)).card =
            beforeCount (G.neighborFinset (τ.symm t)) (τ.symm t) τ := by
          unfold beforeCount
          refine Finset.card_bij (fun u _ => τ.symm ⟨u.1, lt_trans u.2 t.2⟩) ?_ ?_ ?_
          · intro u hu
            have hadj : G.Adj (τ.symm ⟨u.1, lt_trans u.2 t.2⟩) (τ.symm t) :=
              (Finset.mem_filter.mp hu).2
            refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (G.adj_symm hadj), ?_⟩
            simp [Fin.lt_def, u.2]
          · intro u₁ _ u₂ _ h
            have h1 := τ.symm.injective h
            exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h1)
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwN, hlt⟩
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
            have hlt' : (τ w).1 < t.1 := by simpa using hlt
            refine ⟨⟨(τ w).1, hlt'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change G.Adj (τ.symm ⟨(τ w).1, _⟩) (τ.symm t)
              have hfin : (⟨(τ w).1, lt_trans hlt' t.2⟩ : Fin N) = τ w := Fin.ext rfl
              rw [hfin, Equiv.symm_apply_apply]; exact G.adj_symm hadj
            · have hfin : (⟨(τ w).1, lt_trans hlt' t.2⟩ : Fin N) = τ w := Fin.ext rfl
              rw [hfin, Equiv.symm_apply_apply]
        rw [hnb_eq]
        have hsp : (0 : ℝ) < ((s + beforeCount (G.neighborFinset (τ.symm t)) (τ.symm t) τ : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < s + _ by omega)
        rw [Real.log_mul (ne_of_gt (div_pos hfac_pos (Real.rpow_pos_of_pos hs_pos _)))
            (ne_of_gt (Real.rpow_pos_of_pos hsp _)),
          Real.log_div (ne_of_gt hfac_pos) (ne_of_gt (Real.rpow_pos_of_pos hs_pos _)),
          Real.log_rpow hs_pos, Real.log_rpow hsp]
        unfold gRate
        simp only [hs0, ↓reduceIte]
      simp_rw [hterm_log, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1; congr 1
      exact Equiv.sum_comp τ.symm (fun v => Real.log ((s + beforeCount (G.neighborFinset v) v τ : ℕ) : ℝ))
    -- Step 4d: Average hfixed_tau over τ ∈ S_N using Rank Uniformity + A_val_mono
    have hcardN : ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ) = (Nat.factorial N : ℝ) := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := ne_of_gt hfac_pos
    have havg_bound :
        (((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin N), Real.log (∑ π : Fin N → Equiv.Perm (Fin s), Real.exp (y τ π)) ≤
        (N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s := by
      rw [hcardN]
      calc
        (Nat.factorial N : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin N), Real.log (∑ π : Fin N → Equiv.Perm (Fin s), Real.exp (y τ π))
            ≤ (Nat.factorial N : ℝ)⁻¹ *
              ∑ τ : Equiv.Perm (Fin N), ((N : ℝ) * gRate s +
                ((s : ℝ) / 2) * ∑ v : Fin N,
                  Real.log ((s + beforeCount (G.neighborFinset v) v τ : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hfixed_tau τ) (by positivity)
        _ = (N : ℝ) * gRate s +
              ((s : ℝ) / 2) * ∑ v : Fin N, A_val (G.degree v) s := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
              have hv_eval : ∀ v : Fin N,
                  ∑ τ : Equiv.Perm (Fin N),
                    Real.log ((s + beforeCount (G.neighborFinset v) v τ : ℕ) : ℝ) =
                  (Nat.factorial N : ℝ) * A_val (G.degree v) s := by
                intro v
                have hvnot : v ∉ G.neighborFinset v := fun h =>
                  G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
                rw [sum_perm_beforeCount (G.neighborFinset v) hvnot (fun k => Real.log ((s + k : ℕ) : ℝ))]
                have hdeg : (G.neighborFinset v).card = G.degree v := rfl
                rw [hdeg]
                unfold A_val
                have hcomm : ∑ k ∈ Finset.range (G.degree v + 1), Real.log ((s + k : ℕ) : ℝ) =
                    ∑ j ∈ Finset.range (G.degree v + 1), Real.log ((j + s : ℕ) : ℝ) :=
                  Finset.sum_congr rfl fun j _ => by congr 1; push_cast; ring
                rw [hcomm]; ring
              simp_rw [hv_eval, ← Finset.mul_sum]
              field_simp [hfac_ne]
        _ ≤ (N : ℝ) * gRate s + ((s : ℝ) / 2) * ∑ _v : Fin N, A_val R s := by
              apply add_le_add_right
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Finset.sum_le_sum fun v _ => A_val_mono hs (hDeg v)
        _ = (N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hjensen.trans havg_bound
  -- Combine Steps 1–4
  have hsum_pos : 0 < ∑ π : Fin N → Equiv.Perm (Fin s),
      Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 1, Finset.mem_univ _⟩
  calc
    (∑ U : Fin N → Fin N → Bool, ((recolorCount G V U : ℝ) ^ 2))
        = (Pairs.card : ℝ) := hPairs_card
    _ ≤ ∑ π : Fin N → Equiv.Perm (Fin s),
          ∏ i : Fin s, ∏ j : Fin s, (pmCount (cellSubgraph G V π i j) : ℝ) := hcell_bound
    _ ≤ ∑ π : Fin N → Equiv.Perm (Fin s),
          Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i)) := hkl_bound
    _ = Real.exp (Real.log (∑ π : Fin N → Equiv.Perm (Fin s),
          Real.exp ((1 / 2 : ℝ) * ∑ v : Fin N, ∑ i : Fin s, bregmanMean (localDeg π v i)))) :=
          (Real.exp_log hsum_pos).symm
    _ ≤ Real.exp ((N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s) :=
          Real.exp_le_exp.mpr hmain_log

/-! ### Part 2: Unconditional Theorem 2.2 (Two-End Exchangeability Cancellation) -/

/-- Exact telescoping of the per-step rate potential `λ_r = g(r) - g(r - 1)`:
    `∑_{r = s+1}^{R-s} (g(r) - g(r - 1)) = g(R - s) - g(s)`. -/
theorem sum_lambda_telescope (R s : ℕ) (h2s : 2 * s ≤ R) :
    ∑ r ∈ Finset.Icc (s + 1) (R - s), (gRate r - gRate (r - 1)) = gRate (R - s) - gRate s := by
  have hgen : ∀ k : ℕ, ∑ r ∈ Finset.Icc (s + 1) (s + k), (gRate r - gRate (r - 1)) =
      gRate (s + k) - gRate s := by
    intro k
    induction k with
    | zero =>
      have : Finset.Icc (s + 1) (s + 0) = ∅ := by ext x; simp
      rw [this]; simp
    | succ m ih =>
      have hIcc : Finset.Icc (s + 1) (s + (m + 1)) =
          insert (s + m + 1) (Finset.Icc (s + 1) (s + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have hsub : s + m + 1 - 1 = s + m := by omega
      have hadd : s + (m + 1) = s + m + 1 := by omega
      rw [hsub, hadd]; ring
  have hk : R - s = s + (R - 2 * s) := by omega
  rw [hk, hgen (R - 2 * s)]

/-- Full `R`-coloring partitioning `E(G)` with masks `V : Fin R → Finset (Fin N)`. -/
def IsFullColoring {N R : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin R → Finset (Fin N)) (X : Fin R → Equiv.Perm (Fin N)) : Prop :=
  IsColorBlock G V X ∧ ∀ u v : Fin N, unionAdj X u v = decide (G.Adj u v)

/-- Masked residual graph `C_r[V_{π(t)}]` formed by the remaining matchings `k ≥ t` in color order
    `π`, induced on `Fin (V (π t)).card`. -/
def maskedRemGraph {N R : ℕ} (V : Fin R → Finset (Fin N))
    (π : Equiv.Perm (Fin R)) (X : Fin R → Equiv.Perm (Fin N))
    (t : Fin R) : SimpleGraph (Fin (V (π t)).card) where
  Adj a b :=
    let e := (V (π t)).orderIsoOfFin rfl
    (e a).1 ≠ (e b).1 ∧ ∃ k : Fin R, t.1 ≤ k.1 ∧
      (X (π k) (e a).1 = (e b).1 ∨ X (π k) (e b).1 = (e a).1)
  symm := ⟨fun _ _ ⟨hne, k, hk, h⟩ => ⟨hne.symm, k, hk, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance decidableMaskedRemGraphAdj {N R : ℕ} (V : Fin R → Finset (Fin N))
    (π : Equiv.Perm (Fin R)) (X : Fin R → Equiv.Perm (Fin N)) (t : Fin R) :
    DecidableRel (maskedRemGraph V π X t).Adj := fun a b => by
  unfold maskedRemGraph; dsimp only; infer_instance

/-- Involution on `Fin R` swapping the first `s` indices `{0, …, s-1}` with the last `s` indices
    `{R-s, …, R-1}` (for `2s ≤ R`), leaving the middle indices fixed. -/
def blockSwap (R s : ℕ) (h2s : 2 * s ≤ R) : Equiv.Perm (Fin R) :=
  let f : Fin R → Fin R := fun i =>
    if h1 : i.1 < s then ⟨R - s + i.1, by omega⟩
    else if h2 : R - s ≤ i.1 then ⟨i.1 - (R - s), by omega⟩
    else i
  have hf_inv : Function.Involutive f := fun i => by
    dsimp only [f]
    by_cases h1 : i.1 < s
    · simp only [h1, ↓reduceDIte]
      have h1' : ¬ (R - s + i.1 < s) := by omega
      have h2' : R - s ≤ R - s + i.1 := by omega
      simp only [h1', h2', ↓reduceDIte]
      apply Fin.ext; dsimp only; omega
    · by_cases h2 : R - s ≤ i.1
      · simp only [h1, h2, ↓reduceDIte]
        have h1' : i.1 - (R - s) < s := by omega
        simp only [h1', ↓reduceDIte]
        apply Fin.ext; dsimp only; omega
      · simp only [h1, h2, ↓reduceDIte]
  ⟨f, f, hf_inv.leftInverse, hf_inv.rightInverse⟩

/-- **UNCONDITIONAL Theorem 2.2 (Two-end exchangeability cancellation):**
    For every `N`-vertex simple graph `G` of max degree `≤ R`, masks `V : Fin R → Finset (Fin N)`,
    every `1 ≤ s` with `2s ≤ R`, and ANY probability distribution `p` supported on valid
    `R`-colorings partitioning `E(G)`:
    `H(p) ≤ N g(s) + (1/2) N s A(R, s) + E_{π, X}[∑_{t ∈ [s, R-s)} log pm(C_{R-t}[V_{π(t)}])]`. -/
theorem theorem_2_2_two_end_exchangeability {N R s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s ≤ R)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hDeg : ∀ v : Fin N, G.degree v ≤ R)
    (V : Fin R → Finset (Fin N))
    (p : (Fin R → Equiv.Perm (Fin N)) → ℝ)
    (hp_nonneg : ∀ X, 0 ≤ p X) (hp_sum : ∑ X : Fin R → Equiv.Perm (Fin N), p X = 1)
    (hp_supp : ∀ X, 0 < p X → IsFullColoring G V X) :
    shannonEntropy p ≤
      (N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s +
      ((Nat.factorial R : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin R),
        ∑ X : Fin R → Equiv.Perm (Fin N), p X *
          ∑ t ∈ (Finset.univ : Finset (Fin R)).filter (fun t => s ≤ t.1 ∧ t.1 < R - s),
            Real.log (pmCount (maskedRemGraph V π X t) : ℝ) := by
  have hfacR_pos : (0 : ℝ) < (Nat.factorial R : ℝ) := by exact_mod_cast Nat.factorial_pos R
  have hfacR_ne : (Nat.factorial R : ℝ) ≠ 0 := ne_of_gt hfacR_pos
  -- First/last s-blocks and their recoloring counts under ordering π
  let firstMasks : Equiv.Perm (Fin R) → Fin s → Finset (Fin N) :=
    fun π i => V (π ⟨i.1, by omega⟩)
  let lastMasks : Equiv.Perm (Fin R) → Fin s → Finset (Fin N) :=
    fun π i => V (π ⟨R - s + i.1, by omega⟩)
  let firstProj : Equiv.Perm (Fin R) → (Fin R → Equiv.Perm (Fin N)) → (Fin s → Equiv.Perm (Fin N)) :=
    fun π X i => X (π ⟨i.1, by omega⟩)
  let lastProj : Equiv.Perm (Fin R) → (Fin R → Equiv.Perm (Fin N)) → (Fin s → Equiv.Perm (Fin N)) :=
    fun π X i => X (π ⟨R - s + i.1, by omega⟩)
  -- Per-ordering bound via 3-way chain rule: first s, middle R-2s, last s
  have hfixed_pi : ∀ π : Equiv.Perm (Fin R),
      shannonEntropy p +
          ∑ X : Fin R → Equiv.Perm (Fin N),
            p X * Real.log (recolorCount G (firstMasks π) (unionAdj (firstProj π X)) : ℝ) ≤
        (N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s +
        (∑ X : Fin R → Equiv.Perm (Fin N), p X *
          ∑ t ∈ (Finset.univ : Finset (Fin R)).filter (fun t => s ≤ t.1 ∧ t.1 < R - s),
            Real.log (pmCount (maskedRemGraph V π X t) : ℝ)) +
        ∑ X : Fin R → Equiv.Perm (Fin N),
          p X * Real.log (recolorCount G (lastMasks π) (unionAdj (lastProj π X)) : ℝ) := by
    intro π
    let mLen := R - 2 * s
    let midProj : (Fin R → Equiv.Perm (Fin N)) → (Fin mLen → Equiv.Perm (Fin N)) :=
      fun X i => X (π ⟨s + i.1, by omega⟩)
    -- Bijection X ↦ ((firstProj π X, midProj X), lastProj π X)
    let split3 : (Fin R → Equiv.Perm (Fin N)) ≃
        ((Fin s → Equiv.Perm (Fin N)) × (Fin mLen → Equiv.Perm (Fin N))) ×
          (Fin s → Equiv.Perm (Fin N)) :=
      { toFun := fun X => ((firstProj π X, midProj X), lastProj π X)
        invFun := fun ⟨⟨f, m⟩, l⟩ k =>
          let idx := π.symm k
          if h1 : idx.1 < s then f ⟨idx.1, h1⟩
          else if h2 : idx.1 < R - s then m ⟨idx.1 - s, by omega⟩
          else l ⟨idx.1 - (R - s), by omega⟩
        left_inv := fun X => by
          funext k
          dsimp only [firstProj, midProj, lastProj]
          set idx := π.symm k
          change (if h1 : idx.1 < s then X (π ⟨idx.1, by omega⟩)
            else if h2 : idx.1 < R - s then X (π ⟨s + (idx.1 - s), by omega⟩)
            else X (π ⟨R - s + (idx.1 - (R - s)), by omega⟩)) = X k
          by_cases h1 : idx.1 < s
          · simp only [h1, ↓reduceDIte]
            have : (⟨idx.1, by omega⟩ : Fin R) = idx := Fin.ext rfl
            rw [this]; simp [idx]
          · by_cases h2 : idx.1 < R - s
            · simp only [h1, h2, ↓reduceDIte]
              have : (⟨s + (idx.1 - s), by omega⟩ : Fin R) = idx := by apply Fin.ext; dsimp only; omega
              rw [this]; simp [idx]
            · simp only [h1, h2, ↓reduceDIte]
              have : (⟨R - s + (idx.1 - (R - s)), by omega⟩ : Fin R) = idx := by
                apply Fin.ext; dsimp only; omega
              rw [this]; simp [idx]
        right_inv := fun ⟨⟨f, m⟩, l⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · funext i
              dsimp only [firstProj]
              simp only [Equiv.symm_apply_apply, i.2, ↓reduceDIte]
            · funext i
              dsimp only [midProj]
              have h1 : ¬ (s + i.1 < s) := by omega
              have h2 : s + i.1 < R - s := by omega
              simp only [Equiv.symm_apply_apply, h1, h2, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
          · funext i
            dsimp only [lastProj]
            have h1 : ¬ (R - s + i.1 < s) := by omega
            have h2 : ¬ (R - s + i.1 < R - s) := by omega
            simp only [Equiv.symm_apply_apply, h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
    let q3 := fun z => p (split3.symm z)
    have hq3_nn : ∀ z, 0 ≤ q3 z := fun z => hp_nonneg _
    have hq3_sum : ∑ z, q3 z = 1 := by
      dsimp only [q3]; rw [Equiv.sum_comp split3.symm p]; exact hp_sum
    have hH3 : shannonEntropy p = shannonEntropy q3 := by
      unfold shannonEntropy; congr 1
      exact (Equiv.sum_comp split3.symm (fun X => p X * Real.log (p X))).symm
    let qFM := fun fm => ∑ l, q3 (fm, l)
    let qLcond := fun fm l => if qFM fm = 0 then 0 else q3 (fm, l) / qFM fm
    have hqFM_nn : ∀ fm, 0 ≤ qFM fm := fun fm => Finset.sum_nonneg fun l _ => hq3_nn (fm, l)
    have hqFM_sum : ∑ fm, qFM fm = 1 := by
      dsimp only [qFM]; rw [← Fintype.sum_prod_type]; exact hq3_sum
    have hchain1 := shannonEntropy_prod_chain_rule q3 hq3_nn
    let qF := fun f => ∑ m, qFM (f, m)
    let qMcond := fun f m => if qF f = 0 then 0 else qFM (f, m) / qF f
    have hqF_nn : ∀ f, 0 ≤ qF f := fun f => Finset.sum_nonneg fun m _ => hqFM_nn (f, m)
    have hqF_sum : ∑ f, qF f = 1 := by
      dsimp only [qF]; rw [← Fintype.sum_prod_type]; exact hqFM_sum
    have hchain2 := shannonEntropy_prod_chain_rule qFM hqFM_nn
    -- Piece (1): First s matchings — apply Theorem 2.1(i) + Theorem 2.1(ii) unconditionally!
    have hpiece1 :
        shannonEntropy qF +
            ∑ X : Fin R → Equiv.Perm (Fin N),
              p X * Real.log (recolorCount G (firstMasks π) (unionAdj (firstProj π X)) : ℝ) ≤
          (N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s := by
      -- Restrict qF to the subtype of valid color blocks for (G, firstMasks π)
      let CB_first := Finset.univ.filter (fun f : Fin s → Equiv.Perm (Fin N) =>
        IsColorBlock G (firstMasks π) f)
      have hqF_supp : ∀ f, 0 < qF f → f ∈ CB_first := by
        intro f hfpos
        have hex : ∃ m l, 0 < q3 ((f, m), l) := by
          by_contra h; push Not at h
          have h0 : qF f = 0 := Finset.sum_eq_zero fun m _ =>
            Finset.sum_eq_zero fun l _ => le_antisymm (h m l) (hq3_nn ((f, m), l))
          linarith
        obtain ⟨m, l, hpos⟩ := hex
        have hfull := hp_supp (split3.symm ((f, m), l)) hpos
        have hf_eq : firstProj π (split3.symm ((f, m), l)) = f := by
          have := split3.apply_symm_apply ((f, m), l)
          exact congrArg (fun z => z.1.1) this
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          have hfi : f i = split3.symm ((f, m), l) (π ⟨i.1, by omega⟩) := congrFun hf_eq.symm i
          rw [hfi]
          exact hfull.1.1 (π ⟨i.1, by omega⟩)
        · intro i₁ i₂ hne v hv
          have hfi₁ : f i₁ = split3.symm ((f, m), l) (π ⟨i₁.1, by omega⟩) := congrFun hf_eq.symm i₁
          have hfi₂ : f i₂ = split3.symm ((f, m), l) (π ⟨i₂.1, by omega⟩) := congrFun hf_eq.symm i₂
          have hpi_ne : π ⟨i₁.1, by omega⟩ ≠ π ⟨i₂.1, by omega⟩ := fun h =>
            hne (Fin.ext (congrArg (Fin.val : Fin R → ℕ) (π.injective h)))
          rw [hfi₁] at hv ⊢
          rw [hfi₂]
          exact hfull.1.2 _ _ hpi_ne v hv
      have hCB_ne : CB_first.Nonempty := by
        have hex : ∃ f, 0 < qF f := by
          by_contra h; push Not at h
          have h0 : ∑ f, qF f = 0 := Finset.sum_eq_zero fun f _ => le_antisymm (h f) (hqF_nn f)
          linarith [hqF_sum]
        obtain ⟨f, hf⟩ := hex
        exact ⟨f, hqF_supp f hf⟩
      -- Apply Gibbs step on CB_first with weight recolorCount G (firstMasks π) (unionAdj f)
      have hw_pos : ∀ f ∈ CB_first, (0 : ℝ) < (recolorCount G (firstMasks π) (unionAdj f) : ℝ) := by
        intro f hf
        have hcb := (Finset.mem_filter.mp hf).2
        have hmem : f ∈ Finset.univ.filter (fun X => IsColorBlock G (firstMasks π) X ∧
            unionAdj X = unionAdj f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb, rfl⟩
        exact_mod_cast Finset.card_pos.mpr ⟨f, hmem⟩
      have hgibbs := gibbs_weighted_step_ineq CB_first hCB_ne qF
        (fun f => (recolorCount G (firstMasks π) (unionAdj f) : ℝ))
        hqF_nn hqF_sum hqF_supp hw_pos
      have hZ_eq : (∑ f ∈ CB_first, (recolorCount G (firstMasks π) (unionAdj f) : ℝ)) =
          ∑ U : Fin N → Fin N → Bool, (recolorCount G (firstMasks π) U : ℝ) ^ 2 := by
        have hnat : ∑ f ∈ CB_first, recolorCount G (firstMasks π) (unionAdj f) =
            ∑ U : Fin N → Fin N → Bool, (recolorCount G (firstMasks π) U) ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := unionAdj) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro U _
          have hcongr : ∑ f ∈ CB_first.filter (fun f => unionAdj f = U),
              recolorCount G (firstMasks π) (unionAdj f) =
              ∑ _f ∈ CB_first.filter (fun f => unionAdj f = U),
                recolorCount G (firstMasks π) U :=
            Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
          rw [hcongr, Finset.sum_const, smul_eq_mul, sq]
          congr 1; unfold recolorCount; congr 1; ext f
          simp [CB_first]
        exact_mod_cast hnat
      have hZ_pos : 0 < ∑ U : Fin N → Fin N → Bool, (recolorCount G (firstMasks π) U : ℝ) ^ 2 := by
        rw [← hZ_eq]; exact Finset.sum_pos hw_pos hCB_ne
      have h21 := theorem_2_1_second_moment_bound hs G hDeg (firstMasks π)
      have hlog21 := Real.log_le_log hZ_pos h21
      rw [Real.log_exp] at hlog21
      rw [hZ_eq] at hgibbs
      -- Match ∑ f, qF f * log c(U(f)) with ∑ X, p X * log c(U(firstProj π X))
      have hE_eq : (∑ f : Fin s → Equiv.Perm (Fin N),
            qF f * Real.log (recolorCount G (firstMasks π) (unionAdj f) : ℝ)) =
          ∑ X : Fin R → Equiv.Perm (Fin N),
            p X * Real.log (recolorCount G (firstMasks π) (unionAdj (firstProj π X)) : ℝ) := by
        rw [← Equiv.sum_comp split3.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro f _
        dsimp only [qF, qFM, q3]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro l _
        have hf_eq : firstProj π (split3.symm ((f, m), l)) = f :=
          congrArg (fun z => z.1.1) (split3.apply_symm_apply ((f, m), l))
        rw [hf_eq]
      rw [hE_eq] at hgibbs
      exact hgibbs.trans hlog21
    -- Piece (2): Middle R - 2s matchings — sequential support-size bound via master chain rule
    have hpiece2 :
        (∑ f : Fin s → Equiv.Perm (Fin N), qF f * shannonEntropy (qMcond f)) ≤
          ∑ X : Fin R → Equiv.Perm (Fin N), p X *
            ∑ t ∈ (Finset.univ : Finset (Fin R)).filter (fun t => s ≤ t.1 ∧ t.1 < R - s),
              Real.log (pmCount (maskedRemGraph V π X t) : ℝ) := by
      -- For each fixed f with qF f > 0, apply master_weighted_entropy_chain_rule_fn on Fin mLen
      have hper_f : ∀ f : Fin s → Equiv.Perm (Fin N),
          qF f * shannonEntropy (qMcond f) ≤
            ∑ m : Fin mLen → Equiv.Perm (Fin N), ∑ l : Fin s → Equiv.Perm (Fin N),
              q3 ((f, m), l) *
                ∑ j : Fin mLen,
                  Real.log (pmCount (maskedRemGraph V π (split3.symm ((f, m), l)) ⟨s + j.1, by omega⟩) : ℝ) := by
        intro f
        rcases (hqF_nn f).eq_or_lt with hz | hfpos
        · have hz' : qF f = 0 := hz.symm
          have hq0 : ∀ m l, q3 ((f, m), l) = 0 := fun m l => by
            have hm0 : qFM (f, m) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hqFM_nn (f, k))).mp hz' m (Finset.mem_univ m)
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hq3_nn ((f, m), k))).mp hm0 l
              (Finset.mem_univ l)
          simp [hz', hq0]
        · have hne : qF f ≠ 0 := ne_of_gt hfpos
          -- Available set at step j given prefix pref: masked matchings on V(π(s+j)) avoiding edges of f and pref
          let Avail : ∀ j : Fin mLen, (Fin j.1 → Equiv.Perm (Fin N)) → Finset (Equiv.Perm (Fin N)) :=
            fun j pref =>
              Finset.univ.filter (fun M : Equiv.Perm (Fin N) =>
                IsMaskedMatching G (V (π ⟨s + j.1, by omega⟩)) M ∧
                (∀ u : Fin N, M u ≠ u →
                  (∀ i : Fin s, f i u ≠ M u) ∧
                  (∀ r : Fin j.1, pref r u ≠ M u)))
          have hqM_nn : ∀ m, 0 ≤ qMcond f m := fun m => by
            dsimp only [qMcond]; simp only [hne, ↓reduceIte]; exact div_nonneg (hqFM_nn _) (le_of_lt hfpos)
          have hqM_sum : ∑ m, qMcond f m = 1 := by
            dsimp only [qMcond]; simp only [hne, ↓reduceIte]; rw [← Finset.sum_div]; exact div_self hne
          have hqM_supp : ∀ m, 0 < qMcond f m → ∀ j : Fin mLen, m j ∈ Avail j (tuplePrefix m j) := by
            intro m hmpos j
            dsimp only [qMcond] at hmpos; simp only [hne, ↓reduceIte] at hmpos
            have hFMpos : 0 < qFM (f, m) := by
              by_contra hle; push Not at hle
              linarith [div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hfpos)]
            have hex_l : ∃ l, 0 < q3 ((f, m), l) := by
              by_contra h; push Not at h
              have h0 : qFM (f, m) = 0 := Finset.sum_eq_zero fun l _ => le_antisymm (h l) (hq3_nn _)
              linarith
            obtain ⟨l, hlpos⟩ := hex_l
            set X := split3.symm ((f, m), l)
            have hfull := hp_supp X hlpos
            have hfeq : firstProj π X = f := congrArg (fun z => z.1.1) (split3.apply_symm_apply ((f, m), l))
            have hmeq : midProj X = m := congrArg (fun z => z.1.2) (split3.apply_symm_apply ((f, m), l))
            have hmj : m j = X (π ⟨s + j.1, by omega⟩) := by
              rw [← hmeq]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [hmj]; exact hfull.1.1 _
            · intro u hu
              rw [hmj] at hu ⊢
              refine ⟨fun i => ?_, fun r => ?_⟩
              · have hfi : f i = X (π ⟨i.1, by omega⟩) := by rw [← hfeq]
                rw [hfi]
                have hne_idx : π ⟨s + j.1, by omega⟩ ≠ π ⟨i.1, by omega⟩ := fun h => by
                  have := congrArg Fin.val (π.injective h); dsimp only at this; omega
                exact (hfull.1.2 _ _ hne_idx u hu).symm
              · have hpr : tuplePrefix m j r = X (π ⟨s + r.1, by omega⟩) := by
                  change m ⟨r.1, lt_trans r.2 j.2⟩ = _; rw [← hmeq]
                rw [hpr]
                have hne_idx : π ⟨s + j.1, by omega⟩ ≠ π ⟨s + r.1, by omega⟩ := fun h => by
                  have := congrArg Fin.val (π.injective h); dsimp only at this; omega
                exact (hfull.1.2 _ _ hne_idx u hu).symm
          have hchain_m := master_weighted_entropy_chain_rule_fn mLen (qMcond f) hqM_nn hqM_sum
            Avail (fun _ _ _ => (1 : ℝ)) hqM_supp (fun _ _ _ _ => by norm_num)
          simp only [Real.log_one, Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one] at hchain_m
          -- For every (m, l) with q3 ((f, m), l) > 0, (Avail j (tuplePrefix m j)).card ≤ pmCount (maskedRemGraph ...)
          have hcard_le_pm : ∀ m l, 0 < q3 ((f, m), l) → ∀ j : Fin mLen,
              (Avail j (tuplePrefix m j)).card ≤
                pmCount (maskedRemGraph V π (split3.symm ((f, m), l)) ⟨s + j.1, by omega⟩) := by
            intro m l hlpos j
            set X := split3.symm ((f, m), l)
            have hfull := hp_supp X hlpos
            have hfeq : firstProj π X = f := congrArg (fun z => z.1.1) (split3.apply_symm_apply ((f, m), l))
            have hmeq : midProj X = m := congrArg (fun z => z.1.2) (split3.apply_symm_apply ((f, m), l))
            set t : Fin R := ⟨s + j.1, by omega⟩
            let Vt := V (π t)
            let e := Vt.orderIsoOfFin rfl
            let PM := Finset.univ.filter (fun σ : Equiv.Perm (Fin Vt.card) =>
              IsPerfectMatching (maskedRemGraph V π X t) σ)
            -- Inject Avail j (tuplePrefix m j) into PM by restricting M to Vt
            have hex_res : ∀ M ∈ Avail j (tuplePrefix m j),
                ∃ σ : Equiv.Perm (Fin Vt.card), σ ∈ PM ∧ ∀ a : Fin Vt.card, (e (σ a)).1 = M (e a).1 := by
              intro M hM
              rcases (Finset.mem_filter.mp hM).2 with ⟨hMM, hdisj⟩
              let g : Fin Vt.card → Fin Vt.card := fun a =>
                e.symm ⟨M (e a).1, (hMM.2.2 (e a).1 (e a).2).1⟩
              have hg_inv : Function.Involutive g := fun a => by
                dsimp only [g]; apply e.injective; apply Subtype.ext
                simp only [OrderIso.apply_symm_apply]; exact hMM.1 (e a).1
              let σ : Equiv.Perm (Fin Vt.card) := ⟨g, g, hg_inv.leftInverse, hg_inv.rightInverse⟩
              refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_inv, fun a => ?_⟩, fun a => by
                change (e (g a)).1 = M (e a).1; simp [g]⟩
              -- Show maskedRemGraph.Adj a (g a): edge {e a, M (e a)} is in G and not in first/prefix
              have hadjG : G.Adj (e a).1 (M (e a).1) := (hMM.2.2 (e a).1 (e a).2).2
              have hne : (e a).1 ≠ M (e a).1 := G.ne_of_adj hadjG
              have htrue : unionAdj X (e a).1 (M (e a).1) = true := by
                rw [hfull.2]; exact decide_eq_true hadjG
              simp only [unionAdj, decide_eq_true_eq] at htrue
              obtain ⟨c, _, hc⟩ := htrue
              set k : Fin R := π.symm c
              have hkc : π k = c := by simp [k]
              have ht_le_k : t.1 ≤ k.1 := by
                by_contra hlt; push Not at hlt
                have hMne : M (e a).1 ≠ (e a).1 := hne.symm
                rcases hdisj (e a).1 hMne with ⟨hf_no, hm_no⟩
                by_cases hk1 : k.1 < s
                · have h1 := hf_no ⟨k.1, hk1⟩
                  have hfk : f ⟨k.1, hk1⟩ = X c := by
                    rw [← hfeq]; dsimp only [firstProj]
                    have : (⟨k.1, by omega⟩ : Fin R) = k := Fin.ext rfl
                    rw [this, hkc]
                  rw [hfk] at h1
                  exact h1 hc
                · have hk2 : k.1 - s < j.1 := by dsimp only [t] at hlt; omega
                  have h1 := hm_no ⟨k.1 - s, hk2⟩
                  have hmk : tuplePrefix m j ⟨k.1 - s, hk2⟩ = X c := by
                    change m ⟨k.1 - s, lt_trans hk2 j.2⟩ = X c
                    rw [← hmeq]; dsimp only [midProj]
                    have : (⟨s + (k.1 - s), by omega⟩ : Fin R) = k := by apply Fin.ext; dsimp only; omega
                    rw [this, hkc]
                  rw [hmk] at h1
                  exact h1 hc
              change (e a).1 ≠ (e (g a)).1 ∧ ∃ k : Fin R, t.1 ≤ k.1 ∧
                (X (π k) (e a).1 = (e (g a)).1 ∨ X (π k) (e (g a)).1 = (e a).1)
              have heg : (e (g a)).1 = M (e a).1 := by simp [g]
              rw [heg]
              exact ⟨hne, k, ht_le_k, Or.inl (hkc.symm ▸ hc)⟩
            let res : Equiv.Perm (Fin N) → Equiv.Perm (Fin Vt.card) := fun M =>
              if h : M ∈ Avail j (tuplePrefix m j) then Classical.choose (hex_res M h) else 1
            have hinj : Set.InjOn res ((Avail j (tuplePrefix m j) : Finset _) : Set _) := by
              intro M₁ h1 M₂ h2 heq
              have h1' : M₁ ∈ Avail j (tuplePrefix m j) := Finset.mem_coe.mp h1
              have h2' : M₂ ∈ Avail j (tuplePrefix m j) := Finset.mem_coe.mp h2
              dsimp only [res] at heq; simp only [h1', h2', ↓reduceDIte] at heq
              have hs1 := (Classical.choose_spec (hex_res M₁ h1')).2
              have hs2 := (Classical.choose_spec (hex_res M₂ h2')).2
              have hMM1 := (Finset.mem_filter.mp h1').2.1
              have hMM2 := (Finset.mem_filter.mp h2').2.1
              apply Equiv.ext; intro v
              by_cases hv : v ∈ Vt
              · let a := e.symm ⟨v, hv⟩
                have hea : (e a).1 = v := by simp [a]
                have e1 := hs1 a; have e2 := hs2 a
                rw [heq] at e1
                rw [← hea, ← e1, e2]
              · rw [hMM1.2.1 v hv, hMM2.2.1 v hv]
            calc
              (Avail j (tuplePrefix m j)).card
                  = ((Avail j (tuplePrefix m j)).image res).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ PM.card := Finset.card_le_card fun σ hσ => by
                    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hσ
                    dsimp only [res]; simp only [hM, ↓reduceDIte]
                    exact (Classical.choose_spec (hex_res M hM)).1
          have hmul := mul_le_mul_of_nonneg_left hchain_m (le_of_lt hfpos)
          rw [Finset.mul_sum] at hmul
          refine hmul.trans ?_
          apply Finset.sum_le_sum; intro m _
          have hqM_val : qF f * qMcond f m = ∑ l, q3 ((f, m), l) := by
            dsimp only [qMcond]; simp only [hne, ↓reduceIte]
            rw [mul_div_cancel₀ _ hne]
          rw [← mul_assoc, hqM_val, Finset.sum_mul]
          apply Finset.sum_le_sum; intro l _
          rcases (hq3_nn ((f, m), l)).eq_or_lt with hzl | hlpos
          · rw [← hzl, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (le_of_lt hlpos)
            apply Finset.sum_le_sum; intro j _
            have hApos : (0 : ℝ) < ((Avail j (tuplePrefix m j)).card : ℝ) := by
              have hqMpos : 0 < qMcond f m := by
                dsimp only [qMcond]; simp only [hne, ↓reduceIte]
                have hFMpos : 0 < qFM (f, m) := Finset.sum_pos' (fun k _ => hq3_nn _) ⟨l, Finset.mem_univ l, hlpos⟩
                exact div_pos hFMpos hfpos
              exact_mod_cast Finset.card_pos.mpr ⟨m j, hqM_supp m hqMpos j⟩
            exact Real.log_le_log hApos (by exact_mod_cast hcard_le_pm m l hlpos j)
      have hsum_f := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hper_f f)
      refine hsum_f.trans (le_of_eq ?_)
      rw [← Equiv.sum_comp split3.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro f _
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro l _
      congr 1
      -- Reindex j : Fin mLen ↔ t ∈ univ.filter (s ≤ t.1 ∧ t.1 < R - s)
      refine Finset.sum_bij (fun j _ => (⟨s + j.1, by omega⟩ : Fin R)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩
        refine ⟨⟨t.1 - s, by omega⟩, Finset.mem_univ _, by apply Fin.ext; dsimp only; omega⟩
      · intro _ _; rfl
    -- Piece (3): Last s matchings — conditioned on (f, m), the union U(l) is deterministic!
    have hpiece3 :
        (∑ fm, qFM fm * shannonEntropy (qLcond fm)) ≤
          ∑ X : Fin R → Equiv.Perm (Fin N),
            p X * Real.log (recolorCount G (lastMasks π) (unionAdj (lastProj π X)) : ℝ) := by
      have hper_fm : ∀ fm,
          qFM fm * shannonEntropy (qLcond fm) ≤
            ∑ l : Fin s → Equiv.Perm (Fin N),
              q3 (fm, l) * Real.log (recolorCount G (lastMasks π) (unionAdj l) : ℝ) := by
        intro ⟨f, m⟩
        rcases (hqFM_nn (f, m)).eq_or_lt with hz | hpos
        · have hz' : qFM (f, m) = 0 := hz.symm
          have hq0 : ∀ l, q3 ((f, m), l) = 0 := fun l =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hq3_nn ((f, m), k))).mp hz' l (Finset.mem_univ l)
          simp [hz', hq0]
        · have hne : qFM (f, m) ≠ 0 := ne_of_gt hpos
          have hex_l : ∃ l₀, 0 < q3 ((f, m), l₀) := by
            by_contra h; push Not at h
            have h0 : qFM (f, m) = 0 := Finset.sum_eq_zero fun l _ => le_antisymm (h l) (hq3_nn _)
            linarith
          obtain ⟨l₀, hl₀⟩ := hex_l
          -- All l with q3 ((f, m), l) > 0 share the exact same unionAdj l = unionAdj l₀!
          have hsame_U : ∀ l, 0 < q3 ((f, m), l) →
              IsColorBlock G (lastMasks π) l ∧ unionAdj l = unionAdj l₀ := by
            intro l hl
            set X := split3.symm ((f, m), l)
            set X₀ := split3.symm ((f, m), l₀)
            have hfull := hp_supp X hl
            have hfull₀ := hp_supp X₀ hl₀
            have hfeq : firstProj π X = f := congrArg (fun z => z.1.1) (split3.apply_symm_apply ((f, m), l))
            have hmeq : midProj X = m := congrArg (fun z => z.1.2) (split3.apply_symm_apply ((f, m), l))
            have hleq : lastProj π X = l := congrArg Prod.snd (split3.apply_symm_apply ((f, m), l))
            have hfeq₀ : firstProj π X₀ = f := congrArg (fun z => z.1.1) (split3.apply_symm_apply ((f, m), l₀))
            have hmeq₀ : midProj X₀ = m := congrArg (fun z => z.1.2) (split3.apply_symm_apply ((f, m), l₀))
            have hleq₀ : lastProj π X₀ = l₀ := congrArg Prod.snd (split3.apply_symm_apply ((f, m), l₀))
            have hagree_pref : ∀ k : Fin R, k.1 < R - s → X (π k) = X₀ (π k) := by
              intro k hk
              by_cases h1 : k.1 < s
              · have hk1 : (⟨k.1, by omega⟩ : Fin R) = k := Fin.ext rfl
                have : firstProj π X ⟨k.1, h1⟩ = firstProj π X₀ ⟨k.1, h1⟩ := by rw [hfeq, hfeq₀]
                simpa [firstProj, hk1] using this
              · have hk2 : (⟨s + (k.1 - s), by omega⟩ : Fin R) = k := by apply Fin.ext; dsimp only; omega
                have : midProj X ⟨k.1 - s, by omega⟩ = midProj X₀ ⟨k.1 - s, by omega⟩ := by rw [hmeq, hmeq₀]
                simpa [midProj, hk2] using this
            refine ⟨⟨fun i => by simpa [lastMasks, lastProj, ← hleq] using hfull.1.1 (π ⟨R - s + i.1, by omega⟩),
              fun i₁ i₂ hne_i v hv => by
                have hpi_ne : π ⟨R - s + i₁.1, by omega⟩ ≠ π ⟨R - s + i₂.1, by omega⟩ := fun h =>
                  hne_i (Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp only at this; omega))
                simpa [lastProj, ← hleq] using hfull.1.2 _ _ hpi_ne v (by simpa [lastProj, ← hleq] using hv)⟩, ?_⟩
            funext u v
            have hiff : (∃ i : Fin s, u ≠ v ∧ l i u = v) ↔ (∃ i : Fin s, u ≠ v ∧ l₀ i u = v) := by
              -- Both are equivalent to G.Adj u v ∧ ∀ k < R - s, X (π k) u ≠ v
              have hchar : ∀ (Y : Fin R → Equiv.Perm (Fin N)) (ly : Fin s → Equiv.Perm (Fin N)),
                  IsFullColoring G V Y → lastProj π Y = ly →
                  ((∃ i : Fin s, u ≠ v ∧ ly i u = v) ↔
                   (G.Adj u v ∧ ∀ k : Fin R, k.1 < R - s → Y (π k) u ≠ v)) := by
                intro Y ly hY hly
                constructor
                · rintro ⟨i, huv, hli⟩
                  have hYi : Y (π ⟨R - s + i.1, by omega⟩) u = v := by
                    rw [← hli, ← hly]
                  have htrue : unionAdj Y u v = true := by
                    simp only [unionAdj, decide_eq_true_eq]
                    exact ⟨π ⟨R - s + i.1, by omega⟩, huv, hYi⟩
                  rw [hY.2] at htrue
                  refine ⟨of_decide_eq_true htrue, fun k hk heq => ?_⟩
                  have hne_idx : π ⟨R - s + i.1, by omega⟩ ≠ π k := fun h => by
                    have := congrArg Fin.val (π.injective h); dsimp only at this; omega
                  exact hY.1.2 _ _ hne_idx u (by rw [hYi]; exact huv.symm) (hYi.trans heq.symm)
                · rintro ⟨hadj, hno⟩
                  have htrue : unionAdj Y u v = true := by rw [hY.2]; exact decide_eq_true hadj
                  simp only [unionAdj, decide_eq_true_eq] at htrue
                  obtain ⟨c, huv, hc⟩ := htrue
                  set k := π.symm c
                  have hkc : π k = c := by simp [k]
                  have hkge : R - s ≤ k.1 := by
                    by_contra hlt; push Not at hlt
                    exact hno k hlt (hkc.symm ▸ hc)
                  refine ⟨⟨k.1 - (R - s), by omega⟩, huv, ?_⟩
                  rw [← hly]; dsimp only [lastProj]
                  have : (⟨R - s + (k.1 - (R - s)), by omega⟩ : Fin R) = k := by
                    apply Fin.ext; dsimp only; omega
                  rw [this, hkc, hc]
              rw [hchar X l hfull hleq, hchar X₀ l₀ hfull₀ hleq₀]
              constructor <;> rintro ⟨hadj, hno⟩ <;> refine ⟨hadj, fun k hk => ?_⟩
              · rw [← hagree_pref k hk]; exact hno k hk
              · rw [hagree_pref k hk]; exact hno k hk
            simp only [unionAdj, decide_eq_decide]
            exact hiff
          let S_last := Finset.univ.filter (fun l : Fin s → Equiv.Perm (Fin N) =>
            IsColorBlock G (lastMasks π) l ∧ unionAdj l = unionAdj l₀)
          have hS_ne : S_last.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsame_U l₀ hl₀)⟩⟩
          have hqL_nn : ∀ l, 0 ≤ qLcond (f, m) l := fun l => by
            dsimp only [qLcond]; simp only [hne, ↓reduceIte]; exact div_nonneg (hq3_nn _) (le_of_lt hpos)
          have hqL_sum : ∑ l, qLcond (f, m) l = 1 := by
            dsimp only [qLcond]; simp only [hne, ↓reduceIte]; rw [← Finset.sum_div]; exact div_self hne
          have hqL_supp : ∀ l, 0 < qLcond (f, m) l → l ∈ S_last := fun l hl => by
            dsimp only [qLcond] at hl; simp only [hne, ↓reduceIte] at hl
            have hl' : 0 < q3 ((f, m), l) := by
              by_contra hle; push Not at hle
              linarith [div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hpos)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_U l hl'⟩
          have hcard := shannonEntropy_le_log_card S_last hS_ne (qLcond (f, m)) hqL_nn hqL_sum hqL_supp
          have hmul := mul_le_mul_of_nonneg_left hcard (le_of_lt hpos)
          refine hmul.trans (le_of_eq ?_)
          change (∑ l, q3 ((f, m), l)) * Real.log (recolorCount G (lastMasks π) (unionAdj l₀) : ℝ) = _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro l _
          rcases (hq3_nn ((f, m), l)).eq_or_lt with hzl | hlpos
          · rw [← hzl, zero_mul, zero_mul]
          · rw [(hsame_U l hlpos).2]
      have hsum_fm := Finset.sum_le_sum (s := Finset.univ) (fun fm _ => hper_fm fm)
      refine hsum_fm.trans (le_of_eq ?_)
      conv_rhs => rw [← Equiv.sum_comp split3.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro fm _
      apply Finset.sum_congr rfl; intro l _
      have hl_eq : lastProj π (split3.symm (fm, l)) = l :=
        congrArg Prod.snd (split3.apply_symm_apply (fm, l))
      rw [hl_eq]
    linarith [hH3, hchain1, hchain2, hpiece1, hpiece2, hpiece3]
  -- Average hfixed_pi over all π : Equiv.Perm (Fin R) and cancel E[log c(U_first)] = E[log c(U_last)]!
  have hsum_pi := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hfixed_pi π)
  -- Exact exchangeability cancellation via blockSwap R s h2s
  have hcancel :
      (∑ π : Equiv.Perm (Fin R), ∑ X : Fin R → Equiv.Perm (Fin N),
          p X * Real.log (recolorCount G (lastMasks π) (unionAdj (lastProj π X)) : ℝ)) =
        ∑ π : Equiv.Perm (Fin R), ∑ X : Fin R → Equiv.Perm (Fin N),
          p X * Real.log (recolorCount G (firstMasks π) (unionAdj (firstProj π X)) : ℝ) := by
    let sw := blockSwap R s h2s
    have hsw_eq : ∀ π : Equiv.Perm (Fin R),
        firstMasks (π * sw) = lastMasks π ∧
        (∀ X, firstProj (π * sw) X = lastProj π X) := by
      intro π
      have hsw_i : ∀ i : Fin s, sw ⟨i.1, by omega⟩ = ⟨R - s + i.1, by omega⟩ := fun i => by
        dsimp only [sw, blockSwap, Equiv.coe_fn_mk]
        simp only [i.2, ↓reduceDIte]
      refine ⟨funext fun i => ?_, fun X => funext fun i => ?_⟩
      · dsimp only [firstMasks, lastMasks]; rw [Equiv.Perm.mul_apply, hsw_i i]
      · dsimp only [firstProj, lastProj]; rw [Equiv.Perm.mul_apply, hsw_i i]
    calc
      ∑ π : Equiv.Perm (Fin R), ∑ X : Fin R → Equiv.Perm (Fin N),
          p X * Real.log (recolorCount G (lastMasks π) (unionAdj (lastProj π X)) : ℝ)
          = ∑ π : Equiv.Perm (Fin R), ∑ X : Fin R → Equiv.Perm (Fin N),
              p X * Real.log (recolorCount G (firstMasks (π * sw)) (unionAdj (firstProj (π * sw) X)) : ℝ) := by
                apply Finset.sum_congr rfl; intro π _
                rcases hsw_eq π with ⟨hm, hp_eq⟩
                simp_rw [hm, hp_eq]
      _ = ∑ π : Equiv.Perm (Fin R), ∑ X : Fin R → Equiv.Perm (Fin N),
            p X * Real.log (recolorCount G (firstMasks π) (unionAdj (firstProj π X)) : ℝ) :=
              Equiv.sum_comp (Equiv.mulRight sw)
                (fun π => ∑ X : Fin R → Equiv.Perm (Fin N),
                  p X * Real.log (recolorCount G (firstMasks π) (unionAdj (firstProj π X)) : ℝ))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at hsum_pi
  have hle_scaled :
      (Nat.factorial R : ℝ) * shannonEntropy p ≤
        (Nat.factorial R : ℝ) * ((N : ℝ) * gRate s + (1 / 2 : ℝ) * (N : ℝ) * (s : ℝ) * A_val R s) +
        ∑ π : Equiv.Perm (Fin R), ∑ X : Fin R → Equiv.Perm (Fin N), p X *
          ∑ t ∈ (Finset.univ : Finset (Fin R)).filter (fun t => s ≤ t.1 ∧ t.1 < R - s),
            Real.log (pmCount (maskedRemGraph V π X t) : ℝ) := by
    linarith [hsum_pi, hcancel]
  have hdiv := mul_le_mul_of_nonneg_left hle_scaled (inv_nonneg.mpr (le_of_lt hfacR_pos))
  rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hfacR_ne, one_mul, one_mul] at hdiv
  exact hdiv

/-! ### Part 3: Unconditional Lemma 2.3 (Cycle-Closure Entropy Inequality) -/

/-- Exact number `Z₁(σ)` of disjoint cycles in the cycle decomposition of `σ : Equiv.Perm (Fin n)`. -/
def cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.image (fun v : Fin n => permOrbit σ v)).card

/-- Single backward step along the already-revealed prefix `pref : Fin t.1 → Fin n` at step `t`
    in row order `τ`. -/
def walkBackStep {n : ℕ} (τ : Equiv.Perm (Fin n)) (t : Fin n)
    (pref : Fin t.1 → Fin n) (cur : Fin n) : Fin n :=
  if h : (Finset.univ.filter (fun s : Fin t.1 => pref s = cur)).Nonempty
  then τ ⟨((Finset.univ.filter (fun s : Fin t.1 => pref s = cur)).min' h).1,
          lt_trans ((Finset.univ.filter (fun s : Fin t.1 => pref s = cur)).min' h).2 t.2⟩
  else cur

/-- Deterministic closing column `w_t` at step `t`, depending ONLY on `τ`, `t`, and the prefix
    `(σ(τ 0), …, σ(τ (t-1)))`. -/
def closingCol {n : ℕ} (τ : Equiv.Perm (Fin n)) (t : Fin n)
    (pref : Fin t.1 → Fin n) : Fin n :=
  (walkBackStep τ t pref)^[n] (τ t)

/-- Step `t` closes a cycle of `σ` under order `τ` iff `τ t` is the last element of its `σ`-orbit. -/
def isCycleClose {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (t : Fin n) : Prop :=
  ∀ w ∈ permOrbit σ (τ t), τ.symm w ≤ t

instance decidableIsCycleClose {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (t : Fin n) :
    Decidable (isCycleClose τ σ t) := by
  unfold isCycleClose; infer_instance

/-- Every cycle of `σ` is closed at exactly one step `t : Fin n`, so
    `∑_t 1_{isCycleClose τ σ t} = cycleCount σ`. -/
theorem sum_isCycleClose_eq_cycleCount {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun t : Fin n => isCycleClose τ σ t)).card = cycleCount σ := by
  unfold cycleCount
  refine Finset.card_bij (fun t _ => permOrbit σ (τ t)) ?_ ?_ ?_
  · intro t _
    exact Finset.mem_image.mpr ⟨τ t, Finset.mem_univ _, rfl⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hc1 := (Finset.mem_filter.mp ht₁).2
    have hc2 := (Finset.mem_filter.mp ht₂).2
    have hm1 : τ t₁ ∈ permOrbit σ (τ t₂) := heq ▸ mem_permOrbit_self σ (τ t₁)
    have hm2 : τ t₂ ∈ permOrbit σ (τ t₁) := heq.symm ▸ mem_permOrbit_self σ (τ t₂)
    have hle1 : t₁ ≤ t₂ := by simpa using hc2 (τ t₁) hm1
    have hle2 : t₂ ≤ t₁ := by simpa using hc1 (τ t₂) hm2
    exact le_antisymm hle1 hle2
  · intro O hO
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨w, hwO, hwmax⟩ := Finset.exists_max_image (permOrbit σ v) (fun u => τ.symm u)
      (permOrbit_nonempty σ v)
    have horb_eq : permOrbit σ w = permOrbit σ v := permOrbit_eq_of_mem σ hwO
    refine ⟨τ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩, ?_⟩
    · simp only [Equiv.apply_symm_apply] at hu
      rw [horb_eq] at hu
      exact hwmax u hu
    · simp only [Equiv.apply_symm_apply]; exact horb_eq

/-- Key cycle-closure characterization: whenever step `t` closes the cycle of `τ t`, the
    prefix-determined closing column `closingCol τ t (prefixOfPerm τ σ t)` equals `σ (τ t)`. -/
theorem closingCol_eq_of_isCycleClose {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (t : Fin n)
    (hclose : isCycleClose τ σ t) :
    closingCol τ t (prefixOfPerm τ σ t) = σ (τ t) := by
  set v := τ t
  set pref := prefixOfPerm τ σ t
  -- Behavior of walkBackStep on any vertex u
  have hstep_lt : ∀ u : Fin n, τ.symm (σ⁻¹ u) < t → walkBackStep τ t pref u = σ⁻¹ u := by
    intro u hlt
    let s₀ : Fin t.1 := ⟨(τ.symm (σ⁻¹ u)).1, hlt⟩
    have hs₀_mem : s₀ ∈ Finset.univ.filter (fun s : Fin t.1 => pref s = u) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change σ (τ ⟨(τ.symm (σ⁻¹ u)).1, _⟩) = u
      have hfin : (⟨(τ.symm (σ⁻¹ u)).1, lt_trans hlt t.2⟩ : Fin n) = τ.symm (σ⁻¹ u) := Fin.ext rfl
      rw [hfin, Equiv.apply_symm_apply]; simp
    have hne : (Finset.univ.filter (fun s : Fin t.1 => pref s = u)).Nonempty := ⟨s₀, hs₀_mem⟩
    unfold walkBackStep
    simp only [hne, ↓reduceDIte]
    set smin := (Finset.univ.filter (fun s : Fin t.1 => pref s = u)).min' hne
    have hsmin_eq : pref smin = u := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have htau : σ (τ ⟨smin.1, lt_trans smin.2 t.2⟩) = u := hsmin_eq
    have : τ ⟨smin.1, lt_trans smin.2 t.2⟩ = σ⁻¹ u := by
      apply σ.injective; simpa using htau
    exact this
  have hstep_ge : ∀ u : Fin n, t ≤ τ.symm (σ⁻¹ u) → walkBackStep τ t pref u = u := by
    intro u hge
    have hempty : ¬ (Finset.univ.filter (fun s : Fin t.1 => pref s = u)).Nonempty := by
      rintro ⟨s, hs⟩
      have hps : σ (τ ⟨s.1, lt_trans s.2 t.2⟩) = u := (Finset.mem_filter.mp hs).2
      have h1 : τ ⟨s.1, lt_trans s.2 t.2⟩ = σ⁻¹ u := by apply σ.injective; simpa using hps
      have h2 : (⟨s.1, lt_trans s.2 t.2⟩ : Fin n) = τ.symm (σ⁻¹ u) := by rw [← h1, Equiv.symm_apply_apply]
      have hlt : (τ.symm (σ⁻¹ u)).1 < t.1 := by rw [← h2]; exact s.2
      exact not_lt_of_ge hge hlt
    unfold walkBackStep
    simp only [hempty, ↓reduceDIte]
  -- Find minimal positive period p ≤ n of v under σ⁻¹
  have hex_per : ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ (σ⁻¹ ^ p) v = v := by
    have hnotinj : ¬Set.InjOn (fun j : ℕ => (σ⁻¹ ^ j) v) (Finset.range (n + 1) : Set ℕ) := by
      intro hinj
      have hle := Finset.card_le_card (Finset.subset_univ ((Finset.range (n + 1)).image (fun j => (σ⁻¹ ^ j) v)))
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_univ, Fintype.card_fin] at hle
      omega
    unfold Set.InjOn at hnotinj; push Not at hnotinj
    obtain ⟨i, hi, j, hj, hij_eq, hij_ne⟩ := hnotinj
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · refine ⟨j - i, by omega, by omega, ?_⟩
      have h1 : (σ⁻¹ ^ i) ((σ⁻¹ ^ (j - i)) v) = (σ⁻¹ ^ i) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hij_eq.symm
      exact (σ⁻¹ ^ i).injective h1
    · refine ⟨i - j, by omega, by omega, ?_⟩
      have h1 : (σ⁻¹ ^ j) ((σ⁻¹ ^ (i - j)) v) = (σ⁻¹ ^ j) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        exact hij_eq
      exact (σ⁻¹ ^ j).injective h1
  let p := Nat.find hex_per
  have hp_spec : 0 < p ∧ p ≤ n ∧ (σ⁻¹ ^ p) v = v := Nat.find_spec hex_per
  have hp_min : ∀ k : ℕ, 0 < k → k < p → (σ⁻¹ ^ k) v ≠ v := fun k hk0 hkp heq =>
    Nat.find_min hex_per hkp ⟨hk0, by omega, heq⟩
  -- For 0 ≤ k ≤ p - 1, walkBackStep^[k] v = (σ⁻¹ ^ k) v
  have hwalk_le : ∀ k : ℕ, k ≤ p - 1 → (walkBackStep τ t pref)^[k] v = (σ⁻¹ ^ k) v := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Function.iterate_succ_apply', ih (by omega), pow_succ', Equiv.Perm.mul_apply]
      apply hstep_lt
      have hmem : σ⁻¹ ((σ⁻¹ ^ r) v) ∈ permOrbit σ v := by
        rw [← permOrbit_inv_eq σ v, ← Equiv.Perm.mul_apply, ← pow_succ']
        exact pow_apply_mem_permOrbit σ⁻¹ v (r + 1)
      have hle : τ.symm (σ⁻¹ ((σ⁻¹ ^ r) v)) ≤ t := hclose _ hmem
      have hne_v : σ⁻¹ ((σ⁻¹ ^ r) v) ≠ v := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact hp_min (r + 1) (by omega) (by omega)
      have hne_t : τ.symm (σ⁻¹ ((σ⁻¹ ^ r) v)) ≠ t := fun h => hne_v (by
        have := congrArg τ h; simpa [v] using this)
      exact lt_of_le_of_ne hle hne_t
  -- At k = p - 1, (σ⁻¹ ^ (p - 1)) v = σ v, and walkBackStep fixes σ v!
  have hsig : (σ⁻¹ ^ (p - 1)) v = σ v := by
    apply σ⁻¹.injective
    have h1 : σ⁻¹ ((σ⁻¹ ^ (p - 1)) v) = (σ⁻¹ ^ p) v := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp_spec.1]
    rw [h1, hp_spec.2.2]; simp
  have hfix_sv : walkBackStep τ t pref (σ v) = σ v := by
    apply hstep_ge
    have h1 : σ⁻¹ (σ v) = v := by simp
    rw [h1]; simp [v]
  have hwalk_const : ∀ m : ℕ, (walkBackStep τ t pref)^[m] (σ v) = σ v := by
    intro m; induction m with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, hfix_sv]
  unfold closingCol
  have hsplit : n = (n - (p - 1)) + (p - 1) := by omega
  have hiter : (walkBackStep τ t pref)^[n] v = (walkBackStep τ t pref)^[(n - (p - 1)) + (p - 1)] v :=
    congrArg (fun k => (walkBackStep τ t pref)^[k] v) hsplit
  change (walkBackStep τ t pref)^[n] v = σ v
  rw [hiter, Function.iterate_add_apply, hwalk_le (p - 1) le_rfl, hsig, hwalk_const]

/-- Elementary rank-step bound: `log(k - 1 + u) ≤ log k + (u - 1) / k` for `k ≥ 1`, `u ≥ 1`. -/
theorem cycle_closure_log_step (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 1 ≤ u) :
    Real.log ((k : ℝ) - 1 + u) ≤ Real.log (k : ℝ) + (u - 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hratio_pos : 0 < 1 + (u - 1) / (k : ℝ) := by
    have : 0 ≤ (u - 1) / (k : ℝ) := div_nonneg (by linarith) (le_of_lt hk_pos)
    linarith
  have heq : (k : ℝ) - 1 + u = (k : ℝ) * (1 + (u - 1) / (k : ℝ)) := by
    field_simp [ne_of_gt hk_pos]; ring
  rw [heq, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hratio_pos)]
  linarith [Real.log_le_sub_one_of_pos hratio_pos]

/-- Scalar harmonic bound for Lemma 2.3:
    `∑_{k=1}^h log(k - 1 + u) ≤ log(h!) + (u - 1) (1 + log h)`. -/
theorem cycle_closure_log_bound (h : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ≤
      Real.log (Nat.factorial h : ℝ) + (u - 1) * (1 + Real.log h) := by
  have hfac : ∑ k ∈ Finset.Icc 1 h, Real.log (k : ℝ) = Real.log (Nat.factorial h : ℝ) := by
    induction h with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ]
      push_cast
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfm : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      rw [Real.log_mul (ne_of_gt hm1) (ne_of_gt hfm)]
  have hsum : ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ≤
      Real.log (Nat.factorial h : ℝ) + (u - 1) * ∑ k ∈ Finset.Icc 1 h, (1 / (k : ℝ)) := by
    calc
      ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u)
          ≤ ∑ k ∈ Finset.Icc 1 h, (Real.log (k : ℝ) + (u - 1) / (k : ℝ)) :=
            Finset.sum_le_sum fun k hk => cycle_closure_log_step k (Finset.mem_Icc.mp hk).1 u hu
      _ = (∑ k ∈ Finset.Icc 1 h, Real.log (k : ℝ)) +
            (u - 1) * ∑ k ∈ Finset.Icc 1 h, (1 / (k : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro k _; ring
      _ = Real.log (Nat.factorial h : ℝ) + (u - 1) * ∑ k ∈ Finset.Icc 1 h, (1 / (k : ℝ)) := by
            rw [hfac]
  apply hsum.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    one_div] using harmonic_le_one_add_log h

/-- **UNCONDITIONAL Lemma 2.3 (Cycle-closure entropy inequality, equation (2.12)):**
    For any `N × N` board `B` with every row having exact degree `h ≥ 1`, ANY probability
    distribution `p` on `Equiv.Perm (Fin N)` supported on `B`, and any real `u ≥ 1`:
    `H(p) + (log u) E_p[Z₁(σ)] ≤ (N / h) ∑_{k=1}^h log(k - 1 + u) ≤ (N / h) log(h!) + N u (1 + log h) / h`. -/
theorem lemma_2_3_cycle_closure_entropy {N h : ℕ} (hh : 1 ≤ h)
    (B : Fin N → Fin N → Prop) [DecidableRel B]
    (hRowDeg : ∀ i : Fin N, (Finset.univ.filter (fun j : Fin N => B i j)).card = h)
    (p : Equiv.Perm (Fin N) → ℝ)
    (hp_nonneg : ∀ σ, 0 ≤ p σ) (hp_sum : ∑ σ : Equiv.Perm (Fin N), p σ = 1)
    (hp_supp : ∀ σ, 0 < p σ → ∀ i : Fin N, B i (σ i))
    (u : ℝ) (hu : 1 ≤ u) :
    shannonEntropy p + Real.log u * (∑ σ : Equiv.Perm (Fin N), p σ * (cycleCount σ : ℝ)) ≤
      ((N : ℝ) / (h : ℝ)) * ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ∧
    ((N : ℝ) / (h : ℝ)) * ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ≤
      ((N : ℝ) / (h : ℝ)) * Real.log (Nat.factorial h : ℝ) +
        (N : ℝ) * u * (1 + Real.log h) / (h : ℝ) := by
  have hu_pos : 0 < u := by linarith
  have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  constructor
  · -- Fixed-order bound via master_weighted_entropy_chain_rule with closing-column weight u
    have hfixed : ∀ τ : Equiv.Perm (Fin N),
        shannonEntropy p + Real.log u * (∑ σ : Equiv.Perm (Fin N), p σ * (cycleCount σ : ℝ)) ≤
          ∑ σ : Equiv.Perm (Fin N), p σ *
            ∑ i : Fin N, Real.log ((afterCount (Finset.univ.filter (fun w : Fin N => B i (σ w))) i τ.symm : ℝ) - 1 + u) := by
      intro τ
      let Avail : ∀ t : Fin N, (Fin t.1 → Fin N) → Finset (Fin N) := fun t pref =>
        Finset.univ.filter (fun j : Fin N => B (τ t) j ∧ ∀ s : Fin t.1, j ≠ pref s)
      let W : ∀ t : Fin N, (Fin t.1 → Fin N) → Fin N → ℝ := fun t pref j =>
        if j = closingCol τ t pref then u else 1
      have hstep := master_weighted_entropy_chain_rule p hp_nonneg hp_sum τ Avail W
        (fun σ hpos t => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_supp σ hpos (τ t), fun s heq => ?_⟩
          have h1 : τ t = τ ⟨s.1, lt_trans s.2 t.2⟩ := σ.injective heq
          have h2 : t.1 = s.1 := congrArg Fin.val (τ.injective h1)
          omega)
        (fun _ _ _ _ => by dsimp only [W]; split_ifs <;> linarith)
      -- Lower bound on LHS weight sum: log u * cycleCount σ ≤ ∑_t log W_t(σ(τ t))
      have hlhs_le : Real.log u * (∑ σ : Equiv.Perm (Fin N), p σ * (cycleCount σ : ℝ)) ≤
          ∑ σ : Equiv.Perm (Fin N), p σ *
            ∑ t : Fin N, Real.log (W t (prefixOfPerm τ σ t) (σ (τ t))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro σ _
        have h1 : Real.log u * (p σ * (cycleCount σ : ℝ)) = p σ * (Real.log u * (cycleCount σ : ℝ)) := by ring
        rw [h1]
        apply mul_le_mul_of_nonneg_left _ (hp_nonneg σ)
        rw [← sum_isCycleClose_eq_cycleCount τ σ]
        have hcard_sum : ((Finset.univ.filter (fun t : Fin N => isCycleClose τ σ t)).card : ℝ) =
            ∑ t : Fin N, (if isCycleClose τ σ t then (1 : ℝ) else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcard_sum, Finset.mul_sum]
        apply Finset.sum_le_sum; intro t _
        dsimp only [W]
        by_cases hc : isCycleClose τ σ t
        · have heq := closingCol_eq_of_isCycleClose τ σ t hc
          simp only [hc, heq.symm, ↓reduceIte, mul_one, le_rfl]
        · simp only [hc, ↓reduceIte, mul_zero]
          split_ifs
          · exact hlogu_nn
          · simp
      -- Upper bound on RHS: for each σ with p σ > 0 and step t, ∑_{j ∈ Avail} W ≤ K - 1 + u
      have hrhs_le :
          (∑ σ : Equiv.Perm (Fin N), p σ *
            ∑ t : Fin N, Real.log (∑ j ∈ Avail t (prefixOfPerm τ σ t), W t (prefixOfPerm τ σ t) j)) ≤
          ∑ σ : Equiv.Perm (Fin N), p σ *
            ∑ i : Fin N, Real.log ((afterCount (Finset.univ.filter (fun w : Fin N => B i (σ w))) i τ.symm : ℝ) - 1 + u) := by
        apply Finset.sum_le_sum; intro σ _
        rcases (hp_nonneg σ).eq_or_lt with hz | hpos
        · rw [← hz, zero_mul, zero_mul]
        · apply mul_le_mul_of_nonneg_left _ (le_of_lt hpos)
          rw [← Equiv.sum_comp τ.symm]
          apply Finset.sum_le_sum; intro i _
          set t := τ.symm i
          have hcard_eq : (Avail t (prefixOfPerm τ σ t)).card =
              afterCount (Finset.univ.filter (fun w : Fin N => B i (σ w))) i τ.symm := by
            refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
            · intro j hj
              rcases Finset.mem_filter.mp hj with ⟨_, hBij, hnotprev⟩
              simp only [t, Equiv.apply_symm_apply] at hBij
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hBij⟩, ?_⟩
              by_contra hlt; push Not at hlt
              have hs : (τ.symm (σ.symm j)).1 < t.1 := hlt
              exact hnotprev ⟨(τ.symm (σ.symm j)).1, hs⟩ (by
                change j = σ (τ (τ.symm (σ.symm j))); simp)
            · intro j₁ _ j₂ _ h; exact σ.symm.injective h
            · intro w hw
              rcases Finset.mem_filter.mp hw with ⟨hwB, hge⟩
              have hBw := (Finset.mem_filter.mp hwB).2
              refine ⟨σ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [t] using hBw, fun s heq => ?_⟩,
                by simp⟩
              have hw_eq : w = τ ⟨s.1, lt_trans s.2 t.2⟩ := σ.injective heq
              have hts : τ.symm w = ⟨s.1, lt_trans s.2 t.2⟩ := by rw [hw_eq, Equiv.symm_apply_apply]
              have hle : t.1 ≤ (τ.symm w).1 := hge
              rw [hts] at hle; exact not_lt_of_ge hle s.2
          have hA_ne : (Avail t (prefixOfPerm τ σ t)).Nonempty := by
            refine ⟨σ (τ t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_supp σ hpos (τ t), fun s heq => ?_⟩⟩
            have h1 : τ t = τ ⟨s.1, lt_trans s.2 t.2⟩ := σ.injective heq
            have h2 : t.1 = s.1 := congrArg Fin.val (τ.injective h1)
            omega
          have hWsum_pos : 0 < ∑ j ∈ Avail t (prefixOfPerm τ σ t), W t (prefixOfPerm τ σ t) j :=
            Finset.sum_pos (fun j _ => by dsimp only [W]; split_ifs <;> linarith) hA_ne
          have hWsum_le : ∑ j ∈ Avail t (prefixOfPerm τ σ t), W t (prefixOfPerm τ σ t) j ≤
              ((Avail t (prefixOfPerm τ σ t)).card : ℝ) - 1 + u := by
            set w0 := closingCol τ t (prefixOfPerm τ σ t)
            by_cases hw0 : w0 ∈ Avail t (prefixOfPerm τ σ t)
            · rw [← Finset.add_sum_erase _ _ hw0]
              have hself : W t (prefixOfPerm τ σ t) w0 = u := by simp [W, w0]
              rw [hself]
              have hrest : ∑ j ∈ (Avail t (prefixOfPerm τ σ t)).erase w0, W t (prefixOfPerm τ σ t) j =
                  (((Avail t (prefixOfPerm τ σ t)).card - 1 : ℕ) : ℝ) := by
                have h1 : ∑ j ∈ (Avail t (prefixOfPerm τ σ t)).erase w0, W t (prefixOfPerm τ σ t) j =
                    ∑ _j ∈ (Avail t (prefixOfPerm τ σ t)).erase w0, (1 : ℝ) :=
                  Finset.sum_congr rfl fun j hj => by
                    dsimp only [W]
                    split_ifs with heq
                    · exact (Finset.ne_of_mem_erase hj heq).elim
                    · rfl
                rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hw0]
              rw [hrest, Nat.cast_sub (Finset.card_pos.mpr hA_ne), Nat.cast_one]
              linarith
            · have h1 : ∑ j ∈ Avail t (prefixOfPerm τ σ t), W t (prefixOfPerm τ σ t) j =
                  ((Avail t (prefixOfPerm τ σ t)).card : ℝ) := by
                have h2 : ∀ j ∈ Avail t (prefixOfPerm τ σ t), W t (prefixOfPerm τ σ t) j = 1 := by
                  intro j hj; dsimp only [W]
                  split_ifs with heq
                  · exact (hw0 (by dsimp only [w0]; exact heq ▸ hj)).elim
                  · rfl
                rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [h1]; linarith
          rw [← hcard_eq]
          exact Real.log_le_log hWsum_pos hWsum_le
      linarith
    -- Average hfixed over uniform τ ∈ S_N using Rank Uniformity!
    have hsum_tau := Finset.sum_le_sum (s := Finset.univ) (fun τ _ => hfixed τ)
    have hfacN_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum_tau
    have hrhs_eval :
        (∑ τ : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N), p σ *
            ∑ i : Fin N, Real.log ((afterCount (Finset.univ.filter (fun w : Fin N => B i (σ w))) i τ.symm : ℝ) - 1 + u)) =
          (Nat.factorial N : ℝ) * (((N : ℝ) / (h : ℝ)) * ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u)) := by
      rw [Finset.sum_comm]
      have hper_sig : ∀ σ : Equiv.Perm (Fin N),
          ∑ τ : Equiv.Perm (Fin N), p σ *
              ∑ i : Fin N, Real.log ((afterCount (Finset.univ.filter (fun w : Fin N => B i (σ w))) i τ.symm : ℝ) - 1 + u) =
            p σ * ((Nat.factorial N : ℝ) * (((N : ℝ) / (h : ℝ)) *
              ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u))) := by
        intro σ
        rcases (hp_nonneg σ).eq_or_lt with hz | hpos
        · rw [← hz]; simp
        · rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          have hper_i : ∀ i : Fin N,
              ∑ τ : Equiv.Perm (Fin N),
                Real.log ((afterCount (Finset.univ.filter (fun w : Fin N => B i (σ w))) i τ.symm : ℝ) - 1 + u) =
              ((Nat.factorial N : ℝ) / (h : ℝ)) * ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) := by
            intro i
            let T := Finset.univ.filter (fun w : Fin N => B i (σ w))
            have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp_supp σ hpos i⟩
            have hTcard : T.card = h := by
              rw [← hRowDeg i]
              refine Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_
              · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
              · intro w₁ _ w₂ _ h; exact σ.injective h
              · intro j hj
                exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
            have hsymm : (∑ τ : Equiv.Perm (Fin N), Real.log ((afterCount T i τ.symm : ℝ) - 1 + u)) =
                ∑ τ : Equiv.Perm (Fin N), Real.log ((afterCount T i τ : ℝ) - 1 + u) :=
              Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) (fun τ => Real.log ((afterCount T i τ : ℝ) - 1 + u))
            rw [hsymm, sum_perm_afterCount T hiT (fun k => Real.log ((k : ℝ) - 1 + u)), hTcard]
          simp_rw [hper_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      simp_rw [hper_sig, ← Finset.sum_mul, hp_sum, one_mul]
    rw [hrhs_eval] at hsum_tau
    exact le_of_mul_le_mul_left hsum_tau hfacN_pos
  · -- Second inequality: multiply cycle_closure_log_bound by N / h and use u - 1 ≤ u
    have hlog := cycle_closure_log_bound h u hu
    have hlog_nonneg : 0 ≤ 1 + Real.log (h : ℝ) := by
      have : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh)
      linarith
    have hu1 : (u - 1) * (1 + Real.log (h : ℝ)) ≤ u * (1 + Real.log (h : ℝ)) := by nlinarith
    have hlog2 : ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ≤
        Real.log (Nat.factorial h : ℝ) + u * (1 + Real.log (h : ℝ)) := by linarith
    have hstep := mul_le_mul_of_nonneg_left hlog2 (div_nonneg (Nat.cast_nonneg N) (le_of_lt hh_pos))
    linarith [show ((N : ℝ) / (h : ℝ)) * (Real.log (Nat.factorial h : ℝ) + u * (1 + Real.log (h : ℝ))) =
      ((N : ℝ) / (h : ℝ)) * Real.log (Nat.factorial h : ℝ) + (N : ℝ) * u * (1 + Real.log (h : ℝ)) / (h : ℝ) by ring]

/-! ### Part 4: Unconditional Theorem 2.4 (Bipartite Trace-Transfer 3-Matching Split) -/

/-- Every arc `e` in a fixed-point-free partial permutation conflicts with at most `2` other arcs. -/
theorem partial_perm_conflict_deg_le_two {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) (e : V × V) (he : e ∈ E) :
    (E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e)).card ≤ 2 := by
  let S_in := E.filter (fun e' => e'.2 = e.1)
  let S_out := E.filter (fun e' => e'.1 = e.2)
  have hsub : E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e) ⊆ S_in ∪ S_out := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_union, S_in, S_out] at he' ⊢
    rcases he' with ⟨he'E, hne, hconf⟩
    rcases hconf with h1 | h2 | h3 | h4
    · exact (hne (hP.2.1 e' he'E e he h1)).elim
    · exact Or.inr ⟨he'E, h2⟩
    · exact Or.inl ⟨he'E, h3⟩
    · exact (hne (hP.2.2 e' he'E e he h4)).elim
  have hcard_in : S_in.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, S_in] at ha hb
    exact hP.2.2 a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  have hcard_out : S_out.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, S_out] at ha hb
    exact hP.2.1 a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  calc
    (E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e)).card
        ≤ (S_in ∪ S_out).card := Finset.card_le_card hsub
    _ ≤ S_in.card + S_out.card := Finset.card_union_le S_in S_out
    _ ≤ 1 + 1 := Nat.add_le_add hcard_in hcard_out
    _ = 2 := rfl

private theorem isPartialPerm_erase {V : Type*} [DecidableEq V]
    {E : Finset (V × V)} (hP : IsPartialPerm E) (e : V × V) :
    IsPartialPerm (E.erase e) :=
  ⟨fun x hx => hP.1 x (Finset.mem_of_mem_erase hx),
   fun x hx y hy hxy => hP.2.1 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy,
   fun x hx y hy hxy => hP.2.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy⟩

/-- Every fixed-point-free partial permutation partitions into at most `3` vertex-disjoint matchings. -/
theorem partial_perm_three_disjoint_split {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) :
    ∃ χ : V × V → Fin 3, ∀ k : Fin 3, IsVertexDisjoint (E.filter (fun e => χ e = k)) := by
  suffices h : ∀ (n : ℕ) (E : Finset (V × V)), E.card = n → IsPartialPerm E →
      ∃ χ : V × V → Fin 3, ∀ k : Fin 3, IsVertexDisjoint (E.filter (fun e => χ e = k)) from
    h E.card E rfl hP
  intro n
  induction n with
  | zero =>
    intro E hcard _
    have hE : E = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨fun _ => 0, fun k => ?_⟩
    subst hE; simp [IsVertexDisjoint]
  | succ m ih =>
    intro E hcard hP
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    have hcard_erase : (E.erase e).card = m := by rw [Finset.card_erase_of_mem he, hcard]; omega
    obtain ⟨χ₀, hχ₀⟩ := ih (E.erase e) hcard_erase (isPartialPerm_erase hP e)
    let N_e := E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e)
    have hN_card : N_e.card ≤ 2 := partial_perm_conflict_deg_le_two E hP e he
    let used : Finset (Fin 3) := N_e.image χ₀
    have hused_lt : used.card < (Finset.univ : Finset (Fin 3)).card := by
      have h1 : used.card ≤ N_e.card := Finset.card_image_le
      have h2 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    have hex_free : ∃ c : Fin 3, c ∉ used := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (fun c _ => hall c : (Finset.univ : Finset (Fin 3)) ⊆ used)
      omega
    obtain ⟨c₀, hc₀⟩ := hex_free
    let χ : V × V → Fin 3 := fun x => if x = e then c₀ else χ₀ x
    refine ⟨χ, fun k => ⟨fun x hx => hP.1 x (Finset.mem_filter.mp hx).1, ?_⟩⟩
    intro x hx y hy hxy hconf
    simp only [Finset.mem_filter] at hx hy
    by_cases hxe : x = e
    · subst hxe
      have hye : y ≠ x := hxy.symm
      have hyN : y ∈ N_e := Finset.mem_filter.mpr ⟨hy.1, hye, by
        rcases hconf with h1 | h2 | h3 | h4
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr (Or.inl h2.symm))
        · exact Or.inr (Or.inl h3.symm)
        · exact Or.inr (Or.inr (Or.inr h4.symm))⟩
      have hcx : χ x = c₀ := by simp [χ]
      have hcy : χ y = χ₀ y := by simp [χ, hye]
      exact hc₀ (Finset.mem_image.mpr ⟨y, hyN, by rw [← hcy, hy.2, ← hx.2, hcx]⟩)
    · by_cases hye : y = e
      · subst hye
        have hxN : x ∈ N_e := Finset.mem_filter.mpr ⟨hx.1, hxe, hconf⟩
        have hcx : χ x = χ₀ x := by simp [χ, hxe]
        have hcy : χ y = c₀ := by simp [χ]
        exact hc₀ (Finset.mem_image.mpr ⟨x, hxN, by rw [← hcx, hx.2, ← hy.2, hcy]⟩)
      · have hx' : x ∈ (E.erase e).filter (fun z => χ₀ z = k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxe, hx.1⟩, by simpa [χ, hxe] using hx.2⟩
        have hy' : y ∈ (E.erase e).filter (fun z => χ₀ z = k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hye, hy.1⟩, by simpa [χ, hye] using hy.2⟩
        exact (hχ₀ k).2 x hx' y hy' hxy hconf

theorem partial_perm_weight_le_three_max {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) (c : V × V → ℝ) (B : ℝ)
    (hB : ∀ M : Finset (V × V), IsVertexDisjoint M → ∑ e ∈ M, c e ≤ B) :
    ∑ e ∈ E, c e ≤ 3 * B := by
  obtain ⟨χ, hχ⟩ := partial_perm_three_disjoint_split E hP
  rw [← Finset.sum_fiberwise_of_maps_to (g := χ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc
    ∑ k : Fin 3, ∑ e ∈ E.filter (fun e => χ e = k), c e
        ≤ ∑ _k : Fin 3, B := Finset.sum_le_sum fun k _ => hB _ (hχ k)
    _ = 3 * B := by simp

/-- Off-diagonal codegree row sum `∑_{y ≠ x} (A^2)_{xy} = H (H - 1)` for `H`-regular `{0, 1}` `A`. -/
theorem codegree_offdiag_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (H : ℝ)
    (hSym : ∀ u v, A u v = A v u) (hBin : ∀ u v, A u v * A u v = A u v)
    (hReg : ∀ u, ∑ v : V, A u v = H) (x : V) :
    (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) else 0) = H * (H - 1) := by
  have htot : ∑ y : V, ∑ w : V, A x w * A y w = H ^ 2 := by
    rw [Finset.sum_comm]
    calc
      ∑ w : V, ∑ y : V, A x w * A y w
          = ∑ w : V, A x w * ∑ y : V, A w y := by
            apply Finset.sum_congr rfl; intro w _
            rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun y _ => hSym y w
      _ = ∑ w : V, A x w * H := by simp_rw [hReg]
      _ = (∑ w : V, A x w) * H := (Finset.sum_mul _ _ _).symm
      _ = H ^ 2 := by rw [hReg x, sq]
  have hdiag : ∑ w : V, A x w * A x w = H := by simp_rw [hBin]; exact hReg x
  have hsplit : (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) else 0) +
      (∑ w : V, A x w * A x w) = ∑ y : V, ∑ w : V, A x w * A y w := by
    symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext y; simp) (fun _ _ => rfl)
  linarith

/-- **UNCONDITIONAL Theorem 2.4 (Off-diagonal codegree splitting, zero convex-decomp hypothesis!):**
    For EVERY `H`-regular symmetric nonnegative `{0, 1}` adjacency matrix `A` on a finite type `V`
    (`H > 0`), with codegrees `c(x, y) = ∑_w A_{xw} A_{yw}`,
    `∑_{x ≠ y} c(x, y)^2 ≤ 3 H^2 B`, where `B` bounds `∑_{e ∈ M} c(e)` over vertex-disjoint `M`. -/
theorem theorem_2_4_bipartite_trace_transfer {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (H B : ℝ) (hH : 0 < H)
    (hNN : ∀ u v, 0 ≤ A u v)
    (hSym : ∀ u v, A u v = A v u)
    (hBin : ∀ u v, A u v * A u v = A u v)
    (hReg : ∀ u, ∑ v : V, A u v = H)
    (hB : ∀ M : Finset (V × V), IsVertexDisjoint M →
      ∑ e ∈ M, (∑ w : V, A e.1 w * A e.2 w) ≤ B) :
    (∑ x : V, ∑ y : V, if x ≠ y then (∑ w : V, A x w * A y w) ^ 2 else 0) ≤
      3 * H ^ 2 * B := by
  let c : V × V → ℝ := fun e => ∑ w : V, A e.1 w * A e.2 w
  let Q : V → V → ℝ := fun x y => if x ≠ y then c (x, y) / H ^ 2 else 0
  have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
  have hQ_nn : ∀ x y, 0 ≤ Q x y := fun x y => by
    dsimp only [Q, c]; split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hNN _ _) (hNN _ _)) (le_of_lt hH2)
    · exact le_rfl
  have hQ_diag : ∀ x, Q x x = 0 := fun x => by
    dsimp only [Q]; split_ifs with h
    · exact (h rfl).elim
    · rfl
  have hQ_sym : ∀ x y, Q x y = Q y x := fun x y => by
    dsimp only [Q, c]
    split_ifs with h1 h2 h3
    · congr 1; apply Finset.sum_congr rfl; intro w _; ring
    · exact (h2 h1.symm).elim
    · exact (h1 h3.symm).elim
    · rfl
  have hQ_row : ∀ x, ∑ y : V, Q x y ≤ 1 := fun x => by
    have hrow := codegree_offdiag_row_sum A H hSym hBin hReg x
    have hdiv : ∑ y : V, Q x y =
        (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) else 0) / H ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro y _
      dsimp only [Q, c]
      split_ifs with h1 h2 h3
      · rfl
      · exact (h2 h1.symm).elim
      · exact (h1 h3.symm).elim
      · exact (zero_div _).symm
    rw [hdiv, hrow, div_le_one hH2]; nlinarith
  have hQ_col : ∀ y, ∑ x : V, Q x y ≤ 1 := fun y => by
    have : ∑ x : V, Q x y = ∑ x : V, Q y x := Finset.sum_congr rfl fun x _ => hQ_sym x y
    rw [this]; exact hQ_row y
  -- Invoke our PROVED Birkhoff–von Neumann substochastic completion!
  obtain ⟨w, E, hw_nn, hw_sum, hE_perm, hDecomp⟩ :=
    birkhoff_substochastic_decomp Q hQ_nn hQ_diag hQ_row hQ_col
  have hrewrite :
      (∑ x : V, ∑ y : V, if x ≠ y then c (x, y) ^ 2 else 0) =
        H ^ 2 * ∑ t : Equiv.Perm (V ⊕ V), w t * (∑ e ∈ E t, c e) := by
    have hstep1 : ∀ x y : V,
        (if x ≠ y then c (x, y) ^ 2 else 0) =
          H ^ 2 * ∑ t : Equiv.Perm (V ⊕ V), w t * (if (x, y) ∈ E t then c (x, y) else 0) := by
      intro x y
      split_ifs with hxy
      · have hd := hDecomp x y
        dsimp only [Q] at hd
        split_ifs at hd
        have hmul : c (x, y) = H ^ 2 * ∑ t : Equiv.Perm (V ⊕ V),
            w t * (if (x, y) ∈ E t then (1 : ℝ) else 0) := by
          rw [← hd]; field_simp [ne_of_gt hH2]
        calc
          c (x, y) ^ 2 = c (x, y) * c (x, y) := sq _
          _ = (H ^ 2 * ∑ t : Equiv.Perm (V ⊕ V),
                w t * (if (x, y) ∈ E t then (1 : ℝ) else 0)) * c (x, y) :=
              congrArg (· * c (x, y)) hmul
          _ = H ^ 2 * ∑ t : Equiv.Perm (V ⊕ V), w t * (if (x, y) ∈ E t then c (x, y) else 0) := by
              rw [mul_assoc, Finset.sum_mul]; congr 1
              apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      · push Not at hxy; subst hxy
        have hterm0 : ∀ t : Equiv.Perm (V ⊕ V), w t * (if (x, x) ∈ E t then c (x, x) else 0) = 0 := fun t => by
          have hnot : (x, x) ∉ E t := fun hm => (hE_perm t).1 (x, x) hm rfl
          simp only [hnot, ↓reduceIte, mul_zero]
        simp_rw [hterm0, Finset.sum_const_zero, mul_zero]
    simp_rw [hstep1, ← Finset.mul_sum]; congr 1
    have hswap1 : ∀ x : V,
        (∑ y : V, ∑ t : Equiv.Perm (V ⊕ V), w t * if (x, y) ∈ E t then c (x, y) else 0) =
          ∑ t : Equiv.Perm (V ⊕ V), ∑ y : V, w t * if (x, y) ∈ E t then c (x, y) else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    rw [← Fintype.sum_prod_type (fun e : V × V => w t * if e ∈ E t then c e else 0),
      ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp) (fun _ _ => rfl)
  change (∑ x : V, ∑ y : V, if x ≠ y then c (x, y) ^ 2 else 0) ≤ 3 * H ^ 2 * B
  rw [hrewrite]
  have hinner : ∑ t : Equiv.Perm (V ⊕ V), w t * (∑ e ∈ E t, c e) ≤ 3 * B := by
    calc
      ∑ t : Equiv.Perm (V ⊕ V), w t * (∑ e ∈ E t, c e)
          ≤ ∑ t : Equiv.Perm (V ⊕ V), w t * (3 * B) :=
            Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (partial_perm_weight_le_three_max (E t) (hE_perm t) c B hB) (hw_nn t)
      _ = (∑ t : Equiv.Perm (V ⊕ V), w t) * (3 * B) := (Finset.sum_mul _ _ _).symm
      _ = 3 * B := by rw [hw_sum, one_mul]
  linarith [mul_le_mul_of_nonneg_left hinner (le_of_lt hH2)]

/-- Exact trace-of-fourth-power identity for symmetric matrices:
    `tr(A^4) = ∑_x ∑_y ((A^2)_{xy})^2`. -/
theorem trace_A4_eq_sum_codegree_sq {V : Type*} [Fintype V]
    (A : V → V → ℝ) (hSym : ∀ u v, A u v = A v u) :
    (∑ x : V, ∑ y : V, (∑ w : V, A x w * A w y) * (∑ z : V, A y z * A z x)) =
      ∑ x : V, ∑ y : V, (∑ w : V, A x w * A y w) ^ 2 := by
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have h1 : ∑ w : V, A x w * A w y = ∑ w : V, A x w * A y w :=
    Finset.sum_congr rfl fun w _ => by rw [hSym w y]
  have h2 : ∑ z : V, A y z * A z x = ∑ w : V, A x w * A y w :=
    Finset.sum_congr rfl fun w _ => by rw [hSym w x, mul_comm]
  rw [h1, h2, sq]

/-- **UNCONDITIONAL Theorem 2.4 (Full `tr(A^4)` bound, equation (2.13)):**
    `tr(A^4) ≤ |V| H^2 + 3 H^2 B` for every `H`-regular symmetric `{0, 1}` matrix `A`. -/
theorem theorem_2_4_trace_A4 {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (H B : ℝ) (hH : 0 < H)
    (hNN : ∀ u v, 0 ≤ A u v)
    (hSym : ∀ u v, A u v = A v u)
    (hBin : ∀ u v, A u v * A u v = A u v)
    (hReg : ∀ u, ∑ v : V, A u v = H)
    (hB : ∀ M : Finset (V × V), IsVertexDisjoint M →
      ∑ e ∈ M, (∑ w : V, A e.1 w * A e.2 w) ≤ B) :
    (∑ x : V, ∑ y : V, (∑ w : V, A x w * A w y) * (∑ z : V, A y z * A z x)) ≤
      (Fintype.card V : ℝ) * H ^ 2 + 3 * H ^ 2 * B := by
  rw [trace_A4_eq_sum_codegree_sq A hSym]
  have hoff := theorem_2_4_bipartite_trace_transfer A H B hH hNN hSym hBin hReg hB
  have hsplit : (∑ x : V, ∑ y : V, (∑ w : V, A x w * A y w) ^ 2) =
      (∑ x : V, (∑ w : V, A x w * A x w) ^ 2) +
      (∑ x : V, ∑ y : V, if x ≠ y then (∑ w : V, A x w * A y w) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext y; simp [ne_comm]) (fun _ _ => rfl)
  have hdiag : (∑ x : V, (∑ w : V, A x w * A x w) ^ 2) = (Fintype.card V : ℝ) * H ^ 2 := by
    have h1 : ∀ x : V, (∑ w : V, A x w * A x w) ^ 2 = H ^ 2 := fun x => by
      simp_rw [hBin, hReg]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsplit, hdiag]
  linarith

end StsE2E



