module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pillar 1: Two-Coloring Injective Encoding, Degree Domination, and Conditional CLL Bound

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the finite combinatorial and analytic backbone of the two-coloring moment bound
(Theorem 2.1 on `∑_U c(U)^2` and the two-end log-sum inequality in Paper 18):

1. **Injective cell encoding** (`two_coloring_cell_encoding_injective`): decomposing a pair of
   `s`-colorings `(c₁, c₂)` on a common edge set into color-pair cells `M_{ij}` uniquely recovers
   both colorings.
2. **Identity-extension row-sum identity** (`identity_extension_row_sum_eq`,
   `identity_extension_row_sum_eq_real`): extending each vertex color bijection `π_w` by the
   identity on absent colors ensures that for every earlier-neighbor set `S` and every color `i`,
   `∑_j (1 + a_{ij}) = s + |S|`, making all squared row norms identical in Carlen--Lieb--Loss.
3. **Cell degree domination & Brégman factorial-mean monotonicity**
   (`cell_degree_le_total_degree`, `bregmanMean_nonneg`, `bregmanMean_step_le`,
   `bregmanMean_mono`): dropping mask restrictions and adding absent colors only increases
   `∑_{v,i} log(d_{vi}!) / d_{vi}`.
4. **Reverse-order summation under Carlen--Lieb--Loss** (`reverse_sum_factorized_bound`,
   `two_coloring_weighted_sum_bound_of_CLL`): taking Carlen--Lieb--Loss Theorem 1.1 as an explicit
   per-vertex hypothesis yields the exact product bound over all permutation arrays.
5. **Two-end log-sum recoloring inequality** (`log_sum_recoloring_ineq`): for any nonnegative
   probability distribution on the full space `Ω` of ordered blocks `X` with union map `U` and fibre
   sizes `c(u)`, `H(X) + E[log c(U(X))] ≤ log (∑_u c(u)^2)` (Theorem 2.1(i), equation (2.3)).
-/

@[expose] public section

namespace StsExactLinear

open Finset

/-- Cell indicator of two partial `s`-colorings `(c₁, c₂)` on an edge set `E`:
    an edge `e` belongs to cell `(i, j)` iff `c₁ e = some i` and `c₂ e = some j`. -/
def colorCell {E : Type*} {s : ℕ} (c₁ c₂ : E → Option (Fin s)) (i j : Fin s) (e : E) : Prop :=
  c₁ e = some i ∧ c₂ e = some j

/-- Two partial `s`-colorings sharing the same support (`c₁ e = none ↔ c₂ e = none`) are uniquely
    recovered from their `(i, j)` cell predicates. -/
theorem two_coloring_cell_encoding_injective {E : Type*} {s : ℕ}
    (c₁ c₂ c₁' c₂' : E → Option (Fin s))
    (hSupp : ∀ e, c₁ e = none ↔ c₂ e = none)
    (hSupp' : ∀ e, c₁' e = none ↔ c₂' e = none)
    (hCells : ∀ i j e, colorCell c₁ c₂ i j e ↔ colorCell c₁' c₂' i j e) :
    c₁ = c₁' ∧ c₂ = c₂' := by
  constructor
  · funext e
    cases h1 : c₁ e with
    | none =>
      cases h1' : c₁' e with
      | none => rfl
      | some i =>
        cases h2' : c₂' e with
        | none =>
          have := (hSupp' e).mpr h2'
          rw [h1'] at this
          cases this
        | some j =>
          have hc : colorCell c₁ c₂ i j e := (hCells i j e).mpr ⟨h1', h2'⟩
          rw [colorCell, h1] at hc
          cases hc.1
    | some i =>
      cases h2 : c₂ e with
      | none =>
        have := (hSupp e).mpr h2
        rw [h1] at this
        cases this
      | some j =>
        have hc : colorCell c₁' c₂' i j e := (hCells i j e).mp ⟨h1, h2⟩
        exact hc.1.symm
  · funext e
    cases h2 : c₂ e with
    | none =>
      cases h2' : c₂' e with
      | none => rfl
      | some j =>
        cases h1' : c₁' e with
        | none =>
          have := (hSupp' e).mp h1'
          rw [h2'] at this
          cases this
        | some i =>
          have hc : colorCell c₁ c₂ i j e := (hCells i j e).mpr ⟨h1', h2'⟩
          rw [colorCell, h2] at hc
          cases hc.2
    | some j =>
      cases h1 : c₁ e with
      | none =>
        have := (hSupp e).mp h1
        rw [h2] at this
        cases this
      | some i =>
        have hc : colorCell c₁' c₂' i j e := (hCells i j e).mp ⟨h1, h2⟩
        exact hc.2.symm

/-- Count of earlier neighbors `w ∈ S` whose color bijection `π w` sends `i` to `j`. -/
def earlierColorCount {V : Type*} {s : ℕ} (S : Finset V) (π : V → Equiv.Perm (Fin s))
    (i j : Fin s) : ℕ :=
  (S.filter (fun w => π w i = j)).card

/-- Extending each vertex color bijection by the identity on absent colors ensures that every
    earlier neighbor contributes exactly `1` to row `i`, so `∑_j (1 + a_{ij}) = s + |S|`. -/
theorem identity_extension_row_sum_eq {V : Type*} [DecidableEq V] {s : ℕ}
    (S : Finset V) (π : V → Equiv.Perm (Fin s)) (i : Fin s) :
    ∑ j : Fin s, (1 + earlierColorCount S π i j) = s + S.card := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ _j : Fin s, (1 : ℕ)) = s := by simp
  have h2 : ∑ j : Fin s, earlierColorCount S π i j = S.card := by
    unfold earlierColorCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp
    · intro j₁ _ j₂ _ hne
      change Disjoint (S.filter (fun w => π w i = j₁)) (S.filter (fun w => π w i = j₂))
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter] at hw₁ hw₂
      exact hne (hw₁.2.symm.trans hw₂.2)
  rw [h1, h2]

/-- Real-valued version of the constant squared-row-norm identity `∑_j (1 + a_{ij}) = s + |S|`. -/
theorem identity_extension_row_sum_eq_real {V : Type*} [DecidableEq V] {s : ℕ}
    (S : Finset V) (π : V → Equiv.Perm (Fin s)) (i : Fin s) :
    ∑ j : Fin s, ((1 + earlierColorCount S π i j : ℕ) : ℝ) = (s : ℝ) + (S.card : ℝ) := by
  have h := identity_extension_row_sum_eq S π i
  exact_mod_cast h

/-- Dropping the mask membership condition `w ∈ V_i` can only increase the local cell degree. -/
theorem cell_degree_le_total_degree {V : Type*} [DecidableEq V] {s : ℕ}
    (N_v V_i : Finset V) (π : V → Equiv.Perm (Fin s)) (v : V) (i : Fin s) :
    ((N_v ∩ V_i).filter (fun w => π w i = π v i)).card ≤
      (N_v.filter (fun w => π w i = π v i)).card := by
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_inter] at hw ⊢
  exact ⟨hw.1.1, hw.2⟩

/-- Brégman factorial mean `log(d!) / d` (with convention `0` at `d = 0`). -/
noncomputable def bregmanMean (d : ℕ) : ℝ :=
  if d = 0 then 0 else Real.log (Nat.factorial d : ℝ) / (d : ℝ)

/-- `bregmanMean d ≥ 0` for all `d : ℕ`. -/
theorem bregmanMean_nonneg (d : ℕ) : 0 ≤ bregmanMean d := by
  unfold bregmanMean
  split_ifs with h0
  · exact le_rfl
  · apply div_nonneg
    · apply Real.log_nonneg
      have hpos : 1 ≤ Nat.factorial d := Nat.factorial_pos d
      exact_mod_cast hpos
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

/-- Single-step monotonicity: `log(d!)/d ≤ log((d+1)!)/(d+1)` for every `d : ℕ`. -/
theorem bregmanMean_step_le (d : ℕ) : bregmanMean d ≤ bregmanMean (d + 1) := by
  cases d with
  | zero =>
    unfold bregmanMean
    simp
  | succ k =>
    unfold bregmanMean
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    rw [div_le_div_iff₀ hk1 hk2]
    have hfac : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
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

/-- Full monotonicity of `bregmanMean`: `d₁ ≤ d₂ → log(d₁!)/d₁ ≤ log(d₂!)/d₂`. -/
theorem bregmanMean_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) : bregmanMean d₁ ≤ bregmanMean d₂ := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (bregmanMean_step_le _)

/-- Prefix restriction of an array `π : Fin n → α` to `Fin t` (for `t : Fin n`). -/
def prefixOf {n : ℕ} {α : Type*} (π : Fin n → α) (t : Fin n) : Fin t.1 → α :=
  fun j => π ⟨j.1, lt_trans j.2 t.2⟩

/-- Reverse-order summation lemma: if each vertex step `t` has a deterministic upper bound `B t`
    independent of the prefix `π|_{Fin t}`, then the full partition sum over all arrays `π`
    is at most `∏_t B t`. -/
theorem reverse_sum_factorized_bound {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (n : ℕ) (W : ∀ t : Fin n, (Fin t.1 → α) → α → ℝ) (B : Fin n → ℝ),
      (∀ t p x, 0 ≤ W t p x) →
      (∀ t p, ∑ x : α, W t p x ≤ B t) →
      ∑ π : Fin n → α, ∏ t : Fin n, W t (prefixOf π t) (π t) ≤ ∏ t : Fin n, B t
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
        right_inv := fun q => by
          ext i
          · simp
          · simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hprod_split : ∀ (p : Fin n → α) (x : α),
        (∏ t : Fin (n + 1), W t (prefixOf (e.symm (p, x)) t) (e.symm (p, x) t)) =
          (∏ t : Fin n, W t.castSucc (prefixOf p t) (p t)) * W (Fin.last n) p x := by
      intro p x
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl
        intro t _
        have hpref : prefixOf (e.symm (p, x)) t.castSucc = prefixOf p t := by
          funext j
          change Fin.snoc (α := fun _ => α) p x ⟨j.1, _⟩ = p ⟨j.1, _⟩
          have hj : (⟨j.1, lt_trans j.2 t.castSucc.2⟩ : Fin (n + 1)) =
              (⟨j.1, lt_trans j.2 t.2⟩ : Fin n).castSucc := rfl
          rw [hj, Fin.snoc_castSucc]
        have hval : e.symm (p, x) t.castSucc = p t := by
          change Fin.snoc (α := fun _ => α) p x t.castSucc = p t
          simp
        rw [hpref, hval]
      · have hpref : prefixOf (e.symm (p, x)) (Fin.last n) = p := by
          funext j
          change Fin.snoc (α := fun _ => α) p x ⟨j.1, _⟩ = p j
          have hj : (⟨j.1, lt_trans j.2 (Fin.last n).2⟩ : Fin (n + 1)) = j.castSucc := rfl
          rw [hj, Fin.snoc_castSucc]
        have hval : e.symm (p, x) (Fin.last n) = x := by
          change Fin.snoc (α := fun _ => α) p x (Fin.last n) = x
          simp
        rw [hpref, hval]
    simp_rw [hprod_split, ← Finset.mul_sum]
    have hstep_last :
        ∑ p : Fin n → α, (∏ t : Fin n, W t.castSucc (prefixOf p t) (p t)) *
            ∑ x : α, W (Fin.last n) p x ≤
          ∑ p : Fin n → α, (∏ t : Fin n, W t.castSucc (prefixOf p t) (p t)) * B (Fin.last n) := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left (hStep (Fin.last n) p)
      exact Finset.prod_nonneg fun t _ => hW_nonneg t.castSucc _ _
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

/-- Fixed-order bound (2.10) given Carlen--Lieb--Loss Theorem 1.1
    as an explicit per-vertex permanent bound. -/
theorem two_coloring_weighted_sum_bound_of_CLL
    (n s : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hCLL : ∀ (t : Fin n) (p : Fin t.1 → Equiv.Perm (Fin s)),
      let prevNb : Finset (Fin t.1) := Finset.univ.filter (fun w => adj ⟨w.1, lt_trans w.2 t.2⟩ t)
      let k_t : ℕ := prevNb.card
      ∑ σ : Equiv.Perm (Fin s),
        ∏ i : Fin s, Real.sqrt ((1 + earlierColorCount prevNb p i (σ i) : ℕ) : ℝ) ≤
        ((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
          (((s + k_t : ℕ) : ℝ) ^ ((s : ℝ) / 2))) :
    ∑ π : Fin n → Equiv.Perm (Fin s),
      ∏ t : Fin n,
        ∏ i : Fin s,
          Real.sqrt ((1 + earlierColorCount
            (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t))
            (prefixOf π t) i (π t i) : ℕ) : ℝ) ≤
    ∏ t : Fin n,
      (((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
        (((s + (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) ^
          ((s : ℝ) / 2))) := by
  exact reverse_sum_factorized_bound n
    (fun t p σ => ∏ i : Fin s, Real.sqrt ((1 + earlierColorCount
      (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t)) p i (σ i) : ℕ) : ℝ))
    (fun t => ((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
      (((s + (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) ^
        ((s : ℝ) / 2)))
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    (fun t p => hCLL t p)

/-- Fibre size `c(u) = |{x : U(x) = u}|` for a map `U : Ω → Γ`. -/
def fibreCard {Ω Γ : Type*} [Fintype Ω] [DecidableEq Γ] (U : Ω → Γ) (u : Γ) : ℕ :=
  (Finset.univ.filter (fun x : Ω => U x = u)).card

/-- Exact second-moment fibre identity: `∑_{x : Ω} c(U(x)) = ∑_{u : Γ} c(u)^2`. -/
theorem sum_fibreCard_eq_sum_sq {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (U : Ω → Γ) :
    ∑ x : Ω, (fibreCard U (U x) : ℝ) = ∑ u : Γ, ((fibreCard U u : ℝ) ^ 2) := by
  have h : ∑ x : Ω, fibreCard U (U x) = ∑ u : Γ, fibreCard U u ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro u _
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Ω => U x = u), fibreCard U (U x) =
        ∑ _x ∈ Finset.univ.filter (fun x : Ω => U x = u), fibreCard U u := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, sq]
    rfl
  exact_mod_cast h

/-- Two-end log-sum recoloring inequality (Theorem 2.1(i), equation (2.3)):
    for any nonnegative probability distribution `p` on the full space `Ω` with union map `U : Ω → Γ`,
    `H(p) + E_p[log c(U)] ≤ log (∑_u c(u)^2)`. -/
theorem log_sum_recoloring_ineq {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    [Nonempty Ω] (U : Ω → Γ) (p : Ω → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : Ω, p x = 1) :
    (-∑ x : Ω, p x * Real.log (p x)) + ∑ x : Ω, p x * Real.log (fibreCard U (U x) : ℝ) ≤
      Real.log (∑ u : Γ, ((fibreCard U u : ℝ) ^ 2)) := by
  let Z : ℝ := ∑ u : Γ, ((fibreCard U u : ℝ) ^ 2)
  have hc_pos : ∀ x : Ω, (0 : ℝ) < (fibreCard U (U x) : ℝ) := fun x => by
    have hmem : x ∈ Finset.univ.filter (fun y : Ω => U y = U x) := by simp
    exact_mod_cast Finset.card_pos.mpr ⟨x, hmem⟩
  have hZ_eq : ∑ x : Ω, (fibreCard U (U x) : ℝ) = Z := sum_fibreCard_eq_sum_sq U
  have hZ_pos : 0 < Z := by
    rw [← hZ_eq]
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    exact Finset.sum_pos (fun x _ => hc_pos x) ⟨x₀, Finset.mem_univ x₀⟩
  have hterm : ∀ x : Ω,
      p x * (-Real.log (p x) + Real.log (fibreCard U (U x) : ℝ) - Real.log Z) ≤
        (fibreCard U (U x) : ℝ) / Z - p x := by
    intro x
    rcases (hp_nonneg x).eq_or_lt with hz | hp_pos
    · rw [← hz, zero_mul, sub_zero]
      exact (div_pos (hc_pos x) hZ_pos).le
    have hratio_pos : 0 < (fibreCard U (U x) : ℝ) / (p x * Z) := by
      exact div_pos (hc_pos x) (mul_pos hp_pos hZ_pos)
    have hlog := Real.log_le_sub_one_of_pos hratio_pos
    have hlog_eq : Real.log ((fibreCard U (U x) : ℝ) / (p x * Z)) =
        -Real.log (p x) + Real.log (fibreCard U (U x) : ℝ) - Real.log Z := by
      rw [Real.log_div (ne_of_gt (hc_pos x)) (ne_of_gt (mul_pos hp_pos hZ_pos)),
        Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hZ_pos)]
      ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
    have hsimp : p x * ((fibreCard U (U x) : ℝ) / (p x * Z) - 1) =
        (fibreCard U (U x) : ℝ) / Z - p x := by
      have hp0 : p x ≠ 0 := ne_of_gt hp_pos
      field_simp [hp0]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
  have hrhs : ∑ x : Ω, ((fibreCard U (U x) : ℝ) / Z - p x) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hZ_eq, div_self (ne_of_gt hZ_pos), hp_sum, sub_self]
  have hlhs : ∑ x : Ω, p x * (-Real.log (p x) + Real.log (fibreCard U (U x) : ℝ) - Real.log Z) =
      (-∑ x : Ω, p x * Real.log (p x)) + ∑ x : Ω, p x * Real.log (fibreCard U (U x) : ℝ) -
        Real.log Z := by
    have h1 : ∀ x : Ω, p x * (-Real.log (p x) + Real.log (fibreCard U (U x) : ℝ) - Real.log Z) =
        -(p x * Real.log (p x)) + p x * Real.log (fibreCard U (U x) : ℝ) - p x * Real.log Z := by
      intro x; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hp_sum, one_mul]
  linarith

end StsExactLinear
