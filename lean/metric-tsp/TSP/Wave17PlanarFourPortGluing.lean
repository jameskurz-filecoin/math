module
public import Mathlib.Tactic

/-!
# Wave 17C: Planar 4-Port Boundary-State Gluing (`CPC(1/3)`) and Exact Digon Chain Polytope

This module formalizes the elementary core of Wave 13C Theorems 1, 2B(1), 2C and Wave 14A
Proposition 4.1:

1. `BoundaryState` and `compatible`: the 9 planar 4-port open binary-tour states
   `{s12, s23, s34, s14, s13, s24, J, P1, P2}` and their compatibility relation
   `K_{3,3} \ {(P1, P1), (P2, P2)}` on the four-port states.
2. `explicit_four_port_coupling` (Wave 13C Theorem 1, both directions `↔`):
   two boundary-state laws agreeing on all 6 two-port states admit a compatible coupling
   if and only if `μ₁ .P1 + μ₂ .P1 ≤ S4 μ₁` and `μ₁ .P2 + μ₂ .P2 ≤ S4 μ₁`, witnessed by the
   explicit 5-line closed-form coupling.
3. `delta7_universal_vertex_replacement` (Wave 14A Proposition 4.1):
   every external boundary-state law couples compatibly with a `Δ_7`-supported internal law
   (`μ_in .P1 = 0 ∧ μ_in .P2 = 0`) preserving all 6 two-port masses and all 4 port marginals.
4. `digon_chain_exact_polytope` (Wave 13C Theorem 2B(1), both directions `↔`):
   on the concrete length-`L` digon chain `D_L` (`L + 1` vertices, `2 L` internal edges),
   a boundary-state law lies in `P_{D_L}^{open}(β)` if and only if
   `μ .P1 = 0 ∧ μ .s14 + μ .s23 + μ .J + (1 - 2 / L) * μ .P2 ≤ 1 - 2 * β`.
5. `digon_chain_universal_stretching` (Wave 13C Theorem 2C) and `digon_chain_strict_nesting`:
   any law with `μ .P1 = 0` and crossing mass `≥ 2/3` belongs to `P_{D_L}^{open}(1/3)` for all
   `L ≥ 1`, while the sequence `P_{D_L}(1/3)` is strictly nested at every `L ≥ 1`.
-/

@[expose] public section

open Finset

namespace TSP.Wave17

/-! ## 1. The 9 Planar 4-Port Boundary States -/

/-- The 9 valid open binary-tour boundary states of a planar 4-port disk with cyclic ports
`(e₁, e₂, e₃, e₄)`: six 2-port states and three non-crossing 4-port states
(`J` = 1 component, `P1 = (12|34)`, `P2 = (14|23)`). -/
inductive BoundaryState : Type
  | s12 | s23 | s34 | s14 | s13 | s24 | J | P1 | P2
  deriving DecidableEq, Repr

instance : Fintype BoundaryState where
  elems := {.s12, .s23, .s34, .s14, .s13, .s24, .J, .P1, .P2}
  complete := fun x => by cases x <;> decide

theorem sum_boundaryState (f : BoundaryState → ℚ) :
    ∑ s : BoundaryState, f s =
      f .s12 + f .s23 + f .s34 + f .s14 + f .s13 + f .s24 + f .J + f .P1 + f .P2 := by
  change ∑ s ∈ ({.s12, .s23, .s34, .s14, .s13, .s24, .J, .P1, .P2} : Finset BoundaryState), f s = _
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

/-- The 6 two-port boundary states. -/
def twoPortStates : Finset BoundaryState :=
  {.s12, .s23, .s34, .s14, .s13, .s24}

/-- The 4 left-to-right crossing two-port states `T_× = {s12, s13, s24, s34}`
(1 port from `{e₁, e₄}` and 1 port from `{e₂, e₃}`). -/
def crossingStates : Finset BoundaryState :=
  {.s12, .s13, .s24, .s34}

/-- Total four-port probability mass `S_4(μ) = μ(J) + μ(P_1) + μ(P_2)`. -/
def S4 (μ : BoundaryState → ℚ) : ℚ :=
  μ .J + μ .P1 + μ .P2

/-- Total crossing two-port probability mass `μ(T_×)`. -/
def crossingMass (μ : BoundaryState → ℚ) : ℚ :=
  μ .s12 + μ .s13 + μ .s24 + μ .s34

/-- A rational probability distribution on the 9 boundary states. -/
def IsProbLaw (μ : BoundaryState → ℚ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1

/-- Whether port `i` (`0 ↦ e₁, 1 ↦ e₂, 2 ↦ e₃, 3 ↦ e₄`) is used in boundary state `s`. -/
def portActive (s : BoundaryState) (i : Fin 4) : Bool :=
  match s, i.val with
  | .s12, 0 | .s12, 1 => true
  | .s23, 1 | .s23, 2 => true
  | .s34, 2 | .s34, 3 => true
  | .s14, 0 | .s14, 3 => true
  | .s13, 0 | .s13, 2 => true
  | .s24, 1 | .s24, 3 => true
  | .J, _ | .P1, _ | .P2, _ => true
  | _, _ => false

/-- Marginal usage probability `m_i(μ) = Pr[e_i ∈ T]` of port `i`. -/
def portMarginal (μ : BoundaryState → ℚ) (i : Fin 4) : ℚ :=
  ∑ s : BoundaryState, if portActive s i then μ s else 0

theorem portMarginal_zero (μ : BoundaryState → ℚ) :
    portMarginal μ 0 = μ .s12 + μ .s14 + μ .s13 + S4 μ := by
  simp only [portMarginal, sum_boundaryState, S4]
  simp [portActive]
  ring

theorem portMarginal_one (μ : BoundaryState → ℚ) :
    portMarginal μ 1 = μ .s12 + μ .s23 + μ .s24 + S4 μ := by
  simp only [portMarginal, sum_boundaryState, S4]
  simp [portActive]
  ring

theorem portMarginal_two (μ : BoundaryState → ℚ) :
    portMarginal μ 2 = μ .s23 + μ .s34 + μ .s13 + S4 μ := by
  simp only [portMarginal, sum_boundaryState, S4]
  simp [portActive]
  ring

theorem portMarginal_three (μ : BoundaryState → ℚ) :
    portMarginal μ 3 = μ .s34 + μ .s14 + μ .s24 + S4 μ := by
  simp only [portMarginal, sum_boundaryState, S4]
  simp [portActive]
  ring

/-- Universal port-marginal identity `∑_{i=0}^3 m_i(μ) = 2 + 2 S_4(μ)`. -/
theorem sum_portMarginal (μ : BoundaryState → ℚ) (hsum : ∑ s, μ s = 1) :
    ∑ i : Fin 4, portMarginal μ i = 2 + 2 * S4 μ := by
  rw [Fin.sum_univ_four, portMarginal_zero, portMarginal_one, portMarginal_two, portMarginal_three]
  rw [sum_boundaryState] at hsum
  unfold S4 at *
  linarith

/-- If every port marginal is at most `1 - β`, then `S_4(μ) ≤ 1 - 2 β`. -/
theorem S4_le_of_portMarginal_le (μ : BoundaryState → ℚ) (β : ℚ)
    (hsum : ∑ s, μ s = 1) (hm : ∀ i : Fin 4, portMarginal μ i ≤ 1 - β) :
    S4 μ ≤ 1 - 2 * β := by
  have htot := sum_portMarginal μ hsum
  have hle : ∑ i : Fin 4, portMarginal μ i ≤ ∑ _i : Fin 4, (1 - β) :=
    Finset.sum_le_sum fun i _ => hm i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith

/-- Two planar 4-port open binary-tour states glue to a single connected global tour iff they
agree on active ports and do not pair `(P_1, P_1)` or `(P_2, P_2)`. -/
def compatible : BoundaryState → BoundaryState → Prop
  | .P1, .P1 => False
  | .P2, .P2 => False
  | .J,  .J  | .J,  .P1 | .J,  .P2 | .P1, .J | .P2, .J
  | .P1, .P2 | .P2, .P1 => True
  | a, b => a = b

instance : DecidableRel compatible := fun a b => by
  cases a <;> cases b <;> unfold compatible <;> infer_instance

/-- A compatible rational coupling between boundary-state laws `μ₁` and `μ₂`. -/
def IsCompatibleCoupling (μ₁ μ₂ : BoundaryState → ℚ)
    (π : BoundaryState → BoundaryState → ℚ) : Prop :=
  (∀ a b, 0 ≤ π a b) ∧
  (∀ a b, ¬ compatible a b → π a b = 0) ∧
  (∀ a, ∑ b, π a b = μ₁ a) ∧
  (∀ b, ∑ a, π a b = μ₂ b)

/-! ## 2. Theorem 1: Exact 2-Inequality Planar 4-Port Gluing (`↔`) -/

/-- Explicit 5-line closed-form coupling on `S_6 ∪ H_4`. -/
def explicitCoupling (μ₁ μ₂ : BoundaryState → ℚ) : BoundaryState → BoundaryState → ℚ
  | .J,  .J  => μ₂ .J - (μ₁ .P1 - min (μ₁ .P1) (μ₂ .P2)) - (μ₁ .P2 - min (μ₁ .P2) (μ₂ .P1))
  | .J,  .P1 => μ₂ .P1 - min (μ₁ .P2) (μ₂ .P1)
  | .J,  .P2 => μ₂ .P2 - min (μ₁ .P1) (μ₂ .P2)
  | .P1, .J  => μ₁ .P1 - min (μ₁ .P1) (μ₂ .P2)
  | .P1, .P2 => min (μ₁ .P1) (μ₂ .P2)
  | .P1, .P1 => 0
  | .P2, .J  => μ₁ .P2 - min (μ₁ .P2) (μ₂ .P1)
  | .P2, .P1 => min (μ₁ .P2) (μ₂ .P1)
  | .P2, .P2 => 0
  | a,   b   => if a = b then μ₁ a else 0

theorem S4_eq_of_match {μ₁ μ₂ : BoundaryState → ℚ}
    (hsum1 : ∑ s, μ₁ s = 1) (hsum2 : ∑ s, μ₂ s = 1)
    (hmatch : ∀ s ∈ twoPortStates, μ₁ s = μ₂ s) :
    S4 μ₁ = S4 μ₂ := by
  have h12 : μ₁ .s12 = μ₂ .s12 := hmatch .s12 (by decide)
  have h23 : μ₁ .s23 = μ₂ .s23 := hmatch .s23 (by decide)
  have h34 : μ₁ .s34 = μ₂ .s34 := hmatch .s34 (by decide)
  have h14 : μ₁ .s14 = μ₂ .s14 := hmatch .s14 (by decide)
  have h13 : μ₁ .s13 = μ₂ .s13 := hmatch .s13 (by decide)
  have h24 : μ₁ .s24 = μ₂ .s24 := hmatch .s24 (by decide)
  rw [sum_boundaryState] at hsum1 hsum2
  unfold S4
  linarith

/-- **Wave 13C Theorem 1 (Exact 2-Inequality 9-State Planar 4-Port Gluing — Both Directions):**
Two boundary-state probability laws `μ₁, μ₂` agreeing on all 6 two-port states admit a compatible
coupling if and only if `μ₁ .P1 + μ₂ .P1 ≤ S4 μ₁` and `μ₁ .P2 + μ₂ .P2 ≤ S4 μ₁`. -/
theorem explicit_four_port_coupling
    (μ₁ μ₂ : BoundaryState → ℚ)
    (h1 : IsProbLaw μ₁) (h2 : IsProbLaw μ₂)
    (hmatch : ∀ s ∈ twoPortStates, μ₁ s = μ₂ s) :
    (∃ π, IsCompatibleCoupling μ₁ μ₂ π) ↔
      (μ₁ .P1 + μ₂ .P1 ≤ S4 μ₁ ∧ μ₁ .P2 + μ₂ .P2 ≤ S4 μ₁) := by
  have hS4 : S4 μ₁ = S4 μ₂ := S4_eq_of_match h1.2 h2.2 hmatch
  constructor
  · rintro ⟨π, hnn, hsupp, hrow, hcol⟩
    have hzero : ∀ a b, ¬ compatible a b → π a b = 0 := hsupp
    constructor
    · have hr := hrow .P1
      rw [sum_boundaryState] at hr
      have hP1 : μ₁ .P1 = π .P1 .J + π .P1 .P2 := by
        rw [← hr,
          hzero .P1 .s12 (by decide), hzero .P1 .s23 (by decide),
          hzero .P1 .s34 (by decide), hzero .P1 .s14 (by decide),
          hzero .P1 .s13 (by decide), hzero .P1 .s24 (by decide),
          hzero .P1 .P1 (by decide)]
        ring
      have hJ : π .P1 .J ≤ μ₂ .J := by
        have hc := hcol .J
        rw [sum_boundaryState] at hc
        have := hnn .s12 .J; have := hnn .s23 .J; have := hnn .s34 .J
        have := hnn .s14 .J; have := hnn .s13 .J; have := hnn .s24 .J
        have := hnn .J .J; have := hnn .P2 .J
        linarith
      have hP2 : π .P1 .P2 ≤ μ₂ .P2 := by
        have hc := hcol .P2
        rw [sum_boundaryState] at hc
        have := hnn .s12 .P2; have := hnn .s23 .P2; have := hnn .s34 .P2
        have := hnn .s14 .P2; have := hnn .s13 .P2; have := hnn .s24 .P2
        have := hnn .J .P2; have := hnn .P2 .P2
        linarith
      unfold S4 at hS4 ⊢
      linarith
    · have hr := hrow .P2
      rw [sum_boundaryState] at hr
      have hP2 : μ₁ .P2 = π .P2 .J + π .P2 .P1 := by
        rw [← hr,
          hzero .P2 .s12 (by decide), hzero .P2 .s23 (by decide),
          hzero .P2 .s34 (by decide), hzero .P2 .s14 (by decide),
          hzero .P2 .s13 (by decide), hzero .P2 .s24 (by decide),
          hzero .P2 .P2 (by decide)]
        ring
      have hJ : π .P2 .J ≤ μ₂ .J := by
        have hc := hcol .J
        rw [sum_boundaryState] at hc
        have := hnn .s12 .J; have := hnn .s23 .J; have := hnn .s34 .J
        have := hnn .s14 .J; have := hnn .s13 .J; have := hnn .s24 .J
        have := hnn .J .J; have := hnn .P1 .J
        linarith
      have hP1 : π .P2 .P1 ≤ μ₂ .P1 := by
        have hc := hcol .P1
        rw [sum_boundaryState] at hc
        have := hnn .s12 .P1; have := hnn .s23 .P1; have := hnn .s34 .P1
        have := hnn .s14 .P1; have := hnn .s13 .P1; have := hnn .s24 .P1
        have := hnn .J .P1; have := hnn .P1 .P1
        linarith
      unfold S4 at hS4 ⊢
      linarith
  · rintro ⟨hP1, hP2⟩
    refine ⟨explicitCoupling μ₁ μ₂, ?_, ?_, ?_, ?_⟩
    · intro a b
      cases a with
      | s12 | s23 | s34 | s14 | s13 | s24 =>
        dsimp [explicitCoupling]
        split_ifs
        · exact h1.1 _
        · exact le_refl 0
      | J =>
        cases b with
        | J =>
          dsimp [explicitCoupling]
          unfold S4 at hS4 hP1 hP2
          rcases le_total (μ₁ .P1) (μ₂ .P2) with hA | hA <;>
            rcases le_total (μ₁ .P2) (μ₂ .P1) with hB | hB
          · rw [min_eq_left hA, min_eq_left hB]; linarith [h2.1 .J]
          · rw [min_eq_left hA, min_eq_right hB]; linarith
          · rw [min_eq_right hA, min_eq_left hB]; linarith
          · rw [min_eq_right hA, min_eq_right hB]; linarith [h1.1 .J]
        | P1 => dsimp [explicitCoupling]; linarith [min_le_right (μ₁ .P2) (μ₂ .P1)]
        | P2 => dsimp [explicitCoupling]; linarith [min_le_right (μ₁ .P1) (μ₂ .P2)]
        | s12 | s23 | s34 | s14 | s13 | s24 => simp [explicitCoupling]
      | P1 =>
        cases b with
        | J  => dsimp [explicitCoupling]; linarith [min_le_left (μ₁ .P1) (μ₂ .P2)]
        | P2 => dsimp [explicitCoupling]; exact le_min (h1.1 .P1) (h2.1 .P2)
        | P1 => exact le_refl 0
        | s12 | s23 | s34 | s14 | s13 | s24 => simp [explicitCoupling]
      | P2 =>
        cases b with
        | J  => dsimp [explicitCoupling]; linarith [min_le_left (μ₁ .P2) (μ₂ .P1)]
        | P1 => dsimp [explicitCoupling]; exact le_min (h1.1 .P2) (h2.1 .P1)
        | P2 => exact le_refl 0
        | s12 | s23 | s34 | s14 | s13 | s24 => simp [explicitCoupling]
    · intro a b hnc
      cases a with
      | s12 | s23 | s34 | s14 | s13 | s24 =>
        dsimp [explicitCoupling]
        split_ifs with h
        · exact False.elim (hnc (by subst h; rfl))
        · rfl
      | J =>
        cases b with
        | J | P1 | P2 => exact False.elim (hnc trivial)
        | s12 | s23 | s34 | s14 | s13 | s24 => simp [explicitCoupling]
      | P1 =>
        cases b with
        | J | P2 => exact False.elim (hnc trivial)
        | P1 => rfl
        | s12 | s23 | s34 | s14 | s13 | s24 => simp [explicitCoupling]
      | P2 =>
        cases b with
        | J | P1 => exact False.elim (hnc trivial)
        | P2 => rfl
        | s12 | s23 | s34 | s14 | s13 | s24 => simp [explicitCoupling]
    · intro a
      rw [sum_boundaryState]
      cases a with
      | J =>
        simp only [explicitCoupling, reduceCtorEq, ↓reduceIte]
        unfold S4 at hS4
        linarith
      | s12 | s23 | s34 | s14 | s13 | s24 | P1 | P2 =>
        simp only [explicitCoupling, reduceCtorEq, ↓reduceIte]
        ring
    · intro b
      rw [sum_boundaryState]
      cases b <;> simp only [explicitCoupling, ↓reduceIte, reduceCtorEq]
      · have := hmatch .s12 (by decide); linarith
      · have := hmatch .s23 (by decide); linarith
      · have := hmatch .s34 (by decide); linarith
      · have := hmatch .s14 (by decide); linarith
      · have := hmatch .s13 (by decide); linarith
      · have := hmatch .s24 (by decide); linarith
      · ring
      · ring
      · ring

/-! ## 3. Theorem 2: `Δ_7` Universal Vertex Replacement (Wave 14A Proposition 4.1) -/

/-- Project any boundary-state law onto `Δ_7 = conv(S_6 ∪ {J})` by collapsing all four-port mass
into `J`. -/
def projectDelta7 (μ : BoundaryState → ℚ) : BoundaryState → ℚ
  | .J  => S4 μ
  | .P1 => 0
  | .P2 => 0
  | s   => μ s

/-- **Wave 14A Proposition 4.1 (`Δ_7` Universal Vertex Replacement):**
For any external boundary-state law `μ_ext`, `projectDelta7 μ_ext` is a valid law supported
strictly on `Δ_7` (`μ_in .P1 = 0 ∧ μ_in .P2 = 0`), matches `μ_ext` on all 6 two-port states,
preserves all 4 port marginals identically, and admits a compatible coupling with `μ_ext`. -/
theorem delta7_universal_vertex_replacement
    (μ_ext : BoundaryState → ℚ) (hext : IsProbLaw μ_ext) :
    ∃ (μ_in : BoundaryState → ℚ) (π : BoundaryState → BoundaryState → ℚ),
      IsProbLaw μ_in ∧
      μ_in .P1 = 0 ∧ μ_in .P2 = 0 ∧
      (∀ s ∈ twoPortStates, μ_in s = μ_ext s) ∧
      (∀ i : Fin 4, portMarginal μ_in i = portMarginal μ_ext i) ∧
      IsCompatibleCoupling μ_ext μ_in π := by
  let μ_in := projectDelta7 μ_ext
  have hin_prob : IsProbLaw μ_in := by
    refine ⟨?_, ?_⟩
    · intro s
      cases s <;> dsimp [μ_in, projectDelta7, S4]
      all_goals try exact hext.1 _
      · linarith [hext.1 .J, hext.1 .P1, hext.1 .P2]
      · exact le_refl 0
      · exact le_refl 0
    · rw [sum_boundaryState]
      have hsum := hext.2
      rw [sum_boundaryState] at hsum
      dsimp [μ_in, projectDelta7, S4]
      linarith
  have hmatch_ext : ∀ s ∈ twoPortStates, μ_ext s = μ_in s := by
    intro s hs
    cases s <;> simp [twoPortStates] at hs <;> rfl
  have hmatch_in : ∀ s ∈ twoPortStates, μ_in s = μ_ext s := fun s hs => (hmatch_ext s hs).symm
  have hS4_in : S4 μ_in = S4 μ_ext := by
    dsimp [μ_in, S4, projectDelta7]; ring
  have hmarg : ∀ i : Fin 4, portMarginal μ_in i = portMarginal μ_ext i := by
    intro i
    fin_cases i
    · change portMarginal μ_in 0 = portMarginal μ_ext 0
      rw [portMarginal_zero, portMarginal_zero, hS4_in]; rfl
    · change portMarginal μ_in 1 = portMarginal μ_ext 1
      rw [portMarginal_one, portMarginal_one, hS4_in]; rfl
    · change portMarginal μ_in 2 = portMarginal μ_ext 2
      rw [portMarginal_two, portMarginal_two, hS4_in]; rfl
    · change portMarginal μ_in 3 = portMarginal μ_ext 3
      rw [portMarginal_three, portMarginal_three, hS4_in]; rfl
  have hcouple : ∃ π, IsCompatibleCoupling μ_ext μ_in π := by
    rw [explicit_four_port_coupling μ_ext μ_in hext hin_prob hmatch_ext]
    dsimp [μ_in, projectDelta7, S4]
    constructor <;> linarith [hext.1 .J, hext.1 .P1, hext.1 .P2]
  obtain ⟨π, hπ⟩ := hcouple
  exact ⟨μ_in, π, hin_prob, rfl, rfl, hmatch_in, hmarg, hπ⟩

/-! ## 4. Theorem 3: Concrete Digon Chain `D_L` and Exact Polytope Characterization -/

/-- The length-`L` digon chain `D_L` has `L + 1` vertices `Fin (L + 1)` (`v_0, ..., v_L`) and
`2 L` internal edges `Fin L × Bool`, where digon `r : Fin L` has two parallel edges `(r, false)`
and `(r, true)` joining `v_r` and `v_{r+1}`. Ports `e₁, e₄` attach at `v_0` and `e₂, e₃` attach
at `v_L`. -/
abbrev DigonEdge (L : ℕ) := Fin L × Bool

/-- Number of edges of `T` used in digon `r` (`0`, `1`, or `2`). -/
def digonCount {L : ℕ} (T : Finset (DigonEdge L)) (r : Fin L) : ℕ :=
  (if (r, false) ∈ T then 1 else 0) + (if (r, true) ∈ T then 1 else 0)

theorem digonCount_le_two {L : ℕ} (T : Finset (DigonEdge L)) (r : Fin L) :
    digonCount T r ≤ 2 := by
  unfold digonCount; split_ifs <;> omega

theorem card_eq_sum_digonCount {L : ℕ} (T : Finset (DigonEdge L)) :
    T.card = ∑ r : Fin L, digonCount T r := by
  have hcard : T.card = ∑ e : DigonEdge L, if e ∈ T then 1 else 0 := by
    simp
  rw [hcard, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  unfold digonCount
  omega

/-- Internal degree of vertex `v : Fin (L + 1)` in `T ⊆ DigonEdge L`. -/
def digonInternalDeg {L : ℕ} (T : Finset (DigonEdge L)) (v : Fin (L + 1)) : ℕ :=
  (if h : 0 < v.val then digonCount T ⟨v.val - 1, by omega⟩ else 0) +
  (if h : v.val < L then digonCount T ⟨v.val, h⟩ else 0)

/-- Number of active external ports incident to vertex `v : Fin (L + 1)` for state `s`
(`e₁, e₄` at `0`; `e₂, e₃` at `L`). -/
def digonPortDeg (L : ℕ) (s : BoundaryState) (v : Fin (L + 1)) : ℕ :=
  (if v.val = 0 then
    (if portActive s 0 then 1 else 0) + (if portActive s 3 then 1 else 0)
   else 0) +
  (if v.val = L then
    (if portActive s 1 then 1 else 0) + (if portActive s 2 then 1 else 0)
   else 0)

/-- One-step adjacency in `D_L` restricted to edge set `T`. -/
def digonAdj {L : ℕ} (T : Finset (DigonEdge L)) (u v : Fin (L + 1)) : Prop :=
  ∃ r : Fin L, 0 < digonCount T r ∧
    ((u.val = r.val ∧ v.val = r.val + 1) ∨ (u.val = r.val + 1 ∧ v.val = r.val))

/-- Reachability in `D_L` restricted to edge set `T`. -/
def digonReach {L : ℕ} (T : Finset (DigonEdge L)) : Fin (L + 1) → Fin (L + 1) → Prop :=
  Relation.ReflTransGen (digonAdj T)

/-- Port attachment vertex in `D_L`: `e₁, e₄ ↦ v_0` and `e₂, e₃ ↦ v_L`. -/
def digonPortVertex (L : ℕ) (i : Fin 4) : Fin (L + 1) :=
  match i.val with
  | 0 | 3 => ⟨0, Nat.zero_lt_succ L⟩
  | _ => ⟨L, Nat.lt_succ_self L⟩

/-- A faithful open binary tour of `D_L` realizing boundary state `s`:
1. Every vertex has total degree (internal + incident active ports) in `{2, 4}`.
2. The connected-component partition matches `s`:
   - For `P1 = (12|34)`: `e₁` and `e₄` must lie in distinct components (impossible in `D_L` since
     both attach at `v_0`).
   - For `P2 = (14|23)`: `v_0` and `v_L` lie in distinct components, and every vertex reaches
     `v_0` or `v_L`.
   - For `J` and every 2-port state: every vertex reaches every other vertex (single spanning
     component containing all active ports). -/
def IsValidDigonTour (L : ℕ) (s : BoundaryState) (T : Finset (DigonEdge L)) : Prop :=
  (∀ v : Fin (L + 1),
    digonInternalDeg T v + digonPortDeg L s v = 2 ∨
    digonInternalDeg T v + digonPortDeg L s v = 4) ∧
  match s with
  | .P1 => ¬ digonReach T (digonPortVertex L 0) (digonPortVertex L 3)
  | .P2 =>
      ¬ digonReach T ⟨0, Nat.zero_lt_succ L⟩ ⟨L, Nat.lt_succ_self L⟩ ∧
      ∀ v : Fin (L + 1),
        digonReach T v ⟨0, Nat.zero_lt_succ L⟩ ∨ digonReach T v ⟨L, Nat.lt_succ_self L⟩
  | _ => ∀ u v : Fin (L + 1), digonReach T u v

/-! ### Graph-theoretic structural lemmas for `IsValidDigonTour` -/

private theorem digonReach_no_cross {L : ℕ} {T : Finset (DigonEdge L)} {r : Fin L}
    (hr : digonCount T r = 0) {u v : Fin (L + 1)} (hreach : digonReach T u v) :
    u.val ≤ r.val ↔ v.val ≤ r.val := by
  induction hreach with
  | refl => rfl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨r', hpos, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · have hne : r'.val ≠ r.val := fun heq => by
        have hrr : r' = r := Fin.ext heq
        rw [hrr, hr] at hpos
        omega
      have hstep_iff : b.val ≤ r.val ↔ c.val ≤ r.val := by constructor <;> intro h <;> omega
      exact ih.trans hstep_iff
    · have hne : r'.val ≠ r.val := fun heq => by
        have hrr : r' = r := Fin.ext heq
        rw [hrr, hr] at hpos
        omega
      have hstep_iff : b.val ≤ r.val ↔ c.val ≤ r.val := by constructor <;> intro h <;> omega
      exact ih.trans hstep_iff

private theorem digonReach_of_all_pos {L : ℕ} {T : Finset (DigonEdge L)}
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ L)
    (hpos : ∀ r : Fin L, a ≤ r.val → r.val < b → 0 < digonCount T r) :
    digonReach T ⟨a, by omega⟩ ⟨b, by omega⟩ := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Relation.ReflTransGen.refl
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact Relation.ReflTransGen.refl
    · have h1 : digonReach T ⟨a, by omega⟩ ⟨b, by omega⟩ :=
        ih (by omega) (by omega) (fun r hr1 hr2 => hpos r hr1 (by omega))
      refine Relation.ReflTransGen.tail h1 ?_
      exact ⟨⟨b, by omega⟩, hpos ⟨b, by omega⟩ (by simp; omega) (by simp), Or.inl ⟨rfl, rfl⟩⟩

private theorem digonReach_symm {L : ℕ} {T : Finset (DigonEdge L)} {u v : Fin (L + 1)}
    (h : digonReach T u v) : digonReach T v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hstep with ⟨r, hp, h1 | h2⟩
    · exact ⟨r, hp, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact ⟨r, hp, Or.inl ⟨h2.2, h2.1⟩⟩

private theorem digon_not_P1 {L : ℕ} {T : Finset (DigonEdge L)}
    (h : IsValidDigonTour L .P1 T) : False :=
  h.2 Relation.ReflTransGen.refl

private theorem digon_parity_adj {L : ℕ} {s : BoundaryState} {T : Finset (DigonEdge L)}
    (hdeg : ∀ v : Fin (L + 1),
      digonInternalDeg T v + digonPortDeg L s v = 2 ∨
      digonInternalDeg T v + digonPortDeg L s v = 4)
    (i : ℕ) (hi : i + 1 < L) :
    digonCount T ⟨i, by omega⟩ % 2 = digonCount T ⟨i + 1, hi⟩ % 2 := by
  have hv := hdeg ⟨i + 1, by omega⟩
  have hport : digonPortDeg L s ⟨i + 1, by omega⟩ = 0 := by
    unfold digonPortDeg; simp [show i + 1 ≠ L by omega]
  have hint : digonInternalDeg T ⟨i + 1, by omega⟩ =
      digonCount T ⟨i, by omega⟩ + digonCount T ⟨i + 1, hi⟩ := by
    unfold digonInternalDeg
    simp [hi]
  rw [hport, hint, add_zero] at hv
  omega

private theorem digon_parity_const {L : ℕ} (hL : 1 ≤ L) {s : BoundaryState}
    {T : Finset (DigonEdge L)}
    (hdeg : ∀ v : Fin (L + 1),
      digonInternalDeg T v + digonPortDeg L s v = 2 ∨
      digonInternalDeg T v + digonPortDeg L s v = 4) :
    ∀ r : Fin L, digonCount T r % 2 = digonCount T ⟨0, by omega⟩ % 2 := by
  intro ⟨r, hr⟩
  induction r with
  | zero => rfl
  | succ i ih =>
    have hstep := digon_parity_adj hdeg i hr
    have hprev := ih (by omega)
    omega

/-- Exact edge-count identity for every valid open tour of `D_L`:
- crossing states `T_×`: `T.card = L`,
- single-component even states `{s14, s23, J}`: `T.card = 2 * L`,
- disconnected state `P2`: `T.card = 2 * (L - 1)`,
- state `P1`: impossible. -/
theorem digon_tour_card {L : ℕ} (hL : 1 ≤ L) {s : BoundaryState} {T : Finset (DigonEdge L)}
    (h : IsValidDigonTour L s T) :
    match s with
    | .s12 | .s13 | .s24 | .s34 => T.card = L
    | .s14 | .s23 | .J => T.card = 2 * L
    | .P2 => T.card = 2 * (L - 1)
    | .P1 => False := by
  have hconst := digon_parity_const hL h.1
  have hv0 := h.1 ⟨0, Nat.zero_lt_succ L⟩
  have hint0 : digonInternalDeg T ⟨0, Nat.zero_lt_succ L⟩ = digonCount T ⟨0, by omega⟩ := by
    unfold digonInternalDeg
    simp [show 0 < L by omega]
  rw [hint0] at hv0
  have hle2 : ∀ r : Fin L, digonCount T r ≤ 2 := digonCount_le_two T
  cases s with
  | P1 => exact digon_not_P1 h
  | s12 | s13 | s24 | s34 =>
    unfold digonPortDeg at hv0
    simp [portActive, show (0 : ℕ) ≠ L by omega] at hv0
    have h0 : digonCount T ⟨0, by omega⟩ = 1 := by have := hle2 ⟨0, by omega⟩; omega
    have hall : ∀ r : Fin L, digonCount T r = 1 := fun r => by
      have := hconst r; have := hle2 r; omega
    rw [card_eq_sum_digonCount]
    simp [hall]
  | s14 | s23 | J =>
    have h0even : digonCount T ⟨0, by omega⟩ % 2 = 0 := by
      unfold digonPortDeg at hv0
      simp [portActive, show (0 : ℕ) ≠ L by omega] at hv0
      omega
    have hall : ∀ r : Fin L, digonCount T r = 2 := by
      intro r
      have heven : digonCount T r % 2 = 0 := by have := hconst r; omega
      have hpos : 0 < digonCount T r := by
        by_contra hz
        have hzero : digonCount T r = 0 := by omega
        have hreach : digonReach T ⟨0, Nat.zero_lt_succ L⟩ ⟨L, Nat.lt_succ_self L⟩ :=
          h.2 ⟨0, Nat.zero_lt_succ L⟩ ⟨L, Nat.lt_succ_self L⟩
        have hcross := (digonReach_no_cross hzero hreach).mp (Nat.zero_le r.val)
        simp at hcross
        omega
      have := hle2 r
      omega
    rw [card_eq_sum_digonCount]
    simp [hall, mul_comm]
  | P2 =>
    have hport0 : digonPortDeg L .P2 ⟨0, Nat.zero_lt_succ L⟩ = 2 := by
      unfold digonPortDeg; simp [portActive, show (0 : ℕ) ≠ L by omega]
    rw [hport0] at hv0
    have h0even : digonCount T ⟨0, by omega⟩ % 2 = 0 := by omega
    have heven : ∀ r : Fin L, digonCount T r = 0 ∨ digonCount T r = 2 := fun r => by
      have := hconst r; have := hle2 r; omega
    -- At least one digon has count 0 (since v_0 cannot reach v_L)
    have hex : ∃ r₀ : Fin L, digonCount T r₀ = 0 := by
      by_contra hno
      push Not at hno
      have hpos : ∀ r : Fin L, 0 < digonCount T r := fun r => by
        rcases heven r with h0 | h2
        · exact absurd h0 (hno r)
        · omega
      exact h.2.1 (digonReach_of_all_pos (Nat.zero_le L) (le_refl L) (fun r _ _ => hpos r))
    obtain ⟨r₀, hr₀⟩ := hex
    -- At most one digon has count 0 (otherwise intermediate vertices cannot reach v_0 or v_L)
    have huniq : ∀ r : Fin L, r ≠ r₀ → digonCount T r = 2 := by
      intro r hne
      rcases heven r with h0 | h2
      · exfalso
        have hval : r.val ≠ r₀.val := fun heq => hne (Fin.ext heq)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · let mid : Fin (L + 1) := ⟨r.val + 1, by omega⟩
          rcases h.2.2 mid with hleft | hright
          · have hc := (digonReach_no_cross h0 hleft).mpr (Nat.zero_le r.val)
            dsimp [mid] at hc; omega
          · have hc := (digonReach_no_cross hr₀ hright).mp (by dsimp [mid]; omega)
            simp at hc; omega
        · let mid : Fin (L + 1) := ⟨r₀.val + 1, by omega⟩
          rcases h.2.2 mid with hleft | hright
          · have hc := (digonReach_no_cross hr₀ hleft).mpr (Nat.zero_le r₀.val)
            dsimp [mid] at hc; omega
          · have hc := (digonReach_no_cross h0 hright).mp (by dsimp [mid]; omega)
            simp at hc; omega
      · exact h2
    rw [card_eq_sum_digonCount]
    have hsplit : ∑ r : Fin L, digonCount T r =
        digonCount T r₀ + ∑ r ∈ Finset.univ.erase r₀, digonCount T r := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    rw [hsplit, hr₀, zero_add]
    have hsum2 : ∑ r ∈ Finset.univ.erase r₀, digonCount T r =
        ∑ _r ∈ Finset.univ.erase r₀, 2 :=
      Finset.sum_congr rfl fun r hr => huniq r (Finset.ne_of_mem_erase hr)
    rw [hsum2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-! ### Exact Digon Chain Polytope Definition and Equivalence -/

/-- Total weight of all tours in `dist` having boundary state `s`. -/
def digonStateMass {L : ℕ} (dist : List (BoundaryState × Finset (DigonEdge L) × ℚ))
    (s : BoundaryState) : ℚ :=
  ((dist.filter fun t => t.1 == s).map fun t => t.2.2).sum

/-- Total weight of all tours in `dist` containing internal edge `e`. -/
def digonEdgeLoad {L : ℕ} (dist : List (BoundaryState × Finset (DigonEdge L) × ℚ))
    (e : DigonEdge L) : ℚ :=
  ((dist.filter fun t => decide (e ∈ t.2.1)).map fun t => t.2.2).sum

/-- Membership of a boundary-state law `μ` in the open digon-chain polytope `P_{D_L}^{open}(β)`:
there exists a finite nonnegative distribution on valid open tours of `D_L` realizing marginal
`μ s` for every `s` and internal edge load `≤ 1 - β` for every edge `e : DigonEdge L`. -/
def InDigonChainPolytope (L : ℕ) (β : ℚ) (μ : BoundaryState → ℚ) : Prop :=
  ∃ dist : List (BoundaryState × Finset (DigonEdge L) × ℚ),
    (∀ t ∈ dist, 0 ≤ t.2.2 ∧ IsValidDigonTour L t.1 t.2.1) ∧
    (∀ s : BoundaryState, digonStateMass dist s = μ s) ∧
    (∀ e : DigonEdge L, digonEdgeLoad dist e ≤ 1 - β)

private theorem sum_digonEdgeLoad_eq {L : ℕ}
    (dist : List (BoundaryState × Finset (DigonEdge L) × ℚ)) :
    ∑ e : DigonEdge L, digonEdgeLoad dist e =
      (dist.map fun t => (t.2.1.card : ℚ) * t.2.2).sum := by
  induction dist with
  | nil => simp [digonEdgeLoad]
  | cons hd tl ih =>
    simp only [digonEdgeLoad, List.filter_cons, List.map_cons, List.sum_cons]
    have hstep : ∀ e : DigonEdge L,
        ((List.map (fun t => t.2.2)
            (if decide (e ∈ hd.2.1) = true then hd :: tl.filter (fun t => decide (e ∈ t.2.1))
             else tl.filter (fun t => decide (e ∈ t.2.1)))).sum) =
          (if e ∈ hd.2.1 then hd.2.2 else 0) + digonEdgeLoad tl e := by
      intro e
      by_cases he : e ∈ hd.2.1 <;> simp [he, digonEdgeLoad]
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private theorem digon_list_weighted_card_eq {L : ℕ} (hL : 1 ≤ L)
    (dist : List (BoundaryState × Finset (DigonEdge L) × ℚ))
    (hvalid : ∀ t ∈ dist, IsValidDigonTour L t.1 t.2.1) :
    (dist.map fun t => (t.2.1.card : ℚ) * t.2.2).sum =
      (L : ℚ) * (digonStateMass dist .s12 + digonStateMass dist .s13 +
                 digonStateMass dist .s24 + digonStateMass dist .s34) +
      (2 * L : ℚ) * (digonStateMass dist .s14 + digonStateMass dist .s23 +
                     digonStateMass dist .J) +
      (2 * ((L : ℚ) - 1)) * digonStateMass dist .P2 := by
  induction dist with
  | nil => simp [digonStateMass]
  | cons hd tl ih =>
    have hhd := digon_tour_card hL (hvalid hd (by simp))
    have htl := ih (fun t ht => hvalid t (List.mem_cons_of_mem _ ht))
    rcases hd with ⟨s, T, w⟩
    simp only [List.map_cons, List.sum_cons]
    have hmass : ∀ s' : BoundaryState,
        digonStateMass ((s, T, w) :: tl) s' =
          (if s = s' then w else 0) + digonStateMass tl s' := by
      intro s'
      unfold digonStateMass
      by_cases hss : s = s' <;> simp [hss]
    simp_rw [hmass]
    rw [htl]
    have hLcast : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by
      rw [Nat.cast_sub hL, Nat.cast_one]
    cases s with
    | P1 => exact False.elim hhd
    | s12 | s13 | s24 | s34 =>
      dsimp at hhd; rw [hhd]; simp only [ite_true, ite_false, reduceCtorEq]; ring
    | s14 | s23 | J =>
      dsimp at hhd; rw [hhd, Nat.cast_mul, Nat.cast_ofNat]
      simp only [ite_true, ite_false, reduceCtorEq]; ring
    | P2 =>
      dsimp at hhd; rw [hhd, Nat.cast_mul, Nat.cast_ofNat, hLcast]
      simp only [ite_true, ite_false, reduceCtorEq]; ring

private theorem digonStateMass_P1_zero {L : ℕ}
    (dist : List (BoundaryState × Finset (DigonEdge L) × ℚ))
    (hvalid : ∀ t ∈ dist, IsValidDigonTour L t.1 t.2.1) :
    digonStateMass dist .P1 = 0 := by
  induction dist with
  | nil => simp [digonStateMass]
  | cons hd tl ih =>
    have htl := ih (fun t ht => hvalid t (List.mem_cons_of_mem _ ht))
    unfold digonStateMass at htl ⊢
    by_cases hP1 : hd.1 = .P1
    · exfalso
      have := hvalid hd (by simp)
      rw [hP1] at this
      exact digon_not_P1 this
    · simp [hP1, htl]

/-! ### Explicit constructive tour witnesses for `D_L` -/

private def digonCrossingTour (L : ℕ) (b : Bool) : Finset (DigonEdge L) :=
  Finset.univ.filter fun e => e.2 = b

private def digonFullTour (L : ℕ) : Finset (DigonEdge L) :=
  Finset.univ

private def digonOmitTour (L : ℕ) (r₀ : Fin L) : Finset (DigonEdge L) :=
  Finset.univ.filter fun e => e.1 ≠ r₀

private theorem digonCount_crossing (L : ℕ) (b : Bool) (r : Fin L) :
    digonCount (digonCrossingTour L b) r = 1 := by
  unfold digonCount digonCrossingTour
  cases b <;> simp

private theorem digonCount_full (L : ℕ) (r : Fin L) :
    digonCount (digonFullTour L) r = 2 := by
  unfold digonCount digonFullTour; simp

private theorem digonCount_omit (L : ℕ) (r₀ r : Fin L) :
    digonCount (digonOmitTour L r₀) r = if r = r₀ then 0 else 2 := by
  unfold digonCount digonOmitTour
  by_cases h : r = r₀ <;> simp [h]

private theorem valid_crossing_tour {L : ℕ} (hL : 1 ≤ L) (b : Bool)
    {s : BoundaryState} (hs : s ∈ crossingStates) :
    IsValidDigonTour L s (digonCrossingTour L b) := by
  have hreach : ∀ u v : Fin (L + 1), digonReach (digonCrossingTour L b) u v := by
    intro u v
    rcases le_total u.val v.val with huv | hvu
    · exact digonReach_of_all_pos huv (by omega)
        (fun r _ _ => by rw [digonCount_crossing]; omega)
    · exact digonReach_symm (digonReach_of_all_pos hvu (by omega)
        (fun r _ _ => by rw [digonCount_crossing]; omega))
  have hdeg : ∀ v : Fin (L + 1),
      digonInternalDeg (digonCrossingTour L b) v + digonPortDeg L s v = 2 ∨
      digonInternalDeg (digonCrossingTour L b) v + digonPortDeg L s v = 4 := by
    intro v
    left
    unfold digonInternalDeg digonPortDeg
    simp only [digonCount_crossing]
    have hLne : (0 : ℕ) ≠ L := by omega
    cases s <;> simp [crossingStates] at hs
    all_goals
      by_cases hv0 : v.val = 0
      · simp [portActive, hv0, show 0 < L by omega, hLne]
      · by_cases hvL : v.val = L
        · simp [portActive, hvL, show 0 < L by omega, hLne.symm]
        · have h1 : 0 < v.val := by omega
          have h2 : v.val < L := by omega
          simp [hv0, hvL, h1, h2]
  cases s <;> simp [crossingStates] at hs <;> exact ⟨hdeg, hreach⟩

private theorem valid_full_tour {L : ℕ} (hL : 1 ≤ L)
    {s : BoundaryState} (hs : s = .s14 ∨ s = .s23 ∨ s = .J) :
    IsValidDigonTour L s (digonFullTour L) := by
  have hreach : ∀ u v : Fin (L + 1), digonReach (digonFullTour L) u v := by
    intro u v
    rcases le_total u.val v.val with huv | hvu
    · exact digonReach_of_all_pos huv (by omega)
        (fun r _ _ => by rw [digonCount_full]; omega)
    · exact digonReach_symm (digonReach_of_all_pos hvu (by omega)
        (fun r _ _ => by rw [digonCount_full]; omega))
  have hdeg : ∀ v : Fin (L + 1),
      digonInternalDeg (digonFullTour L) v + digonPortDeg L s v = 2 ∨
      digonInternalDeg (digonFullTour L) v + digonPortDeg L s v = 4 := by
    intro v
    unfold digonInternalDeg digonPortDeg
    simp only [digonCount_full]
    have hLne : (0 : ℕ) ≠ L := by omega
    rcases hs with rfl | rfl | rfl
    all_goals
      by_cases hv0 : v.val = 0
      · simp [portActive, hv0, show 0 < L by omega, hLne]
      · by_cases hvL : v.val = L
        · simp [portActive, hvL, show 0 < L by omega, hLne.symm]
        · have h1 : 0 < v.val := by omega
          have h2 : v.val < L := by omega
          simp [hv0, hvL, h1, h2]
  rcases hs with rfl | rfl | rfl <;> exact ⟨hdeg, hreach⟩

private theorem valid_omit_tour {L : ℕ} (hL : 1 ≤ L) (r₀ : Fin L) :
    IsValidDigonTour L .P2 (digonOmitTour L r₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    unfold digonInternalDeg digonPortDeg
    simp only [digonCount_omit]
    have hLne : (0 : ℕ) ≠ L := by omega
    by_cases hv0 : v.val = 0
    · simp only [hv0, lt_irrefl, ↓reduceDIte, show 0 < L by omega, ↓reduceIte, hLne,
        portActive, zero_add, add_zero]
      split_ifs <;> omega
    · by_cases hvL : v.val = L
      · simp only [hvL, show 0 < L by omega, ↓reduceDIte, lt_irrefl, hLne.symm, ↓reduceIte,
          portActive, add_zero, zero_add]
        split_ifs <;> omega
      · have h1 : 0 < v.val := by omega
        have h2 : v.val < L := by omega
        simp only [hv0, hvL, h1, h2, ↓reduceDIte, ↓reduceIte, add_zero]
        by_cases ha : (⟨v.val - 1, by omega⟩ : Fin L) = r₀
        · have hb : (⟨v.val, h2⟩ : Fin L) ≠ r₀ := fun heq => by
            have := congrArg Fin.val (ha.trans heq.symm); simp at this; omega
          simp [ha, hb]
        · by_cases hb : (⟨v.val, h2⟩ : Fin L) = r₀ <;> simp [ha, hb]
  · intro hreach
    have h0 : digonCount (digonOmitTour L r₀) r₀ = 0 := by simp [digonCount_omit]
    have hc := (digonReach_no_cross h0 hreach).mp (Nat.zero_le r₀.val)
    simp at hc
    omega
  · intro v
    by_cases hv : v.val ≤ r₀.val
    · left
      exact digonReach_symm (digonReach_of_all_pos (Nat.zero_le v.val) (by omega)
        (fun r _ hr => by
          rw [digonCount_omit]
          have hne : r ≠ r₀ := fun heq => by subst heq; omega
          simp [hne]))
    · right
      exact digonReach_of_all_pos (by omega) (le_refl L)
        (fun r hr _ => by
          rw [digonCount_omit]
          have hne : r ≠ r₀ := fun heq => by subst heq; omega
          simp [hne])

private def digonWitnessDist (L : ℕ) (μ : BoundaryState → ℚ) :
    List (BoundaryState × Finset (DigonEdge L) × ℚ) :=
  [ (.s12, digonCrossingTour L false, μ .s12 / 2),
    (.s12, digonCrossingTour L true,  μ .s12 / 2),
    (.s13, digonCrossingTour L false, μ .s13 / 2),
    (.s13, digonCrossingTour L true,  μ .s13 / 2),
    (.s24, digonCrossingTour L false, μ .s24 / 2),
    (.s24, digonCrossingTour L true,  μ .s24 / 2),
    (.s34, digonCrossingTour L false, μ .s34 / 2),
    (.s34, digonCrossingTour L true,  μ .s34 / 2),
    (.s14, digonFullTour L, μ .s14),
    (.s23, digonFullTour L, μ .s23),
    (.J,   digonFullTour L, μ .J) ] ++
  (List.finRange L).map fun r₀ => (.P2, digonOmitTour L r₀, μ .P2 / (L : ℚ))

private theorem digonStateMass_append {L : ℕ}
    (l₁ l₂ : List (BoundaryState × Finset (DigonEdge L) × ℚ)) (s : BoundaryState) :
    digonStateMass (l₁ ++ l₂) s = digonStateMass l₁ s + digonStateMass l₂ s := by
  simp [digonStateMass, List.filter_append, List.map_append, List.sum_append]

private theorem digonEdgeLoad_append {L : ℕ}
    (l₁ l₂ : List (BoundaryState × Finset (DigonEdge L) × ℚ)) (e : DigonEdge L) :
    digonEdgeLoad (l₁ ++ l₂) e = digonEdgeLoad l₁ e + digonEdgeLoad l₂ e := by
  simp [digonEdgeLoad, List.filter_append, List.map_append, List.sum_append]

private theorem sum_map_const_rat {α : Type} (l : List α) (c : ℚ) :
    (l.map fun _ => c).sum = (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons _ tl ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- **Wave 13C Theorem 2B(1) (Exact Digon Chain Polytope — Both Directions `↔`):**
For every `L ≥ 1`, every `β : ℚ`, and every boundary-state probability law `μ`,
`μ ∈ P_{D_L}^{open}(β)` if and only if
`μ .P1 = 0 ∧ μ .s14 + μ .s23 + μ .J + (1 - 2 / L) * μ .P2 ≤ 1 - 2 * β`. -/
theorem digon_chain_exact_polytope (L : ℕ) (hL : 1 ≤ L) (β : ℚ)
    (μ : BoundaryState → ℚ) (hμ : IsProbLaw μ) :
    InDigonChainPolytope L β μ ↔
      μ .P1 = 0 ∧
        μ .s14 + μ .s23 + μ .J + (1 - 2 / (L : ℚ)) * μ .P2 ≤ 1 - 2 * β := by
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (show 0 < L by omega)
  have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLpos
  constructor
  · rintro ⟨dist, hvalid, hmass, hload⟩
    have hP1 : μ .P1 = 0 := by
      rw [← hmass .P1]
      exact digonStateMass_P1_zero dist (fun t ht => (hvalid t ht).2)
    refine ⟨hP1, ?_⟩
    have hsum_le : ∑ e : DigonEdge L, digonEdgeLoad dist e ≤
        ∑ _e : DigonEdge L, (1 - β) :=
      Finset.sum_le_sum fun e _ => hload e
    have hcard_edges : (Fintype.card (DigonEdge L) : ℚ) = 2 * (L : ℚ) := by
      simp [DigonEdge]; ring
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_edges] at hsum_le
    rw [sum_digonEdgeLoad_eq,
      digon_list_weighted_card_eq hL dist (fun t ht => (hvalid t ht).2)] at hsum_le
    simp_rw [hmass] at hsum_le
    have htot := hμ.2
    rw [sum_boundaryState] at htot
    have hcross : μ .s12 + μ .s13 + μ .s24 + μ .s34 =
        1 - (μ .s14 + μ .s23 + μ .J + μ .P2) := by
      linarith
    rw [hcross] at hsum_le
    have hmul : (L : ℚ) * (μ .s14 + μ .s23 + μ .J + (1 - 2 / (L : ℚ)) * μ .P2) ≤
        (L : ℚ) * (1 - 2 * β) := by
      have hrewrite : (L : ℚ) * (μ .s14 + μ .s23 + μ .J + (1 - 2 / (L : ℚ)) * μ .P2) =
          (L : ℚ) * (μ .s14 + μ .s23 + μ .J) + ((L : ℚ) - 2) * μ .P2 := by
        field_simp [hLne]
      rw [hrewrite]
      linarith
    exact le_of_mul_le_mul_left hmul hLpos
  · rintro ⟨hP1, hineq⟩
    refine ⟨digonWitnessDist L μ, ?_, ?_, ?_⟩
    · intro t ht
      unfold digonWitnessDist at ht
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, List.mem_map,
        List.mem_finRange, true_and, or_false] at ht
      rcases ht with hhead | ⟨r₀, rfl⟩
      · rcases hhead with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by linarith [hμ.1 .s12], valid_crossing_tour hL false (s := .s12) (by decide)⟩
        · exact ⟨by linarith [hμ.1 .s12], valid_crossing_tour hL true (s := .s12) (by decide)⟩
        · exact ⟨by linarith [hμ.1 .s13], valid_crossing_tour hL false (s := .s13) (by decide)⟩
        · exact ⟨by linarith [hμ.1 .s13], valid_crossing_tour hL true (s := .s13) (by decide)⟩
        · exact ⟨by linarith [hμ.1 .s24], valid_crossing_tour hL false (s := .s24) (by decide)⟩
        · exact ⟨by linarith [hμ.1 .s24], valid_crossing_tour hL true (s := .s24) (by decide)⟩
        · exact ⟨by linarith [hμ.1 .s34], valid_crossing_tour hL false (s := .s34) (by decide)⟩
        · exact ⟨by linarith [hμ.1 .s34], valid_crossing_tour hL true (s := .s34) (by decide)⟩
        · exact ⟨hμ.1 .s14, valid_full_tour hL (Or.inl rfl)⟩
        · exact ⟨hμ.1 .s23, valid_full_tour hL (Or.inr (Or.inl rfl))⟩
        · exact ⟨hμ.1 .J,   valid_full_tour hL (Or.inr (Or.inr rfl))⟩
      · exact ⟨div_nonneg (hμ.1 .P2) (le_of_lt hLpos), valid_omit_tour hL r₀⟩
    · intro s
      unfold digonWitnessDist
      rw [digonStateMass_append]
      have htail_ne : ∀ s' : BoundaryState, s' ≠ .P2 →
          digonStateMass
            ((List.finRange L).map fun r₀ => (.P2, digonOmitTour L r₀, μ .P2 / (L : ℚ))) s' =
          0 := by
        intro s' hs'
        unfold digonStateMass
        rw [List.filter_map]
        have hbeq : (BoundaryState.P2 == s') = false := beq_false_of_ne hs'.symm
        simp [Function.comp_def, hbeq]
      cases s with
      | P2 =>
        have htail :
            digonStateMass
              ((List.finRange L).map fun r₀ => (.P2, digonOmitTour L r₀, μ .P2 / (L : ℚ))) .P2 =
            μ .P2 := by
          unfold digonStateMass
          rw [List.filter_map]
          simp only [Function.comp_def, beq_self_eq_true, List.filter_true, List.map_map]
          change ((List.finRange L).map fun _ => μ .P2 / (L : ℚ)).sum = μ .P2
          rw [sum_map_const_rat, List.length_finRange]
          field_simp [hLne]
        rw [htail]
        simp [digonStateMass]
      | P1 =>
        rw [htail_ne .P1 (by decide), hP1]
        simp [digonStateMass]
      | s12 | s13 | s24 | s34 | s14 | s23 | J =>
        rw [htail_ne _ (by decide)]
        simp [digonStateMass]
    · intro ⟨r, b⟩
      unfold digonWitnessDist
      rw [digonEdgeLoad_append]
      have hhead :
          digonEdgeLoad
            [ (.s12, digonCrossingTour L false, μ .s12 / 2),
              (.s12, digonCrossingTour L true,  μ .s12 / 2),
              (.s13, digonCrossingTour L false, μ .s13 / 2),
              (.s13, digonCrossingTour L true,  μ .s13 / 2),
              (.s24, digonCrossingTour L false, μ .s24 / 2),
              (.s24, digonCrossingTour L true,  μ .s24 / 2),
              (.s34, digonCrossingTour L false, μ .s34 / 2),
              (.s34, digonCrossingTour L true,  μ .s34 / 2),
              (.s14, digonFullTour L, μ .s14),
              (.s23, digonFullTour L, μ .s23),
              (.J,   digonFullTour L, μ .J) ] (r, b) =
          (μ .s12 + μ .s13 + μ .s24 + μ .s34) / 2 + μ .s14 + μ .s23 + μ .J := by
        cases b <;> simp [digonEdgeLoad, digonCrossingTour, digonFullTour] <;> ring
      have htail :
          digonEdgeLoad
            ((List.finRange L).map fun r₀ => (.P2, digonOmitTour L r₀, μ .P2 / (L : ℚ))) (r, b) =
          (1 - 1 / (L : ℚ)) * μ .P2 := by
        unfold digonEdgeLoad
        rw [List.filter_map]
        have hpred : (fun r₀ : Fin L => decide ((r, b) ∈ digonOmitTour L r₀)) =
            (fun r₀ : Fin L => decide (r ≠ r₀)) := by
          funext r₀; simp [digonOmitTour]
        simp only [Function.comp_def, hpred, List.map_map]
        change (((List.finRange L).filter fun r₀ => decide (r ≠ r₀)).map
          fun _ => μ .P2 / (L : ℚ)).sum = (1 - 1 / (L : ℚ)) * μ .P2
        rw [sum_map_const_rat]
        have hlen : ((List.finRange L).filter fun r₀ => decide (r ≠ r₀)).length = L - 1 := by
          have hnodup : (List.finRange L).Nodup := List.nodup_finRange L
          have hfin : (((List.finRange L).filter fun r₀ => decide (r ≠ r₀)).toFinset) =
              Finset.univ.erase r := by
            ext x; simp [ne_comm]
          rw [← List.toFinset_card_of_nodup (hnodup.filter _), hfin,
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        rw [hlen, Nat.cast_sub hL, Nat.cast_one]
        field_simp [hLne]
      rw [hhead, htail]
      have htot := hμ.2
      rw [sum_boundaryState] at htot
      have hcross : μ .s12 + μ .s13 + μ .s24 + μ .s34 =
          1 - (μ .s14 + μ .s23 + μ .J + μ .P2) := by
        linarith
      rw [hcross]
      have halg :
          (1 - (μ .s14 + μ .s23 + μ .J + μ .P2)) / 2 + μ .s14 + μ .s23 + μ .J +
            (1 - 1 / (L : ℚ)) * μ .P2 =
          (1 + (μ .s14 + μ .s23 + μ .J + (1 - 2 / (L : ℚ)) * μ .P2)) / 2 := by
        ring
      rw [halg]
      linarith

/-- **Wave 13C Theorem 2C (Universal `2/3`-Crossing Chain-Stretching Corollary):**
Any boundary-state law with `μ .P1 = 0` and crossing mass `μ(T_×) ≥ 2 β` (in particular `≥ 2/3`
at `β = 1/3`) belongs to `P_{D_L}^{open}(β)` for **every** chain length `L ≥ 1`. -/
theorem digon_chain_universal_stretching (β : ℚ) (μ : BoundaryState → ℚ)
    (hμ : IsProbLaw μ) (hP1 : μ .P1 = 0) (hcross : 2 * β ≤ crossingMass μ) :
    ∀ L : ℕ, 1 ≤ L → InDigonChainPolytope L β μ := by
  intro L hL
  rw [digon_chain_exact_polytope L hL β μ hμ]
  refine ⟨hP1, ?_⟩
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (show 0 < L by omega)
  have hdiv : 0 ≤ (2 / (L : ℚ)) * μ .P2 :=
    mul_nonneg (div_nonneg (by norm_num) (le_of_lt hLpos)) (hμ.1 .P2)
  have htot := hμ.2
  rw [sum_boundaryState] at htot
  unfold crossingMass at hcross
  linarith

/-- Explicit boundary-state law witnessing strict nesting `P_{D_L}(1/3) ⊋ P_{D_{L+1}}(1/3)`. -/
def nestingWitness (L : ℕ) : BoundaryState → ℚ
  | .P2  => 1 / 3
  | .s12 => 1 / 3 - 1 / (3 * (L : ℚ))
  | .s34 => 1 / 3 - 1 / (3 * (L : ℚ))
  | .s14 => 1 / (3 * (L : ℚ))
  | .s23 => 1 / (3 * (L : ℚ))
  | _    => 0

/-- **Strict Local Nesting of Digon Chains (Wave 13C §3.4):**
For every `L ≥ 1`, `nestingWitness L` is a valid law with all four port marginals equal to `2/3`
that lies in `P_{D_L}^{open}(1/3)` yet fails `P_{D_{L+1}}^{open}(1/3)`. -/
theorem digon_chain_strict_nesting (L : ℕ) (hL : 1 ≤ L) :
    IsProbLaw (nestingWitness L) ∧
    (∀ i : Fin 4, portMarginal (nestingWitness L) i = 2 / 3) ∧
    InDigonChainPolytope L (1 / 3) (nestingWitness L) ∧
    ¬ InDigonChainPolytope (L + 1) (1 / 3) (nestingWitness L) := by
  have hL1 : (1 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hLpos : (0 : ℚ) < (L : ℚ) := by linarith
  have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLpos
  have hL1pos : (0 : ℚ) < (L : ℚ) + 1 := by linarith
  have hL1ne : (L : ℚ) + 1 ≠ 0 := ne_of_gt hL1pos
  have hprob : IsProbLaw (nestingWitness L) := by
    have hle : 1 / (3 * (L : ℚ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    refine ⟨?_, ?_⟩
    · intro s
      cases s <;> dsimp [nestingWitness]
      · linarith
      · exact div_nonneg (by norm_num) (by linarith)
      · linarith
      · exact div_nonneg (by norm_num) (by linarith)
      · exact le_refl 0
      · exact le_refl 0
      · exact le_refl 0
      · exact le_refl 0
      · norm_num
    · rw [sum_boundaryState]; dsimp [nestingWitness]; ring
  have hmarg : ∀ i : Fin 4, portMarginal (nestingWitness L) i = 2 / 3 := by
    intro i
    fin_cases i
    · change portMarginal (nestingWitness L) 0 = 2 / 3
      rw [portMarginal_zero]; dsimp [nestingWitness, S4]; ring
    · change portMarginal (nestingWitness L) 1 = 2 / 3
      rw [portMarginal_one]; dsimp [nestingWitness, S4]; ring
    · change portMarginal (nestingWitness L) 2 = 2 / 3
      rw [portMarginal_two]; dsimp [nestingWitness, S4]; ring
    · change portMarginal (nestingWitness L) 3 = 2 / 3
      rw [portMarginal_three]; dsimp [nestingWitness, S4]; ring
  have hin : InDigonChainPolytope L (1 / 3) (nestingWitness L) := by
    rw [digon_chain_exact_polytope L hL (1 / 3) (nestingWitness L) hprob]
    refine ⟨rfl, ?_⟩
    dsimp [nestingWitness]
    have heq : 1 / (3 * (L : ℚ)) + 1 / (3 * (L : ℚ)) + 0 + (1 - 2 / (L : ℚ)) * (1 / 3) =
        1 / 3 := by
      field_simp [hLne]; ring
    linarith
  have hout : ¬ InDigonChainPolytope (L + 1) (1 / 3) (nestingWitness L) := by
    rw [digon_chain_exact_polytope (L + 1) (by omega) (1 / 3) (nestingWitness L) hprob]
    rintro ⟨_, hle⟩
    dsimp [nestingWitness] at hle
    rw [Nat.cast_add, Nat.cast_one] at hle
    have hdiff :
        1 / (3 * (L : ℚ)) + 1 / (3 * (L : ℚ)) + 0 + (1 - 2 / ((L : ℚ) + 1)) * (1 / 3) -
          (1 - 2 * (1 / 3)) =
        2 / (3 * (L : ℚ) * ((L : ℚ) + 1)) := by
      field_simp [hLne, hL1ne]; ring
    have hpos : (0 : ℚ) < 2 / (3 * (L : ℚ) * ((L : ℚ) + 1)) :=
      div_pos (by norm_num) (by positivity)
    linarith
  exact ⟨hprob, hmarg, hin, hout⟩

end TSP.Wave17
