module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Block-Reduction Simplicity Algebra (`RandomRegular.BlockSimplicity`)

Formalizes the exact algebraic core of Lemma 2.1(a) of Paper 11 (*Crude transfer from P to G_{n,d}*):
for any finite block `O` of a `d`-regular vertex set with cut half-edge counts `C_w ≤ d` (`w ∈ O`),
induced degrees `g_w = d - C_w`, `k' = ∑_{w ∈ O} C_w`, `M₁ = |O| d - k' > 0`,
`M₂ = ∑_{w ∈ O} g_w (g_w - 1)`, and `X = (d k' - ∑_{w ∈ O} C_w^2) / M₁`:

1. **Exact Moment Identity:** `M₂ / M₁ = d - 1 - X`.
2. **Exact Range Bound:** `0 ≤ X ≤ d k' / M₁`.
3. **McKay–Wormald Leading Quadratic Identity:**
   with `λ = (d - 1) / 2` and `λ_O = M₂ / (2 M₁)`,
   `(λ - λ_O)(1 + λ + λ_O) = (d / 2) X - X^2 / 4`.
-/

@[expose] public section

namespace RandomRegular

open Finset

section BlockSimplicity

variable {V : Type*}

/-- **Lemma 2.1(a) Exact Block-Reduction Algebraic Core:**
Exact factorial-moment identity `M₂ / M₁ = d - 1 - X`, exact range `0 ≤ X ≤ d k' / M₁`,
and exact McKay–Wormald quadratic difference `(λ - λ_O)(1 + λ + λ_O) = (d / 2) X - X^2 / 4`. -/
theorem block_simplicity_algebra (O : Finset V) (d : ℕ) (C : V → ℕ)
    (hC : ∀ w ∈ O, C w ≤ d)
    (hM1 : 0 < (O.card : ℝ) * (d : ℝ) - ∑ w ∈ O, (C w : ℝ)) :
    let k' : ℝ := ∑ w ∈ O, (C w : ℝ)
    let M1 : ℝ := (O.card : ℝ) * (d : ℝ) - k'
    let M2 : ℝ := ∑ w ∈ O, (((d - C w : ℕ) : ℝ) * (((d - C w : ℕ) : ℝ) - 1))
    let X : ℝ := ((d : ℝ) * k' - ∑ w ∈ O, (C w : ℝ) ^ 2) / M1
    let lam : ℝ := ((d : ℝ) - 1) / 2
    let lamO : ℝ := M2 / (2 * M1)
    (M2 / M1 = (d : ℝ) - 1 - X) ∧
    (0 ≤ X ∧ X ≤ (d : ℝ) * k' / M1) ∧
    ((lam - lamO) * (1 + lam + lamO) = (d : ℝ) / 2 * X - X ^ 2 / 4) := by
  intro k' M1 M2 X lam lamO
  have hM1_ne : M1 ≠ 0 := ne_of_gt hM1
  have hM1_sum : M1 = ∑ w ∈ O, ((d : ℝ) - (C w : ℝ)) := by
    change (O.card : ℝ) * (d : ℝ) - ∑ w ∈ O, (C w : ℝ) = ∑ w ∈ O, ((d : ℝ) - (C w : ℝ))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hnum_eq :
      (d : ℝ) * k' - ∑ w ∈ O, (C w : ℝ) ^ 2 =
        ∑ w ∈ O, (C w : ℝ) * ((d : ℝ) - (C w : ℝ)) := by
    change (d : ℝ) * (∑ w ∈ O, (C w : ℝ)) - ∑ w ∈ O, (C w : ℝ) ^ 2 = _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  have hM2_eq :
      M2 = ((d : ℝ) - 1) * M1 - ((d : ℝ) * k' - ∑ w ∈ O, (C w : ℝ) ^ 2) := by
    rw [hM1_sum, hnum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    have hcast : ((d - C w : ℕ) : ℝ) = (d : ℝ) - (C w : ℝ) := Nat.cast_sub (hC w hw)
    rw [hcast]
    ring
  have hmoment : M2 / M1 = (d : ℝ) - 1 - X := by
    change M2 / M1 = (d : ℝ) - 1 - ((d : ℝ) * k' - ∑ w ∈ O, (C w : ℝ) ^ 2) / M1
    rw [hM2_eq, sub_div, mul_div_cancel_right₀ _ hM1_ne]
  have hX_nonneg : 0 ≤ X := by
    change 0 ≤ ((d : ℝ) * k' - ∑ w ∈ O, (C w : ℝ) ^ 2) / M1
    rw [hnum_eq]
    apply div_nonneg _ (le_of_lt hM1)
    apply Finset.sum_nonneg
    intro w hw
    have hCw : (C w : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hC w hw)
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hCw)
  have hX_le : X ≤ (d : ℝ) * k' / M1 := by
    change ((d : ℝ) * k' - ∑ w ∈ O, (C w : ℝ) ^ 2) / M1 ≤ (d : ℝ) * k' / M1
    apply div_le_div_of_nonneg_right _ (le_of_lt hM1)
    have hsq : 0 ≤ ∑ w ∈ O, (C w : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun w _ => sq_nonneg _)
    linarith
  have hquad : (lam - lamO) * (1 + lam + lamO) = (d : ℝ) / 2 * X - X ^ 2 / 4 := by
    have hlamO_eq : lamO = ((d : ℝ) - 1 - X) / 2 := by
      change M2 / (2 * M1) = ((d : ℝ) - 1 - X) / 2
      rw [← hmoment]
      field_simp [hM1_ne]
    rw [hlamO_eq]
    change (((d : ℝ) - 1) / 2 - ((d : ℝ) - 1 - X) / 2) *
      (1 + ((d : ℝ) - 1) / 2 + ((d : ℝ) - 1 - X) / 2) = (d : ℝ) / 2 * X - X ^ 2 / 4
    ring
  exact ⟨hmoment, ⟨hX_nonneg, hX_le⟩, hquad⟩

end BlockSimplicity

end RandomRegular
