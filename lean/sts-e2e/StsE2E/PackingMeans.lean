module

public import StsE2E.SparseCoarseRatioClose

@[expose] public section

namespace StsE2E
open Matrix Finset
/-! ### 1. Generic `unifExp` Helpers -/

lemma unifExp_nonneg_of_nonneg {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ unifExp f := by
  unfold unifExp
  exact div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

lemma unifExp_le_of_le {α : Type*} [Fintype α] [Nonempty α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : unifExp f ≤ unifExp g := by
  unfold unifExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

lemma abs_unifExp_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    |unifExp f| ≤ unifExp (fun a => |f a|) := by
  unfold unifExp
  have hc : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hc)

lemma unifExp_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    unifExp (fun a => f a + g a) = unifExp f + unifExp g := by
  unfold unifExp; rw [Finset.sum_add_distrib, add_div]

lemma unifExp_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    unifExp (fun a => f a - g a) = unifExp f - unifExp g := by
  unfold unifExp; rw [Finset.sum_sub_distrib, sub_div]

lemma unifExp_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    unifExp (fun _ : α => c) = c := by
  unfold unifExp
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c hc]

lemma unifExp_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    unifExp (fun a => c * f a) = c * unifExp f := by
  unfold unifExp; rw [← Finset.mul_sum, mul_div_assoc]

lemma unifExp_sum_comm {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    unifExp (fun a => ∑ x ∈ s, f x a) = ∑ x ∈ s, unifExp (f x) := by
  unfold unifExp; rw [Finset.sum_comm, Finset.sum_div]

lemma unifExp_cauchy_schwarz {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) :
    unifExp (fun a => |f a * g a|) ≤ Real.sqrt (unifExp (fun a => f a ^ 2)) * Real.sqrt (unifExp (fun a => g a ^ 2)) := by
  unfold unifExp
  have hc : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun a => |f a|) (fun a => |g a|)
  simp_rw [sq_abs] at h1
  have hL : (∑ a : α, |f a * g a|) = ∑ a : α, |f a| * |g a| :=
    Finset.sum_congr rfl fun a _ => abs_mul _ _
  rw [hL, ← Real.sqrt_mul (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hc))]
  rw [← Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_of_lt hc))]
  apply Real.sqrt_le_sqrt
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma unifExp_ite_le_mul_prob {α : Type*} [Fintype α] [Nonempty α]
    (E : α → Prop) [DecidablePred E] (f : α → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ a, E a → |f a| ≤ B) :
    |unifExp (fun a => if E a then f a else 0)| ≤ B * unifProb E := by
  classical
  calc |unifExp (fun a => if E a then f a else 0)|
      ≤ unifExp (fun a => |if E a then f a else 0|) := abs_unifExp_le _
    _ ≤ unifExp (fun a => if E a then B else 0) := by
        apply unifExp_le_of_le; intro a
        by_cases hE : E a
        · simp only [hE, ↓reduceIte]; exact hf a hE
        · simp only [hE, ↓reduceIte, abs_zero, le_rfl]
    _ = B * unifProb E := by
        unfold unifExp unifProb
        have hsum : ∑ a : α, (if E a then B else 0) = B * ((Finset.univ.filter E).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum, mul_div_assoc]
        congr 4
        ext a
        simp

lemma vecL1Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

end StsE2E
