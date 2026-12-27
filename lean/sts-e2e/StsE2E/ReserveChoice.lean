module

public import StsE2E.Enumeration

/-! # Exact reserve rounding and eventual side conditions for Section 8 -/

@[expose] public section
namespace StsE2E
open Filter Real

theorem choose_reserve {α : ℝ} (ha : 1 / 3 < α) (hb : α < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsAdmissible n →
      ∃ r : ReserveSplit, r.n = n ∧
      (r.H : ℝ) ≤ (n : ℝ) ^ α ∧ (n : ℝ) ^ α < (r.H : ℝ) + 6 ∧
      2 ≤ r.H ∧ 2 * r.H + 2 ≤ r.N ∧ r.N ≤ r.H ^ 3 := by
  have big (a : ℝ) (h : 0 < a) (M : ℝ) :
      ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ a :=
    ((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)
  apply eventually_atTop.mp
  filter_upwards [big α (by linarith) 12, big (1 - α) (by linarith) 4,
    big (α * 3 - 1) (by linarith) 8, eventually_ge_atTop 1] with n hn hsmall hlarge hn1
  intro hadm
  have hpos : 0 < (n : ℝ) := by positivity
  let x := (n : ℝ) ^ α
  let k := Nat.floor ((x - 1) / 6)
  let H := 6 * k + 1
  have hlo : (H : ℝ) ≤ x := by
    have ht : (k : ℝ) ≤ (x - 1) / 6 := Nat.floor_le (by unfold x; linarith)
    unfold H
    push_cast
    linarith
  have hhi : x < (H : ℝ) + 6 := by
    have ht : (x - 1) / 6 < k + (1 : ℝ) := Nat.lt_floor_add_one _
    unfold H
    push_cast
    linarith
  change 12 ≤ x at hn
  have h2 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have hx : 4 * x ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by rw [← rpow_add hpos, sub_add_cancel, rpow_one]
  have h3 : 3 * H + 2 ≤ n := by exact_mod_cast (show 3 * (H : ℝ) + 2 ≤ n by linarith)
  have hu : 8 * (n : ℝ) ≤ x ^ 3 := by
    calc
      _ ≤ (n : ℝ) ^ (α * 3 - 1) * n := mul_le_mul_of_nonneg_right hlarge hpos.le
      _ = _ := by
        unfold x
        rw [← rpow_add_one hpos.ne', sub_add_cancel, ← rpow_mul_natCast hpos.le]
        norm_num
  have hnH : n ≤ H ^ 3 := by
    have he := pow_le_pow_left₀ (show 0 ≤ x by linarith) (show x ≤ 2 * (H : ℝ) by linarith) 3
    exact_mod_cast (show (n : ℝ) ≤ (H : ℝ) ^ 3 by linarith)
  refine ⟨⟨n,H,hadm,by unfold H; omega,by omega⟩,rfl,hlo,hhi,h2,?_,?_⟩ <;>
    simp only [ReserveSplit.N] <;> omega

end StsE2E
