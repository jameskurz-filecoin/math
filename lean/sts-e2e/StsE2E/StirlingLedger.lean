module

public import StsE2E.NativeCounts
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Effective Stirling estimates for the reserve ledger

The log gamma difference is bounded directly by a telescoping sum, allowing
the nonintegral capacity N(N−1)/6. The matching contribution requires the
sharp Stirling constant, with an explicit error at most 1/(12H).
-/

@[expose] public section
namespace StsE2E
open Real Filter Finset Stirling
noncomputable section

theorem log_stirling_remainder (n : ℕ) (hn : 0 < n) :
    |log (stirlingSeq n) - log (√π)| ≤ 1 / (12 * n) := by
  have hπ : 0 < √π := by positivity
  have ht := tendsto_stirlingSeq_sqrt_pi.log hπ.ne'
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hπ (sqrt_pi_le_stirlingSeq hn.ne')))]
  have hlim := tendsto_const_nhds (x := log (stirlingSeq n)) |>.sub
    (ht.comp (tendsto_add_atTop_nat n))
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun m => ?_
  change log (stirlingSeq n) - log (stirlingSeq (m + n)) ≤ _
  let f (k : ℕ) := log (stirlingSeq (k + n))
  let g (k : ℕ) := 1 / (12 * ((k : ℝ) + n))
  have hs : ∑ k ∈ range m, (f k - f (k+1)) ≤ ∑ k ∈ range m, (g k - g (k+1)) := by
    apply sum_le_sum
    intro k _
    unfold f g
    rw [show k + 1 + n = k + n + 1 by omega]
    refine (log_stirlingSeq_sdiff_le _).trans (le_of_eq ?_)
    push_cast
    rw [show (k : ℝ) + 1 + n = k + n + 1 by ring]
    field_simp
    ring
  rw [sum_range_sub', sum_range_sub'] at hs
  simp only [f, g, Nat.cast_zero, zero_add] at hs
  exact hs.trans (sub_le_self _ (by positivity))

def pinCentre (H : ℕ) : ℝ := log (2 / √(2 * π * H))

theorem matching_pin_cancellation (H : ℕ) (hH : 0 < H) :
    |gRate H + pinCentre H - ((H : ℝ) / 2 * (log H - 2) + log 2)| ≤
      1 / (12 * H) := by
  have hr := log_stirling_remainder H hH
  rw [log_stirlingSeq_formula, log_div (by positivity) (by positivity), log_exp,
    log_sqrt pi_pos.le] at hr
  have hp := stirling_log_2piH_cancellation H (by positivity)
  rw [show 2 * π * (H : ℝ) = 2 * H * π by ring, log_mul (by positivity) pi_pos.ne'] at hp
  simp only [gRate, hH.ne', ↓reduceIte]
  unfold pinCentre
  rw [show 2 * π * (H : ℝ) = 2 * H * π by ring]
  apply le_trans _ hr
  exact le_of_eq (congrArg abs (by linarith))

theorem log_step_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b - a ≤ b * (log b - log a) ∧ a * (log b - log a) ≤ b - a := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  have h' := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne', le_sub_iff_add_le] at h
  rw [log_div hb.ne' ha.ne'] at h'
  constructor
  · have hm := mul_le_mul_of_nonneg_left h hb.le
    rw [mul_div_cancel₀ _ hb.ne'] at hm
    linarith
  · have hm := mul_le_mul_of_nonneg_left h' ha.le
    rw [mul_sub a (b / a), mul_div_cancel₀ _ ha.ne'] at hm
    linarith

def logPrimitive (x : ℝ) : ℝ := x * log x - x

theorem gamma_difference_bound (x : ℝ) (hx : 0 < x) (m : ℕ) :
    |log (Gamma (x + m + 1)) - log (Gamma (x + 1)) -
      (logPrimitive (x + m) - logPrimitive x)| ≤ log (x + m) - log x := by
  induction m with
  | zero => simp
  | succ m ih =>
    let y := x + m
    have hy : 0 < y := by unfold y; positivity
    have hs := log_step_bounds hy (show 0 < y + 1 by positivity)
    rw [Nat.cast_succ, ← add_assoc x, Gamma_add_one (show y + 1 ≠ 0 by positivity),
      log_mul (by positivity) (Gamma_pos_of_pos (by positivity)).ne']
    rw [abs_le] at ih ⊢
    have hlog := log_le_log hy (show y ≤ y+1 by linarith)
    unfold logPrimitive at *
    unfold y at *
    constructor <;> linarith

def shiftedBaseline (N H I : ℝ) : ℝ :=
  I * (log (N - 2) - 2 + log (N - 1) - log (N - 1 - H)) +
    N * H / 2 * (log (N - 1) - 2) + N * log 2

theorem shiftedBaseline_error {N H I : ℕ} (hn : 3 ≤ N) (hh : 0 < H) (hi : 0 < I)
    (he : (I : ℝ) = N * ((N : ℝ) - 1 - H) / 6) :
    |packingBaseline N I + N * (gRate H + pinCentre H) - shiftedBaseline N H I| ≤
      2 + log I / 2 + 3 * (log ((N : ℝ) - 1) - log H) + N * (1 / (12 * (H : ℝ))) := by
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hl : 0 < (N : ℝ) - 1 := by linarith
  have hl' : 0 < (N : ℝ) - 2 := by linarith
  have hI : 0 < (I : ℝ) := by positivity
  have hd : 0 < (N : ℝ) - 1 - H := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N) h]
  have hx : packingCapacity N - I = (N : ℝ) * H / 6 := by
    unfold packingCapacity
    rw [he]; ring
  have hγ := gamma_difference_bound (packingCapacity N - I) (by rw [hx]; positivity) I
  rw [sub_add_cancel] at hγ
  unfold logPrimitive at hγ
  have hB : log (packingCapacity N) = log N + log ((N : ℝ) - 1) - log 6 := by
    rw [packingCapacity, log_div (by positivity) (by positivity), log_mul (by positivity) hl.ne']
  have hX : log (packingCapacity N - I) = log N + log H - log 6 := by
    rw [hx, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  have hT : log (tripleScale N) = log N + log ((N : ℝ) - 1) + log ((N : ℝ) - 2) - log 6 := by
    rw [tripleScale, log_div (by positivity) (by positivity), log_mul (by positivity) hl'.ne',
      log_mul (by positivity) hl.ne']
  have hL : log I = log N + log ((N : ℝ) - 1 - H) - log 6 := by
    rw [he, log_div (by positivity) (by positivity), log_mul (by positivity) hd.ne']
  have hf := log_factorial_stirling_err I hi
  have hf' := log_nonneg (show (1 : ℝ) ≤ I by exact_mod_cast hi)
  have hg := matching_pin_cancellation H hh
  obtain ⟨hg1,hg2⟩ := abs_le.mp hg
  have hgl := mul_le_mul_of_nonneg_left hg1 (Nat.cast_nonneg (α := ℝ) N)
  have hgu := mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg (α := ℝ) N)
  unfold packingBaseline shiftedBaseline
  rw [hT, hB]
  rw [hB,hX, abs_le] at hγ
  rw [abs_le] at hf
  rw [abs_le]
  rw [hL] at hf hf' ⊢
  unfold packingCapacity at hγ ⊢
  rw [he] at hf hγ ⊢
  constructor <;> linarith
theorem scaled_log_shift {a b D N : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd' : D ≤ a) (hn : 0 ≤ N) (hn' : N ≤ 2 * a) :
    0 ≤ N * (b - a) - N * D * (log b - log a) ∧
    N * (b - a) - N * D * (log b - log a) ≤ 2 * (b - D) * (b - a) := by
  have hl := sub_nonneg.mpr (log_le_log ha hab)
  obtain ⟨hs,ht⟩ := log_step_bounds ha (ha.trans_le hab)
  have hu : D * (log b - log a) ≤ b - a :=
    (mul_le_mul_of_nonneg_right hd' hl).trans ht
  have hv : N * (log b - log a) ≤ 2 * (b - a) :=
    (mul_le_mul_of_nonneg_right hn' hl).trans (by linarith)
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu hn]
  · linarith [mul_le_mul_of_nonneg_left hs hn,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hd'.trans hab))]

def enumerationCentre (n : ℕ) : ℝ :=
  (n : ℝ) * (n - 1 : ℝ) / 6 * (log n - 2) + (1 / 12 + log 2 / 2) * n

theorem host_shift_bound {N H I : ℝ} (hh : 1 ≤ H) (hn : 2 * H + 2 ≤ N)
    (hi : I = N * (N - 1 - H) / 6) :
    |shiftedBaseline N H I + N * denseCorrection 1 -
      ((N + H) * (N + H - 1) / 6 * (log (N + H) - 2) +
        (1 / 12 + log 2 / 2) * (N + H) -
        H * (H - 1) / 6 * (log (N + H) - 2))| ≤ 7 * H ^ 2 := by
  have h₁ := scaled_log_shift (a := N - 2) (b := N + H) (D := N - 1 - H) (N := N)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := scaled_log_shift (a := N - 1 - H) (b := N - 1) (D := N - 1 - H) (N := N)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
  have h₃ := log_step_bounds (show 0 < N - 1 by linarith) (show 0 < N + H by linarith)
  have h₄ := sub_nonneg.mpr (log_le_log (show 0 < N - 1 by linarith) (show N - 1 ≤ N + H by linarith))
  have h₅ : N * (log (N + H) - log (N - 1)) ≤ 2 * (H + 1) := by
    linarith [mul_le_mul_of_nonneg_right (show N ≤ 2 * (N - 1) by linarith) h₄]
  have hc : 0 ≤ 1 / 12 + log 2 / 2 := by linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hc' : 1 / 12 + log 2 / 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hp : 0 ≤ H := by linarith
  unfold shiftedBaseline
  rw [hi, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₅ hp,
    mul_nonneg (mul_nonneg (show 0 ≤ N by linarith) hp) h₄,
    mul_nonneg hp hc, mul_le_mul_of_nonneg_left hc' hp,
    mul_le_mul_of_nonneg_left hh hp,
    congrArg (N * ·) linear_constant_exact_identity]

def ledgerError (N H I : ℕ) : ℝ :=
  2 + log I / 2 + 3 * (log ((N : ℝ) - 1) - log H) + N * (1 / (12 * (H : ℝ))) +
    7 * (H : ℝ) ^ 2 + |(H : ℝ) * (H - 1 : ℝ) / 6 * (log ((N : ℝ) + H) - 2)|

theorem reserve_ledger (r : ReserveSplit) (hn : 2 * r.H + 2 ≤ r.N) :
    |packingBaseline r.N r.I + r.N * (gRate r.H + pinCentre r.H + denseCorrection 1) -
      enumerationCentre r.n| ≤ ledgerError r.N r.H r.I := by
  have hm := r.hH_mod
  have hp : 0 < r.H := by omega
  have hN : 3 ≤ r.N := by omega
  have he : 6 * r.I = r.N * (r.N - 1 - r.H) := Nat.mul_div_cancel' r.six_dvd_I_num
  have hi : 0 < r.I := by
    have := Nat.mul_pos (show 0 < r.N by omega) (show 0 < r.N - 1 - r.H by omega)
    omega
  have hi' : (r.I : ℝ) = r.N * ((r.N : ℝ) - 1 - r.H) / 6 := by
    have he' := congrArg (Nat.cast : ℕ → ℝ) he
    push_cast [Nat.cast_sub (by omega : r.H ≤ r.N - 1), Nat.cast_sub (by omega : 1 ≤ r.N)] at he'
    linarith
  have h₁ := shiftedBaseline_error hN hp hi hi'
  have h₂ := host_shift_bound (by exact_mod_cast hp : (1 : ℝ) ≤ r.H)
    (by exact_mod_cast hn) hi'
  have hsum : (r.n : ℝ) = (r.N : ℝ) + r.H := by
    have := r.hH_le
    exact_mod_cast (show r.n = r.N + r.H by unfold ReserveSplit.N; omega)
  unfold ledgerError enumerationCentre
  rw [hsum, abs_le]
  rw [abs_le] at h₁ h₂
  have ha := abs_le.mp (le_refl |(r.H : ℝ) * (r.H - 1 : ℝ) / 6 * (log ((r.N : ℝ) + r.H) - 2)|)
  constructor <;> linarith

end
end StsE2E
