module

public import StsE2E.DegreeBalance
public import StsE2E.SparseTail
public import StsE2E.StirlingLedger

/-!
# Finite reduction of the enumeration error

This file separates the packing, pinning and completion estimates from
the arithmetic of the reserve. All counts refer to labelled packings.
-/

@[expose] public section
namespace StsE2E
open Real Finset
noncomputable section

theorem ledgerError_le (r : ReserveSplit) (hn : 2 * r.H + 2 ≤ r.N) (hu : r.N ≤ r.H ^ 3) :
    ledgerError r.N r.H r.I ≤ 16 * (r.H : ℝ) ^ 2 * (1 + log r.n) := by
  have hm := r.hH_mod
  have hs := r.hH_le
  have hn' : 1 ≤ r.n := by omega
  have hh : (1 : ℝ) ≤ r.H := by exact_mod_cast (show 1 ≤ r.H by omega)
  have hl := log_nonneg (show (1 : ℝ) ≤ r.n by exact_mod_cast hn')
  have hsum : (r.N : ℝ) + r.H = r.n := by
    exact_mod_cast (show r.N + r.H = r.n by unfold ReserveSplit.N; omega)
  have hN : (3 : ℝ) ≤ r.N := by exact_mod_cast (show 3 ≤ r.N by omega)
  have he : 6 * r.I = r.N * (r.N - 1 - r.H) := Nat.mul_div_cancel' r.six_dvd_I_num
  have hi : 0 < r.I := by
    have := Nat.mul_pos (show 0 < r.N by omega) (show 0 < r.N - 1 - r.H by omega)
    omega
  have hi' : r.I ≤ r.n ^ 2 := by
    have hN' : r.N ≤ r.n := Nat.sub_le _ _
    rw [sq]
    exact le_trans (by omega : r.I ≤ r.N * (r.N - 1 - r.H)) (Nat.mul_le_mul hN' (by omega))
  have hlogI : log r.I ≤ 2 * log r.n := by
    have hx := log_le_log (show 0 < (r.I : ℝ) by positivity)
      (show (r.I : ℝ) ≤ (r.n : ℝ) ^ 2 by exact_mod_cast hi')
    simpa only [log_pow, Nat.cast_ofNat] using hx
  have hlogN := log_le_log (show 0 < (r.N : ℝ) - 1 by linarith)
    (show (r.N : ℝ) - 1 ≤ r.n by linarith)
  have hc : (r.N : ℝ) * (1 / (12 * (r.H : ℝ))) ≤ (r.H : ℝ) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [show (r.N : ℝ) ≤ (r.H : ℝ) ^ 3 by exact_mod_cast hu,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) r.H) 3]
  have hsq : (1 : ℝ) ≤ (r.H : ℝ) ^ 2 := one_le_pow₀ hh
  have hx : |(r.H : ℝ) * (r.H - 1 : ℝ) / 6 * (log r.n - 2)| ≤
      (r.H : ℝ) ^ 2 * (log r.n + 2) := by
    rw [abs_mul, abs_of_nonneg (by exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh)) (by norm_num))]
    exact mul_le_mul (by nlinarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (sq_nonneg _)
  unfold ledgerError
  rw [hsum]
  linarith [log_nonneg hh, mul_le_mul_of_nonneg_right hsq hl]

def levelDeviation (r : ReserveSplit) : ℝ :=
  ∑ i ∈ range r.I, log (levelRatio r.N i) - r.N * denseCorrection 1

def pinDeviation (r : ReserveSplit) : ℝ :=
  ∑ k ∈ range r.N, log (pinMass r.N r.I r.H k) - r.N * pinCentre r.H

def completionDeviation (r : ReserveSplit) : ℝ :=
  log (stsCard r.n) - (log (regularCount r.N r.I r.H) + r.N * gRate r.H)

/-- Exact additive decomposition with explicit host error. -/
theorem enumeration_decomposition (r : ReserveSplit) (hh : 2 ≤ r.H)
    (hn : 2 * r.H + 2 ≤ r.N) (hu : r.N ≤ r.H ^ 3) :
    |log (stsCard r.n) - enumerationCentre r.n -
      (levelDeviation r + pinDeviation r + completionDeviation r)| ≤
        16 * (r.H : ℝ) ^ 2 * (1 + log r.n) := by
  have he : 6 * r.I = r.N * (r.N - 1 - r.H) := Nat.mul_div_cancel' r.six_dvd_I_num
  have hleave : 6 * r.I + 2 * r.N ≤ r.N * (r.N - 1) := by
    rw [he, mul_comm 2, ← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ (by omega)
  have ht := packing_log_telescope (show 3 ≤ r.N by omega) (show 6 * r.I ≤ r.N * (r.N - 1) by omega)
    (fun _ _ => packingLevel_nonempty_of_leave (by omega) (by omega))
  unfold levelDeviation pinDeviation completionDeviation
  rw [← ht, ← pinMass_telescope (reserve_regular_pos r hh)]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((reserve_ledger r hn).trans (ledgerError_le r hn hu))
  ring

theorem enumeration_bound (r : ReserveSplit) (hh : 2 ≤ r.H)
    (hn : 2 * r.H + 2 ≤ r.N) (hu : r.N ≤ r.H ^ 3) :
    |log (stsCard r.n) - enumerationCentre r.n| ≤
      16 * (r.H : ℝ) ^ 2 * (1 + log r.n) +
        (|levelDeviation r| + |pinDeviation r| + |completionDeviation r|) := by
  have h := enumeration_decomposition r hh hn hu
  rw [abs_le] at h ⊢
  constructor <;> linarith [le_abs_self (levelDeviation r), le_abs_self (pinDeviation r),
      le_abs_self (completionDeviation r), neg_le_abs (levelDeviation r),
      neg_le_abs (pinDeviation r), neg_le_abs (completionDeviation r)]

end
end StsE2E
