module

public import StsE2E.DenseRatioAndTriangles
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Section 5. Exact packing ledger

The gamma arguments need not be integers, even when the terminal packing
level is integral. Positivity of every factor is derived before taking logs.
-/

@[expose] public section
namespace StsE2E

open Finset Real
noncomputable section

def packingCapacity (N : ℕ) : ℝ := N * ((N : ℝ) - 1) / 6

def packingDensity (N i : ℕ) : ℝ :=
  ((N * (N - 1) - 6 * i : ℕ) : ℝ) / (N * ((N : ℝ) - 1))

def tripleScale (N : ℕ) : ℝ := N * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6

def levelRatio (N i : ℕ) : ℝ :=
  ((i + 1 : ℕ) : ℝ) * packingCount N (i + 1) /
    ((packingCount N i : ℝ) * (tripleScale N * packingDensity N i ^ 3))

def packingBaseline (N i : ℕ) : ℝ :=
  i * log (tripleScale N) - log (Nat.factorial i) +
    3 * (log (Gamma (packingCapacity N + 1)) -
      log (Gamma (packingCapacity N - i + 1)) - i * log (packingCapacity N))

theorem packingCount_zero (N : ℕ) : packingCount N 0 = 1 := by
  let e : PackingLevel N 0 := ⟨∅, ⟨fun _ h => (notMem_empty _ h).elim,
    fun _ _ _ => by simp [pairBlockCount]⟩, rfl⟩
  exact Fintype.card_eq_one_iff.mpr ⟨e, fun P => Subtype.ext (card_eq_zero.mp P.2.2)⟩

theorem packingDensity_eq {N i : ℕ} (hN : 3 ≤ N) (hi : 6 * i ≤ N * (N - 1)) :
    packingDensity N i = (packingCapacity N - i) / packingCapacity N := by
  unfold packingDensity packingCapacity
  rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [div_div_eq_mul_div]
  ring

theorem packingCapacity_sub_pos {N i : ℕ} (hN : 3 ≤ N) (hi : 6 * i < N * (N - 1)) :
    0 < packingCapacity N - i := by
  have h : ((6 * i : ℕ) : ℝ) < ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hi
  push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at h
  unfold packingCapacity
  linarith

theorem packingBaseline_step {N i : ℕ} (hN : 3 ≤ N) (hi : 6 * i < N * (N - 1)) :
    packingBaseline N (i + 1) - packingBaseline N i =
      log (tripleScale N * packingDensity N i ^ 3 / ((i + 1 : ℕ) : ℝ)) := by
  have hB := packingCapacity_sub_pos hN hi
  have hb : 0 < packingCapacity N := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : 0 < tripleScale N := by
    unfold tripleScale
    have : 0 < (N : ℝ) - 2 := by linarith
    have : 0 < (N : ℝ) - 1 := by linarith
    positivity
  unfold packingBaseline
  rw [packingDensity_eq hN hi.le, log_div (by positivity) (by positivity),
    log_mul ht.ne' (by positivity), log_pow, log_div hB.ne' hb.ne', Nat.factorial_succ,
    Nat.cast_mul, log_mul (by positivity) (by positivity)]
  push_cast
  rw [show packingCapacity N - ((i : ℝ) + 1) + 1 = packingCapacity N - i by ring,
    Gamma_add_one hB.ne', log_mul hB.ne' (Gamma_pos_of_pos hB).ne']
  ring

theorem packing_log_telescope {N I : ℕ} (hN : 3 ≤ N) (hI : 6 * I ≤ N * (N - 1))
    (hne : ∀ i ≤ I, Nonempty (PackingLevel N i)) :
    log (packingCount N I) - packingBaseline N I = ∑ i ∈ range I, log (levelRatio N i) := by
  let F (i : ℕ) := log (packingCount N i) - packingBaseline N i
  have hzero : F 0 = 0 := by simp [F, packingCount_zero, packingBaseline]
  have hpos (i : ℕ) (hi : i ≤ I) : 0 < (packingCount N i : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (hne i hi))
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : 0 < tripleScale N := by
    unfold tripleScale
    have : 0 < (N : ℝ) - 2 := by linarith
    have : 0 < (N : ℝ) - 1 := by linarith
    positivity
  change F I = _
  rw [← sub_zero (F I), ← hzero, ← sum_range_sub F]
  apply sum_congr rfl
  intro i hi
  have hiI := mem_range.mp hi
  have hi' : 6 * i < N * (N - 1) := by omega
  have hp : 0 < packingDensity N i := by
    rw [packingDensity_eq hN hi'.le]
    have := packingCapacity_sub_pos hN hi'
    exact div_pos this (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have ha := hpos i hiI.le
  have hb := hpos (i+1) hiI
  unfold F levelRatio
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hb.ne',
    log_mul ha.ne' (by positivity)]
  have step := packingBaseline_step hN hi'
  rw [log_div (by positivity) (by positivity)] at step
  linarith

end
end StsE2E
