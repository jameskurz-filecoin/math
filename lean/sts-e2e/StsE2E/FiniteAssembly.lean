module

public import StsE2E.AsymptoticReduction
public import StsE2E.PinEndpoints
public import StsE2E.SharpPathRatio

/-!
# Finite assembly on actual packing and system counts

The hypotheses separate the moving dense cutoff, the pair of sparse
walk estimates, the middle pins and the two directions of completion.
-/

@[expose] public section
namespace StsE2E
open Finset Real
noncomputable section

theorem reserve_host_eq (r : ReserveSplit) :
    r.N * r.H + 6 * r.I = r.N * (r.N - 1) := by
  have hn := r.hH_le
  have hs : r.H + 1 ≤ r.N := by unfold ReserveSplit.N; omega
  rw [show 6 * r.I = r.N * (r.N - 1 - r.H) from Nat.mul_div_cancel' r.six_dvd_I_num,
    ← Nat.left_distrib]
  congr 1; omega

theorem reserve_mesh_end (r : ReserveSplit) (hn : 3 ≤ r.N) :
    ((r.N : ℝ) - 1) * packingDensity r.N r.I = (r.H : ℝ) := by
  have he := reserve_host_eq r
  have hl : (0 : ℝ) < r.N - (1 : ℝ) := by linarith [show (3 : ℝ) ≤ r.N by exact_mod_cast hn]
  unfold packingDensity
  rw [show r.N * (r.N-1) - 6 * r.I = r.N * r.H by omega, Nat.cast_mul]
  field_simp

theorem reserve_level_bound (r : ReserveSplit) (hn : 20 ≤ r.N) (hh : 2 ≤ r.H)
    {J K : ℕ} (hj : J+K = r.I) {D W : ℝ} (hw : 1 ≤ W)
    (hd : |(∑ i ∈ range J, log (levelRatio r.N i)) - r.N * denseCorrection 1| ≤ D)
    (hs : ∀ k < K,
      let L := (r.N : ℝ) - 1
      let p := packingDensity r.N (J+k)
      let h := L * p
      p ≤ 1/10 ∧ 22 * W * sparseScale L h ≤ 1/2 ∧
      SharpPathMeans r.N (J+k) (by omega) (W * sparseScale L h)) :
    |levelDeviation r| ≤ D + 44 * W * ((r.N : ℝ) / (3 * √r.H) + K / ((r.N : ℝ) - 1)) := by
  have he := reserve_host_eq r
  have hi : 6 * (J+K) + 2 * r.N ≤ r.N * (r.N - 1) := by
    rw [hj]; nlinarith
  have ht := packing_log_telescope (show 3 ≤ r.N by omega) (show 6 * r.I ≤ r.N * (r.N - 1) by omega)
    (fun _ _ => packingLevel_nonempty_of_leave (by omega) (by omega))
  have hm (k : ℕ) (hk : k < K) : 2 ≤ ((r.N : ℝ) - 1) * packingDensity r.N (J+k) := by
    have hl : (0 : ℝ) < r.N - (1 : ℝ) := by linarith [show (20 : ℝ) ≤ r.N by exact_mod_cast hn]
    unfold packingDensity
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hle : (2 : ℝ) * r.N ≤ ((r.N * (r.N-1) - 6 * (J+k) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * r.N ≤ r.N * (r.N-1) - 6 * (J+k) by omega)
    linarith [mul_le_mul_of_nonneg_left hle hl.le]
  have hratio (k : ℕ) (hk : k < K) := (sharp_ratio_at_level hn
    (by omega : 6 * (J+k) ≤ r.N * (r.N - 1)) (hm k hk) (hs k hk).1 hw
    (by linarith [(hs k hk).2.1]) (hs k hk).2.2).2
  have hb := packing_log_split_bound (show 3 ≤ r.N by omega) hi
    (by positivity : 0 ≤ 22 * W) hd hratio (fun k hk => (hs k hk).2.1)
  dsimp only at hb
  rw [hj, ht, reserve_mesh_end r (by omega), show 2 * (22 * W) = 44 * W by ring] at hb
  exact hb

theorem reserve_pin_bound (r : ReserveSplit) (hh : 2 ≤ r.H) {m b : ℕ}
    (hb : m + b + m = r.N) {D : ℝ}
    (hmid : |∑ j ∈ range b, (log (pinMass r.N r.I r.H (m+j)) - pinCentre r.H)| ≤ D) :
    |pinDeviation r| ≤ D + m * (5 * log r.N + 2 * |pinCentre r.H|) := by
  have hn := even_iff_two_dvd.mpr r.even_N
  have hm := r.hH_mod
  have hl := r.hH_le
  have hp : 0 < r.N := by unfold ReserveSplit.N; omega
  have ho : Odd r.H := ⟨r.H / 2,by omega⟩
  have he := reserve_host_eq r
  have hr := reserve_regular_pos r hh
  let f := fun j => log (pinMass r.N r.I r.H j)
  let c := pinCentre r.H
  have hf : |∑ j ∈ range m, f j| ≤ m * (4 * log r.N) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range m, 4 * log r.N :=
        sum_le_sum fun j hj => pin_log_cost hn ho he (by have := mem_range.mp hj; omega) hr
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have ht := pin_tail_log hp hn ho he hr (m+b) m hb
  have hm' : |(∑ j ∈ range b, f (m+j)) - b * c| ≤ D := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hmid
    exact hmid
  have hid : pinDeviation r = (∑ j ∈ range m, f j) + ((∑ j ∈ range b, f (m+j)) - b*c)
      + (∑ j ∈ range m, f (m+b+j)) - 2 * m * c := by
    change (∑ j ∈ range r.N, f j) - r.N * c = _
    rw [← hb, sum_range_add, sum_range_add]
    push_cast
    ring
  rw [hid]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hf hm')) ht) le_rfl).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ))]
  unfold c
  exact le_of_eq (by ring)

def repairLogCharge (n H m : ℕ) : ℝ :=
  ((H * H / 6 : ℕ) : ℝ) * log 2 + log (30 * (m : ℝ) + 1) +
    30 * (m : ℝ) * (log 2 + 3 * log n)

/-- Quantified reduction for the completion error. The lower input is a
family of partial systems before repair. The upper input is separate. -/
theorem completion_of_repair_family (hBKLO : DenseTriangleDecompProp) :
    ∃ H₀ : ℕ, 200000 ≤ H₀ ∧
      ∀ r : ReserveSplit, H₀ ≤ r.H →
      ∀ (m : ℕ) (R : Finset (Fin r.n)), R.card = r.H → 25000 * m ≤ r.H * r.H →
      ∀ A : Finset (Finset (Finset (Fin r.n))), 0 < A.card →
      (∀ P ∈ A, IsPartialSTS r.n P ∧ totalResDeficit R P = 0 ∧
        totalOrdDeg R P ≤ 2 * m ∧
        (∀ v : Fin r.n, v ∉ R → 100 * (leaveNb P v).card ≤ r.H) ∧
        ∃ T ⊆ R, T.card = r.H / 5 ∧ ∀ x ∈ T, crossDeg R P x = 0) →
      ∀ U V : ℝ,
      log (stsCard r.n) ≤ log (regularCount r.N r.I r.H) + r.N * gRate r.H + U →
      log (regularCount r.N r.I r.H) + r.N * gRate r.H - V ≤ log A.card →
      0 < stsCard r.n ∧ |completionDeviation r| ≤ max U (V + repairLogCharge r.n r.H m) := by
  obtain ⟨H₀,h₀,hrepair⟩ := repair_count_le hBKLO
  refine ⟨H₀,h₀,?_⟩
  intro r hh m R hR hm A ha hA U V hu hv
  have hn := r.hH_le
  obtain ⟨hp,hcost⟩ := log_repair_cost (by omega : 1 ≤ r.n) ha (hrepair r.hn hh R hR hm A hA)
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
  · unfold completionDeviation repairLogCharge
    have hl := le_max_right U (V + repairLogCharge r.n r.H m)
    unfold repairLogCharge at hl
    linarith
  · unfold completionDeviation
    exact le_trans (by linarith : _ ≤ U) (le_max_left _ _)

theorem finite_enumeration_of_local_bounds (r : ReserveSplit)
    (hn : 20 ≤ r.N) (hh : 2 ≤ r.H) (hsplit : 2*r.H + 2 ≤ r.N) (hu : r.N ≤ r.H^3)
    {J K m b : ℕ} (hj : J+K = r.I) (hb : m+b+m = r.N)
    {D W M E : ℝ} (hw : 1 ≤ W)
    (hd : |(∑ i ∈ range J, log (levelRatio r.N i)) - r.N * denseCorrection 1| ≤ D)
    (hs : ∀ k < K,
      let L := (r.N : ℝ) - 1
      let p := packingDensity r.N (J+k)
      let h := L * p
      p ≤ 1/10 ∧ 22 * W * sparseScale L h ≤ 1/2 ∧
      SharpPathMeans r.N (J+k) (by omega) (W * sparseScale L h))
    (hmid : |∑ j ∈ range b, (log (pinMass r.N r.I r.H (m+j)) - pinCentre r.H)| ≤ M)
    (hc : |completionDeviation r| ≤ E) :
    |log (stsCard r.n) - enumerationCentre r.n| ≤
      16 * (r.H : ℝ)^2 * (1 + log r.n) +
      ((D + 44 * W * ((r.N : ℝ) / (3 * √r.H) + K / ((r.N : ℝ) - 1))) +
        (M + m * (5 * log r.N + 2 * |pinCentre r.H|)) + E) :=
  (enumeration_bound r hh hsplit hu).trans (add_le_add le_rfl
    (add_le_add (add_le_add (reserve_level_bound r hn hh hj hw hd hs)
      (reserve_pin_bound r hh hb hmid)) hc))
end
end StsE2E
