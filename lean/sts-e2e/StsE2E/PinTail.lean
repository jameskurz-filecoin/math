module

public import StsE2E.DegreeBalance

/-! # Section 6. Terminal block of pins -/

@[expose] public section
namespace StsE2E
open Finset Real
noncomputable section

theorem pin_tail_card {N I H : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (k : ℕ) :
    (pinnedFamily N I H k).card ≤ N ^ (N-k) * regularCount N I H := by
  classical
  let d := fun (f : Fin (N-k) → Fin N) (v : Fin N) =>
    if h : v.val < k then H else (f ⟨v.val-k, by omega⟩).val
  let fib := fun f => degreeFibre (I := I) (d f)
  have cover : pinnedFamily N I H k ⊆ univ.biUnion fib := by
    intro P hP
    let g : Fin N → Fin N := fun v => ⟨(leaveGraph N P.val).degree v, by
      simpa using (leaveGraph N P.val).degree_lt_card_verts v⟩
    let f : Fin (N-k) → Fin N := fun t => g ⟨k+t.val, by omega⟩
    refine mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun v => ?_⟩⟩
    unfold d
    split
    · exact (mem_filter.mp hP).2 v ‹_›
    · change (g v).val = (g ⟨k + (v.val-k), _⟩).val
      congr 2
      exact Fin.ext (by simp; omega)
  have hc : (degreeFibre (I := I) (fun _ : Fin N => H)).card = regularCount N I H := by
    rw [← pinnedFamily_terminal]
    congr 1
    ext P
    simp only [degreeFibre,pinnedFamily,mem_filter,mem_univ,true_and]
    exact ⟨fun h v _ => h v, fun h v => h v v.isLt⟩
  calc
    _ ≤ (univ.biUnion fib).card := card_le_card cover
    _ ≤ ∑ f, (fib f).card := card_biUnion_le
    _ ≤ ∑ _f : Fin (N-k) → Fin N, regularCount N I H :=
      sum_le_sum fun f _ => (degreeFibre_maximal hN hH he (d f)).trans hc.le
    _ = _ := by simp

theorem pin_tail_log {N I H : ℕ} (hn : 0 < N) (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (hr : 0 < regularCount N I H)
    (k m : ℕ) (hk : k + m = N) :
    |∑ j ∈ range m, log (pinMass N I H (k+j))| ≤ (m : ℝ) * log N := by
  let a := fun j => ((pinnedFamily N I H j).card : ℝ)
  have hle (j : ℕ) : (regularCount N I H : ℝ) ≤ a j := by
    unfold a
    rw [← pinnedFamily_terminal, Nat.cast_le]
    apply card_le_card
    intro P hP
    exact mem_filter.mpr ⟨mem_univ _, fun v _ => (mem_filter.mp hP).2 v v.isLt⟩
  have hpos : (0 : ℝ) < regularCount N I H := by positivity
  have hp (j : ℕ) := hpos.trans_le (hle j)
  have hu : a k ≤ (N : ℝ)^m * regularCount N I H := by
    have h := pin_tail_card hN hH he k
    rw [show N-k=m by omega] at h
    unfold a
    exact_mod_cast h
  have ht : (∑ j ∈ range m, log (pinMass N I H (k+j))) =
      log (regularCount N I H) - log (a k) := by
    calc
      _ = ∑ j ∈ range m, (log (a (k+(j+1))) - log (a (k+j))) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← add_assoc]
        exact log_div (hp (k+j+1)).ne' (hp (k+j)).ne'
      _ = _ := by
        rw [sum_range_sub (fun j => log (a (k+j))), hk, add_zero]
        simp [a,pinnedFamily_terminal]
  rw [ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log hpos (hle k)))]
  have h := log_le_log (hp k) hu
  rw [log_mul (by positivity) hpos.ne', log_pow] at h
  linarith

end
end StsE2E
