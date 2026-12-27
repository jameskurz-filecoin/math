module

public import StsE2E.OpenCliqueRepair

/-!
# Counting the outputs of the open-clique repair (§8)

The only literature input to the repair step is the explicit proposition
`DenseTriangleDecompProp` (Barber–Kühn–Lo–Osthus and Dross).
-/

@[expose] public section

namespace StsE2E
open Finset

/-- Uniform counting version of Lemma 7.1, allowing the clean set to vary with the input. -/
theorem repair_count_le (hBKLO : DenseTriangleDecompProp) :
    ∃ H₀ : ℕ, 200000 ≤ H₀ ∧
      ∀ {n H m : ℕ}, IsAdmissible n → H₀ ≤ H →
        ∀ R : Finset (Fin n), R.card = H → 25000 * m ≤ H * H →
        ∀ A : Finset (Finset (Finset (Fin n))),
        (∀ P ∈ A, IsPartialSTS n P ∧ totalResDeficit R P = 0 ∧
          totalOrdDeg R P ≤ 2 * m ∧
          (∀ v : Fin n, v ∉ R → 100 * (leaveNb P v).card ≤ H) ∧
          ∃ T ⊆ R, T.card = H / 5 ∧ ∀ x ∈ T, crossDeg R P x = 0) →
        A.card ≤ stsCard n * (2 ^ (H * H / 6) * (30 * m + 1) * (2 * n ^ 3) ^ (30 * m)) := by
  classical
  obtain ⟨H₀, h₀, repair⟩ := lemma_7_1_open_repair hBKLO
  refine ⟨H₀, h₀, ?_⟩
  intro n H m hn hH R hR hm A hA
  have hn1 : 1 ≤ n := by unfold IsAdmissible at hn; omega
  let Ω := { S : Finset (Finset (Fin n)) // IsSTS n S }
  let fib (S : Ω) := univ.filter fun P => ∃ (T : Finset (Finset (Fin n))) (ops : List (RepairOp n)),
    T ⊆ S.val.filter (fun B => B ⊆ R) ∧ ops.length ≤ 30 * m ∧ undoOps (S.val \ T) ops = P
  have cover : A ⊆ univ.biUnion fib := by
    intro P hP
    obtain ⟨hp, hr, hd, hv, T, ht, ht', hclean⟩ := hA P hP
    obtain ⟨S, U, ops, hs, hu, hlen, he⟩ :=
      repair hn hH R T hR ht ht' hm hp hr hd hv hclean
    exact mem_biUnion.mpr ⟨⟨S, hs⟩, mem_univ _, mem_filter.mpr
      ⟨mem_univ _, U, ops, hu, hlen, he⟩⟩
  calc
    A.card ≤ (univ.biUnion fib).card := card_le_card cover
    _ ≤ ∑ S : Ω, (fib S).card := card_biUnion_le
    _ ≤ ∑ _S : Ω, 2 ^ (H * H / 6) * (30 * m + 1) * (2 * n ^ 3) ^ (30 * m) :=
      sum_le_sum fun S _ => repair_fibre_card_le (L := 30 * m) hn1 R hR S.val S.property
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; rfl

/-- A nonempty family of repairable partial systems guarantees positivity before taking logs. -/
theorem log_repair_cost {n H m a : ℕ} (hn : 1 ≤ n) (ha : 0 < a)
    (hc : a ≤ stsCard n * (2 ^ (H * H / 6) * (30 * m + 1) * (2 * n ^ 3) ^ (30 * m))) :
    0 < stsCard n ∧
    Real.log a ≤ Real.log (stsCard n) + ((H * H / 6 : ℕ) : ℝ) * Real.log 2 +
      Real.log (30 * (m : ℝ) + 1) + 30 * (m : ℝ) * (Real.log 2 + 3 * Real.log n) := by
  have hs : 0 < stsCard n := Nat.pos_of_mul_pos_right (ha.trans_le hc)
  refine ⟨hs, ?_⟩
  have h := Real.log_le_log (show (0 : ℝ) < a by positivity) (Nat.cast_le.mpr hc)
  push_cast at h
  refine h.trans (le_of_eq ?_)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

end StsE2E
