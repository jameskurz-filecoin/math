module

public import StsE2E.CyclicPacking
public import StsE2E.RepairCount

/-!
# Native counts for Sections 5, 6 and 8

The maximal packing identity is unconditional. The eventual positivity
statement invokes the explicit dense decomposition hypothesis on the
complete graph. The pinning telescope assumes a nonempty terminal fibre.
-/

@[expose] public section
namespace StsE2E
open Finset Real

theorem stsCard_eq_packingCount {n b : ℕ} (hb : 6 * b = n * (n - 1)) :
    stsCard n = packingCount n b := by
  have iff' (S : Finset (Finset (Fin n))) :
      IsSTS n S ↔ IsPartialSTS n S ∧ S.card = b := by
    constructor
    · intro hs
      have h := leaveGraph_sum_degrees (N := n) (i := S.card) ⟨S, hs.1, rfl⟩
      change (∑ v : Fin n, (leaveGraph n S).degree v) + _ = _ at h
      have hz (v : Fin n) : (leaveGraph n S).degree v = 0 := by
        rw [SimpleGraph.degree_eq_zero_iff_notMem_support]
        rw [leaveGraph_eq_bot_of_isSTS hs]
        simp
      simp only [hz, sum_const_zero, zero_add] at h
      exact ⟨hs.1, by omega⟩
    · intro hs
      have h := leaveGraph_sum_degrees (N := n) (i := b) ⟨S, hs⟩
      change (∑ v : Fin n, (leaveGraph n S).degree v) + _ = _ at h
      refine ⟨hs.1, ?_⟩
      intro x y hxy
      have hd : (leaveGraph n S).degree x = 0 := by
        have hle := single_le_sum (s := univ) (f := fun v => (leaveGraph n S).degree v)
          (fun _ _ => Nat.zero_le _) (mem_univ x)
        omega
      have hnot := (SimpleGraph.degree_eq_zero_iff_notMem_support _ _).mp hd
      have hle := hs.1.2 x y hxy
      by_contra hne
      have hzero : pairBlockCount S x y = 0 := by omega
      apply hnot
      refine ⟨y, hxy, ?_⟩
      intro B hB hxyB
      exact notMem_empty B (card_eq_zero.mp hzero ▸
        (show B ∈ S.filter (fun C => x ∈ C ∧ y ∈ C) from mem_filter.mpr ⟨hB, hxyB⟩))
  exact Fintype.card_congr (Equiv.subtypeEquivRight iff')

theorem stsCard_eventually_pos (hBKLO : DenseTriangleDecompProp) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsAdmissible n → 0 < stsCard n := by
  obtain ⟨N,hN⟩ := hBKLO
  refine ⟨max 20 N, ?_⟩
  intro n hn ha
  let r : ReserveSplit := ⟨n, 1, ha, by decide, by omega⟩
  let G : SimpleGraph (Fin n) := ⊤
  have hd (v : Fin n) : G.degree v = n - 1 := by
    have h : G.neighborFinset v = univ.erase v := by
      ext w
      simp [G, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have hdiv : IsK3Divisible G := by
    constructor
    · intro v
      rw [hd]
      unfold IsAdmissible at ha
      exact ⟨(n-1)/2, by omega⟩
    · unfold G
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
      obtain ⟨k,hk⟩ : 6 ∣ n * (n-1) := r.six_dvd_n_mul_pred
      exact ⟨k, by omega⟩
  obtain ⟨S,hs,hcov⟩ := hN n (by omega) G hdiv (by
    intro v
    rw [hd, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith [show (20 : ℝ) ≤ n by exact_mod_cast (show 20 ≤ n by omega)])
  exact Fintype.card_pos_iff.mpr ⟨⟨S, hs, fun x y hxy => (hcov x y hxy).mp hxy⟩⟩

noncomputable section

def pinnedFamily (N I H k : ℕ) : Finset (PackingLevel N I) :=
  univ.filter fun P => ∀ v : Fin N, v.val < k → (leaveGraph N P.val).degree v = H

def pinMass (N I H k : ℕ) : ℝ :=
  ((pinnedFamily N I H (k+1)).card : ℝ) / (pinnedFamily N I H k).card

def regularCount (N I H : ℕ) : ℕ := Fintype.card (ColoredRegularConfig N I H 0)

theorem pinnedFamily_terminal (N I H : ℕ) :
    (pinnedFamily N I H N).card = regularCount N I H := by
  let e := packingLevelEquivColoredZero N I
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine e.subtypeEquiv (fun P => ?_)
  simp only [pinnedFamily, mem_filter, mem_univ, true_and]
  exact ⟨fun h v => h v v.isLt, fun h v _ => h v⟩

theorem pinMass_telescope {N I H : ℕ} (hR : 0 < regularCount N I H) :
    log (regularCount N I H) - log (packingCount N I) =
      ∑ k ∈ range N, log (pinMass N I H k) := by
  have hp (k : ℕ) : 0 < ((pinnedFamily N I H k).card : ℝ) := by
    apply Nat.cast_pos.mpr
    rw [← pinnedFamily_terminal] at hR
    apply lt_of_lt_of_le hR
    apply card_le_card
    intro P hP
    exact mem_filter.mpr ⟨mem_univ _, fun v _ => (mem_filter.mp hP).2 v v.isLt⟩
  have h0 : (pinnedFamily N I H 0).card = packingCount N I := by
    simp [pinnedFamily, packingCount]
  rw [← pinnedFamily_terminal, ← h0, ← sum_range_sub
    (fun k => log (pinnedFamily N I H k).card)]
  exact sum_congr rfl fun k _ => (log_div (hp (k+1)).ne' (hp k).ne').symm

end
end StsE2E
