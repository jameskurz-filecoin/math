module

public import StsE2E.PinTail

/-!
# Section 6. A polynomial lower bound for every next pin

Among the free vertices one degree is at least H and one is at most H.
Stratify by the two vertices and their degrees. A transfer on these two
vertices leaves earlier pins alone. After iterating, at least one of the
two degrees is H. Relabel that vertex into position k.
-/

@[expose] public section
namespace StsE2E
open Finset Real
noncomputable section

def pinPair {N : ℕ} (I H k : ℕ) (x y : Fin N) (a b : ℕ) :=
  (pinnedFamily N I H k).filter fun P =>
    (leaveGraph N P.val).degree x = a ∧ (leaveGraph N P.val).degree y = b

theorem pin_relabel {N I H k : ℕ} (hk : k < N) (x : Fin N) (hx : k ≤ x.val)
    (A : Finset (PackingLevel N I)) (hA : A ⊆ pinnedFamily N I H k)
    (hd : ∀ P ∈ A, (leaveGraph N P.val).degree x = H) :
    A.card ≤ (pinnedFamily N I H (k+1)).card := by
  classical
  let z : Fin N := ⟨k,hk⟩
  let σ := Equiv.swap x z
  let e := packingLevelEquivColoredZero N I
  let f := fun P => e.symm (permColoredPacking σ (e P))
  have hf : Function.Injective f := by
    intro P Q h
    have hp := e.symm.injective h
    apply e.injective
    simpa only [permColoredPacking_symm] using congrArg (permColoredPacking σ.symm) hp
  have he (P : PackingLevel N I) (u : Fin N) :
      (leaveGraph N (f P).val).degree (σ u) = (leaveGraph N P.val).degree u := by
    apply Nat.cast_injective (R := ℝ)
    rw [← leaveAdj_row_sum, ← leaveAdj_row_sum, ← Equiv.sum_comp σ]
    refine sum_congr rfl fun v _ => ?_
    rw [leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat]
    change leaveAdjMat (e (e.symm (permColoredPacking σ (e P)))) (σ u) (σ v) =
      leaveAdjMat (e P) u v
    rw [e.apply_symm_apply, permColoredPacking_leaveAdj]
  rw [← card_image_of_injective _ hf]
  apply card_le_card
  intro Q hQ
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hQ
  refine mem_filter.mpr ⟨mem_univ _,fun v hv => ?_⟩
  by_cases h : v = z
  · rw [h, ← show σ x = z from Equiv.swap_apply_left x z, he, hd P hP]
  · have hvk : v.val < k := by
      have hvn : v.val ≠ k := fun e => h (Fin.ext e)
      omega
    have hvx : v ≠ x := by intro eq; subst v; omega
    have hσ : σ v = v := Equiv.swap_apply_of_ne_of_ne hvx h
    rw [← hσ, he]
    exact (mem_filter.mp (hA hP)).2 v hvk

theorem pinPair_balance {N I H k a b : ℕ} {x y : Fin N}
    (hx : k ≤ x.val) (hy : k ≤ y.val) (hxy : x ≠ y) (hgap : b + 4 ≤ a) :
    (pinPair I H k x y a b).card ≤ (pinPair I H k x y (a-2) (b+2)).card := by
  classical
  let A := packingLevelEquivColoredZero N I
  let p := fun P => posPaths (A P) x y
  let m := fun P => negPaths (A P) x y
  have gap (P : PackingLevel N I) (hP : P ∈ pinPair I H k x y a b) :
      (m P).card + 2 ≤ (p P).card := by
    have h := degree_diff_eq_two_mul_path_imbalance (A P) hxy
    obtain ⟨hx',hy'⟩ := (mem_filter.mp hP).2
    have hdx : (coloredLeaveGraph (A P)).degree x = a := (coloredLeave_degree_eq (A P) x).trans hx'
    have hdy : (coloredLeaveGraph (A P)).degree y = b := (coloredLeave_degree_eq (A P) y).trans hy'
    rw [hdx,hdy] at h
    unfold p m
    exact_mod_cast (show ((negPaths (A P) x y).card : ℝ) + 2 ≤ (posPaths (A P) x y).card by
      linarith [show (b : ℝ) + 4 ≤ a by exact_mod_cast hgap])
  apply weighted_transfer _ _ p m (fun P γ => flipPackingPaths P hxy {γ})
    (fun P hP => by have := gap P hP; omega)
  intro P hP γ hγ
  obtain ⟨_,hm,hd⟩ := flip_positive_path P hxy γ hγ
  have hsub : ({γ} : Finset _) ⊆ altPaths (A P) x y :=
    singleton_subset_iff.mpr (mem_filter.mp hγ).1
  obtain ⟨hpack,hx',hy'⟩ := mem_filter.mp hP
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩, ?_, ?_⟩, ?_,
    flipPackingPaths_involutive P hxy hsub, ?_⟩
  · have hvx : v ≠ x := by intro eq; subst v; omega
    have hvy : v ≠ y := by intro eq; subst v; omega
    rw [hd]
    simpa [balanceList,hvx,hvy] using (mem_filter.mp hpack).2 v hv
  · rw [hd]; simp [balanceList,hx']
  · rw [hd]; simp [balanceList,hxy.symm,hy']
  · unfold m A; rw [hm]; exact mem_insert_self _ _
  · have hl := card_insert_le γ (m P)
    have hh := gap P hP
    unfold m A at hl hh ⊢
    rw [hm]
    omega

theorem pinPair_le_next {N I H k : ℕ} (hN : Even N) (hH : Odd H)
    (hk : k < N) {x y : Fin N} (hx : k ≤ x.val) (hy : k ≤ y.val)
    (a b : ℕ) (ha : H ≤ a) (hb : b ≤ H) :
    (pinPair I H k x y a b).card ≤ (pinnedFamily N I H (k+1)).card := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases h : a = H
    · exact pin_relabel hk x hx _ (filter_subset _ _) fun _ hP =>
        (mem_filter.mp hP).2.1.trans h
    by_cases h' : b = H
    · exact pin_relabel hk y hy _ (filter_subset _ _) fun _ hP =>
        (mem_filter.mp hP).2.2.trans h'
    by_cases he : (pinPair I H k x y a b).Nonempty
    · obtain ⟨P,hP⟩ := he
      obtain ⟨hdx,hdy⟩ := (mem_filter.mp hP).2
      have hxy : x ≠ y := by intro eq; subst y; omega
      have ho := leaveGraph_degree_odd_of_even hN P.2.1
      obtain ⟨u,hu⟩ := ho x
      obtain ⟨v,hv⟩ := ho y
      obtain ⟨w,hw⟩ := hH
      exact (pinPair_balance hx hy hxy (by omega)).trans
        (ih (a-2) (by omega) (b+2) (by omega) (by omega))
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty]; exact Nat.zero_le _

theorem pin_next_card {N I H k : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (hk : k < N) :
    (pinnedFamily N I H k).card ≤ N^4 * (pinnedFamily N I H (k+1)).card := by
  classical
  let S := Fin N × Fin N × Fin N × Fin N
  let good := fun t : S => k ≤ t.1.val ∧ k ≤ t.2.1.val ∧ H ≤ t.2.2.1.val ∧ t.2.2.2.val ≤ H
  let fib := fun t : S => pinPair I H k t.1 t.2.1 t.2.2.1.val t.2.2.2.val
  let T := univ.filter good
  have cover : pinnedFamily N I H k ⊆ T.biUnion fib := by
    intro P hP
    let d := fun v => (leaveGraph N P.val).degree v
    have hsum : ∑ v, d v = ∑ _v : Fin N, H := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      unfold d
      have := leaveGraph_sum_degrees P
      omega
    have hpin (v : Fin N) (hv : v.val < k) : d v = H := (mem_filter.mp hP).2 v hv
    have hx : ∃ x : Fin N, k ≤ x.val ∧ H ≤ d x := by
      by_contra! h
      apply hsum.not_lt
      refine sum_lt_sum (fun v _ => ?_) ⟨⟨k,hk⟩,mem_univ _,h _ le_rfl⟩
      rcases lt_or_ge v.val k with hv|hv
      · exact (hpin v hv).le
      · exact (h v hv).le
    have hy : ∃ y : Fin N, k ≤ y.val ∧ d y ≤ H := by
      by_contra! h
      apply hsum.symm.not_lt
      refine sum_lt_sum (fun v _ => ?_) ⟨⟨k,hk⟩,mem_univ _,h _ le_rfl⟩
      rcases lt_or_ge v.val k with hv|hv
      · exact (hpin v hv).ge
      · exact (h v hv).le
    obtain ⟨x,hx,ha⟩ := hx
    obtain ⟨y,hy,hb⟩ := hy
    have hd (v) : d v < N := by simpa [d] using (leaveGraph N P.val).degree_lt_card_verts v
    exact mem_biUnion.mpr ⟨(x,y,⟨d x,hd x⟩,⟨d y,hd y⟩),
      mem_filter.mpr ⟨mem_univ _,hx,hy,ha,hb⟩,mem_filter.mpr ⟨hP,rfl,rfl⟩⟩
  have hcard : T.card ≤ N^4 := by
    refine (card_le_card (filter_subset good univ)).trans ?_
    simp [S]
    exact le_of_eq (by ring)
  calc
    _ ≤ (T.biUnion fib).card := card_le_card cover
    _ ≤ ∑ t ∈ T, (fib t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ T, (pinnedFamily N I H (k+1)).card := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨hx,hy,ha,hb⟩ := (mem_filter.mp ht).2
      exact pinPair_le_next hN hH hk hx hy _ _ ha hb
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard

theorem pin_log_cost {N I H k : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (hk : k < N)
    (hr : 0 < regularCount N I H) :
    |log (pinMass N I H k)| ≤ 4 * log N := by
  let a := fun j => ((pinnedFamily N I H j).card : ℝ)
  have hle {i j : ℕ} (h : i ≤ j) : a j ≤ a i := by
    unfold a
    rw [Nat.cast_le]
    apply card_le_card
    intro P hP
    exact mem_filter.mpr ⟨mem_univ _, fun v hv => (mem_filter.mp hP).2 v (hv.trans_le h)⟩
  have hn : 0 < a N := by unfold a; rw [pinnedFamily_terminal]; positivity
  have hb := hn.trans_le (hle hk)
  have ha := hb.trans_le (hle (Nat.le_succ k))
  have hu : a k ≤ (N : ℝ)^4 * a (k+1) := by
    unfold a
    exact_mod_cast pin_next_card hN hH he hk
  have h := log_le_log ha hu
  have hpos : 0 < N := by omega
  rw [log_mul (by positivity) hb.ne',log_pow] at h
  change |log (a (k+1) / a k)| ≤ _
  rw [log_div hb.ne' ha.ne', abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr (log_le_log hb (hle (Nat.le_succ k))))]
  push_cast at h
  linarith
end
end StsE2E
