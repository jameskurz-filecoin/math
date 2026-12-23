module

public import Vizing.MixedCover

@[expose] public section

/-!
# Round 6 `J₃` Thinning Bound (Eq. 16 of `codex_round6_070.md`)

Proves:
1. `phi_j3_ge_two_thirds_phi`: for any `0 < A`, `0 < J ≤ (3/2)*A`, `t ≥ 0`,
   `(2/3) * phi A 2 t ≤ phi J 3 t`.
2. `j3_thinning_local`: for any 2-packing `u` supported in `WG` and admissible `(J, 3)` with
   `0 < J ≤ (3/2)*A`, applying `evalThin` at `q = 1/4` gives
   `((21/8)*A - J) * (∑ u / m) ≤ (5/4)*t' + (21/4)*b₀ + 4*(a₀ - w/6)`.
3. `j3_thinning_eq16`: summing over an undiscounted minimum cover of `WH` via `three_mul_gammaSet_le`
   and `weighted_replacement` proves Eq. (16):
   `0 ≤ ((21/8)*A - J) * (3*W₀ + w₀ + 4*Q - 3*π) + (5/2)*w + (1 - y)*((21/4)*b₀ + 4*(a₀ - w/6))`.
-/

namespace Vizing

open Finset

section ThinningJ3

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Clean potential comparison: if `0 < A`, `0 < J`, `2 * J ≤ 3 * A`, and `0 ≤ t`, then
`(2/3) * phi A 2 t ≤ phi J 3 t`. -/
lemma phi_j3_ge_two_thirds_phi {A J t : ℝ} (hA : 0 < A) (hJ : 0 < J) (h2J : 2 * J ≤ 3 * A)
    (ht : 0 ≤ t) :
    (2 / 3 : ℝ) * phi A 2 t ≤ phi J 3 t := by
  by_cases hlt : t < J / 3
  · have hlt2 : t < A / 2 := by linarith
    unfold phi eta
    have h1 : t < J / ((3 : ℕ) : ℝ) := by norm_num; exact hlt
    have h2 : t < A / ((2 : ℕ) : ℝ) := by norm_num; exact hlt2
    rw [if_pos h1, if_pos h2]
    have hjm2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    have hjm3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rw [hjm2, hjm3, one_mul]
    have hd1 : 0 < A - t := by linarith
    have hd2 : 0 < J - 2 * t := by linarith
    rw [show (2 / 3 : ℝ) * (t * (t / (A - t))) = (2 * t ^ 2) / (3 * (A - t)) by
            field_simp [hd1.ne'],
        show t * (t / (J - 2 * t)) = t ^ 2 / (J - 2 * t) by
            field_simp [hd2.ne'],
        div_le_div_iff₀ (by linarith) hd2]
    have hdiff : t ^ 2 * (3 * (A - t)) - 2 * t ^ 2 * (J - 2 * t) =
        t ^ 2 * ((3 * A - 2 * J) + t) := by ring
    have hnn : 0 ≤ t ^ 2 * ((3 * A - 2 * J) + t) := mul_nonneg (sq_nonneg t) (by linarith)
    linarith
  · push_neg at hlt
    have hphi3 : phi J 3 t = t := by
      unfold phi eta
      have hnot : ¬ (t < J / ((3 : ℕ) : ℝ)) := by norm_num; exact hlt
      rw [if_neg hnot, mul_one]
    rw [hphi3]
    have hphi2_le : phi A 2 t ≤ t := phi_le_self hA (le_refl 2) ht
    linarith

set_option maxHeartbeats 800000 in
/-- **Local `J₃` Thinning Inequality at `q = 1/4`:**
For any packing `PG`, any 2-packing `u` supported in `WG = V \ N[PG]`, and any admissible
`(J, 3)` intercept `J` for `H` with `0 < J ≤ (3/2) * A` (where `A = 2 - ρ(H)/γ(H)`):
`((21/8)*A - J) * n * (∑ g, u g) ≤ (5/4) * (∑ g, u g * n * τ_g) + (21/4) * |D ∩ (BG × W)| + 4 * (a0_raw - (1/6) * n * m * w)`. -/
theorem j3_thinning_local
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG : Finset V} (hPG : IsPacking G PG) {PH : Finset W}
    {u : V → ℕ} (hu : IsTwoPackingOn G (Finset.univ \ closedNbhdSet G PG) u)
    {J : ℝ} (hJ : 0 < J)
    (hJ_le : 2 * J ≤ 3 * (2 - (rho H : ℝ) / (gamma H : ℝ)))
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (3 : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ)) :
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let A : ℝ := 2 - y
    let BG := closedNbhdSet G PG \ PG
    let WG := Finset.univ \ closedNbhdSet G PG
    let wSum : ℝ := ∑ g ∈ WG,
      ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) * min (((layerG D g).card : ℝ) / n) (1 - y)
    let a0_raw : ℝ := 4 * (D.card : ℝ) - J * (gamma G : ℝ) * n -
      (4 * n - (rho H : ℝ) - J * n) * (PG.card : ℝ) -
      2 * (∑ p ∈ PG, ellG (G := G) (H := H) D p) - (∑ p ∈ PG, kayG (G := G) (H := H) D p)
    ((21 / 8 : ℝ) * A - J) * n * (∑ g : V, (u g : ℝ)) ≤
      (5 / 4 : ℝ) * (∑ g : V, (u g : ℝ) * (n * min (((layerG D g).card : ℝ) / n) (1 - y))) +
      (21 / 4 : ℝ) * ((sliceG D BG).card : ℝ) +
      4 * (a0_raw - (1 / 6 : ℝ) * wSum) := by
  classical
  intro n y A BG WG wSum a0_raw
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hy1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ))
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hA_le2 : A ≤ 2 := by dsimp only [A]; linarith
  have hAn : A * n = 2 * n - (rho H : ℝ) := by dsimp only [A, y]; field_simp [hn_ne]
  -- Step 1: Eq. (7) for EVERY subset Z ⊆ WG with (J, 3)!
  have heq7 : ∀ Z : Finset V, Z ⊆ WG →
      3 * ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ) +
      ((sliceG D Z).card : ℝ) - J * n * (Z.card : ℝ) +
      n * (∑ g ∈ WG \ closedNbhdSet G Z, phi J 3 (((layerG D g).card : ℝ) / n)) ≤ a0_raw := by
    intro Z hZsub
    have hpot := general_potential_ineq hD hn (PG ∪ Z) 3 (by omega) J hJ hJ_adm
    have hdisj_PGZ : Disjoint PG Z := by
      rw [Finset.disjoint_left]; intro p hpPG hpZ
      exact (mem_sdiff.mp (hZsub hpZ)).2 (mem_closedNbhdSet.mpr ⟨p, hpPG, self_mem_closedNbhd G p⟩)
    have hcard_PGZ : ((PG ∪ Z).card : ℝ) = (PG.card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint hdisj_PGZ
    have hslice_PGZ : ((sliceG D (PG ∪ Z)).card : ℝ) =
        ((sliceG D PG).card : ℝ) + ((sliceG D Z).card : ℝ) := by
      have hdisj : Disjoint (sliceG D PG) (sliceG D Z) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact Finset.disjoint_left.mp hdisj_PGZ (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hunion : sliceG D PG ∪ sliceG D Z = sliceG D (PG ∪ Z) := by
        ext q; simp only [sliceG, mem_union, mem_filter]; tauto
      exact_mod_cast (by rw [← hunion, Finset.card_union_of_disjoint hdisj] :
        (sliceG D (PG ∪ Z)).card = (sliceG D PG).card + (sliceG D Z).card)
    have hslice_NPGZ : ((sliceG D (closedNbhdSet G (PG ∪ Z))).card : ℝ) =
        ((sliceG D (closedNbhdSet G PG)).card : ℝ) + ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ) := by
      have hdisj : Disjoint (sliceG D (closedNbhdSet G PG)) (sliceG D (closedNbhdSet G Z ∩ WG)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp h2).2).2).2 (mem_filter.mp h1).2
      have hunion : sliceG D (closedNbhdSet G PG) ∪ sliceG D (closedNbhdSet G Z ∩ WG) =
          sliceG D (closedNbhdSet G (PG ∪ Z)) := by
        ext q; simp only [sliceG, WG, mem_union, mem_filter, mem_inter, mem_sdiff, mem_univ,
          true_and, mem_closedNbhdSet]
        constructor
        · rintro (⟨hqD, p, hp, hqp⟩ | ⟨hqD, ⟨z, hz, hqz⟩, _⟩)
          · exact ⟨hqD, p, Or.inl hp, hqp⟩
          · exact ⟨hqD, z, Or.inr hz, hqz⟩
        · rintro ⟨hqD, x, hx, hqx⟩
          by_cases hNPG : ∃ p ∈ PG, q.1 ∈ closedNbhd G p
          · exact Or.inl ⟨hqD, hNPG⟩
          · rcases hx with hxPG | hxZ
            · exact absurd ⟨x, hxPG, hqx⟩ hNPG
            · exact Or.inr ⟨hqD, ⟨x, hxZ, hqx⟩, hNPG⟩
      exact_mod_cast (by rw [← hunion, Finset.card_union_of_disjoint hdisj] :
        (sliceG D (closedNbhdSet G (PG ∪ Z))).card =
          (sliceG D (closedNbhdSet G PG)).card + (sliceG D (closedNbhdSet G Z ∩ WG)).card)
    have hV0_eq : Finset.univ \ closedNbhdSet G (PG ∪ Z) = WG \ closedNbhdSet G Z := by
      ext g; simp only [WG, mem_sdiff, mem_univ, true_and, mem_closedNbhdSet, mem_union]
      constructor
      · intro h; refine ⟨fun ⟨p, hp, hgp⟩ => h ⟨p, Or.inl hp, hgp⟩, fun ⟨z, hz, hgz⟩ => h ⟨z, Or.inr hz, hgz⟩⟩
      · rintro ⟨h1, h2⟩ ⟨x, hxPG | hxZ, hgx⟩
        · exact h1 ⟨x, hxPG, hgx⟩
        · exact h2 ⟨x, hxZ, hgx⟩
    have hNR : ((sliceG D (closedNbhdSet G PG)).card : ℝ) =
        ∑ p ∈ PG, ((sliceG D (closedNbhd G p)).card : ℝ) := by
      exact_mod_cast card_filter_closedNbhdSet_of_packing D hPG
    have hRsum : ((sliceG D PG).card : ℝ) = ∑ p ∈ PG, ((layerG D p).card : ℝ) := by
      exact_mod_cast card_filter_mem_eq_sum_layerG D PG
    have hell : ∑ p ∈ PG, ellG (G := G) (H := H) D p =
        (∑ p ∈ PG, ((sliceG D (closedNbhd G p)).card : ℝ)) - (PG.card : ℝ) * n := by
      simp only [ellG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
    have hkay : ∑ p ∈ PG, kayG (G := G) (H := H) D p =
        (∑ p ∈ PG, ((sliceG D (closedNbhd G p)).card : ℝ)) +
        (∑ p ∈ PG, ((layerG D p).card : ℝ)) - (PG.card : ℝ) * (2 * n - (rho H : ℝ)) := by
      simp only [kayG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n]; ring
    change J * n * ((gamma G : ℝ) - ((PG ∪ Z).card : ℝ)) +
      ((3 : ℕ) : ℝ) * ((sliceG D (closedNbhdSet G (PG ∪ Z))).card : ℝ) +
      ((sliceG D (PG ∪ Z)).card : ℝ) +
      n * ∑ g ∈ Finset.univ \ closedNbhdSet G (PG ∪ Z), phi J 3 (((layerG D g).card : ℝ) / n) ≤
      (((3 : ℕ) : ℝ) + 1) * (D.card : ℝ) at hpot
    rw [hcard_PGZ, hslice_PGZ, hslice_NPGZ, hV0_eq, hNR, hRsum] at hpot
    dsimp only [a0_raw]; rw [hell, hkay]; norm_num at hpot; linarith
  -- Step 2: Decompose the 2-packing u into ThinComp list cs via exists_two_packing_decomp!
  obtain ⟨cs, hcs_sub, hcs_disj, hcs_edge, hwt_u, hupper_cov, hcov_bound⟩ := exists_two_packing_decomp G hu
  set q : ℝ := 1 / 4
  have hq0 : 0 ≤ q := by dsimp only [q]; norm_num
  have hq1 : q ≤ 1 / 2 := by dsimp only [q]; norm_num
  -- Apply evalThin q cs to heq7!
  have hexp :
      evalThin q cs (fun Z =>
        3 * ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ) +
        ((sliceG D Z).card : ℝ) - J * n * (Z.card : ℝ) +
        n * (∑ g ∈ WG \ closedNbhdSet G Z, phi J 3 (((layerG D g).card : ℝ) / n))) ≤ a0_raw := by
    rw [← evalThin_const q cs a0_raw]
    exact evalThin_mono hq0 hq1 cs fun Z hZ =>
      heq7 Z fun v hv => let ⟨c, hc, hvc⟩ := hZ v hv; hcs_sub c hc hvc
  let L_u : ℝ := ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ)
  let T_u : ℝ := ∑ g : V, (u g : ℝ) * ((layerG D g).card : ℝ)
  let T_tau : ℝ := ∑ g : V, (u g : ℝ) * (n * min (((layerG D g).card : ℝ) / n) (1 - y))
  have hT_tau_le : T_tau ≤ T_u := by
    apply Finset.sum_le_sum; intro g _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h1 : min (((layerG D g).card : ℝ) / n) (1 - y) ≤ ((layerG D g).card : ℝ) / n := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rw [mul_div_cancel₀ _ hn_ne] at h2; exact h2
  -- Compute exact expectations for Z.card, sliceG D Z, sliceG D (N[Z] ∩ WG), and surviving potential!
  have hE_Z : evalThin q cs (fun Z => (Z.card : ℝ)) = q * (∑ g : V, (u g : ℝ)) := by
    have ht : ∀ Z : Finset V, (Z.card : ℝ) = ∑ g : V, (if g ∈ Z then (1 : ℝ) else 0) := by
      intro Z; rw [Finset.sum_boole]; simp
    simp_rw [ht]; rw [evalThin_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [evalThin_mem q g cs hcs_disj (fun c hc g₁ g₂ h' => (hcs_edge c hc g₁ g₂ h').1)]
    have h1 : (cs.map (fun c => (c.weight g : ℝ))).sum = (u g : ℝ) := by
      rw [← hwt_u g, Nat.cast_list_sum, List.map_map]; rfl
    rw [h1]
  have hE_sliceZ : evalThin q cs (fun Z => ((sliceG D Z).card : ℝ)) = q * T_u := by
    have ht : ∀ Z : Finset V, ((sliceG D Z).card : ℝ) =
        ∑ g : V, ((layerG D g).card : ℝ) * (if g ∈ Z then (1 : ℝ) else 0) := by
      intro Z; rw [← sum_card_layerG D Z, Nat.cast_sum]
      have h1 : ∀ g : V, ((layerG D g).card : ℝ) * (if g ∈ Z then (1 : ℝ) else 0) =
          if g ∈ Z then ((layerG D g).card : ℝ) else 0 := fun g => by split_ifs <;> ring
      simp_rw [h1]; rw [← Finset.sum_filter]
      congr 1; ext g; simp
    simp_rw [ht]; rw [evalThin_sum]; dsimp only [T_u]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [evalThin_mul_const, evalThin_mem q g cs hcs_disj (fun c hc g₁ g₂ h' => (hcs_edge c hc g₁ g₂ h').1)]
    have h1 : (cs.map (fun c => (c.weight g : ℝ))).sum = (u g : ℝ) := by
      rw [← hwt_u g, Nat.cast_list_sum, List.map_map]; rfl
    rw [h1]; ring
  have hE_cov : 3 * ((q - q ^ 2 / 2) * L_u + (q ^ 2 / 2) * T_u) ≤
      evalThin q cs (fun Z => 3 * ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ)) := by
    have ht : ∀ Z : Finset V, ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ) =
        ∑ w ∈ WG, ((layerG D w).card : ℝ) * (if w ∈ closedNbhdSet G Z then (1 : ℝ) else 0) := by
      intro Z; rw [← sum_card_layerG D (closedNbhdSet G Z ∩ WG), Nat.cast_sum]
      have h1 : closedNbhdSet G Z ∩ WG = WG.filter (fun w => w ∈ closedNbhdSet G Z) := by
        ext w; simp only [mem_inter, mem_filter]; tauto
      rw [h1, Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    simp_rw [ht]; rw [evalThin_mul_const, evalThin_sum]
    have hpt : ∀ w ∈ WG,
        ((layerG D w).card : ℝ) * ((q - q ^ 2 / 2) * ((∑ g ∈ closedNbhd G w, u g : ℕ) : ℝ) +
          (q ^ 2 / 2) * (u w : ℝ)) ≤
        evalThin q cs (fun Z => ((layerG D w).card : ℝ) * (if w ∈ closedNbhdSet G Z then (1 : ℝ) else 0)) := by
      intro w _
      rw [evalThin_mul_const]
      have hcomp : evalThin q cs (fun Z => if w ∈ closedNbhdSet G Z then (1 : ℝ) else 0) =
          1 - evalThin q cs (fun Z => if w ∈ closedNbhdSet G Z then (0 : ℝ) else 1) := by
        have h1 : (fun Z => if w ∈ closedNbhdSet G Z then (1 : ℝ) else 0) =
            (fun Z => (1 : ℝ) - (if w ∈ closedNbhdSet G Z then (0 : ℝ) else 1)) := by
          ext Z; split_ifs <;> ring
        rw [h1, evalThin_sub, evalThin_const]
      rw [hcomp, evalThin_not_covered]
      have hb := hcov_bound q w hq0 hq1
      have hnn : (0 : ℝ) ≤ ((layerG D w).card : ℝ) := Nat.cast_nonneg _
      have h1 : (q - q ^ 2 / 2) * ((∑ g ∈ closedNbhd G w, u g : ℕ) : ℝ) + q ^ 2 / 2 * (u w : ℝ) ≤
          1 - (cs.map (fun c => 1 - c.hitProb G q w)).prod := by dsimp only [q] at hb ⊢; linarith
      exact mul_le_mul_of_nonneg_left h1 hnn
    have hsum_le := Finset.sum_le_sum hpt
    have hlhs_eq :
        ∑ w ∈ WG, ((layerG D w).card : ℝ) *
          ((q - q ^ 2 / 2) * ((∑ g ∈ closedNbhd G w, u g : ℕ) : ℝ) + (q ^ 2 / 2) * (u w : ℝ)) =
        (q - q ^ 2 / 2) * L_u + (q ^ 2 / 2) * T_u := by
      have h1 : ∀ w ∈ WG,
          ((layerG D w).card : ℝ) *
            ((q - q ^ 2 / 2) * ((∑ g ∈ closedNbhd G w, u g : ℕ) : ℝ) + (q ^ 2 / 2) * (u w : ℝ)) =
          (q - q ^ 2 / 2) * (((layerG D w).card : ℝ) * (∑ g ∈ closedNbhd G w, (u g : ℝ))) +
          (q ^ 2 / 2) * ((u w : ℝ) * ((layerG D w).card : ℝ)) := fun w _ => by push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hL_eq : ∑ w ∈ WG, ((layerG D w).card : ℝ) * (∑ g ∈ closedNbhd G w, (u g : ℝ)) = L_u := by
        dsimp only [L_u]
        calc ∑ w ∈ WG, ((layerG D w).card : ℝ) * (∑ g ∈ closedNbhd G w, (u g : ℝ))
            = ∑ w ∈ WG, ∑ g : V, if g ∈ closedNbhd G w then (u g : ℝ) * ((layerG D w).card : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.mul_sum, ← Finset.sum_filter]
                have hf : Finset.univ.filter (fun g => g ∈ closedNbhd G w) = closedNbhd G w := by ext g; simp
                rw [hf]; refine Finset.sum_congr rfl fun g _ => mul_comm _ _
          _ = ∑ g : V, ∑ w ∈ WG, if g ∈ closedNbhd G w then (u g : ℝ) * ((layerG D w).card : ℝ) else 0 :=
                Finset.sum_comm
          _ = ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ) := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [← sum_card_layerG D (closedNbhd G g ∩ WG), Nat.cast_sum, Finset.mul_sum]
                have hf : closedNbhd G g ∩ WG = WG.filter (fun w => g ∈ closedNbhd G w) := by
                  ext w; simp only [mem_inter, mem_filter]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, mem_closedNbhd_comm.mp h1⟩, fun ⟨h2, h1⟩ => ⟨mem_closedNbhd_comm.mp h1, h2⟩⟩
                rw [hf, Finset.sum_filter]
      have hT_eq : ∑ w ∈ WG, (u w : ℝ) * ((layerG D w).card : ℝ) = T_u := by
        dsimp only [T_u]
        apply Finset.sum_subset (subset_univ WG)
        intro g _ hgNot
        have hu0 : u g = 0 := hu.2 g hgNot
        rw [hu0]; simp
      rw [hL_eq, hT_eq]
    rw [hlhs_eq] at hsum_le
    linarith
  -- Surviving potential: evalThin q cs (n * ∑_{g ∈ WG \ N[Z]} phi J 3 (t_g)) ≥ (1 - 2q) * (1/3) * wSum = (1/6) * wSum!
  have hE_pot : (1 / 6 : ℝ) * wSum ≤
      evalThin q cs (fun Z => n * ∑ g ∈ WG \ closedNbhdSet G Z, phi J 3 (((layerG D g).card : ℝ) / n)) := by
    have ht : ∀ Z : Finset V,
        ∑ g ∈ WG \ closedNbhdSet G Z, phi J 3 (((layerG D g).card : ℝ) / n) =
        ∑ g ∈ WG, phi J 3 (((layerG D g).card : ℝ) / n) * (if g ∈ closedNbhdSet G Z then (0 : ℝ) else 1) := by
      intro Z
      have hf : WG \ closedNbhdSet G Z = WG.filter (fun g => g ∉ closedNbhdSet G Z) := by
        ext g; simp only [mem_sdiff, mem_filter]
      rw [hf, Finset.sum_filter]; refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
    simp_rw [ht]; rw [evalThin_mul_const, evalThin_sum]
    have hpt : ∀ g ∈ WG,
        (1 - 2 * q) * (n * phi J 3 (((layerG D g).card : ℝ) / n)) ≤
        n * evalThin q cs (fun Z => phi J 3 (((layerG D g).card : ℝ) / n) *
          (if g ∈ closedNbhdSet G Z then (0 : ℝ) else 1)) := by
      intro g _
      rw [evalThin_mul_const, evalThin_not_covered]
      have hprod_ge := hupper_cov q g hq0 hq1
      have hphi_nn : 0 ≤ phi J 3 (((layerG D g).card : ℝ) / n) :=
        phi_nonneg hJ (by omega) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
      have hmul := mul_le_mul_of_nonneg_right hprod_ge (mul_nonneg hn_pos.le hphi_nn)
      linarith
    have hsum1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    -- Compare n * phi J 3 (t_g) ≥ (2/3) * n * phi A 2 (t_g) ≥ (1/3) * |D ∩ ({g} × (W \ PH))| * τ_g!
    have hsum2 : (1 / 3 : ℝ) * wSum ≤ ∑ g ∈ WG, n * phi J 3 (((layerG D g).card : ℝ) / n) := by
      dsimp only [wSum]; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro g _
      set tg := ((layerG D g).card : ℝ) / n
      set sg := ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) / n
      set taug := min tg (1 - y)
      have htg0 : 0 ≤ tg := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hsg_le : sg ≤ tg := by
        apply div_le_div_of_nonneg_right _ hn_pos.le
        have hnat : (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card ≤ (layerG D g).card := by
          rw [card_layerG, sliceG]
          exact Finset.card_le_card fun p hp =>
            mem_filter.mpr ⟨(mem_filter.mp hp).1, mem_singleton.mpr (mem_filter.mp hp).2.1⟩
        exact_mod_cast hnat
      have htaug0 : 0 ≤ taug := le_min htg0 (by linarith)
      have hstau : sg * taug ≤ A * phi A 2 tg := by
        have hle1 : sg * taug ≤ tg * taug := mul_le_mul_of_nonneg_right hsg_le htaug0
        have hle2 : tg * taug ≤ A * phi A 2 tg := by
          unfold phi eta
          by_cases hlt : tg < A / ((2 : ℕ) : ℝ)
          · rw [if_pos hlt]
            have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
            rw [hjm, one_mul]
            have hden : 0 < A - tg := by norm_num at hlt; linarith
            have h1 : tg * taug ≤ tg * tg := mul_le_mul_of_nonneg_left (min_le_left _ _) htg0
            have h2 : tg * tg ≤ A * (tg * (tg / (A - tg))) := by
              rw [show A * (tg * (tg / (A - tg))) = (A * (tg * tg)) / (A - tg) by ring, le_div_iff₀ hden]
              nlinarith
            linarith
          · rw [if_neg hlt, mul_one]
            have h1 : taug ≤ A := le_trans (min_le_right _ _) (by dsimp only [A]; linarith)
            nlinarith
        linarith
      have hphi3 := phi_j3_ge_two_thirds_phi hA_pos hJ hJ_le htg0
      have hstep : (1 / 3 : ℝ) * (sg * taug) ≤ phi J 3 tg := by
        have : sg * taug / A ≤ phi A 2 tg := (div_le_iff₀ hA_pos).mpr (by linarith)
        have : (1 / 2 : ℝ) * (sg * taug) ≤ sg * taug / A := by
          rw [le_div_iff₀ hA_pos]
          have : 0 ≤ sg * taug := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) htaug0
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hstep hn_pos.le
      have hsg_mul : n * (sg * taug) = ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) * taug := by
        dsimp only [sg]; field_simp [hn_ne]
      linarith
    have hq_val : 1 - 2 * q = 1 / 2 := by dsimp only [q]; norm_num
    rw [hq_val, ← Finset.mul_sum] at hsum1
    rw [← Finset.mul_sum] at hsum2
    linarith
  -- Step 3: Lower bound L_u + T_tau + 2 * |D ∩ (BG × W)| ≥ A * n * (∑ u)!
  have hLT_lb : A * n * (∑ g : V, (u g : ℝ)) ≤ L_u + T_tau + 2 * ((sliceG D BG).card : ℝ) := by
    have hpt : ∀ g : V, (u g : ℝ) * (A * n) ≤
        (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ) +
        (u g : ℝ) * (n * min (((layerG D g).card : ℝ) / n) (1 - y)) +
        (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ) := by
      intro g
      by_cases hgWG : g ∈ WG
      · have hdisj_NG : closedNbhd G g = (closedNbhd G g ∩ WG) ∪ (closedNbhd G g ∩ BG) := by
          ext x; simp only [WG, BG, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          constructor
          · intro hxg
            by_cases hxNPG : x ∈ closedNbhdSet G PG
            · right; refine ⟨hxg, hxNPG, fun hxPG => ?_⟩
              exact (mem_sdiff.mp hgWG).2 (mem_closedNbhdSet.mpr ⟨x, hxPG, mem_closedNbhd_comm.mp hxg⟩)
            · exact Or.inl ⟨hxg, hxNPG⟩
          · rintro (⟨hxg, _⟩ | ⟨hxg, _⟩) <;> exact hxg
        have hslice_split : ((sliceG D (closedNbhd G g)).card : ℝ) =
            ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ) + ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ) := by
          have hd : Disjoint (sliceG D (closedNbhd G g ∩ WG)) (sliceG D (closedNbhd G g ∩ BG)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp h1).2).2).2
              (mem_sdiff.mp (mem_inter.mp (mem_filter.mp h2).2).2).1
          have hu_eq : sliceG D (closedNbhd G g ∩ WG) ∪ sliceG D (closedNbhd G g ∩ BG) =
              sliceG D (closedNbhd G g) := by
            ext p; simp only [sliceG, mem_union, mem_filter]
            conv_rhs => rw [hdisj_NG]
            simp only [mem_union]; tauto
          exact_mod_cast (by rw [← hu_eq, Finset.card_union_of_disjoint hd] :
            (sliceG D (closedNbhd G g)).card =
              (sliceG D (closedNbhd G g ∩ WG)).card + (sliceG D (closedNbhd G g ∩ BG)).card)
        have hblock_tau : A * n ≤ ((sliceG D (closedNbhd G g)).card : ℝ) +
            n * min (((layerG D g).card : ℝ) / n) (1 - y) := by
          by_cases hle : ((layerG D g).card : ℝ) / n ≤ 1 - y
          · rw [min_eq_left hle, mul_div_cancel₀ _ hn_ne]
            have hk := kayG_nonneg hD g; unfold kayG at hk; linarith
          · push_neg at hle
            rw [min_eq_right hle.le]
            have hl := ellG_nonneg hD g; unfold ellG at hl
            have h1y : n * (1 - y) = n - (rho H : ℝ) := by dsimp only [y]; field_simp [hn_ne]
            linarith
        have hu_nn : (0 : ℝ) ≤ (u g : ℝ) := Nat.cast_nonneg _
        nlinarith
      · have hu0 : u g = 0 := hu.2 g hgWG
        rw [hu0]; simp
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun g _ => hpt g
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    have hBG_le : ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ) ≤
        2 * ((sliceG D BG).card : ℝ) := by
      have hnat : ∑ g : V, u g * (sliceG D (closedNbhd G g ∩ BG)).card ≤ 2 * (sliceG D BG).card := by
        calc ∑ g : V, u g * (sliceG D (closedNbhd G g ∩ BG)).card
            = ∑ g : V, ∑ w ∈ BG, if w ∈ closedNbhd G g then u g * (layerG D w).card else 0 := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [← sum_card_layerG D (closedNbhd G g ∩ BG), Finset.mul_sum]
                have hf : closedNbhd G g ∩ BG = BG.filter (fun w => w ∈ closedNbhd G g) := by
                  ext w; simp only [mem_inter, mem_filter]; tauto
                rw [hf, Finset.sum_filter]
          _ = ∑ w ∈ BG, ∑ g : V, if w ∈ closedNbhd G g then u g * (layerG D w).card else 0 := Finset.sum_comm
          _ = ∑ w ∈ BG, (∑ g ∈ closedNbhd G w, u g) * (layerG D w).card := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_mul, ← Finset.sum_filter]
                have hf : Finset.univ.filter (fun g => w ∈ closedNbhd G g) = closedNbhd G w := by
                  ext g; simp only [mem_filter, mem_univ, true_and]
                  exact ⟨mem_closedNbhd_comm.mp, mem_closedNbhd_comm.mp⟩
                rw [hf]
          _ ≤ ∑ w ∈ BG, 2 * (layerG D w).card :=
                Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right _ (hu.1 w)
          _ = 2 * (sliceG D BG).card := by rw [← Finset.mul_sum, sum_card_layerG]
      exact_mod_cast hnat
    linarith
  -- Combine all expectations at q = 1/4!
  rw [evalThin_add, evalThin_sub, evalThin_add, evalThin_mul_const] at hexp
  rw [evalThin_mul_const] at hexp hE_cov
  rw [hE_Z, hE_sliceZ] at hexp
  dsimp only [q] at hexp hE_cov
  nlinarith

/-- **Eq. (16) Global `J₃` Thinning Inequality (unnormalized × `(m*n)`):**
Summing `j3_thinning_local` over maximum 2-packings of the missed white sets `U_i ∩ WG`
from an undiscounted minimum cover `M` of `WH`:
`0 ≤ ((21/8)*A - J) * (3*|D ∩ (BG × WH)| + |D ∩ (WG × BH)| + 4*|D ∩ (WG × WH)| - 3*(m - |PG|)*(n - |PH|))
     + (5/2) * wSum + (n - |PH|) * ((21/4)*|D ∩ (BG × W)| + 4*(a0_raw - (1/6)*wSum))`! -/
theorem j3_thinning_eq16
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG : Finset V} (hPG : IsPacking G PG) {PH : Finset W} (hPH : IsPacking H PH)
    {J : ℝ} (hJ : 0 < J)
    (hJ_le : 2 * J ≤ 3 * (2 - (rho H : ℝ) / (gamma H : ℝ)))
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (3 : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ)) :
    let m : ℝ := (gamma G : ℝ)
    let n : ℝ := (gamma H : ℝ)
    let y : ℝ := (rho H : ℝ) / n
    let A : ℝ := 2 - y
    let BG := closedNbhdSet G PG \ PG
    let WG := Finset.univ \ closedNbhdSet G PG
    let BH := closedNbhdSet H PH \ PH
    let WH := Finset.univ \ closedNbhdSet H PH
    let wSum : ℝ := ∑ g ∈ WG,
      ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) * min (((layerG D g).card : ℝ) / n) (1 - y)
    let a0_raw : ℝ := 4 * (D.card : ℝ) - J * m * n -
      (4 * n - (rho H : ℝ) - J * n) * (PG.card : ℝ) -
      2 * (∑ p ∈ PG, ellG (G := G) (H := H) D p) - (∑ p ∈ PG, kayG (G := G) (H := H) D p)
    0 ≤ ((21 / 8 : ℝ) * A - J) * n *
        (3 * ((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
         ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
         4 * ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) -
         3 * (m - (PG.card : ℝ)) * (n - (PH.card : ℝ))) +
      (5 / 2 : ℝ) * n * wSum +
      (n - (PH.card : ℝ)) * ((21 / 4 : ℝ) * ((sliceG D BG).card : ℝ) + 4 * (a0_raw - (1 / 6 : ℝ) * wSum)) := by
  classical
  intro m n y A BG WG BH WH wSum a0_raw
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hy1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ))
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hD3_pos : 0 < (21 / 8 : ℝ) * A - J := by linarith
  let D' := D.image Prod.swap
  have hD' : IsDomSet (boxProd H G) D' := isDomSet_swap hD
  obtain ⟨M, hMcov, hMcard⟩ := exists_min_cover H WH
  have hMmin : ∀ M' : Finset W, Covers H M' WH →
      ∑ _i ∈ M, (1 - (0 : ℝ)) ≤ ∑ _i ∈ M', (1 - (0 : ℝ)) := by
    intro M' hM'
    simp only [sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (by rw [hMcard]; exact gammaSet_le_card hM' : M.card ≤ M'.card)
  have hM_ge : gamma H ≤ PH.card + M.card := gamma_le_card_add_cover PH M hMcov
  let assign : W → W := fun h =>
    if hh : h ∈ M ∩ WH then h
    else if hh0 : h ∈ WH then Classical.choose (mem_closedNbhdSet.mp (hMcov hh0))
    else h
  have hassign_mem : ∀ h ∈ WH, assign h ∈ M := fun h hh => by
    dsimp only [assign]; split_ifs with h1
    · exact (mem_inter.mp h1).1
    · exact (Classical.choose_spec (mem_closedNbhdSet.mp (hMcov hh))).1
  have hassign_nbhd : ∀ h ∈ WH, h ∈ closedNbhd H (assign h) := fun h hh => by
    dsimp only [assign]; split_ifs with h1
    · exact self_mem_closedNbhd H h
    · exact (Classical.choose_spec (mem_closedNbhdSet.mp (hMcov hh))).2
  have hassign_self : ∀ h ∈ M ∩ WH, assign h = h := fun h hh => by simp only [assign, hh, dite_true]
  let part (i : W) := WH.filter (fun h => assign h = i)
  let C (i : W) := (D'.filter (fun q => q.1 ∈ part i)).image Prod.snd
  let U (i : W) := Finset.univ \ closedNbhdSet G (C i)
  -- For each i ∈ M, choose a max 2-packing u_i supported on U i ∩ WG!
  have hu_ex : ∀ i : W, ∃ u : V → ℕ, IsTwoPackingOn G (U i ∩ WG) u ∧ ∑ g : V, u g = rho2Set G (U i ∩ WG) := by
    intro i
    let S : Set ℕ := {k | ∃ w : V → ℕ, IsTwoPackingOn G (U i ∩ WG) w ∧ ∑ g ∈ U i ∩ WG, w g = k}
    have hSne : S.Nonempty := ⟨0, fun _ => 0, ⟨fun _ => by simp, fun _ _ => rfl⟩, by simp⟩
    have hmem : sSup S ∈ S := Nat.sSup_mem hSne (rho2Set_bddAbove G (U i ∩ WG))
    rcases hmem with ⟨w, hw, hsum⟩
    refine ⟨w, hw, ?_⟩
    have hsub : ∑ g : V, w g = ∑ g ∈ U i ∩ WG, w g := by
      symm; apply Finset.sum_subset (subset_univ _)
      intro g _ hg; exact hw.2 g hg
    rw [hsub, hsum]; rfl
  let uM (i : W) : V → ℕ := (hu_ex i).choose
  have huM_tp : ∀ i : W, IsTwoPackingOn G (U i ∩ WG) (uM i) := fun i => (hu_ex i).choose_spec.1
  have huM_sum : ∀ i : W, ∑ g : V, uM i g = rho2Set G (U i ∩ WG) := fun i => (hu_ex i).choose_spec.2
  have huM_WG : ∀ i : W, IsTwoPackingOn G WG (uM i) := fun i =>
    ⟨(huM_tp i).1, fun g hg => (huM_tp i).2 g (fun hmem => hg (mem_inter.mp hmem).2)⟩
  -- For each i ∈ M: 3*(m - |PG|) ≤ 3*|C i \ PG| + |U i ∩ WG| + rho2Set G (U i ∩ WG)
  have hpart3 : ∀ i ∈ M,
      3 * (m - (PG.card : ℝ)) ≤
      3 * (((C i) \ PG).card : ℝ) + (((U i) ∩ WG).card : ℝ) + (∑ g : V, (uM i g : ℝ)) := by
    intro i _
    obtain ⟨T, hTcov, hTcard⟩ := exists_min_cover G (U i ∩ WG)
    have hdomG : IsDomSet G (PG ∪ (C i \ PG) ∪ T) := by
      intro g _
      by_cases hgPG : g ∈ closedNbhdSet G PG
      · rcases mem_closedNbhdSet.mp hgPG with ⟨p, hp, hgp⟩
        exact mem_closedNbhdSet.mpr ⟨p, mem_union_left _ (mem_union_left _ hp), hgp⟩
      · have hgWG : g ∈ WG := mem_sdiff.mpr ⟨mem_univ g, hgPG⟩
        by_cases hgC : g ∈ closedNbhdSet G (C i)
        · rcases mem_closedNbhdSet.mp hgC with ⟨c, hc, hgc⟩
          by_cases hcPG : c ∈ PG
          · exfalso; exact hgPG (mem_closedNbhdSet.mpr ⟨c, hcPG, hgc⟩)
          · exact mem_closedNbhdSet.mpr ⟨c, mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hc, hcPG⟩)), hgc⟩
        · have hgUW : g ∈ U i ∩ WG := mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ g, hgC⟩, hgWG⟩
          rcases mem_closedNbhdSet.mp (hTcov hgUW) with ⟨t, ht, hgt⟩
          exact mem_closedNbhdSet.mpr ⟨t, mem_union_right _ ht, hgt⟩
    have hgam : gamma G ≤ PG.card + (C i \ PG).card + gammaSet G (U i ∩ WG) := by
      calc gamma G ≤ (PG ∪ (C i \ PG) ∪ T).card := gammaSet_le_card hdomG
        _ ≤ (PG ∪ (C i \ PG)).card + T.card := card_union_le _ _
        _ ≤ PG.card + (C i \ PG).card + T.card := Nat.add_le_add_right (card_union_le _ _) _
        _ = PG.card + (C i \ PG).card + gammaSet G (U i ∩ WG) := by rw [hTcard]
    have h3g := three_mul_gammaSet_le G (U i ∩ WG)
    have hnat : 3 * gamma G ≤ 3 * PG.card + 3 * (C i \ PG).card + (U i ∩ WG).card + rho2Set G (U i ∩ WG) := by omega
    have hreal : 3 * m ≤ 3 * (PG.card : ℝ) + 3 * (((C i) \ PG).card : ℝ) +
        (((U i) ∩ WG).card : ℝ) + (rho2Set G (U i ∩ WG) : ℝ) := by dsimp only [m]; exact_mod_cast hnat
    have hsum_eq : ∑ g : V, (uM i g : ℝ) = (rho2Set G (U i ∩ WG) : ℝ) := by exact_mod_cast huM_sum i
    linarith
  -- Apply j3_thinning_local to uM i for every i ∈ M, and combine with hpart3!
  set D3 : ℝ := (21 / 8 : ℝ) * A - J
  set R_const : ℝ := (21 / 4 : ℝ) * ((sliceG D BG).card : ℝ) + 4 * (a0_raw - (1 / 6 : ℝ) * wSum)
  have hper_i : ∀ i ∈ M,
      (3 * (m - (PG.card : ℝ)) * D3 * n - R_const) ≤
      D3 * n * (3 * (((C i) \ PG).card : ℝ) + (((U i) ∩ WG).card : ℝ)) +
      (5 / 4 : ℝ) * (∑ g : V, (uM i g : ℝ) * (n * min (((layerG D g).card : ℝ) / n) (1 - y))) := by
    intro i hi
    have hloc := j3_thinning_local hD hn hPG (PH := PH) (huM_WG i) hJ hJ_le hJ_adm
    have hp3 := mul_le_mul_of_nonneg_left (hpart3 i hi) (mul_pos hD3_pos hn_pos).le
    dsimp only [D3, R_const] at *
    linarith
  have hsum_i := Finset.sum_le_sum hper_i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
  -- Bound ∑_{i ∈ M} |C i \ PG| ≤ |BG × WH| + |WG × WH| and ∑_{i ∈ M} |U i ∩ WG| ≤ |WG × BH| + |WG × WH|!
  have hsumC : ∑ i ∈ M, (((C i) \ PG).card : ℝ) ≤
      ((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) := by
    have hnat : ∑ i ∈ M, ((C i) \ PG).card ≤
        (D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card +
        (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card := by
      have h1 : ∀ i ∈ M, ((C i) \ PG).card ≤ (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).card := by
        intro i _
        have hsub : (C i) \ PG ⊆ (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).image Prod.snd := by
          intro g hg; rcases mem_image.mp (mem_sdiff.mp hg).1 with ⟨q, hq, rfl⟩
          exact mem_image.mpr ⟨q, mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2,
            (mem_sdiff.mp hg).2⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hdisj : Set.PairwiseDisjoint (M : Set W)
          (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)) := by
        intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
        exact hne ((mem_filter.mp (mem_filter.mp h1).2.1).2.symm.trans
          (mem_filter.mp (mem_filter.mp h2).2.1).2)
      have hbi_sub : M.biUnion (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)) ⊆
          D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG) := by
        intro q hq; rcases mem_biUnion.mp hq with ⟨i, _, hqi⟩
        exact mem_filter.mpr ⟨(mem_filter.mp hqi).1, (mem_filter.mp (mem_filter.mp hqi).2.1).1,
          (mem_filter.mp hqi).2.2⟩
      have hswap_eq : (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG)).card =
          (D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card +
          (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card := by
        rw [card_filter_swap]
        have hdisj2 : Disjoint (D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH))
            (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h2).2.1).2 (mem_sdiff.mp (mem_filter.mp h1).2.1).1
        rw [← Finset.card_union_of_disjoint hdisj2]
        congr 1; ext p; simp only [BG, WG, mem_union, mem_filter, mem_sdiff, mem_univ, true_and, Prod.swap]
        constructor
        · intro ⟨hpD, hp2, hp1⟩
          by_cases hN : p.1 ∈ closedNbhdSet G PG
          · exact Or.inl ⟨hpD, ⟨hN, hp1⟩, hp2⟩
          · exact Or.inr ⟨hpD, hN, hp2⟩
        · rintro (⟨hpD, ⟨_, hp1⟩, hp2⟩ | ⟨hpD, hN, hp2⟩)
          · exact ⟨hpD, hp2, hp1⟩
          · exact ⟨hpD, hp2, fun hPG1 => hN (subset_closedNbhdSet G PG hPG1)⟩
      calc ∑ i ∈ M, ((C i) \ PG).card
          ≤ ∑ i ∈ M, (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).card := Finset.sum_le_sum h1
        _ = (M.biUnion (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG))).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG)).card := Finset.card_le_card hbi_sub
        _ = _ := hswap_eq
    exact_mod_cast hnat
  -- Per-vertex miss count bound via weighted_replacement:
  have hmiss_g : ∀ g ∈ WG, ((M.filter (fun i => g ∉ closedNbhdSet G (C i))).card : ℝ) ≤
      ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) := by
    intro g _
    have hwr := weighted_replacement hD' PH M (fun _ => (0 : ℝ)) (fun _ => le_refl 0)
      (fun _ => by norm_num) hMmin assign hassign_mem hassign_nbhd hassign_self g
    simp only [sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hwr
    have hsub : D'.filter (fun q => q.2 = g ∧ q.1 ∉ PH ∧ q.1 ∉ M ∩ WH) ⊆
        D'.filter (fun q => q.2 = g ∧ q.1 ∉ PH) :=
      fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1, (mem_filter.mp hq).2.2.1⟩
    have hcard_le : ((D'.filter (fun q => q.2 = g ∧ q.1 ∉ PH ∧ q.1 ∉ M ∩ WH)).card : ℝ) ≤
        ((D'.filter (fun q => q.2 = g ∧ q.1 ∉ PH)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hsw : (D'.filter (fun q => q.2 = g ∧ q.1 ∉ PH)).card =
        (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card := by rw [card_filter_swap]; rfl
    rw [hsw] at hcard_le; linarith
  have hsumU : ∑ i ∈ M, (((U i) ∩ WG).card : ℝ) ≤
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) := by
    have hreidx : ∑ i ∈ M, (((U i) ∩ WG).card : ℝ) =
        ∑ g ∈ WG, ((M.filter (fun i => g ∉ closedNbhdSet G (C i))).card : ℝ) := by
      have hnat : ∑ i ∈ M, ((U i) ∩ WG).card =
          ∑ g ∈ WG, (M.filter (fun i => g ∉ closedNbhdSet G (C i))).card := by
        calc ∑ i ∈ M, ((U i) ∩ WG).card
            = ∑ i ∈ M, ∑ g ∈ WG, if g ∉ closedNbhdSet G (C i) then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_boole]; congr 1; ext g
                simp only [U, mem_inter, mem_sdiff, mem_univ, true_and, mem_filter]; tauto
          _ = ∑ g ∈ WG, ∑ i ∈ M, if g ∉ closedNbhdSet G (C i) then 1 else 0 := Finset.sum_comm
          _ = ∑ g ∈ WG, (M.filter (fun i => g ∉ closedNbhdSet G (C i))).card := by
                refine Finset.sum_congr rfl fun g _ => ?_; rw [Finset.sum_boole]; rfl
      exact_mod_cast hnat
    rw [hreidx]
    have h1 := Finset.sum_le_sum hmiss_g
    have hWG_eq : ∑ g ∈ WG, ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) =
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ) := by
      have hnat : ∑ g ∈ WG, (D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card =
          (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card +
          (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card := by
        have hdisj1 : Set.PairwiseDisjoint (WG : Set V)
            (fun g => D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)) := by
          intro g₁ _ g₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          exact hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
        have hdisj2 : Disjoint (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH))
            (D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h2).2.2).2 (mem_sdiff.mp (mem_filter.mp h1).2.2).1
        rw [← Finset.card_biUnion hdisj1, ← Finset.card_union_of_disjoint hdisj2]
        congr 1; ext p; simp only [BH, WH, mem_biUnion, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        constructor
        · rintro ⟨g, hgWG, hpD, rfl, hpnot⟩
          by_cases hN : p.2 ∈ closedNbhdSet H PH
          · exact Or.inl ⟨hpD, hgWG, hN, hpnot⟩
          · exact Or.inr ⟨hpD, hgWG, hN⟩
        · rintro (⟨hpD, hgWG, _, hpnot⟩ | ⟨hpD, hgWG, hN⟩)
          · exact ⟨p.1, hgWG, hpD, rfl, hpnot⟩
          · exact ⟨p.1, hgWG, hpD, rfl, fun hpPH => hN (subset_closedNbhdSet H PH hpPH)⟩
      exact_mod_cast hnat
    linarith
  -- Bound ∑_{i ∈ M} ∑_{g : V} uM i g * n * τ_g ≤ 2 * n * wSum!
  have hsum_t' : ∑ i ∈ M, ∑ g : V, (uM i g : ℝ) * (n * min (((layerG D g).card : ℝ) / n) (1 - y)) ≤
      2 * n * wSum := by
    rw [Finset.sum_comm]
    have hsub_WG : ∑ g : V, ∑ i ∈ M, (uM i g : ℝ) * (n * min (((layerG D g).card : ℝ) / n) (1 - y)) =
        ∑ g ∈ WG, (∑ i ∈ M, (uM i g : ℝ)) * (n * min (((layerG D g).card : ℝ) / n) (1 - y)) := by
      have h1 : ∀ g : V, ∑ i ∈ M, (uM i g : ℝ) * (n * min (((layerG D g).card : ℝ) / n) (1 - y)) =
          (∑ i ∈ M, (uM i g : ℝ)) * (n * min (((layerG D g).card : ℝ) / n) (1 - y)) :=
        fun g => (Finset.sum_mul M _ _).symm
      simp_rw [h1]
      symm; apply Finset.sum_subset (subset_univ WG)
      intro g _ hgNot
      have hz : ∑ i ∈ M, (uM i g : ℝ) = 0 := Finset.sum_eq_zero fun i _ => by
        rw [(huM_WG i).2 g hgNot]; simp
      rw [hz, zero_mul]
    rw [hsub_WG]
    have hpt_u : ∀ g ∈ WG, ∑ i ∈ M, (uM i g : ℝ) ≤
        2 * ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ) := by
      intro g hg
      have h1 : ∑ i ∈ M, (uM i g : ℝ) ≤
          2 * ((M.filter (fun i => g ∉ closedNbhdSet G (C i))).card : ℝ) := by
        have hnat : ∑ i ∈ M, uM i g ≤ 2 * (M.filter (fun i => g ∉ closedNbhdSet G (C i))).card := by
          calc ∑ i ∈ M, uM i g
              ≤ ∑ i ∈ M, if g ∉ closedNbhdSet G (C i) then 2 else 0 := by
                  apply Finset.sum_le_sum; intro i _
                  by_cases hnot : g ∉ closedNbhdSet G (C i)
                  · rw [if_pos hnot]; exact (huM_tp i).1.le_two g
                  · rw [if_neg hnot]
                    have hgC : g ∈ closedNbhdSet G (C i) := Classical.not_not.mp hnot
                    have hnotU : g ∉ U i ∩ WG := fun hm => (mem_sdiff.mp (mem_inter.mp hm).1).2 hgC
                    rw [(huM_tp i).2 g hnotU]
            _ = 2 * (M.filter (fun i => g ∉ closedNbhdSet G (C i))).card := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        exact_mod_cast hnat
      linarith [hmiss_g g hg]
    calc ∑ g ∈ WG, (∑ i ∈ M, (uM i g : ℝ)) * (n * min (((layerG D g).card : ℝ) / n) (1 - y))
        ≤ ∑ g ∈ WG, (2 * ((D.filter (fun p => p.1 = g ∧ p.2 ∉ PH)).card : ℝ)) *
            (n * min (((layerG D g).card : ℝ) / n) (1 - y)) :=
          Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (hpt_u g hg)
            (mul_nonneg hn_pos.le (le_min (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by linarith)))
      _ = 2 * n * wSum := by
          dsimp only [wSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
  -- Replace |M| on the left by n - |PH| (valid whether the coefficient is ≥ 0 or < 0!).
  have hM_ge_r : n - (PH.card : ℝ) ≤ (M.card : ℝ) := by
    have : n ≤ (PH.card : ℝ) + (M.card : ℝ) := by dsimp only [n]; exact_mod_cast hM_ge
    linarith
  have hRHS_nn : 0 ≤ D3 * n * (3 * (((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) +
      (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ))) + (5 / 2 : ℝ) * n * wSum := by
    have hw_nn : 0 ≤ wSum := Finset.sum_nonneg fun g _ =>
      mul_nonneg (Nat.cast_nonneg _) (le_min (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by linarith))
    positivity
  have hLHS_le : (n - (PH.card : ℝ)) * (3 * (m - (PG.card : ℝ)) * D3 * n - R_const) ≤
      D3 * n * (3 * (((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) +
        (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ))) + (5 / 2 : ℝ) * n * wSum := by
    by_cases hcoef : 0 ≤ 3 * (m - (PG.card : ℝ)) * D3 * n - R_const
    · have h1 : (n - (PH.card : ℝ)) * (3 * (m - (PG.card : ℝ)) * D3 * n - R_const) ≤
          (M.card : ℝ) * (3 * (m - (PG.card : ℝ)) * D3 * n - R_const) :=
        mul_le_mul_of_nonneg_right hM_ge_r hcoef
      have h2 : ∑ i ∈ M, (3 * (((C i) \ PG).card : ℝ) + (((U i) ∩ WG).card : ℝ)) ≤
          3 * (((D.filter (fun p => p.1 ∈ BG ∧ p.2 ∈ WH)).card : ℝ) +
            ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) +
          (((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ BH)).card : ℝ) +
            ((D.filter (fun p => p.1 ∈ WG ∧ p.2 ∈ WH)).card : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hD3_pos hn_pos).le
      linarith
    · push_neg at hcoef
      have hny_nn : 0 ≤ n - (PH.card : ℝ) := by
        have : PH.card ≤ gamma H := packing_le_gammaSet (subset_univ PH) hPH
        have : (PH.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast this
        linarith
      have hneg := mul_nonpos_of_nonneg_of_nonpos hny_nn hcoef.le
      linarith
  dsimp only [D3, R_const] at hLHS_le ⊢
  linarith

end ThinningJ3

end Vizing
