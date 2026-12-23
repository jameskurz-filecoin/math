module

public import Vizing.Thinning

@[expose] public section

/-!
# Layer 5c: Main Thinning & Small-Ratio Inequalities (Eqs. 25 & 27 of `codex_round4.md`)

Uses the pure finite-sum deterministic expectation engine `evalThin` from `Vizing.Thinning`
to prove:
1. `two_packing_thinning_eq25` (Eq. 25): for every 2-packing function `u` supported in `W_G`
   and every `0 < q ≤ 1/2`,
   `q(1 - q) L_u + q^2 T_u ≤ a_0 - (1 - 2q) n f + 2 q |D ∩ (B_G × W)|`.
2. `small_ratio_two_packing_bound` (Section 7):
   `3 * |D| ≥ (2 - x) * m * n + (2 - x) * m * ρ₂(H) / 4`, i.e., `3c ≥ 2 - x + (2 - x) y₂ / 2`.
-/

namespace Vizing

open Finset

section Inequalities

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Eq. (25) of `codex_round4.md` (exact unnormalized form):**
For any packing `PG` in `G`, any 2-packing function `u` supported in `WG = V \ N[PG]`,
and any `0 ≤ q ≤ 1/2`:
`q(1 - q) L_u + q^2 T_u + (1 - 2q) * n * ∑_{g ∈ WG} φ_{A,2}(|D_g|/n) ≤ a₀ + 2 q |D ∩ (B_G × W)|`,
where `L_u = ∑_g u(g) |D ∩ ((N[g] ∩ WG) × W)|`, `T_u = ∑_g u(g) |D_g|`, and
`a₀ = 3 |D| - 2 m n + m ρ(H) - n |PG| - ∑_{p ∈ PG} (ellG p + kayG p)`. -/
theorem two_packing_thinning_eq25
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hn : 0 < gamma H)
    {PG : Finset V} (hPG : IsPacking G PG)
    {u : V → ℕ} (hu : IsTwoPackingOn G (Finset.univ \ closedNbhdSet G PG) u)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    let n : ℝ := (gamma H : ℝ)
    let A : ℝ := 2 - (rho H : ℝ) / n
    let BG := closedNbhdSet G PG \ PG
    let WG := Finset.univ \ closedNbhdSet G PG
    let L_u : ℝ := ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ)
    let T_u : ℝ := ∑ g : V, (u g : ℝ) * ((layerG D g).card : ℝ)
    let a0 : ℝ := 3 * (D.card : ℝ) - 2 * (gamma G : ℝ) * n + (gamma G : ℝ) * (rho H : ℝ) -
        n * (PG.card : ℝ) - (∑ p ∈ PG, ellG (G := G) (H := H) D p) -
        (∑ p ∈ PG, kayG (G := G) (H := H) D p)
    q * (1 - q) * L_u + q ^ 2 * T_u +
      (1 - 2 * q) * n * (∑ g ∈ WG, phi A 2 (((layerG D g).card : ℝ) / n)) ≤
      a0 + 2 * q * ((sliceG D BG).card : ℝ) := by
  classical
  intro n A BG WG L_u T_u a0
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hrho_le : (rho H : ℝ) ≤ n := Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ)
  have hA_pos : 0 < A := by
    dsimp only [A]
    have : (rho H : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hrho_le
    linarith
  have hAn : A * n = 2 * n - (rho H : ℝ) := by
    dsimp only [A]; rw [sub_mul, div_mul_cancel₀ _ hn_ne]
  -- Step 1: Eq. (8) for EVERY subset Z ⊆ WG!
  have heq8 : ∀ Z : Finset V, Z ⊆ WG →
      2 * ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ) +
      ((sliceG D Z).card : ℝ) - A * n * (Z.card : ℝ) +
      n * (∑ g ∈ WG \ closedNbhdSet G Z, phi A 2 (((layerG D g).card : ℝ) / n)) ≤ a0 := by
    intro Z hZsub
    have hpot := general_potential_ineq hD hn (PG ∪ Z) 2 (le_refl 2) A hA_pos (admissible_A2 hn)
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
        ext q
        simp only [sliceG, WG, mem_union, mem_filter, mem_inter, mem_sdiff, mem_univ, true_and,
          mem_closedNbhdSet]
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
      ext g
      simp only [WG, mem_sdiff, mem_univ, true_and, mem_closedNbhdSet, mem_union]
      constructor
      · intro h; refine ⟨fun ⟨p, hp, hgp⟩ => h ⟨p, Or.inl hp, hgp⟩, fun ⟨z, hz, hgz⟩ => h ⟨z, Or.inr hz, hgz⟩⟩
      · rintro ⟨h1, h2⟩ ⟨x, hxPG | hxZ, hgx⟩
        · exact h1 ⟨x, hxPG, hgx⟩
        · exact h2 ⟨x, hxZ, hgx⟩
    -- Express ellG and kayG sums on PG:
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
    dsimp only at hpot
    change A * n * ((gamma G : ℝ) - ((PG ∪ Z).card : ℝ)) +
        (2 : ℝ) * ((sliceG D (closedNbhdSet G (PG ∪ Z))).card : ℝ) +
        ((sliceG D (PG ∪ Z)).card : ℝ) +
        n * ∑ g ∈ Finset.univ \ closedNbhdSet G (PG ∪ Z), phi A 2 (((layerG D g).card : ℝ) / n) ≤
      ((2 : ℝ) + 1) * (D.card : ℝ) at hpot
    rw [hcard_PGZ, hslice_PGZ, hslice_NPGZ, hV0_eq] at hpot
    dsimp only [a0]
    nlinarith
  -- Step 2: Decompose 2-packing u into thinning components cs!
  obtain ⟨cs, hcs_sub, hcs_disj, hcs_edge, hwt_u, hnoncov_lb, hcov_bound⟩ :=
    exists_two_packing_decomp G hu
  -- Apply evalThin_mono to Eq. (8)!
  have hexp_le :
      evalThin q cs (fun Z =>
        2 * ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ) +
        ((sliceG D Z).card : ℝ) - A * n * (Z.card : ℝ) +
        n * (∑ g ∈ WG \ closedNbhdSet G Z, phi A 2 (((layerG D g).card : ℝ) / n))) ≤ a0 := by
    rw [← evalThin_const q cs a0]
    apply evalThin_mono hq0 hq1 cs
    intro Z hZ
    have hZsub : Z ⊆ WG := by
      intro v hv
      obtain ⟨c, hc, hvc⟩ := hZ v hv
      exact hcs_sub c hc hvc
    exact heq8 Z hZsub
  -- Rewrite each of the 4 terms as finite sums over vertices!
  have hterm1 : ∀ Z : Finset V,
      ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ) =
      ∑ v ∈ WG, ((layerG D v).card : ℝ) * (if v ∈ closedNbhdSet G Z then (1 : ℝ) else 0) := by
    intro Z
    rw [← sum_card_layerG D (closedNbhdSet G Z ∩ WG), Nat.cast_sum]
    have h1 : closedNbhdSet G Z ∩ WG = WG.filter (fun v => v ∈ closedNbhdSet G Z) := by
      ext v; simp [and_comm]
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hterm2 : ∀ Z : Finset V,
      ((sliceG D Z).card : ℝ) =
      ∑ v : V, ((layerG D v).card : ℝ) * (if v ∈ Z then (1 : ℝ) else 0) := by
    intro Z
    rw [← sum_card_layerG D Z, Nat.cast_sum]
    have h1 : Z = Finset.univ.filter (fun v => v ∈ Z) := by ext v; simp
    conv_lhs => rw [h1]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hterm3 : ∀ Z : Finset V,
      (Z.card : ℝ) = ∑ v : V, (if v ∈ Z then (1 : ℝ) else 0) := by
    intro Z
    rw [Finset.sum_boole]
    congr 1; congr 1; ext v; simp
  have hterm4 : ∀ Z : Finset V,
      (∑ g ∈ WG \ closedNbhdSet G Z, phi A 2 (((layerG D g).card : ℝ) / n)) =
      ∑ g ∈ WG, phi A 2 (((layerG D g).card : ℝ) / n) *
        (if g ∈ closedNbhdSet G Z then (0 : ℝ) else 1) := by
    intro Z
    have h1 : WG \ closedNbhdSet G Z = WG.filter (fun g => g ∉ closedNbhdSet G Z) := by
      ext g; simp [mem_sdiff, mem_filter]
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> ring
  -- Evaluate each expectation using evalThin linearity + evalThin_mem + evalThin_not_covered!
  have hE_Z : evalThin q cs (fun Z => (Z.card : ℝ)) = q * (∑ v : V, (u v : ℝ)) := by
    simp_rw [hterm3]
    rw [evalThin_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [evalThin_mem q v cs hcs_disj (fun c hc g₁ g₂ h => (hcs_edge c hc g₁ g₂ h).1)]
    have h1 : (cs.map (fun c => (c.weight v : ℝ))).sum = (u v : ℝ) := by
      rw [← hwt_u v, Nat.cast_list_sum, List.map_map]; rfl
    rw [h1]
  have hE_sliceZ : evalThin q cs (fun Z => ((sliceG D Z).card : ℝ)) = q * T_u := by
    simp_rw [hterm2]
    rw [evalThin_sum]
    dsimp only [T_u]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [evalThin_mul_const, evalThin_mem q v cs hcs_disj (fun c hc g₁ g₂ h => (hcs_edge c hc g₁ g₂ h).1)]
    have h1 : (cs.map (fun c => (c.weight v : ℝ))).sum = (u v : ℝ) := by
      rw [← hwt_u v, Nat.cast_list_sum, List.map_map]; rfl
    rw [h1]; ring
  have hE_cov :
      (2 * q - q ^ 2) * L_u + q ^ 2 * T_u ≤
      evalThin q cs (fun Z => 2 * ((sliceG D (closedNbhdSet G Z ∩ WG)).card : ℝ)) := by
    simp_rw [hterm1]
    rw [evalThin_mul_const, evalThin_sum, Finset.mul_sum]
    have hpt : ∀ v ∈ WG,
        ((layerG D v).card : ℝ) * ((2 * q - q ^ 2) * ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) + q ^ 2 * (u v : ℝ)) ≤
        2 * evalThin q cs (fun Z => ((layerG D v).card : ℝ) * (if v ∈ closedNbhdSet G Z then (1 : ℝ) else 0)) := by
      intro v _
      rw [evalThin_mul_const]
      have hcomp : evalThin q cs (fun Z => if v ∈ closedNbhdSet G Z then (1 : ℝ) else 0) =
          1 - evalThin q cs (fun Z => if v ∈ closedNbhdSet G Z then (0 : ℝ) else 1) := by
        have h1 : (fun Z => if v ∈ closedNbhdSet G Z then (1 : ℝ) else 0) =
            (fun Z => (1 : ℝ) - (if v ∈ closedNbhdSet G Z then (0 : ℝ) else 1)) := by
          ext Z; split_ifs <;> ring
        rw [h1, evalThin_sub, evalThin_const]
      rw [hcomp, evalThin_not_covered]
      have hb := hcov_bound q v hq0 hq1
      have hnn : (0 : ℝ) ≤ ((layerG D v).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_le := Finset.sum_le_sum hpt
    -- Simplify LHS sum = (2q - q^2) * L_u + q^2 * T_u!
    have hlhs_eq :
        ∑ v ∈ WG, ((layerG D v).card : ℝ) *
          ((2 * q - q ^ 2) * ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) + q ^ 2 * (u v : ℝ)) =
        (2 * q - q ^ 2) * L_u + q ^ 2 * T_u := by
      have h1 : ∀ v ∈ WG,
          ((layerG D v).card : ℝ) *
            ((2 * q - q ^ 2) * ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) + q ^ 2 * (u v : ℝ)) =
          (2 * q - q ^ 2) * (((layerG D v).card : ℝ) * (∑ g ∈ closedNbhd G v, (u g : ℝ))) +
          q ^ 2 * ((u v : ℝ) * ((layerG D v).card : ℝ)) := by
        intro v _; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      · congr 1
        -- Swap double sum: ∑_{v ∈ WG} |D_v| ∑_{g ∈ N[v]} u(g) = ∑_{g : V} u(g) |sliceG D (N[g] ∩ WG)|!
        dsimp only [L_u]
        calc ∑ v ∈ WG, ((layerG D v).card : ℝ) * ∑ g ∈ closedNbhd G v, (u g : ℝ)
            = ∑ v ∈ WG, ∑ g : V, if g ∈ closedNbhd G v then (u g : ℝ) * ((layerG D v).card : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.mul_sum, ← Finset.sum_filter]
                have hfeq : Finset.univ.filter (fun g => g ∈ closedNbhd G v) = closedNbhd G v := by ext g; simp
                rw [hfeq]; refine Finset.sum_congr rfl fun g _ => mul_comm _ _
          _ = ∑ g : V, ∑ v ∈ WG, if g ∈ closedNbhd G v then (u g : ℝ) * ((layerG D v).card : ℝ) else 0 :=
                Finset.sum_comm
          _ = ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ) := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [← sum_card_layerG D (closedNbhd G g ∩ WG), Nat.cast_sum, Finset.mul_sum]
                have hfeq : closedNbhd G g ∩ WG = WG.filter (fun v => g ∈ closedNbhd G v) := by
                  ext v; simp only [mem_inter, mem_filter]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, mem_closedNbhd_comm.mp h1⟩,
                    fun ⟨h1, h2⟩ => ⟨mem_closedNbhd_comm.mp h2, h1⟩⟩
                rw [hfeq, Finset.sum_filter]
      · congr 1
        dsimp only [T_u]
        have hzero : ∀ v : V, v ∉ WG → (u v : ℝ) * ((layerG D v).card : ℝ) = 0 := by
          intro v hv; rw [hu.2 v hv]; simp
        exact (Finset.sum_subset (subset_univ WG) (fun v _ hv => hzero v hv))
    rw [hlhs_eq, ← Finset.mul_sum] at hsum_le
    dsimp only [L_u] at hsum_le
    rw [Finset.mul_sum] at hsum_le
    exact hsum_le
  have hE_phi :
      (1 - 2 * q) * (∑ g ∈ WG, phi A 2 (((layerG D g).card : ℝ) / n)) ≤
      evalThin q cs (fun Z => ∑ g ∈ WG \ closedNbhdSet G Z, phi A 2 (((layerG D g).card : ℝ) / n)) := by
    simp_rw [hterm4]
    rw [evalThin_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    rw [evalThin_mul_const, evalThin_not_covered]
    have hphi_nn : 0 ≤ phi A 2 (((layerG D g).card : ℝ) / n) :=
      phi_nonneg hA_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have hlb := hnoncov_lb q g hq0 hq1
    nlinarith
  -- Step 3: Eq. (3) lower bound on A * n * ∑ u(g): A * n * ∑ u(g) ≤ L_u + T_u + 2 * |sliceG D BG|!
  have hAn_u : A * n * (∑ v : V, (u v : ℝ)) ≤ L_u + T_u + 2 * ((sliceG D BG).card : ℝ) := by
    have hpt : ∀ g : V, (u g : ℝ) * (A * n) ≤
        (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ) +
        (u g : ℝ) * ((layerG D g).card : ℝ) +
        (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ) := by
      intro g
      by_cases hgWG : g ∈ WG
      · -- Since g ∈ WG = V \ N[PG], N[g] is disjoint from PG, so N[g] = (N[g] ∩ WG) ∪ (N[g] ∩ BG)!
        have hdisj : Disjoint (sliceG D (closedNbhd G g ∩ WG)) (sliceG D (closedNbhd G g ∩ BG)) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp h1).2).2).2
            (mem_sdiff.mp (mem_inter.mp (mem_filter.mp h2).2).2).1
        have hunion : sliceG D (closedNbhd G g ∩ WG) ∪ sliceG D (closedNbhd G g ∩ BG) =
            sliceG D (closedNbhd G g) := by
          ext q; simp only [sliceG, WG, BG, mem_union, mem_filter, mem_inter, mem_sdiff, mem_univ, true_and]
          constructor
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hNPG : q.1 ∈ closedNbhdSet G PG
            · refine Or.inr ⟨h1, h2, hNPG, ?_⟩
              intro hqPG
              exact (mem_sdiff.mp hgWG).2 (mem_closedNbhdSet.mpr ⟨q.1, hqPG, mem_closedNbhd_comm.mp h2⟩)
            · exact Or.inl ⟨h1, h2, hNPG⟩
        have hsplit : ((sliceG D (closedNbhd G g)).card : ℝ) =
            ((sliceG D (closedNbhd G g ∩ WG)).card : ℝ) + ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ) := by
          exact_mod_cast (by rw [← hunion, Finset.card_union_of_disjoint hdisj] :
            (sliceG D (closedNbhd G g)).card =
              (sliceG D (closedNbhd G g ∩ WG)).card + (sliceG D (closedNbhd G g ∩ BG)).card)
        have hkay := kayG_nonneg hD g
        unfold kayG at hkay
        have hnn : (0 : ℝ) ≤ (u g : ℝ) := Nat.cast_nonneg _
        nlinarith
      · rw [hu.2 g hgWG]; simp
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun g _ => hpt g
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    -- Bound ∑_g u(g) * |sliceG D (N[g] ∩ BG)| ≤ 2 * |sliceG D BG|!
    have hBG_ub : ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ) ≤
        2 * ((sliceG D BG).card : ℝ) := by
      have hswap : ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ) =
          ∑ v ∈ BG, ((layerG D v).card : ℝ) * ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) := by
        calc ∑ g : V, (u g : ℝ) * ((sliceG D (closedNbhd G g ∩ BG)).card : ℝ)
            = ∑ g : V, ∑ v ∈ BG, if g ∈ closedNbhd G v then (u g : ℝ) * ((layerG D v).card : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [← sum_card_layerG D (closedNbhd G g ∩ BG), Nat.cast_sum, Finset.mul_sum]
                have hfeq : closedNbhd G g ∩ BG = BG.filter (fun v => g ∈ closedNbhd G v) := by
                  ext v; simp only [mem_inter, mem_filter]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, mem_closedNbhd_comm.mp h1⟩,
                    fun ⟨h1, h2⟩ => ⟨mem_closedNbhd_comm.mp h2, h1⟩⟩
                rw [hfeq, Finset.sum_filter]
          _ = ∑ v ∈ BG, ∑ g : V, if g ∈ closedNbhd G v then (u g : ℝ) * ((layerG D v).card : ℝ) else 0 :=
                Finset.sum_comm
          _ = ∑ v ∈ BG, ((layerG D v).card : ℝ) * ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter]
                have hfeq : Finset.univ.filter (fun g => g ∈ closedNbhd G v) = closedNbhd G v := by ext g; simp
                rw [hfeq]; refine Finset.sum_congr rfl fun g _ => mul_comm _ _
      rw [hswap, ← sum_card_layerG D BG, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have h2 : ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hu.1 v
      have hnn : (0 : ℝ) ≤ ((layerG D v).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    dsimp only [L_u, T_u] at hsum ⊢
    nlinarith
  -- Step 4: Expand hexp_le using linearity and combine!
  rw [evalThin_add, evalThin_sub, evalThin_add, evalThin_mul_const, evalThin_mul_const,
      evalThin_mul_const] at hexp_le
  rw [evalThin_mul_const] at hE_cov
  rw [hE_sliceZ, hE_Z] at hexp_le
  nlinarith

/-- **Section 7 Small-Ratio 2-Packing Bound (`3c ≥ 2 - x + (2 - x) y₂ / 2`):**
For any dominating set `D` of `G □ H` with `γ(G) > 0`:
`4 * (2 * γ(G) - ρ(G)) * γ(H) + (2 * γ(G) - ρ(G)) * ρ₂(H) ≤ 12 * |D|`. -/
theorem small_ratio_two_packing_bound
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (hm : 0 < gamma G) :
    4 * (2 * (gamma G : ℝ) - (rho G : ℝ)) * (gamma H : ℝ) +
      (2 * (gamma G : ℝ) - (rho G : ℝ)) * (rho2 H : ℝ) ≤ 12 * (D.card : ℝ) := by
  classical
  -- Apply general_potential_ineq in transposed direction (H, G, D') with j = 2, J = 2 - ρ(G)/γ(G)!
  let D' : Finset (W × V) := D.image Prod.swap
  have hD'card : D'.card = D.card := Finset.card_image_of_injective D Prod.swap_injective
  have hD' : IsDomSet (boxProd H G) D' := by
    intro ⟨h, g⟩ _
    rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
    · exact mem_closedNbhdSet.mpr ⟨(h, g'), mem_image.mpr ⟨(g', h), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inl ⟨rfl, mem_closedNbhd_comm.mp hg'⟩)⟩
    · exact mem_closedNbhdSet.mpr ⟨(h', g), mem_image.mpr ⟨(g, h'), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inr ⟨mem_closedNbhd_comm.mp hh', rfl⟩)⟩
  set m : ℝ := (gamma G : ℝ)
  set Ax : ℝ := 2 - (rho G : ℝ) / m
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hrho_le : (rho G : ℝ) ≤ m := Nat.cast_le.mpr (rhoSet_le_gammaSet G Finset.univ)
  have hAx_pos : 0 < Ax := by
    dsimp only [Ax]
    have : (rho G : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hrho_le
    linarith
  have hAxm : Ax * m = 2 * m - (rho G : ℝ) := by
    dsimp only [Ax]; rw [sub_mul, div_mul_cancel₀ _ hm_ne]
  -- Extract a maximizing 2-packing function u on H achieving sum = rho2 H!
  let S2 := { k : ℕ | ∃ u : W → ℕ, IsTwoPackingOn H Finset.univ u ∧ ∑ h ∈ Finset.univ, u h = k }
  have hneS2 : S2.Nonempty := ⟨0, fun _ => 0, ⟨fun _ => by simp, fun _ _ => rfl⟩, by simp⟩
  obtain ⟨u, hu, hu_sum⟩ := Nat.sSup_mem hneS2 (rho2Set_bddAbove H Finset.univ)
  obtain ⟨cs, _, hcs_disj, hcs_edge, hwt_u, _, hcov_bound⟩ := exists_two_packing_decomp H hu
  -- For EVERY Z ⊆ W, dropping the nonnegative potential from general_potential_ineq gives:
  have hZ_ineq : ∀ Z : Finset W,
      Ax * m * ((gamma H : ℝ) - (Z.card : ℝ)) +
      2 * ((sliceG D' (closedNbhdSet H Z)).card : ℝ) + ((sliceG D' Z).card : ℝ) ≤ 3 * (D'.card : ℝ) := by
    intro Z
    have hpot := general_potential_ineq hD' hm Z 2 (le_refl 2) Ax hAx_pos (admissible_A2 hm)
    have hphi_nn : 0 ≤ m * ∑ h ∈ Finset.univ \ closedNbhdSet H Z, phi Ax 2 (((layerG D' h).card : ℝ) / m) :=
      mul_nonneg hm_pos.le (Finset.sum_nonneg fun h _ =>
        phi_nonneg hAx_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) hm_pos.le))
    dsimp only at hpot
    change Ax * m * ((gamma H : ℝ) - (Z.card : ℝ)) +
        (2 : ℝ) * ((sliceG D' (closedNbhdSet H Z)).card : ℝ) +
        ((sliceG D' Z).card : ℝ) +
        m * ∑ h ∈ Finset.univ \ closedNbhdSet H Z, phi Ax 2 (((layerG D' h).card : ℝ) / m) ≤
      ((2 : ℝ) + 1) * (D'.card : ℝ) at hpot
    linarith
  -- Apply evalThin (1/2) cs to hZ_ineq!
  set q : ℝ := 1 / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; norm_num
  have hq1 : q ≤ 1 / 2 := le_refl _
  have hexp :
      evalThin q cs (fun Z =>
        Ax * m * ((gamma H : ℝ) - (Z.card : ℝ)) +
        2 * ((sliceG D' (closedNbhdSet H Z)).card : ℝ) + ((sliceG D' Z).card : ℝ)) ≤
      3 * (D'.card : ℝ) := by
    rw [← evalThin_const q cs (3 * (D'.card : ℝ))]
    exact evalThin_mono hq0 hq1 cs fun Z _ => hZ_ineq Z
  -- Compute expectations at q = 1/2!
  let L_u : ℝ := ∑ h : W, (u h : ℝ) * ((sliceG D' (closedNbhd H h)).card : ℝ)
  let T_u : ℝ := ∑ h : W, (u h : ℝ) * ((layerG D' h).card : ℝ)
  have hsum_u : ∑ h : W, (u h : ℝ) = (rho2 H : ℝ) := by exact_mod_cast hu_sum
  have hE_Z : evalThin q cs (fun Z => (Z.card : ℝ)) = q * (rho2 H : ℝ) := by
    have ht : ∀ Z : Finset W, (Z.card : ℝ) = ∑ h : W, (if h ∈ Z then (1 : ℝ) else 0) := by
      intro Z; rw [Finset.sum_boole]; congr 1; congr 1; ext h; simp
    simp_rw [ht]
    rw [evalThin_sum, ← hsum_u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [evalThin_mem q h cs hcs_disj (fun c hc g₁ g₂ h' => (hcs_edge c hc g₁ g₂ h').1)]
    have h1 : (cs.map (fun c => (c.weight h : ℝ))).sum = (u h : ℝ) := by
      rw [← hwt_u h, Nat.cast_list_sum, List.map_map]; rfl
    rw [h1]
  have hE_sliceZ : evalThin q cs (fun Z => ((sliceG D' Z).card : ℝ)) = q * T_u := by
    have ht : ∀ Z : Finset W, ((sliceG D' Z).card : ℝ) =
        ∑ h : W, ((layerG D' h).card : ℝ) * (if h ∈ Z then (1 : ℝ) else 0) := by
      intro Z; rw [← sum_card_layerG D' Z, Nat.cast_sum]
      have h1 : Z = Finset.univ.filter (fun h => h ∈ Z) := by ext h; simp
      conv_lhs => rw [h1]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    simp_rw [ht]
    rw [evalThin_sum]; dsimp only [T_u]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [evalThin_mul_const, evalThin_mem q h cs hcs_disj (fun c hc g₁ g₂ h' => (hcs_edge c hc g₁ g₂ h').1)]
    have h1 : (cs.map (fun c => (c.weight h : ℝ))).sum = (u h : ℝ) := by
      rw [← hwt_u h, Nat.cast_list_sum, List.map_map]; rfl
    rw [h1]; ring
  have hE_cov : (2 * q - q ^ 2) * L_u + q ^ 2 * T_u ≤
      evalThin q cs (fun Z => 2 * ((sliceG D' (closedNbhdSet H Z)).card : ℝ)) := by
    have ht : ∀ Z : Finset W, ((sliceG D' (closedNbhdSet H Z)).card : ℝ) =
        ∑ w : W, ((layerG D' w).card : ℝ) * (if w ∈ closedNbhdSet H Z then (1 : ℝ) else 0) := by
      intro Z; rw [← sum_card_layerG D' (closedNbhdSet H Z), Nat.cast_sum]
      have h1 : closedNbhdSet H Z = Finset.univ.filter (fun w => w ∈ closedNbhdSet H Z) := by ext w; simp
      conv_lhs => rw [h1]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    simp_rw [ht]
    rw [evalThin_mul_const, evalThin_sum, Finset.mul_sum]
    have hpt : ∀ w : W,
        ((layerG D' w).card : ℝ) * ((2 * q - q ^ 2) * ((∑ h ∈ closedNbhd H w, u h : ℕ) : ℝ) + q ^ 2 * (u w : ℝ)) ≤
        2 * evalThin q cs (fun Z => ((layerG D' w).card : ℝ) * (if w ∈ closedNbhdSet H Z then (1 : ℝ) else 0)) := by
      intro w
      rw [evalThin_mul_const]
      have hcomp : evalThin q cs (fun Z => if w ∈ closedNbhdSet H Z then (1 : ℝ) else 0) =
          1 - evalThin q cs (fun Z => if w ∈ closedNbhdSet H Z then (0 : ℝ) else 1) := by
        have h1 : (fun Z => if w ∈ closedNbhdSet H Z then (1 : ℝ) else 0) =
            (fun Z => (1 : ℝ) - (if w ∈ closedNbhdSet H Z then (0 : ℝ) else 1)) := by
          ext Z; split_ifs <;> ring
        rw [h1, evalThin_sub, evalThin_const]
      rw [hcomp, evalThin_not_covered]
      have hb := hcov_bound q w hq0 hq1
      have hnn : (0 : ℝ) ≤ ((layerG D' w).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset W)) fun w _ => hpt w
    have hlhs_eq :
        ∑ w : W, ((layerG D' w).card : ℝ) *
          ((2 * q - q ^ 2) * ((∑ h ∈ closedNbhd H w, u h : ℕ) : ℝ) + q ^ 2 * (u w : ℝ)) =
        (2 * q - q ^ 2) * L_u + q ^ 2 * T_u := by
      have h1 : ∀ w : W,
          ((layerG D' w).card : ℝ) *
            ((2 * q - q ^ 2) * ((∑ h ∈ closedNbhd H w, u h : ℕ) : ℝ) + q ^ 2 * (u w : ℝ)) =
          (2 * q - q ^ 2) * (((layerG D' w).card : ℝ) * (∑ h ∈ closedNbhd H w, (u h : ℝ))) +
          q ^ 2 * ((u w : ℝ) * ((layerG D' w).card : ℝ)) := by
        intro w; push_cast; ring
      rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; congr 1
      dsimp only [L_u]
      calc ∑ w : W, ((layerG D' w).card : ℝ) * ∑ h ∈ closedNbhd H w, (u h : ℝ)
          = ∑ w : W, ∑ h : W, if h ∈ closedNbhd H w then (u h : ℝ) * ((layerG D' w).card : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
              have hfeq : Finset.univ.filter (fun h => h ∈ closedNbhd H w) = closedNbhd H w := by ext h; simp
              rw [hfeq]; refine Finset.sum_congr rfl fun h _ => mul_comm _ _
        _ = ∑ h : W, ∑ w : W, if h ∈ closedNbhd H w then (u h : ℝ) * ((layerG D' w).card : ℝ) else 0 :=
              Finset.sum_comm
        _ = ∑ h : W, (u h : ℝ) * ((sliceG D' (closedNbhd H h)).card : ℝ) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [← sum_card_layerG D' (closedNbhd H h), Nat.cast_sum, Finset.mul_sum]
              have hfeq : closedNbhd H h = Finset.univ.filter (fun w => h ∈ closedNbhd H w) := by
                ext w; simp only [mem_filter, mem_univ, true_and]
                exact ⟨mem_closedNbhd_comm.mp, mem_closedNbhd_comm.mp⟩
              rw [hfeq, Finset.sum_filter]
    rw [hlhs_eq, ← Finset.mul_sum] at hsum_le
    dsimp only [L_u] at hsum_le
    rw [Finset.mul_sum] at hsum_le
    exact hsum_le
  -- By kayG ≥ 0 on D', L_u + T_u ≥ Ax * m * rho2 H!
  have hLT_lb : Ax * m * (rho2 H : ℝ) ≤ L_u + T_u := by
    rw [← hsum_u, Finset.mul_sum]
    dsimp only [L_u, T_u]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    have hk := kayG_nonneg hD' h
    unfold kayG at hk
    have hnn : (0 : ℝ) ≤ (u h : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Combine at q = 1/2!
  rw [evalThin_add, evalThin_add, evalThin_mul_const, evalThin_sub, evalThin_const] at hexp
  rw [hE_Z, hE_sliceZ, hD'card] at hexp
  dsimp only [q] at hexp hE_cov
  nlinarith

end Inequalities

end Vizing
