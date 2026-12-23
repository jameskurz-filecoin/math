module

public import Vizing.PotentialTheorem
public import Vizing.TwoPacking

@[expose] public section

/-!
# Layer 4b: Admissible `j = 3` Intercepts and Packing Potential Inequalities (Eqs. 5, 7, 9)

Formalizes:
1. `admissible_J2`: `j = 3`, `J = 3 - ρ₂(H) / γ(H)` satisfies the `general_potential_ineq` hypothesis.
2. `admissible_J3`: `j = 3`, `J = 3 - ρ₂(H) / (2 γ(H)) - 3 ρ(H) / (2 γ(H))` satisfies the hypothesis.
3. Disjointness of `N[g]` for a packing `R` and the packing potential bounds:
   - `packing_potential_A2` (Eq. 7 of `codex_round4.md`)
   - `packing_potential_j3` (Eq. 9 of `codex_round4.md`)
-/

namespace Vizing

open Finset

section Admissible

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- `j = 3`, `J = 3 - ρ₂(H) / γ(H)` admissibility (from `three_mul_gammaSet_le`). -/
lemma admissible_J2 (hn : 0 < gamma H) (C : Finset W) :
    (3 - (rho2 H : ℝ) / (gamma H : ℝ)) * (gamma H : ℝ) - 3 * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
  set U := Finset.univ \ closedNbhdSet H C
  have h1 : gamma H ≤ C.card + gammaSet H U := by
    obtain ⟨M, hMcov, hMcard⟩ := exists_min_cover H U
    have hdom : IsDomSet H (C ∪ M) := by
      intro w _
      by_cases hw : w ∈ closedNbhdSet H C
      · rcases mem_closedNbhdSet.mp hw with ⟨c, hc, hwc⟩
        exact mem_closedNbhdSet.mpr ⟨c, mem_union_left M hc, hwc⟩
      · rcases mem_closedNbhdSet.mp (hMcov (mem_sdiff.mpr ⟨mem_univ w, hw⟩)) with ⟨m, hm, hwm⟩
        exact mem_closedNbhdSet.mpr ⟨m, mem_union_right C hm, hwm⟩
    calc gamma H ≤ (C ∪ M).card := gammaSet_le_card hdom
      _ ≤ C.card + M.card := card_union_le C M
      _ = C.card + gammaSet H U := by rw [hMcard]
  have h2 : 3 * gammaSet H U ≤ U.card + rho2Set H U := three_mul_gammaSet_le H U
  have h3 : rho2Set H U ≤ rho2 H := rho2Set_mono H (subset_univ U)
  have hnat : 3 * gamma H ≤ 3 * C.card + U.card + rho2 H := by omega
  have hreal : (3 : ℝ) * (gamma H : ℝ) ≤ 3 * (C.card : ℝ) + (U.card : ℝ) + (rho2 H : ℝ) := by
    exact_mod_cast hnat
  have hn' : (gamma H : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmul : (3 - (rho2 H : ℝ) / (gamma H : ℝ)) * (gamma H : ℝ) =
      3 * (gamma H : ℝ) - (rho2 H : ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ hn']
  linarith

/-- `j = 3`, `J = 3 - ρ₂(H) / (2 γ(H)) - 3 ρ(H) / (2 γ(H))` admissibility (from `six_mul_gammaSet_le`). -/
lemma admissible_J3 (hn : 0 < gamma H) (C : Finset W) :
    (3 - (rho2 H : ℝ) / (2 * (gamma H : ℝ)) - 3 * (rho H : ℝ) / (2 * (gamma H : ℝ))) * (gamma H : ℝ) -
      3 * (C.card : ℝ) ≤ ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
  set U := Finset.univ \ closedNbhdSet H C
  have h1 : gamma H ≤ C.card + gammaSet H U := by
    obtain ⟨M, hMcov, hMcard⟩ := exists_min_cover H U
    have hdom : IsDomSet H (C ∪ M) := by
      intro w _
      by_cases hw : w ∈ closedNbhdSet H C
      · rcases mem_closedNbhdSet.mp hw with ⟨c, hc, hwc⟩
        exact mem_closedNbhdSet.mpr ⟨c, mem_union_left M hc, hwc⟩
      · rcases mem_closedNbhdSet.mp (hMcov (mem_sdiff.mpr ⟨mem_univ w, hw⟩)) with ⟨m, hm, hwm⟩
        exact mem_closedNbhdSet.mpr ⟨m, mem_union_right C hm, hwm⟩
    calc gamma H ≤ (C ∪ M).card := gammaSet_le_card hdom
      _ ≤ C.card + M.card := card_union_le C M
      _ = C.card + gammaSet H U := by rw [hMcard]
  have h2 : 6 * gammaSet H U ≤ 2 * U.card + rho2 H + 3 * rho H := six_mul_gammaSet_le H U
  have hnat : 6 * gamma H ≤ 6 * C.card + 2 * U.card + rho2 H + 3 * rho H := by omega
  have hreal : (6 : ℝ) * (gamma H : ℝ) ≤
      6 * (C.card : ℝ) + 2 * (U.card : ℝ) + (rho2 H : ℝ) + 3 * (rho H : ℝ) := by
    exact_mod_cast hnat
  have hn' : (gamma H : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2n' : (2 : ℝ) * (gamma H : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hn'
  have hmul :
      (3 - (rho2 H : ℝ) / (2 * (gamma H : ℝ)) - 3 * (rho H : ℝ) / (2 * (gamma H : ℝ))) * (gamma H : ℝ) =
      3 * (gamma H : ℝ) - (rho2 H : ℝ) / 2 - 3 * (rho H : ℝ) / 2 := by
    have h1' : (rho2 H : ℝ) / (2 * (gamma H : ℝ)) * (gamma H : ℝ) = (rho2 H : ℝ) / 2 := by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hn']
    have h2' : 3 * (rho H : ℝ) / (2 * (gamma H : ℝ)) * (gamma H : ℝ) = 3 * (rho H : ℝ) / 2 := by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hn']
    linarith [sub_mul (3 - (rho2 H : ℝ) / (2 * (gamma H : ℝ)))
      (3 * (rho H : ℝ) / (2 * (gamma H : ℝ))) (gamma H : ℝ),
      sub_mul (3 : ℝ) ((rho2 H : ℝ) / (2 * (gamma H : ℝ))) (gamma H : ℝ)]
  linarith

/-- For a packing `R` in `G`, the slice of `D` over `N[R]` splits as the disjoint sum over `g ∈ R`. -/
lemma card_filter_closedNbhdSet_of_packing
    (D : Finset (V × W)) {R : Finset V} (hR : IsPacking G R) :
    (D.filter (fun p => p.1 ∈ closedNbhdSet G R)).card =
      ∑ g ∈ R, (sliceG D (closedNbhd G g)).card := by
  have hdisj : Set.PairwiseDisjoint (R : Set V) (fun g => sliceG D (closedNbhd G g)) := by
    intro g₁ hg₁ g₂ hg₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1 ∈ closedNbhd G g₁ := (mem_filter.mp hp1).2
    have h2 : p.1 ∈ closedNbhd G g₂ := (mem_filter.mp hp2).2
    exact Finset.disjoint_left.mp (hR g₁ hg₁ g₂ hg₂ hne) h1 h2
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext p
  simp only [sliceG, mem_filter, mem_biUnion, mem_closedNbhdSet]
  constructor
  · rintro ⟨hpD, g, hgR, hpg⟩; exact ⟨g, hgR, hpD, hpg⟩
  · rintro ⟨g, hgR, hpD, hpg⟩; exact ⟨hpD, g, hgR, hpg⟩

/-- The slice of `D` over any `R ⊆ V` equals `∑ g ∈ R, |layerG D g|`. -/
lemma card_filter_mem_eq_sum_layerG (D : Finset (V × W)) (R : Finset V) :
    (D.filter (fun p => p.1 ∈ R)).card = ∑ g ∈ R, (layerG D g).card := by
  have h := sum_card_layerG D R
  simpa [sliceG] using h.symm

/-- Nonnegative unnormalized block slack `ℓ_g = |D ∩ (N[g] × W)| - γ(H) ≥ 0` (as `ℝ`). -/
noncomputable def ellG (D : Finset (V × W)) (g : V) : ℝ :=
  ((sliceG D (closedNbhd G g)).card : ℝ) - (gamma H : ℝ)

/-- Nonnegative unnormalized layer+block slack `k_g = |D ∩ (N[g] × W)| + |D_g| - (2 γ(H) - ρ(H)) ≥ 0` (as `ℝ`). -/
noncomputable def kayG (D : Finset (V × W)) (g : V) : ℝ :=
  ((sliceG D (closedNbhd G g)).card : ℝ) + ((layerG D g).card : ℝ) -
    (2 * (gamma H : ℝ) - (rho H : ℝ))

lemma ellG_nonneg {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (g : V) :
    0 ≤ ellG (G := G) (H := H) D g := by
  unfold ellG
  have h : (gamma H : ℝ) ≤ ((sliceG D (closedNbhd G g)).card : ℝ) := by
    exact_mod_cast gamma_le_slice_closedNbhd hD g
  linarith

lemma kayG_nonneg {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (g : V) :
    0 ≤ kayG (G := G) (H := H) D g := by
  unfold kayG
  have h : 2 * (gamma H : ℝ) ≤
      ((sliceG D (closedNbhd G g)).card : ℝ) + ((layerG D g).card : ℝ) + (rho H : ℝ) := by
    exact_mod_cast two_mul_gamma_le_block_add_layer hD g
  linarith

/-- **Eq. (7) of `codex_round4.md` (unnormalized):**
For any packing `R ⊆ V` with `γ(H) > 0` and `A = 2 - ρ(H) / γ(H) > 0`,
`∑_{g ∈ R} (ℓ_g + k_g) + n * ∑_{g ∈ V \ N[R]} φ_{A, 2}(|D_g| / n) ≤ 3 |D| - 2 m n + m ρ(H) - n |R|`. -/
theorem packing_potential_A2
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hn : 0 < gamma H) {R : Finset V} (hR : IsPacking G R) :
    let n : ℝ := (gamma H : ℝ)
    let A : ℝ := 2 - (rho H : ℝ) / n
    (∑ g ∈ R, ellG (G := G) (H := H) D g) +
      (∑ g ∈ R, kayG (G := G) (H := H) D g) +
      n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) ≤
    3 * (D.card : ℝ) - 2 * (gamma G : ℝ) * n + (gamma G : ℝ) * (rho H : ℝ) - n * (R.card : ℝ) := by
  intro n A
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hrho_le : (rho H : ℝ) ≤ n := Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ)
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hdiv : (rho H : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hrho_le
    linarith
  have hpot := general_potential_ineq hD hn R 2 (le_refl 2) A hA_pos (admissible_A2 hn)
  have hNR : ((D.filter (fun p => p.1 ∈ closedNbhdSet G R)).card : ℝ) =
      ∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ) := by
    exact_mod_cast card_filter_closedNbhdSet_of_packing D hR
  have hRsum : ((D.filter (fun p => p.1 ∈ R)).card : ℝ) =
      ∑ g ∈ R, ((layerG D g).card : ℝ) := by
    exact_mod_cast card_filter_mem_eq_sum_layerG D R
  have hAn : A * n = 2 * n - (rho H : ℝ) := by
    dsimp only [A]; rw [sub_mul, div_mul_cancel₀ _ hn_ne]
  have hell : ∑ g ∈ R, ellG (G := G) (H := H) D g =
      (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) - (R.card : ℝ) * n := by
    simp only [ellG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
  have hkay : ∑ g ∈ R, kayG (G := G) (H := H) D g =
      (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) +
      (∑ g ∈ R, ((layerG D g).card : ℝ)) - (R.card : ℝ) * (2 * n - (rho H : ℝ)) := by
    simp only [kayG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [n]; ring
  have hAn_mul : A * n * ((gamma G : ℝ) - (R.card : ℝ)) =
      (2 * n - (rho H : ℝ)) * ((gamma G : ℝ) - (R.card : ℝ)) := by rw [hAn]
  dsimp only at hpot
  change A * n * ((gamma G : ℝ) - (R.card : ℝ)) +
      (2 : ℝ) * ((D.filter (fun p => p.1 ∈ closedNbhdSet G R)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ R)).card : ℝ) +
      n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi A 2 (((layerG D g).card : ℝ) / n) ≤
    ((2 : ℝ) + 1) * (D.card : ℝ) at hpot
  linarith

/-- **Eq. (9) of `codex_round4.md` (unnormalized):**
For any packing `R ⊆ V`, `γ(H) > 0`, and admissible `(J, 3)` with `J > 0`,
`2 ∑_{g ∈ R} ℓ_g + ∑_{g ∈ R} k_g + n ∑_{g ∈ V \ N[R]} φ_{J, 3}(|D_g|/n) ≤ 4 |D| - J m n - (4 n - ρ(H) - J n) |R|`. -/
theorem packing_potential_j3
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hn : 0 < gamma H) {R : Finset V} (hR : IsPacking G R)
    (J : ℝ) (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (3 : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ)) :
    let n : ℝ := (gamma H : ℝ)
    2 * (∑ g ∈ R, ellG (G := G) (H := H) D g) +
      (∑ g ∈ R, kayG (G := G) (H := H) D g) +
      n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J 3 (((layerG D g).card : ℝ) / n) ≤
    4 * (D.card : ℝ) - J * (gamma G : ℝ) * n - (4 * n - (rho H : ℝ) - J * n) * (R.card : ℝ) := by
  intro n
  have hpot := general_potential_ineq hD hn R 3 (by omega) J hJ (by simpa using hJ_adm)
  have hNR : ((D.filter (fun p => p.1 ∈ closedNbhdSet G R)).card : ℝ) =
      ∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ) := by
    exact_mod_cast card_filter_closedNbhdSet_of_packing D hR
  have hRsum : ((D.filter (fun p => p.1 ∈ R)).card : ℝ) =
      ∑ g ∈ R, ((layerG D g).card : ℝ) := by
    exact_mod_cast card_filter_mem_eq_sum_layerG D R
  have hell : ∑ g ∈ R, ellG (G := G) (H := H) D g =
      (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) - (R.card : ℝ) * n := by
    simp only [ellG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
  have hkay : ∑ g ∈ R, kayG (G := G) (H := H) D g =
      (∑ g ∈ R, ((sliceG D (closedNbhd G g)).card : ℝ)) +
      (∑ g ∈ R, ((layerG D g).card : ℝ)) - (R.card : ℝ) * (2 * n - (rho H : ℝ)) := by
    simp only [kayG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [n]; ring
  dsimp only at hpot
  change J * n * ((gamma G : ℝ) - (R.card : ℝ)) +
      (3 : ℝ) * ((D.filter (fun p => p.1 ∈ closedNbhdSet G R)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ R)).card : ℝ) +
      n * ∑ g ∈ Finset.univ \ closedNbhdSet G R, phi J 3 (((layerG D g).card : ℝ) / n) ≤
    ((3 : ℝ) + 1) * (D.card : ℝ) at hpot
  linarith

end Admissible

end Vizing
