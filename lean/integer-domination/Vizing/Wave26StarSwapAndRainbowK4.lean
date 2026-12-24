module

public import Vizing.Wave19SealedRomanItalian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Wave 26: The Star-Swap Potential Method (`τ_k`, Roman `2/5`, Rainbow `4 - 2/k`, `τ_3` Vizing)
# and Rainbow Vizing Constant `1` for `k ≥ 4` (All Finite Mathlib `SimpleGraph`s)

This module gives 100% Mathlib-`SimpleGraph`-grounded formal proofs (quantifying over ALL finite
`SimpleGraph V`, `SimpleGraph W`, with actual `G □ H`, actual `closedNbhd`, zero `sorry`, zero
`native_decide`, standard Lean axioms only) of:

1. **Faithful `τ_k` and `k`-Rainbow Domination (`SimpleGraph`):**
   - `tauK G k = min_{D ⊆ V(G)} (k |D| + |V(G) \ N[D]|)`, with `tauK_one_eq_gamma : tauK G 1 = gamma G`
     and `tauK_two_eq_gammaRoman : tauK G 2 = gammaRoman G`.
   - `IsRainbowDom`, `gammaRainbow G k`, with `gammaRainbow_le_tauK : gammaRainbow G k ≤ tauK G k`
     and the exact color-class averaging bound.

2. **Wave 23B Theorem 1 (General Star-Swap Inequality, `star_swap_ineq`):**
   - For EVERY finite `SimpleGraph V`, `SimpleGraph W`, every `k ≥ 1`, every `D ⊆ V × W`, and every
     `StarSwapDesign k`,
     `τ_k(G) * τ_k(H) ≤ (a + Γ) * |D| + |U|` (where `U = V(G □ H) \ N[D]`).

3. **Wave 23B Theorem 2 (By-Hand Design `C_k = 3 - 1/k`, `tauK_star_swap_hand`):**
   - Complete elementary formal proof of the hand design for EVERY integer `k ≥ 1`:
     `τ_k(G) * τ_k(H) ≤ (3 * k - 1) * |D| + |U|` (in `ℕ`!).
   - **Corollary 2.1 (`roman_vizing_two_fifths`):**
     `2 * γ_R(G) * γ_R(H) ≤ 5 * γ_R(G □ H)` for ALL finite simple graphs `G, H`!
   - **Corollary 2.2 (`rainbow_vizing_four_minus_two_div_k`):**
     `k * γ_{rk}(G) * γ_{rk}(H) ≤ (4 * k - 2) * γ_{rk}(G □ H)` for ALL finite simple graphs
     `G, H` and ALL integers `k ≥ 1`!
   - **Corollary 2.3 (`vizing_of_tau3_robust` & `vizing_of_tau3_eq_three_gamma`):**
     `τ_3(G) * τ_3(H) ≤ 8 * γ(G □ H)` for ALL finite simple graphs `G, H`, proving full Vizing's
     conjecture `γ(G) * γ(H) ≤ γ(G □ H)` whenever `8 * γ(G) * γ(H) ≤ τ_3(G) * τ_3(H)` (in
     particular, `9 * γ(G) * γ(H) ≤ 8 * γ(G □ H)` whenever `τ_3 = 3 γ` on both factors!).

4. **Wave 22F Theorem A (Rainbow Vizing Constant `1` for ALL `k ≥ 4`, `rainbow4_vizing_ge_one`):**
   - For EVERY finite `SimpleGraph V`, `SimpleGraph W`,
     `γ(G) * γ(H) ≤ γ_{r4}(G □ H)` — proved via the two-scheme (`2/5` Scheme A + `3/5` Scheme B)
     greedy pair-peeling + independent random rounding method with exact certified Taylor bounds!
   - **Monotonicity (`gammaRainbow_mono`):** `k₁ ≤ k₂ → γ_{rk₁}(G) ≤ γ_{rk₂}(G)`.
   - **All `k ≥ 4` (`rainbow_vizing_ge_one_of_four_le`):**
     `4 ≤ k → γ(G) * γ(H) ≤ γ_{rk}(G □ H)` for ALL finite simple graphs `G, H`.
   - **3-Factor Vizing Corollary (`gamma_box_box_ge_of_four_le`):**
     `γ(G) * γ(H) ≤ γ((G □ H) □ K)` for ALL finite simple graphs `G, H, K` with `|V(K)| ≥ 4`!

5. **Wave 26C Theorem H1 (8-Line By-Hand Universal Vizing `0.58574 > 7/12`, beating Steiner `0.5643`!):**
   - Formalizes `rho1 G` (2-packing number), the 2-line `2 * γ(G) ≤ τ_2(G) + ρ_1(G)`, the 2-line
     `3 * γ(G) ≤ τ_3(G) + ρ_2(G)` (via `Vizing.three_mul_gammaSet_le`), and the complete self-contained
     6-line Hou–Lu + capacity-2 packing bound `2 * ρ_1(G) * γ(H) + (γ(G) - ρ_1(G)) * ρ_2(H) ≤ 2 * γ(G □ H)`.
   - Proves the general parametric Theorem H1 (`vizing_theorem_H1_general`) and the unconditional
     purely-by-hand universal Vizing bound (`vizing_hand_universal_058574` & `vizing_hand_universal_seven_twelfths`):
     `58574 * (γ(G) * γ(H)) ≤ 100000 * γ(G □ H)` (and `7 * (γ(G) * γ(H)) ≤ 12 * γ(G □ H)`) for ALL
     finite Mathlib `SimpleGraph`s `G, H`!
-/

@[expose] public section

namespace Vizing
open Finset

/-! ## 1. Faithful `τ_k` and `k`-Rainbow Domination on Mathlib `SimpleGraph` -/

section TauAndRainbow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `τ_k(G) = min_{D ⊆ V(G)} (k |D| + |V(G) \ N[D]|)`. -/
noncomputable def tauK (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset V, k * D.card + (univ \ closedNbhdSet G D).card = m}

lemma tauK_le {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) (D : Finset V) :
    tauK G k ≤ k * D.card + (univ \ closedNbhdSet G D).card :=
  Nat.sInf_le ⟨D, rfl⟩

lemma exists_min_tauK (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ D : Finset V, k * D.card + (univ \ closedNbhdSet G D).card = tauK G k := by
  apply Nat.sInf_mem
    (s := {m : ℕ | ∃ D : Finset V, k * D.card + (univ \ closedNbhdSet G D).card = m})
  exact ⟨_, ∅, rfl⟩

/-- `τ_1(G) = γ(G)` for every finite simple graph `G`. -/
theorem tauK_one_eq_gamma (G : SimpleGraph V) [DecidableRel G.Adj] :
    tauK G 1 = gamma G := by
  apply le_antisymm
  · obtain ⟨D, hDdom, hDcard⟩ := exists_min_cover G univ
    change D.card = gamma G at hDcard
    have hemp : univ \ closedNbhdSet G D = ∅ := by
      rw [sdiff_eq_empty_iff_subset]; exact hDdom
    calc tauK G 1
        ≤ 1 * D.card + (univ \ closedNbhdSet G D).card := tauK_le 1 D
      _ = gamma G := by simp [hemp, hDcard]
  · obtain ⟨D, hD⟩ := exists_min_tauK G 1
    let U := univ \ closedNbhdSet G D
    have hcov : Covers G (D ∪ U) univ := by
      intro v _
      by_cases hv : v ∈ closedNbhdSet G D
      · obtain ⟨u, hu, hvu⟩ := mem_closedNbhdSet.mp hv
        exact mem_closedNbhdSet.mpr ⟨u, mem_union_left U hu, hvu⟩
      · have hvU : v ∈ U := mem_sdiff.mpr ⟨mem_univ v, hv⟩
        exact mem_closedNbhdSet.mpr ⟨v, mem_union_right D hvU, self_mem_closedNbhd G v⟩
    calc gamma G
        ≤ (D ∪ U).card := gammaSet_le_card hcov
      _ ≤ D.card + U.card := card_union_le D U
      _ = 1 * D.card + (univ \ closedNbhdSet G D).card := by ring
      _ = tauK G 1 := hD

/-- `τ_2(G) = γ_R(G)` (Roman domination number) for every finite simple graph `G`. -/
theorem tauK_two_eq_gammaRoman (G : SimpleGraph V) [DecidableRel G.Adj] :
    tauK G 2 = gammaRoman G := by
  apply le_antisymm
  · obtain ⟨f, hf, hfsum⟩ := exists_min_romanDom G
    let D : Finset V := univ.filter fun v => f v = 2
    let O : Finset V := univ.filter fun v => f v = 1
    have hdisj : Disjoint D O := by
      rw [disjoint_left]
      intro v hvD hvO
      have h2 := (mem_filter.mp hvD).2
      have h1 := (mem_filter.mp hvO).2
      omega
    have hsubU : univ \ closedNbhdSet G D ⊆ O := by
      intro v hv
      have hnot : v ∉ closedNbhdSet G D := (mem_sdiff.mp hv).2
      have hne2 : f v ≠ 2 := fun h2 =>
        hnot (mem_closedNbhdSet.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h2⟩, self_mem_closedNbhd G v⟩)
      have hne0 : f v ≠ 0 := by
        intro h0
        obtain ⟨u, hadj, hu2⟩ := hf.2 v h0
        exact hnot (mem_closedNbhdSet.mpr
          ⟨u, mem_filter.mpr ⟨mem_univ u, hu2⟩, mem_closedNbhd.mpr (Or.inr hadj.symm)⟩)
      have hle2 := hf.1 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    have hsum_eq : 2 * D.card + O.card = ∑ v : V, f v := by
      have hpart : ∑ v : V, f v = (∑ v ∈ D, f v) + (∑ v ∈ O, f v) := by
        rw [← sum_union hdisj]
        symm
        apply sum_subset (subset_univ _)
        intro v _ hvnot
        have hle2 := hf.1 v
        simp only [D, O, mem_union, mem_filter, mem_univ, true_and, not_or] at hvnot
        omega
      have hDsum : ∑ v ∈ D, f v = 2 * D.card := by
        calc ∑ v ∈ D, f v = ∑ _v ∈ D, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
          _ = 2 * D.card := by simp [mul_comm]
      have hOsum : ∑ v ∈ O, f v = O.card := by
        calc ∑ v ∈ O, f v = ∑ _v ∈ O, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
          _ = O.card := by simp
      rw [hpart, hDsum, hOsum]
    calc tauK G 2
        ≤ 2 * D.card + (univ \ closedNbhdSet G D).card := tauK_le 2 D
      _ ≤ 2 * D.card + O.card := Nat.add_le_add_left (card_le_card hsubU) _
      _ = ∑ v : V, f v := hsum_eq
      _ = gammaRoman G := hfsum
  · obtain ⟨D, hD⟩ := exists_min_tauK G 2
    let U : Finset V := univ \ closedNbhdSet G D
    let f : V → ℕ := fun v => if v ∈ D then 2 else if v ∈ U then 1 else 0
    have hdisj : Disjoint D U := by
      rw [disjoint_left]
      intro v hvD hvU
      exact (mem_sdiff.mp hvU).2 (subset_closedNbhdSet G D hvD)
    have hf : IsRomanDom G f := by
      refine ⟨fun v => by dsimp only [f]; split_ifs <;> omega, fun v hv0 => ?_⟩
      have hvD : v ∉ D := by intro h; simp [f, h] at hv0
      have hvU : v ∉ U := by intro h; simp [f, hvD, h] at hv0
      have hvN : v ∈ closedNbhdSet G D := by
        by_contra hnot; exact hvU (mem_sdiff.mpr ⟨mem_univ v, hnot⟩)
      obtain ⟨u, huD, hvu⟩ := mem_closedNbhdSet.mp hvN
      rcases mem_closedNbhd.mp hvu with rfl | hadj
      · exact absurd huD hvD
      · exact ⟨u, hadj.symm, by simp [f, huD]⟩
    have hsum : ∑ v : V, f v = 2 * D.card + U.card := by
      have hsplit : ∑ v : V, f v = (∑ v ∈ D, f v) + (∑ v ∈ U, f v) := by
        rw [← sum_union hdisj]
        symm
        apply sum_subset (subset_univ _)
        intro v _ hvnot
        simp only [mem_union, not_or] at hvnot
        simp [f, hvnot.1, hvnot.2]
      have hDsum : ∑ v ∈ D, f v = 2 * D.card := by
        calc ∑ v ∈ D, f v = ∑ _v ∈ D, 2 := sum_congr rfl fun v hv => by simp [f, hv]
          _ = 2 * D.card := by simp [mul_comm]
      have hUsum : ∑ v ∈ U, f v = U.card := by
        calc ∑ v ∈ U, f v = ∑ _v ∈ U, 1 := sum_congr rfl fun v hv => by
              have hnotD : v ∉ D := disjoint_right.mp hdisj hv
              simp [f, hnotD, hv]
          _ = U.card := by simp
      rw [hsplit, hDsum, hUsum]
    calc gammaRoman G
        ≤ ∑ v : V, f v := gammaRoman_le_sum hf
      _ = 2 * D.card + (univ \ closedNbhdSet G D).card := hsum
      _ = tauK G 2 := hD

/-- A `k`-rainbow dominating function assigns a subset of `Fin k` to each vertex so that every
vertex receiving `∅` sees every color `c : Fin k` on its open neighborhood. -/
def IsRainbowDom (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → Finset (Fin k)) : Prop :=
  ∀ v : V, f v = ∅ → ∀ c : Fin k, ∃ u : V, G.Adj v u ∧ c ∈ f u

/-- The `k`-rainbow domination number `γ_{rk}(G)`. -/
noncomputable def gammaRainbow (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ f : V → Finset (Fin k), IsRainbowDom G k f ∧ ∑ v : V, (f v).card = m}

omit [DecidableEq V] in
lemma gammaRainbow_le_sum {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {f : V → Finset (Fin k)} (hf : IsRainbowDom G k f) :
    gammaRainbow G k ≤ ∑ v : V, (f v).card :=
  Nat.sInf_le ⟨f, hf, rfl⟩

omit [DecidableEq V] in
lemma exists_min_rainbowDom (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ f : V → Finset (Fin k), IsRainbowDom G k f ∧ ∑ v : V, (f v).card = gammaRainbow G k := by
  apply Nat.sInf_mem
    (s := {m : ℕ | ∃ f : V → Finset (Fin k), IsRainbowDom G k f ∧ ∑ v : V, (f v).card = m})
  refine ⟨_, fun _ => univ, ?_, rfl⟩
  intro v hv c
  dsimp only at hv
  have : c ∈ (univ : Finset (Fin k)) := mem_univ c
  rw [hv] at this
  exact absurd this (notMem_empty c)

/-- **Wave 22F Lemma 1 (Left):** For every `k ≥ 1` and every finite simple graph `G`,
`γ_{rk}(G) ≤ τ_k(G)`. -/
theorem gammaRainbow_le_tauK (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    gammaRainbow G k ≤ tauK G k := by
  obtain ⟨D, hD⟩ := exists_min_tauK G k
  let U : Finset V := univ \ closedNbhdSet G D
  let c0 : Fin k := ⟨0, hk⟩
  let f : V → Finset (Fin k) := fun v => if v ∈ D then univ else if v ∈ U then {c0} else ∅
  have hdisj : Disjoint D U := by
    rw [disjoint_left]
    intro v hvD hvU
    exact (mem_sdiff.mp hvU).2 (subset_closedNbhdSet G D hvD)
  have hf : IsRainbowDom G k f := by
    intro v hv0 c
    have hvD : v ∉ D := by
      intro hmem
      have : c0 ∈ (univ : Finset (Fin k)) := mem_univ c0
      simp only [f, hmem, ↓reduceIte] at hv0
      rw [hv0] at this; exact notMem_empty c0 this
    have hvU : v ∉ U := by
      intro hmem
      simp only [f, hvD, hmem, ↓reduceIte] at hv0
      exact (singleton_nonempty c0).ne_empty hv0
    have hvN : v ∈ closedNbhdSet G D := by
      by_contra hnot; exact hvU (mem_sdiff.mpr ⟨mem_univ v, hnot⟩)
    obtain ⟨u, huD, hvu⟩ := mem_closedNbhdSet.mp hvN
    rcases mem_closedNbhd.mp hvu with rfl | hadj
    · exact absurd huD hvD
    · exact ⟨u, hadj.symm, by simp [f, huD]⟩
  have hsum : ∑ v : V, (f v).card = k * D.card + U.card := by
    have hsplit : ∑ v : V, (f v).card = (∑ v ∈ D, (f v).card) + (∑ v ∈ U, (f v).card) := by
      rw [← sum_union hdisj]
      symm
      apply sum_subset (subset_univ _)
      intro v _ hvnot
      simp only [mem_union, not_or] at hvnot
      simp [f, hvnot.1, hvnot.2]
    have hDsum : ∑ v ∈ D, (f v).card = k * D.card := by
      calc ∑ v ∈ D, (f v).card = ∑ _v ∈ D, k := sum_congr rfl fun v hv => by simp [f, hv]
        _ = k * D.card := by simp [mul_comm]
    have hUsum : ∑ v ∈ U, (f v).card = U.card := by
      calc ∑ v ∈ U, (f v).card = ∑ _v ∈ U, 1 := sum_congr rfl fun v hv => by
            have hnotD : v ∉ D := disjoint_right.mp hdisj hv
            simp [f, hnotD, hv]
        _ = U.card := by simp
    rw [hsplit, hDsum, hUsum]
  calc gammaRainbow G k
      ≤ ∑ v : V, (f v).card := gammaRainbow_le_sum hf
    _ = k * D.card + (univ \ closedNbhdSet G D).card := hsum
    _ = tauK G k := hD

/-- **Color-Class Averaging Identity (`Wave 22F / Wave 23B §3`):**
For any `k`-rainbow dominating function `f` on `G` (`k ≥ 1`) with color classes
`D_c = {v | c ∈ f v}` and undominated sets `U_c = V \ N[D_c]`:
1. `∑ c, |D_c| = ∑ v, |f v|`, and
2. `∑ c, |U_c| ≤ (k - 1) * ∑ v, |f v|`. -/
lemma rainbow_color_class_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {f : V → Finset (Fin k)} (hf : IsRainbowDom G k f) :
    (∑ c : Fin k, (univ.filter fun v : V => c ∈ f v).card) = (∑ v : V, (f v).card) ∧
    (∑ c : Fin k, (univ \ closedNbhdSet G (univ.filter fun v : V => c ∈ f v)).card) ≤
      (k - 1) * (∑ v : V, (f v).card) := by
  constructor
  · calc ∑ c : Fin k, (univ.filter fun v : V => c ∈ f v).card
        = ∑ c : Fin k, ∑ v : V, if c ∈ f v then 1 else 0 := by
            apply sum_congr rfl; intro c _; rw [card_filter]
      _ = ∑ v : V, ∑ c : Fin k, if c ∈ f v then 1 else 0 := sum_comm
      _ = ∑ v : V, (f v).card := by
            apply sum_congr rfl; intro v _
            rw [← card_filter, filter_mem_eq_inter, univ_inter]
  · calc ∑ c : Fin k, (univ \ closedNbhdSet G (univ.filter fun v : V => c ∈ f v)).card
        = ∑ c : Fin k, ∑ v : V, if v ∉ closedNbhdSet G (univ.filter fun u : V => c ∈ f u) then 1 else 0 := by
            apply sum_congr rfl; intro c _
            rw [← card_filter]; congr 1; ext v; simp
      _ = ∑ v : V, ∑ c : Fin k, if v ∉ closedNbhdSet G (univ.filter fun u : V => c ∈ f u) then 1 else 0 :=
            sum_comm
      _ ≤ ∑ v : V, (k - 1) * (f v).card := by
            apply sum_le_sum
            intro v _
            by_cases hv0 : f v = ∅
            · have hzero : ∀ c : Fin k, v ∈ closedNbhdSet G (univ.filter fun u : V => c ∈ f u) := by
                intro c
                obtain ⟨u, hadj, hcu⟩ := hf v hv0 c
                exact mem_closedNbhdSet.mpr
                  ⟨u, mem_filter.mpr ⟨mem_univ u, hcu⟩, mem_closedNbhd.mpr (Or.inr hadj.symm)⟩
              have hsum0 : (∑ c : Fin k,
                  if v ∉ closedNbhdSet G (univ.filter fun u : V => c ∈ f u) then 1 else 0) = 0 :=
                sum_eq_zero fun c _ => by simp [hzero c]
              rw [hsum0]; exact Nat.zero_le _
            · have hpos : 1 ≤ (f v).card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hv0)
              have hsub : (univ.filter fun c : Fin k =>
                  v ∉ closedNbhdSet G (univ.filter fun u : V => c ∈ f u)) ⊆ univ \ f v := by
                intro c hc
                have hnot := (mem_filter.mp hc).2
                refine mem_sdiff.mpr ⟨mem_univ c, fun hcv => hnot ?_⟩
                exact mem_closedNbhdSet.mpr
                  ⟨v, mem_filter.mpr ⟨mem_univ v, hcv⟩, self_mem_closedNbhd G v⟩
              have hcard_le : (univ.filter fun c : Fin k =>
                  v ∉ closedNbhdSet G (univ.filter fun u : V => c ∈ f u)).card ≤ k - (f v).card := by
                calc _ ≤ (univ \ f v).card := card_le_card hsub
                  _ = k - (f v).card := by
                        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
              rw [← card_filter]
              calc _ ≤ k - (f v).card := hcard_le
                _ ≤ (k - 1) * (f v).card := by
                      have h1 : k - (f v).card ≤ k - 1 := by omega
                      have h2 : k - 1 ≤ (k - 1) * (f v).card := Nat.le_mul_of_pos_right _ hpos
                      exact h1.trans h2
      _ = (k - 1) * ∑ v : V, (f v).card := by rw [mul_sum]

end TauAndRainbow

/-! ## 2. Wave 23B Theorem 1: The General Star-Swap Potential Inequality -/

section StarSwapTheorem1

/-- A **Star-Swap Design** for integer parameter `k ≥ 1` (`Wave 23B §1`):
constant `a`, potential ceiling `Γ`, cell potential `g : ℕ → ℚ` (`g 0 = 0`, `g 1 = 1`, `g ≤ Γ`),
and sampling weights `q s t ≥ 0` (`1 ≤ t ≤ s`) summing to `min(s, k)` and satisfying `(★)`. -/
structure StarSwapDesign (k : ℕ) where
  a : ℚ
  Γ : ℚ
  g : ℕ → ℚ
  q : ℕ → ℕ → ℚ
  g_zero : g 0 = 0
  g_one : g 1 = 1
  g_le : ∀ s : ℕ, g s ≤ Γ
  q_nonneg : ∀ s t : ℕ, 0 ≤ q s t
  q_sum : ∀ s : ℕ, 1 ≤ s → ∑ t ∈ Icc 1 s, q s t = (min s k : ℚ)
  star_cond : ∀ s v d : ℕ, 1 ≤ v → v ≤ s → d ≤ v →
    (k : ℚ) * (∑ t ∈ Icc 1 s, q s t * (1 - ((s - d).choose t : ℚ) / (s.choose t : ℚ))) +
    (∑ t ∈ Icc 1 s, q s t * (((v - d).choose t : ℚ) / (s.choose t : ℚ))) ≤
    a * (d : ℚ) + g s - g (s - v)

lemma StarSwapDesign.a_add_Gamma_nonneg {k : ℕ} (hk : 1 ≤ k) (des : StarSwapDesign k) :
    0 ≤ des.a + des.Γ := by
  have h1 := des.star_cond 1 1 1 le_rfl le_rfl le_rfl
  have hq1 : des.q 1 1 = 1 := by
    have h := des.q_sum 1 le_rfl
    have hm : min (1 : ℚ) (k : ℚ) = 1 := min_eq_left (by exact_mod_cast hk)
    simpa [hm] using h
  simp only [Nat.sub_self, Nat.choose_self, Nat.choose_zero_succ, Nat.cast_zero, Nat.cast_one,
    zero_div, sub_zero, mul_one, mul_zero, Icc_self,
    sum_singleton, hq1, des.g_one, des.g_zero, add_zero] at h1
  have hΓ : (1 : ℚ) ≤ des.Γ := des.g_one ▸ des.g_le 1
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  linarith

lemma StarSwapDesign.Gamma_nonneg {k : ℕ} (des : StarSwapDesign k) : 0 ≤ des.Γ := by
  have h1 : (1 : ℚ) ≤ des.Γ := des.g_one ▸ des.g_le 1
  linarith

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A **cell** of `H` is a nonempty subset of some closed neighborhood `N_H[x]`. -/
def IsStarCell (H : SimpleGraph W) [DecidableRel H.Adj] (c : Finset W) : Prop :=
  c.Nonempty ∧ ∃ x : W, c ⊆ closedNbhd H x

/-- A **cell partition** of `W` is a finite collection of pairwise disjoint cells covering `W`. -/
def IsCellPartition (H : SimpleGraph W) [DecidableRel H.Adj] (P : Finset (Finset W)) : Prop :=
  (∀ c ∈ P, IsStarCell H c) ∧
  (∀ c₁ ∈ P, ∀ c₂ ∈ P, c₁ ≠ c₂ → Disjoint c₁ c₂) ∧
  P.biUnion id = univ

lemma singleton_isCellPartition (H : SimpleGraph W) [DecidableRel H.Adj] :
    IsCellPartition H (univ.image fun w : W => ({w} : Finset W)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨w, _, rfl⟩ := mem_image.mp hc
    exact ⟨singleton_nonempty w, w, singleton_subset_iff.mpr (self_mem_closedNbhd H w)⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨w₁, _, rfl⟩ := mem_image.mp hc₁
    obtain ⟨w₂, _, rfl⟩ := mem_image.mp hc₂
    have hw : w₁ ≠ w₂ := fun h => hne (by rw [h])
    exact disjoint_singleton.mpr hw
  · ext w; simp

private lemma sum_card_slice {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (S : Finset (V × W)) :
    (∑ g : V, (univ.filter fun h : W => (g, h) ∈ S).card) = S.card := by
  calc ∑ g : V, (univ.filter fun h : W => (g, h) ∈ S).card
      = ∑ g : V, ∑ h : W, if (g, h) ∈ S then 1 else 0 := by
          apply sum_congr rfl; intro g _; rw [card_filter]
    _ = ∑ p : V × W, if p ∈ S then 1 else 0 :=
          (Fintype.sum_prod_type (fun p : V × W => if p ∈ S then 1 else 0)).symm
    _ = S.card := by rw [← card_filter, filter_mem_eq_inter, univ_inter]

/-- **Wave 23B Theorem 1 (General Star-Swap Inequality — ALL Finite Mathlib `SimpleGraph`s!):**
For EVERY finite simple graph `G` on `V`, EVERY finite simple graph `H` on `W`, every integer
`k ≥ 1`, every subset `D ⊆ V × W`, and every `StarSwapDesign k`,
`τ_k(G) * τ_k(H) ≤ (a + Γ) * |D| + |V(G □ H) \ N[D]|`. -/
theorem star_swap_ineq (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 1 ≤ k) (des : StarSwapDesign k) (D : Finset (V × W)) :
    (tauK G k : ℚ) * (tauK H k : ℚ) ≤
      (des.a + des.Γ) * (D.card : ℚ) + ((univ \ closedNbhdSet (G □ H) D).card : ℚ) := by
  classical
  let U : Finset (V × W) := univ \ closedNbhdSet (G □ H) D
  by_cases hW : IsEmpty W
  · have htauH : tauK H k = 0 := by
      have hle := tauK_le (G := H) k ∅
      have hemp : (univ \ closedNbhdSet H ∅ : Finset W) = ∅ := by
        ext w; exact isEmptyElim w
      rw [hemp] at hle
      simpa using hle
    rw [htauH, Nat.cast_zero, mul_zero]
    exact add_nonneg (mul_nonneg (des.a_add_Gamma_nonneg hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · rw [not_isEmpty_iff] at hW
    -- Step 1: Choose a cell partition `P` of `W` minimizing `∑ c ∈ P, des.g c.card`.
    let parts : Finset (Finset (Finset W)) := univ.filter (IsCellPartition H)
    have hparts_ne : parts.Nonempty :=
      ⟨univ.image fun w : W => ({w} : Finset W),
        mem_filter.mpr ⟨mem_univ _, singleton_isCellPartition H⟩⟩
    obtain ⟨P, hPmem, hPmin⟩ :=
      Finset.exists_min_image parts (fun Q => ∑ c ∈ Q, des.g c.card) hparts_ne
    have hP : IsCellPartition H P := (mem_filter.mp hPmem).2
    -- Prove `tauK H k ≤ B := ∑ c ∈ P, min c.card k`.
    let B : ℕ := ∑ c ∈ P, min c.card k
    have htauH_le_B : tauK H k ≤ B := by
      let Pbig := P.filter fun c => k ≤ c.card
      let Psmall := P.filter fun c => ¬ k ≤ c.card
      let center : Finset W → W := fun c =>
        if hc : ∃ x : W, c ⊆ closedNbhd H x then hc.choose else hW.some
      let DH : Finset W := Pbig.image center
      have hDH_le : DH.card ≤ Pbig.card := card_image_le
      have hU_sub : univ \ closedNbhdSet H DH ⊆ Psmall.biUnion id := by
        intro h hh
        have hnotN : h ∉ closedNbhdSet H DH := (mem_sdiff.mp hh).2
        have hmem_uni : h ∈ P.biUnion id := hP.2.2.symm ▸ mem_univ h
        obtain ⟨c, hcP, hhc⟩ := mem_biUnion.mp hmem_uni
        refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hcP, fun hbig => ?_⟩, hhc⟩
        have hc_big : c ∈ Pbig := mem_filter.mpr ⟨hcP, hbig⟩
        have hc_ex : ∃ x : W, c ⊆ closedNbhd H x := (hP.1 c hcP).2
        have hcen_mem : center c ∈ DH := mem_image.mpr ⟨c, hc_big, rfl⟩
        have hcen_cov : c ⊆ closedNbhd H (center c) := by
          simp only [center, hc_ex, ↓reduceDIte]
          exact hc_ex.choose_spec
        exact hnotN (mem_closedNbhdSet.mpr ⟨center c, hcen_mem, hcen_cov hhc⟩)
      have hB_split : B = k * Pbig.card + ∑ c ∈ Psmall, c.card := by
        dsimp only [B]
        rw [← sum_filter_add_sum_filter_not P (fun c => k ≤ c.card)]
        congr 1
        · calc ∑ c ∈ Pbig, min c.card k = ∑ _c ∈ Pbig, k :=
                sum_congr rfl fun c hc => min_eq_right (mem_filter.mp hc).2
            _ = k * Pbig.card := by simp [mul_comm]
        · exact sum_congr rfl fun c hc => min_eq_left (le_of_not_ge (mem_filter.mp hc).2)
      calc tauK H k
          ≤ k * DH.card + (univ \ closedNbhdSet H DH).card := tauK_le k DH
        _ ≤ k * Pbig.card + (Psmall.biUnion id).card :=
              Nat.add_le_add (Nat.mul_le_mul_left k hDH_le) (card_le_card hU_sub)
        _ ≤ k * Pbig.card + ∑ c ∈ Psmall, c.card :=
              Nat.add_le_add_left card_biUnion_le _
        _ = B := hB_split.symm
    -- Step 2 & 3: Weighted average over `(c ∈ P, t ∈ Icc 1 c.card, T ∈ c.powersetCard t)`.
    let A : Finset W → Finset V := fun T => univ.filter fun g => ∃ h ∈ T, (g, h) ∈ D
    let Dg : V → Finset W := fun g => univ.filter fun h => (g, h) ∈ D
    let Ug : V → Finset W := fun g => univ.filter fun h => (g, h) ∈ U
    let Vg : V → Finset W := fun g => closedNbhdSet H (Dg g) ∪ Ug g
    -- Key row-inclusion lemma: if `g` is undominated by `A T`, then `T ⊆ Vg g \ Dg g`.
    have hmissed_sub : ∀ (T : Finset W) (g : V),
        g ∉ closedNbhdSet G (A T) → T ⊆ Vg g \ Dg g := by
      intro T g hnot h hhT
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · by_cases hhU : h ∈ Ug g
        · exact mem_union_right _ hhU
        · apply mem_union_left
          have hgh_notU : (g, h) ∉ U := fun hmem => hhU (mem_filter.mpr ⟨mem_univ h, hmem⟩)
          have hgh_dom : (g, h) ∈ closedNbhdSet (G □ H) D := by
            by_contra hnotD; exact hgh_notU (mem_sdiff.mpr ⟨mem_univ _, hnotD⟩)
          obtain ⟨⟨g', h'⟩, hD', hnb⟩ := mem_closedNbhdSet.mp hgh_dom
          rcases mem_closedNbhd.mp hnb with heq | hadj
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact mem_closedNbhdSet.mpr ⟨h, mem_filter.mpr ⟨mem_univ h, hD'⟩, self_mem_closedNbhd H h⟩
          · rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hGadj, hheq⟩ | ⟨hHadj, hgeq⟩
            · dsimp at hGadj hheq; rw [hheq] at hD'
              have hg'A : g' ∈ A T := mem_filter.mpr ⟨mem_univ g', h, hhT, hD'⟩
              exact absurd (mem_closedNbhdSet.mpr ⟨g', hg'A, mem_closedNbhd.mpr (Or.inr hGadj)⟩) hnot
            · dsimp at hHadj hgeq; rw [hgeq] at hD'
              exact mem_closedNbhdSet.mpr
                ⟨h', mem_filter.mpr ⟨mem_univ h', hD'⟩, mem_closedNbhd.mpr (Or.inr hHadj)⟩
      · intro hhD
        have hghD : (g, h) ∈ D := (mem_filter.mp hhD).2
        have hgA : g ∈ A T := mem_filter.mpr ⟨mem_univ g, h, hhT, hghD⟩
        exact hnot (subset_closedNbhdSet G (A T) hgA)
    -- Total weight identity: ∑ c ∈ P, ∑ t ∈ Icc 1 c.card, ∑ T ∈ c.powersetCard t, w(c, t) = B.
    have hw_nonneg : ∀ (c : Finset W) (t : ℕ), 0 ≤ des.q c.card t / (c.card.choose t : ℚ) :=
      fun c t => div_nonneg (des.q_nonneg c.card t) (Nat.cast_nonneg _)
    have hLHS : (B : ℚ) * (tauK G k : ℚ) =
        ∑ c ∈ P, ∑ t ∈ Icc 1 c.card, ∑ _T ∈ c.powersetCard t,
          (des.q c.card t / (c.card.choose t : ℚ)) * (tauK G k : ℚ) := by
      have hB_eq : (B : ℚ) = ∑ c ∈ P, ∑ t ∈ Icc 1 c.card, ∑ _T ∈ c.powersetCard t,
          (des.q c.card t / (c.card.choose t : ℚ)) := by
        dsimp only [B]
        push_cast
        apply sum_congr rfl
        intro c hcP
        have hc_pos : 1 ≤ c.card := Finset.card_pos.mpr (hP.1 c hcP).1
        rw [← des.q_sum c.card hc_pos]
        apply sum_congr rfl
        intro t ht
        have htle : t ≤ c.card := (mem_Icc.mp ht).2
        have hch_pos : (0 : ℚ) < (c.card.choose t : ℚ) := by
          exact_mod_cast Nat.choose_pos htle
        rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hch_pos)]
      rw [hB_eq, sum_mul]
      apply sum_congr rfl; intro c _
      rw [sum_mul]
      apply sum_congr rfl; intro t _
      rw [sum_mul]
    -- Upper bound each sample `T` by `tauK_le k (A T)` and swap row sum `g` to the outside!
    have hsample_le : (B : ℚ) * (tauK G k : ℚ) ≤
        ∑ g : V, ∑ c ∈ P,
          ((k : ℚ) * (∑ t ∈ Icc 1 c.card,
              des.q c.card t * (1 - ((c.card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))) +
           (∑ t ∈ Icc 1 c.card,
              des.q c.card t * ((((c ∩ Vg g).card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ)))) := by
      rw [hLHS]
      -- Bound `(tauK G k : ℚ)` by `∑ g, (k * 1_{g ∈ A T} + 1_{T ⊆ Vg g \ Dg g})`.
      have hT_bound : ∀ T : Finset W, (tauK G k : ℚ) ≤
          ∑ g : V, ((k : ℚ) * (if g ∈ A T then 1 else 0) + (if T ⊆ Vg g \ Dg g then 1 else 0)) := by
        intro T
        have h1 : (tauK G k : ℚ) ≤ (k : ℚ) * ((A T).card : ℚ) + ((univ \ closedNbhdSet G (A T)).card : ℚ) := by
          exact_mod_cast tauK_le k (A T)
        have hAeq : ((A T).card : ℚ) = ∑ g : V, if g ∈ A T then (1 : ℚ) else 0 := by
          rw [sum_boole, filter_mem_eq_inter, univ_inter]
        have hUle : ((univ \ closedNbhdSet G (A T)).card : ℚ) ≤
            ∑ g : V, if T ⊆ Vg g \ Dg g then (1 : ℚ) else 0 := by
          have hcard : (univ \ closedNbhdSet G (A T)).card ≤
              (univ.filter fun g : V => T ⊆ Vg g \ Dg g).card := by
            apply card_le_card
            intro g hg
            exact mem_filter.mpr ⟨mem_univ g, hmissed_sub T g (mem_sdiff.mp hg).2⟩
          calc ((univ \ closedNbhdSet G (A T)).card : ℚ)
              ≤ ((univ.filter fun g : V => T ⊆ Vg g \ Dg g).card : ℚ) := by exact_mod_cast hcard
            _ = ∑ g : V, if T ⊆ Vg g \ Dg g then (1 : ℚ) else 0 := by
                  rw [sum_boole]
        rw [sum_add_distrib, ← mul_sum, ← hAeq]
        linarith
      calc ∑ c ∈ P, ∑ t ∈ Icc 1 c.card, ∑ T ∈ c.powersetCard t,
              (des.q c.card t / (c.card.choose t : ℚ)) * (tauK G k : ℚ)
          ≤ ∑ c ∈ P, ∑ t ∈ Icc 1 c.card, ∑ T ∈ c.powersetCard t,
              (des.q c.card t / (c.card.choose t : ℚ)) *
                ∑ g : V, ((k : ℚ) * (if g ∈ A T then 1 else 0) + (if T ⊆ Vg g \ Dg g then 1 else 0)) := by
            refine sum_le_sum fun c _ => sum_le_sum fun t _ => sum_le_sum fun T _ => ?_
            exact mul_le_mul_of_nonneg_left (hT_bound T) (hw_nonneg c t)
        _ = ∑ g : V, ∑ c ∈ P, ∑ t ∈ Icc 1 c.card, ∑ T ∈ c.powersetCard t,
              (des.q c.card t / (c.card.choose t : ℚ)) *
                ((k : ℚ) * (if g ∈ A T then 1 else 0) + (if T ⊆ Vg g \ Dg g then 1 else 0)) := by
            simp_rw [mul_sum]
            trans (∑ c ∈ P, ∑ g : V, ∑ t ∈ Icc 1 c.card, ∑ T ∈ c.powersetCard t,
              (des.q c.card t / (c.card.choose t : ℚ)) *
                ((k : ℚ) * (if g ∈ A T then 1 else 0) + (if T ⊆ Vg g \ Dg g then 1 else 0)))
            · apply sum_congr rfl; intro c _
              trans (∑ t ∈ Icc 1 c.card, ∑ g : V, ∑ T ∈ c.powersetCard t,
                (des.q c.card t / (c.card.choose t : ℚ)) *
                  ((k : ℚ) * (if g ∈ A T then 1 else 0) + (if T ⊆ Vg g \ Dg g then 1 else 0)))
              · apply sum_congr rfl; intro t _; exact sum_comm
              · exact sum_comm
            · exact sum_comm
        _ = _ := by
            apply sum_congr rfl; intro g _
            apply sum_congr rfl; intro c hcP
            -- Exact combinatorial counting inside cell `c` for row `g`!
            have hDsubV : c ∩ Dg g ⊆ c ∩ Vg g := fun h hh => by
              obtain ⟨hhc, hhd⟩ := mem_inter.mp hh
              exact mem_inter.mpr ⟨hhc, mem_union_left _ (subset_closedNbhdSet H (Dg g) hhd)⟩
            have hinner : ∀ t ∈ Icc 1 c.card,
                (∑ T ∈ c.powersetCard t, (des.q c.card t / (c.card.choose t : ℚ)) *
                  ((k : ℚ) * (if g ∈ A T then 1 else 0) + (if T ⊆ Vg g \ Dg g then 1 else 0))) =
                (k : ℚ) * (des.q c.card t * (1 - ((c.card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))) +
                des.q c.card t * ((((c ∩ Vg g).card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ)) := by
              intro t ht
              have htle : t ≤ c.card := (mem_Icc.mp ht).2
              have hch_ne : (c.card.choose t : ℚ) ≠ 0 :=
                ne_of_gt (by exact_mod_cast Nat.choose_pos htle)
              -- Count `{T ∈ c.powersetCard t | g ∈ A T}` = `s.choose t - (s - d).choose t`.
              have hcntA : ((c.powersetCard t).filter fun T => g ∈ A T).card +
                  (c.card - (c ∩ Dg g).card).choose t = c.card.choose t := by
                have hcompl : (c.powersetCard t).filter (fun T => g ∉ A T) = (c \ (c ∩ Dg g)).powersetCard t := by
                  ext T
                  simp only [mem_filter, mem_powersetCard]
                  constructor
                  · rintro ⟨⟨hTc, hTcard⟩, hno⟩
                    refine ⟨fun h hhT => mem_sdiff.mpr ⟨hTc hhT, fun hmem => hno ?_⟩, hTcard⟩
                    exact mem_filter.mpr ⟨mem_univ g, h, hhT, (mem_filter.mp (mem_inter.mp hmem).2).2⟩
                  · rintro ⟨hTsub, hTcard⟩
                    refine ⟨⟨fun h hhT => (mem_sdiff.mp (hTsub hhT)).1, hTcard⟩, fun hgA => ?_⟩
                    obtain ⟨h, hhT, hgh⟩ := (mem_filter.mp hgA).2
                    exact (mem_sdiff.mp (hTsub hhT)).2
                      (mem_inter.mpr ⟨(mem_sdiff.mp (hTsub hhT)).1, mem_filter.mpr ⟨mem_univ h, hgh⟩⟩)
                have hsplit := card_filter_add_card_filter_not (s := c.powersetCard t) (p := fun T => g ∈ A T)
                rw [hcompl, card_powersetCard, card_sdiff_of_subset inter_subset_left, card_powersetCard] at hsplit
                exact hsplit
              have hcntA_Q : (((c.powersetCard t).filter fun T => g ∈ A T).card : ℚ) / (c.card.choose t : ℚ) =
                  1 - ((c.card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ) := by
                have hQ : (((c.powersetCard t).filter fun T => g ∈ A T).card : ℚ) +
                    ((c.card - (c ∩ Dg g).card).choose t : ℚ) = (c.card.choose t : ℚ) := by
                  exact_mod_cast hcntA
                field_simp [hch_ne]; linarith
              -- Count `{T ∈ c.powersetCard t | T ⊆ Vg g \ Dg g}` = `(v - d).choose t`.
              have hcntU : ((c.powersetCard t).filter fun T => T ⊆ Vg g \ Dg g).card =
                  ((c ∩ Vg g).card - (c ∩ Dg g).card).choose t := by
                have heq : (c.powersetCard t).filter (fun T => T ⊆ Vg g \ Dg g) =
                    ((c ∩ Vg g) \ (c ∩ Dg g)).powersetCard t := by
                  ext T
                  simp only [mem_filter, mem_powersetCard]
                  constructor
                  · rintro ⟨⟨hTc, hTcard⟩, hTV⟩
                    refine ⟨fun h hhT => ?_, hTcard⟩
                    obtain ⟨hhV, hhD⟩ := mem_sdiff.mp (hTV hhT)
                    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hTc hhT, hhV⟩, fun hm => hhD (mem_inter.mp hm).2⟩
                  · rintro ⟨hTsub, hTcard⟩
                    refine ⟨⟨fun h hhT => (mem_inter.mp (mem_sdiff.mp (hTsub hhT)).1).1, hTcard⟩,
                      fun h hhT => ?_⟩
                    obtain ⟨h1, h2⟩ := mem_sdiff.mp (hTsub hhT)
                    obtain ⟨hhc, hhV⟩ := mem_inter.mp h1
                    exact mem_sdiff.mpr ⟨hhV, fun hhD => h2 (mem_inter.mpr ⟨hhc, hhD⟩)⟩
                rw [heq, card_powersetCard, card_sdiff_of_subset hDsubV]
              -- Assemble the inner sum over `T ∈ c.powersetCard t`.
              rw [← mul_sum, sum_add_distrib, ← mul_sum]
              have hs1 : (∑ T ∈ c.powersetCard t, if g ∈ A T then (1 : ℚ) else 0) =
                  (((c.powersetCard t).filter fun T => g ∈ A T).card : ℚ) := by
                rw [sum_boole]
              have hs2 : (∑ T ∈ c.powersetCard t, if T ⊆ Vg g \ Dg g then (1 : ℚ) else 0) =
                  (((c.powersetCard t).filter fun T => T ⊆ Vg g \ Dg g).card : ℚ) := by
                rw [sum_boole]
              rw [hs1, hs2, hcntU]
              calc (des.q c.card t / (c.card.choose t : ℚ)) *
                      ((k : ℚ) * (((c.powersetCard t).filter fun T => g ∈ A T).card : ℚ) +
                        (((c ∩ Vg g).card - (c ∩ Dg g).card).choose t : ℚ))
                  = (k : ℚ) * (des.q c.card t *
                      ((((c.powersetCard t).filter fun T => g ∈ A T).card : ℚ) / (c.card.choose t : ℚ))) +
                    des.q c.card t *
                      ((((c ∩ Vg g).card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ)) := by ring
                _ = _ := by rw [hcntA_Q]
            rw [sum_congr rfl hinner, sum_add_distrib, ← mul_sum]
    -- Step 4 & 5: Apply `(★)` on each `(g, c)` and the Star-Swap on each row `g`!
    have hrow_le : ∀ g : V,
        (∑ c ∈ P,
          ((k : ℚ) * (∑ t ∈ Icc 1 c.card,
              des.q c.card t * (1 - ((c.card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))) +
           (∑ t ∈ Icc 1 c.card,
              des.q c.card t * ((((c ∩ Vg g).card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))))) ≤
        (des.a + des.Γ) * ((Dg g).card : ℚ) + ((Ug g).card : ℚ) := by
      intro g
      -- Step 4: Apply `(★)` cell by cell.
      have hcell : ∀ c ∈ P,
          (k : ℚ) * (∑ t ∈ Icc 1 c.card,
            des.q c.card t * (1 - ((c.card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))) +
          (∑ t ∈ Icc 1 c.card,
            des.q c.card t * ((((c ∩ Vg g).card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))) ≤
          des.a * ((c ∩ Dg g).card : ℚ) + des.g c.card - des.g (c.card - (c ∩ Vg g).card) := by
        intro c _
        have hvle : (c ∩ Vg g).card ≤ c.card := card_le_card inter_subset_left
        have hdle : (c ∩ Dg g).card ≤ (c ∩ Vg g).card := card_le_card fun h hh => by
          obtain ⟨hhc, hhd⟩ := mem_inter.mp hh
          exact mem_inter.mpr ⟨hhc, mem_union_left _ (subset_closedNbhdSet H (Dg g) hhd)⟩
        by_cases hv0 : (c ∩ Vg g).card = 0
        · have hd0 : (c ∩ Dg g).card = 0 := Nat.eq_zero_of_le_zero (hv0 ▸ hdle)
          rw [hv0, hd0]
          have hs1 : (∑ t ∈ Icc 1 c.card,
              des.q c.card t * (1 - ((c.card - 0).choose t : ℚ) / (c.card.choose t : ℚ))) = 0 := by
            apply sum_eq_zero; intro t ht
            have hch : (c.card.choose t : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.choose_pos (mem_Icc.mp ht).2)
            simp [div_self hch]
          have hs2 : (∑ t ∈ Icc 1 c.card,
              des.q c.card t * (((0 - 0).choose t : ℚ) / (c.card.choose t : ℚ))) = 0 := by
            apply sum_eq_zero; intro t ht
            have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
            have h0 : Nat.choose 0 t = 0 := Nat.choose_eq_zero_of_lt ht1
            simp [h0]
          rw [hs1, hs2]; norm_num
        · exact des.star_cond c.card (c ∩ Vg g).card (c ∩ Dg g).card (Nat.pos_of_ne_zero hv0) hvle hdle
      -- Sum `|c ∩ Dg g|` over `c ∈ P` equals `|Dg g|`.
      have hsum_Dg : ∑ c ∈ P, ((c ∩ Dg g).card : ℚ) = ((Dg g).card : ℚ) := by
        have hnat : ∑ c ∈ P, (c ∩ Dg g).card = (Dg g).card := by
          have hdisj_inter : (P : Set (Finset W)).PairwiseDisjoint (fun c => c ∩ Dg g) := by
            intro c₁ hc₁ c₂ hc₂ hne
            exact (hP.2.1 c₁ hc₁ c₂ hc₂ hne).mono inter_subset_left inter_subset_left
          rw [← card_biUnion hdisj_inter]
          congr 1; ext h
          simp only [mem_biUnion, mem_inter]
          constructor
          · rintro ⟨_, _, _, hh⟩; exact hh
          · intro hh
            have hmem : h ∈ P.biUnion id := hP.2.2.symm ▸ mem_univ h
            obtain ⟨c, hcP, hhc⟩ := mem_biUnion.mp hmem
            exact ⟨c, hcP, hhc, hh⟩
        exact_mod_cast hnat
      -- Step 5: Star-Swap! Construct the competing cell partition `P' = P_rem ∪ P_stars ∪ P_single`.
      let P_rem : Finset (Finset W) := (P.image fun c => c \ Vg g).filter Finset.Nonempty
      let owner : W → W := fun h =>
        if hh : ∃ x ∈ Dg g, h ∈ closedNbhd H x then hh.choose else h
      let star : W → Finset W := fun x => (closedNbhdSet H (Dg g)).filter fun h => owner h = x
      let P_stars : Finset (Finset W) := (Dg g).image star |>.filter Finset.Nonempty
      let P_single : Finset (Finset W) := (Ug g).image fun h => ({h} : Finset W)
      let P' : Finset (Finset W) := P_rem ∪ P_stars ∪ P_single
      -- Disjointness of `closedNbhdSet H (Dg g)` and `Ug g`:
      have hdisj_NU : Disjoint (closedNbhdSet H (Dg g)) (Ug g) := by
        rw [disjoint_left]
        intro h hhN hhU
        obtain ⟨x, hxD, hhx⟩ := mem_closedNbhdSet.mp hhN
        have hgxD : (g, x) ∈ D := (mem_filter.mp hxD).2
        have hghU : (g, h) ∈ U := (mem_filter.mp hhU).2
        have hgh_nb : (g, h) ∈ closedNbhd (G □ H) (g, x) := by
          rcases mem_closedNbhd.mp hhx with rfl | hadj
          · exact self_mem_closedNbhd _ _
          · exact mem_closedNbhd.mpr (Or.inr ((SimpleGraph.boxProd_adj).mpr (Or.inr ⟨hadj, rfl⟩)))
        exact (mem_sdiff.mp hghU).2 (mem_closedNbhdSet.mpr ⟨(g, x), hgxD, hgh_nb⟩)
      -- Verify `P'` is a valid `IsCellPartition H P'`.
      have hP'_part : IsCellPartition H P' := by
        have hstar_sub : ∀ x ∈ Dg g, star x ⊆ closedNbhd H x := by
          intro x _ h hh
          obtain ⟨hhN, hown⟩ := mem_filter.mp hh
          have hex : ∃ y ∈ Dg g, h ∈ closedNbhd H y := mem_closedNbhdSet.mp hhN
          have hspec : owner h ∈ Dg g ∧ h ∈ closedNbhd H (owner h) := by
            simp only [owner, hex, ↓reduceDIte]
            exact hex.choose_spec
          rw [hown] at hspec; exact hspec.2
        have hrem_sub_compl : ∀ c' ∈ P_rem, ∀ h ∈ c', h ∉ Vg g := by
          intro c' hc' h hh
          obtain ⟨c, _, rfl⟩ := mem_image.mp (mem_filter.mp hc').1
          exact (mem_sdiff.mp hh).2
        have hstars_sub_N : ∀ c' ∈ P_stars, ∀ h ∈ c', h ∈ closedNbhdSet H (Dg g) := by
          intro c' hc' h hh
          obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hc').1
          exact (mem_filter.mp hh).1
        have hsingle_sub_U : ∀ c' ∈ P_single, ∀ h ∈ c', h ∈ Ug g := by
          intro c' hc' h hh
          obtain ⟨y, hyU, rfl⟩ := mem_image.mp hc'
          rw [mem_singleton.mp hh]; exact hyU
        refine ⟨?_, ?_, ?_⟩
        · intro c' hc'
          simp only [P', mem_union] at hc'
          rcases hc' with (hc' | hc') | hc'
          · obtain ⟨hc'_img, hc'_ne⟩ := mem_filter.mp hc'
            obtain ⟨c, hcP, rfl⟩ := mem_image.mp hc'_img
            obtain ⟨x, hx⟩ := (hP.1 c hcP).2
            exact ⟨hc'_ne, x, sdiff_subset.trans hx⟩
          · obtain ⟨hc'_img, hc'_ne⟩ := mem_filter.mp hc'
            obtain ⟨x, hxD, rfl⟩ := mem_image.mp hc'_img
            exact ⟨hc'_ne, x, hstar_sub x hxD⟩
          · obtain ⟨y, _, rfl⟩ := mem_image.mp hc'
            exact ⟨singleton_nonempty y, y, singleton_subset_iff.mpr (self_mem_closedNbhd H y)⟩
        · intro c₁ hc₁ c₂ hc₂ hne
          rw [disjoint_left]
          intro h hh1 hh2
          simp only [P', mem_union] at hc₁ hc₂
          rcases hc₁ with (hc₁ | hc₁) | hc₁ <;> rcases hc₂ with (hc₂ | hc₂) | hc₂
          · obtain ⟨a, haP, rfl⟩ := mem_image.mp (mem_filter.mp hc₁).1
            obtain ⟨b, hbP, rfl⟩ := mem_image.mp (mem_filter.mp hc₂).1
            have hab : a ≠ b := fun heq => hne (by rw [heq])
            exact disjoint_left.mp (hP.2.1 a haP b hbP hab) (mem_sdiff.mp hh1).1 (mem_sdiff.mp hh2).1
          · exact hrem_sub_compl c₁ hc₁ h hh1 (mem_union_left _ (hstars_sub_N c₂ hc₂ h hh2))
          · exact hrem_sub_compl c₁ hc₁ h hh1 (mem_union_right _ (hsingle_sub_U c₂ hc₂ h hh2))
          · exact hrem_sub_compl c₂ hc₂ h hh2 (mem_union_left _ (hstars_sub_N c₁ hc₁ h hh1))
          · obtain ⟨x₁, _, rfl⟩ := mem_image.mp (mem_filter.mp hc₁).1
            obtain ⟨x₂, _, rfl⟩ := mem_image.mp (mem_filter.mp hc₂).1
            have h1 := (mem_filter.mp hh1).2
            have h2 := (mem_filter.mp hh2).2
            exact hne (by rw [← h1, h2])
          · exact disjoint_left.mp hdisj_NU (hstars_sub_N c₁ hc₁ h hh1) (hsingle_sub_U c₂ hc₂ h hh2)
          · exact hrem_sub_compl c₂ hc₂ h hh2 (mem_union_right _ (hsingle_sub_U c₁ hc₁ h hh1))
          · exact disjoint_left.mp hdisj_NU (hstars_sub_N c₂ hc₂ h hh2) (hsingle_sub_U c₁ hc₁ h hh1)
          · obtain ⟨y₁, _, rfl⟩ := mem_image.mp hc₁
            obtain ⟨y₂, _, rfl⟩ := mem_image.mp hc₂
            have hy1 := mem_singleton.mp hh1
            have hy2 := mem_singleton.mp hh2
            exact hne (by rw [← hy1, hy2])
        · ext h
          simp only [mem_biUnion, id_eq, mem_univ, iff_true]
          by_cases hhV : h ∈ Vg g
          · rcases mem_union.mp hhV with hhN | hhU
            · have hex : ∃ x ∈ Dg g, h ∈ closedNbhd H x := mem_closedNbhdSet.mp hhN
              have hown_mem : owner h ∈ Dg g := by
                simp only [owner, hex, ↓reduceDIte]
                exact hex.choose_spec.1
              have hhstar : h ∈ star (owner h) := mem_filter.mpr ⟨hhN, rfl⟩
              refine ⟨star (owner h), mem_union_left _ (mem_union_right _ ?_), hhstar⟩
              exact mem_filter.mpr ⟨mem_image.mpr ⟨owner h, hown_mem, rfl⟩, ⟨h, hhstar⟩⟩
            · exact ⟨{h}, mem_union_right _ (mem_image.mpr ⟨h, hhU, rfl⟩), mem_singleton_self h⟩
          · have hmem : h ∈ P.biUnion id := hP.2.2.symm ▸ mem_univ h
            obtain ⟨c, hcP, hhc⟩ := mem_biUnion.mp hmem
            have hhc' : h ∈ c \ Vg g := mem_sdiff.mpr ⟨hhc, hhV⟩
            refine ⟨c \ Vg g, mem_union_left _ (mem_union_left _ ?_), hhc'⟩
            exact mem_filter.mpr ⟨mem_image.mpr ⟨c, hcP, rfl⟩, ⟨h, hhc'⟩⟩
      -- Bound the potential `∑ c' ∈ P', des.g c'.card`.
      have hdisj_P12 : Disjoint P_rem P_stars := by
        rw [disjoint_left]
        intro c' hc1 hc2
        obtain ⟨h, hh⟩ := (mem_filter.mp hc1).2
        obtain ⟨c, _, rfl⟩ := mem_image.mp (mem_filter.mp hc1).1
        obtain ⟨x, _, hxEq⟩ := mem_image.mp (mem_filter.mp hc2).1
        have hhN : h ∈ closedNbhdSet H (Dg g) := (mem_filter.mp (hxEq ▸ hh)).1
        exact (mem_sdiff.mp hh).2 (mem_union_left _ hhN)
      have hdisj_P123 : Disjoint (P_rem ∪ P_stars) P_single := by
        rw [disjoint_left]
        intro c' hc12 hc3
        obtain ⟨y, hyU, rfl⟩ := mem_image.mp hc3
        rcases mem_union.mp hc12 with hc1 | hc2
        · obtain ⟨c, _, hcEq⟩ := mem_image.mp (mem_filter.mp hc1).1
          have hy : y ∈ c \ Vg g := hcEq.symm ▸ mem_singleton_self y
          exact (mem_sdiff.mp hy).2 (mem_union_right _ hyU)
        · obtain ⟨x, _, hxEq⟩ := mem_image.mp (mem_filter.mp hc2).1
          have hyN : y ∈ closedNbhdSet H (Dg g) := (mem_filter.mp (hxEq.symm ▸ mem_singleton_self y)).1
          exact disjoint_left.mp hdisj_NU hyN hyU
      have hsum_rem : ∑ c' ∈ P_rem, des.g c'.card =
          ∑ c ∈ P, des.g (c.card - (c ∩ Vg g).card) := by
        have hbij : ∑ c' ∈ P_rem, des.g c'.card =
            ∑ c ∈ P.filter (fun c => (c \ Vg g).Nonempty), des.g (c \ Vg g).card := by
          symm
          refine Finset.sum_bij (fun c _ => c \ Vg g) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro c hc
            exact mem_filter.mpr ⟨mem_image.mpr ⟨c, (mem_filter.mp hc).1, rfl⟩, (mem_filter.mp hc).2⟩
          · intro c₁ hc₁ c₂ hc₂ heq
            by_contra hne
            obtain ⟨h, hh1⟩ := (mem_filter.mp hc₁).2
            have hh2 : h ∈ c₂ \ Vg g := heq ▸ hh1
            exact disjoint_left.mp (hP.2.1 c₁ (mem_filter.mp hc₁).1 c₂ (mem_filter.mp hc₂).1 hne)
              (mem_sdiff.mp hh1).1 (mem_sdiff.mp hh2).1
          · intro c' hc'
            obtain ⟨hc'_img, hc'_ne⟩ := mem_filter.mp hc'
            obtain ⟨c, hcP, rfl⟩ := mem_image.mp hc'_img
            exact ⟨c, mem_filter.mpr ⟨hcP, hc'_ne⟩, rfl⟩
        rw [hbij]
        have hsub_zero : ∑ c ∈ P.filter (fun c => (c \ Vg g).Nonempty), des.g (c \ Vg g).card =
            ∑ c ∈ P, des.g (c \ Vg g).card := by
          apply sum_subset (filter_subset _ _)
          intro c hcP hnot
          have hemp : c \ Vg g = ∅ := not_nonempty_iff_eq_empty.mp fun hne =>
            hnot (mem_filter.mpr ⟨hcP, hne⟩)
          rw [hemp, card_empty, des.g_zero]
        rw [hsub_zero]
        apply sum_congr rfl; intro c _
        have hcard_eq : (c \ Vg g).card = c.card - (c ∩ Vg g).card := by
          have h := card_sdiff_add_card_inter c (Vg g); omega
        rw [hcard_eq]
      have hsum_stars : ∑ c' ∈ P_stars, des.g c'.card ≤ des.Γ * ((Dg g).card : ℚ) := by
        calc ∑ c' ∈ P_stars, des.g c'.card
            ≤ ∑ _c' ∈ P_stars, des.Γ := sum_le_sum fun c' _ => des.g_le c'.card
          _ = (P_stars.card : ℚ) * des.Γ := by simp [nsmul_eq_mul]
          _ ≤ ((Dg g).card : ℚ) * des.Γ := by
                apply mul_le_mul_of_nonneg_right _ des.Gamma_nonneg
                have hle : P_stars.card ≤ (Dg g).card :=
                  (card_filter_le _ _).trans card_image_le
                exact_mod_cast hle
          _ = des.Γ * ((Dg g).card : ℚ) := mul_comm _ _
      have hsum_single : ∑ c' ∈ P_single, des.g c'.card = ((Ug g).card : ℚ) := by
        rw [sum_image (fun x _ y _ h => singleton_injective h)]
        simp [des.g_one]
      have hmin_ineq : ∑ c ∈ P, des.g c.card ≤ ∑ c' ∈ P', des.g c'.card :=
        hPmin P' (mem_filter.mpr ⟨mem_univ P', hP'_part⟩)
      have hP'_sum : ∑ c' ∈ P', des.g c'.card =
          (∑ c ∈ P, des.g (c.card - (c ∩ Vg g).card)) +
          (∑ c' ∈ P_stars, des.g c'.card) + ((Ug g).card : ℚ) := by
        dsimp only [P']
        rw [sum_union hdisj_P123, sum_union hdisj_P12, hsum_rem, hsum_single]
      have hswap_bound : ∑ c ∈ P, (des.g c.card - des.g (c.card - (c ∩ Vg g).card)) ≤
          des.Γ * ((Dg g).card : ℚ) + ((Ug g).card : ℚ) := by
        rw [sum_sub_distrib]; linarith
      calc ∑ c ∈ P,
              ((k : ℚ) * (∑ t ∈ Icc 1 c.card,
                  des.q c.card t * (1 - ((c.card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))) +
               (∑ t ∈ Icc 1 c.card,
                  des.q c.card t * ((((c ∩ Vg g).card - (c ∩ Dg g).card).choose t : ℚ) / (c.card.choose t : ℚ))))
          ≤ ∑ c ∈ P, (des.a * ((c ∩ Dg g).card : ℚ) + (des.g c.card - des.g (c.card - (c ∩ Vg g).card))) := by
            refine sum_le_sum fun c hc => ?_
            linarith [hcell c hc]
        _ = des.a * (∑ c ∈ P, ((c ∩ Dg g).card : ℚ)) +
              ∑ c ∈ P, (des.g c.card - des.g (c.card - (c ∩ Vg g).card)) := by
            rw [sum_add_distrib, ← mul_sum]
        _ ≤ des.a * ((Dg g).card : ℚ) + (des.Γ * ((Dg g).card : ℚ) + ((Ug g).card : ℚ)) := by
            rw [hsum_Dg]; linarith
        _ = (des.a + des.Γ) * ((Dg g).card : ℚ) + ((Ug g).card : ℚ) := by ring
    -- Step 6: Sum over all rows `g : V` and combine with `tauK H k ≤ B`!
    have hsum_D : ∑ g : V, ((Dg g).card : ℚ) = (D.card : ℚ) := by
      exact_mod_cast sum_card_slice D
    have hsum_U : ∑ g : V, ((Ug g).card : ℚ) = (U.card : ℚ) := by
      exact_mod_cast sum_card_slice U
    have hB_tauG : (B : ℚ) * (tauK G k : ℚ) ≤ (des.a + des.Γ) * (D.card : ℚ) + (U.card : ℚ) := by
      calc (B : ℚ) * (tauK G k : ℚ)
          ≤ ∑ g : V, ((des.a + des.Γ) * ((Dg g).card : ℚ) + ((Ug g).card : ℚ)) :=
            hsample_le.trans (sum_le_sum fun g _ => hrow_le g)
        _ = (des.a + des.Γ) * (∑ g : V, ((Dg g).card : ℚ)) + ∑ g : V, ((Ug g).card : ℚ) := by
            rw [sum_add_distrib, ← mul_sum]
        _ = (des.a + des.Γ) * (D.card : ℚ) + (U.card : ℚ) := by rw [hsum_D, hsum_U]
    have htauH_Q : (tauK H k : ℚ) ≤ (B : ℚ) := by exact_mod_cast htauH_le_B
    calc (tauK G k : ℚ) * (tauK H k : ℚ)
        = (tauK H k : ℚ) * (tauK G k : ℚ) := mul_comm _ _
      _ ≤ (B : ℚ) * (tauK G k : ℚ) := mul_le_mul_of_nonneg_right htauH_Q (Nat.cast_nonneg _)
      _ ≤ (des.a + des.Γ) * (D.card : ℚ) + (U.card : ℚ) := hB_tauG

end StarSwapTheorem1

/-! ## 3. Wave 23B Theorem 2: By-Hand Design `C_k = 3 - 1/k` (Zero Computers, Zero Calculus!) -/

section HandDesign

/-! ### Elementary Combinatorial & Algebraic Lemmas (100% over `ℚ`) -/

/-- Exact binomial-ratio absorption: `C(s-1, t-1) / C(s, t) = t / s` for `1 ≤ t ≤ s`. -/
lemma choose_pred_div_choose {s t : ℕ} (ht1 : 1 ≤ t) (htle : t ≤ s) :
    ((s - 1).choose (t - 1) : ℚ) / (s.choose t : ℚ) = (t : ℚ) / (s : ℚ) := by
  have hs1 : 1 ≤ s := ht1.trans htle
  have hsne : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hch_ne : (s.choose t : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.choose_pos htle)
  have hnat : s * (s - 1).choose (t - 1) = t * s.choose t := by
    have h := Nat.add_one_mul_choose_eq (s - 1) (t - 1)
    rw [show s - 1 + 1 = s by omega, show t - 1 + 1 = t by omega] at h
    linarith
  have hQ : (s : ℚ) * ((s - 1).choose (t - 1) : ℚ) = (t : ℚ) * (s.choose t : ℚ) := by
    exact_mod_cast hnat
  rw [div_eq_div_iff hch_ne hsne]
  linarith

/-- Union bound on hitting `d` elements: `1 - C(s - d, t) / C(s, t) ≤ d * t / s`. -/
lemma one_sub_choose_div_le {s t d : ℕ} (ht1 : 1 ≤ t) (htle : t ≤ s) (hd : d ≤ s) :
    1 - ((s - d).choose t : ℚ) / (s.choose t : ℚ) ≤ (d : ℚ) * (t : ℚ) / (s : ℚ) := by
  have hch_pos : (0 : ℚ) < (s.choose t : ℚ) := by exact_mod_cast Nat.choose_pos htle
  induction d with
  | zero =>
    simp [div_self (ne_of_gt hch_pos)]
  | succ d ih =>
    have hd_le : d ≤ s := by omega
    have hrec := ih hd_le
    have hpascal : (s - d).choose t = (s - (d + 1)).choose t + (s - (d + 1)).choose (t - 1) := by
      have h1 : s - d = (s - (d + 1)) + 1 := by omega
      have h2 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [h1, h2]
      rw [Nat.choose_succ_succ, add_comm]
      simp [← h2]
    have hmono : (s - (d + 1)).choose (t - 1) ≤ (s - 1).choose (t - 1) :=
      Nat.choose_le_choose (t - 1) (by omega)
    have hstep : ((s - (d + 1)).choose (t - 1) : ℚ) / (s.choose t : ℚ) ≤ (t : ℚ) / (s : ℚ) := by
      rw [← choose_pred_div_choose ht1 htle]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmono) (le_of_lt hch_pos)
    have hdiff : 1 - ((s - (d + 1)).choose t : ℚ) / (s.choose t : ℚ) =
        (1 - ((s - d).choose t : ℚ) / (s.choose t : ℚ)) +
        ((s - (d + 1)).choose (t - 1) : ℚ) / (s.choose t : ℚ) := by
      have hQ : ((s - d).choose t : ℚ) =
          ((s - (d + 1)).choose t : ℚ) + ((s - (d + 1)).choose (t - 1) : ℚ) := by
        exact_mod_cast hpascal
      rw [hQ, add_div]; ring
    rw [hdiff]
    have hcast : ((d + 1 : ℕ) : ℚ) * (t : ℚ) / (s : ℚ) =
        (d : ℚ) * (t : ℚ) / (s : ℚ) + (t : ℚ) / (s : ℚ) := by push_cast; ring
    linarith

/-- Hypergeometric-to-binomial bound: `C(a, m) / C(b, m) ≤ (a / b)^m` for `a ≤ b`, `1 ≤ b`. -/
lemma choose_div_choose_le_pow {a b m : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (hm : m ≤ b) :
    (a.choose m : ℚ) / (b.choose m : ℚ) ≤ ((a : ℚ) / (b : ℚ)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch_b_pos : (0 : ℚ) < (b.choose (m + 1) : ℚ) := by exact_mod_cast Nat.choose_pos hm
    by_cases hma : m + 1 ≤ a
    · have hrec := ih (by omega)
      have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have hstep_a : (m + 1) * a.choose (m + 1) = (a - m) * a.choose m := by
        have h := Nat.choose_succ_right_eq a m; linarith
      have hstep_b : (m + 1) * b.choose (m + 1) = (b - m) * b.choose m := by
        have h := Nat.choose_succ_right_eq b m; linarith
      have hbm_pos : (0 : ℚ) < ((b - m : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - m)
      have hch_bm_pos : (0 : ℚ) < (b.choose m : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ b)
      have hratio : (a.choose (m + 1) : ℚ) / (b.choose (m + 1) : ℚ) =
          ((a.choose m : ℚ) / (b.choose m : ℚ)) * (((a - m : ℕ) : ℚ) / ((b - m : ℕ) : ℚ)) := by
        have haQ : ((m + 1 : ℕ) : ℚ) * (a.choose (m + 1) : ℚ) = ((a - m : ℕ) : ℚ) * (a.choose m : ℚ) := by
          exact_mod_cast hstep_a
        have hbQ : ((m + 1 : ℕ) : ℚ) * (b.choose (m + 1) : ℚ) = ((b - m : ℕ) : ℚ) * (b.choose m : ℚ) := by
          exact_mod_cast hstep_b
        have hm1ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [ne_of_gt hch_b_pos, ne_of_gt hch_bm_pos, ne_of_gt hbm_pos]
        nlinarith
      have hfrac : ((a - m : ℕ) : ℚ) / ((b - m : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
        rw [div_le_div_iff₀ hbm_pos hb_pos]
        have ha_sub : ((a - m : ℕ) : ℚ) = (a : ℚ) - (m : ℚ) := Nat.cast_sub (by omega)
        have hb_sub : ((b - m : ℕ) : ℚ) = (b : ℚ) - (m : ℚ) := Nat.cast_sub (by omega)
        rw [ha_sub, hb_sub]
        have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
        have hmQ : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
        nlinarith
      rw [hratio, pow_succ]
      exact mul_le_mul hrec hfrac (div_nonneg (Nat.cast_nonneg _) (le_of_lt hbm_pos))
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos)) m)
    · have h0 : a.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, zero_div]
      exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

/-- Exact algebraic sum identity (zero calculus!): for every `n : ℕ` and `w : ℚ` with `0 ≤ w`,
`((n + 1 : ℚ) - n * w) * w ^ n ≤ 1`.
Proof: `1 - ((n + 1) - n * w) * w ^ n = (1 - w)^2 * ∑_{i < n} (i + 1) * w ^ i ≥ 0`! -/
lemma poly_weighted_amgm (n : ℕ) {w : ℚ} (hw : 0 ≤ w) :
    ((n + 1 : ℚ) - (n : ℚ) * w) * w ^ n ≤ 1 := by
  have hid : (1 - w) ^ 2 * (∑ i ∈ range n, ((i + 1 : ℕ) : ℚ) * w ^ i) =
      1 - ((n + 1 : ℚ) - (n : ℚ) * w) * w ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hnn : 0 ≤ (1 - w) ^ 2 * (∑ i ∈ range n, ((i + 1 : ℕ) : ℚ) * w ^ i) :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw i))
  linarith

/-- Bernoulli's inequality over `ℚ`: `1 + m * a ≤ (1 + a) ^ m` for `0 ≤ a`. -/
lemma one_add_mul_le_pow (m : ℕ) {a : ℚ} (ha : 0 ≤ a) :
    1 + (m : ℚ) * a ≤ (1 + a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : (1 + (m : ℚ) * a) * (1 + a) ≤ (1 + a) ^ m * (1 + a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (m : ℚ) * a * a := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) ha) ha
    push_cast
    linarith

/-- Key elementary inequality for `y ≥ 2` (`Wave 23B §2`, zero calculus!):
for every `t ≥ 2` and `0 ≤ x ≤ 1`, `(1 - x) * x ^ (t - 1) ≤ 1 / (2 * t)`. -/
lemma one_sub_mul_pow_le_inv_two_mul {t : ℕ} (ht : 2 ≤ t) {x : ℚ} (hx0 : 0 ≤ x) :
    (1 - x) * x ^ (t - 1) ≤ 1 / (2 * (t : ℚ)) := by
  set n := t - 1
  have hn1 : 1 ≤ n := by omega
  have ht_eq : (t : ℚ) = (n : ℚ) + 1 := by exact_mod_cast (by omega : t = n + 1)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
  set w : ℚ := (t : ℚ) * x / (n : ℚ)
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg (le_of_lt ht_pos) hx0) (le_of_lt hn_pos)
  have h1 := poly_weighted_amgm n hw0
  -- `(n + 1 - n * w) * w^n = t * (1 - x) * (t / n)^n * x^n ≤ 1`.
  have hrew : ((n + 1 : ℚ) - (n : ℚ) * w) * w ^ n =
      (t : ℚ) * (1 - x) * x ^ n * ((t : ℚ) / (n : ℚ)) ^ n := by
    dsimp only [w]
    rw [show (t : ℚ) * x / (n : ℚ) = ((t : ℚ) / (n : ℚ)) * x by ring, mul_pow]
    have hnw : (n : ℚ) * ((t : ℚ) / (n : ℚ) * x) = (t : ℚ) * x := by
      field_simp [ne_of_gt hn_pos]
    rw [hnw, ← ht_eq]; ring
  rw [hrew] at h1
  -- By Bernoulli: `((t : ℚ) / n)^n = (1 + 1 / n)^n ≥ 1 + n * (1 / n) = 2`!
  have hbern : (2 : ℚ) ≤ ((t : ℚ) / (n : ℚ)) ^ n := by
    have hsplit : (t : ℚ) / (n : ℚ) = 1 + 1 / (n : ℚ) := by
      rw [ht_eq]; field_simp [ne_of_gt hn_pos]
    rw [hsplit]
    have hb := one_add_mul_le_pow n (div_nonneg zero_le_one (le_of_lt hn_pos))
    have hcancel : (n : ℚ) * (1 / (n : ℚ)) = 1 := by field_simp [ne_of_gt hn_pos]
    linarith
  have hpow_pos : (0 : ℚ) < ((t : ℚ) / (n : ℚ)) ^ n := lt_of_lt_of_le (by norm_num) hbern
  by_cases hx1 : x ≤ 1
  · have hnn : 0 ≤ (t : ℚ) * (1 - x) * x ^ n :=
      mul_nonneg (mul_nonneg (le_of_lt ht_pos) (sub_nonneg.mpr hx1)) (pow_nonneg hx0 n)
    have h2 : (t : ℚ) * (1 - x) * x ^ n * 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hbern hnn).trans h1
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < 2 * (t : ℚ))]
    linarith
  · have hneg : (1 - x) * x ^ n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hx0 n)
    exact hneg.trans (div_nonneg zero_le_one (by positivity))

/-! ### Explicit Hand Design Construction (`C_k = 3 - 1/k` for EVERY integer `k ≥ 1`) -/

/-- Potential function `g` of Wave 23B Theorem 2: `g(s) = s` for `s ≤ k`, and
`g(s) = 2k - 1 - k(k - 1)/s` for `s > k`. -/
def handG (k s : ℕ) : ℚ :=
  if s ≤ k then (s : ℚ) else (2 * k - 1 : ℚ) - (k : ℚ) * ((k : ℚ) - 1) / (s : ℚ)

/-- Sampling weights `q_s(t)` of Wave 23B Theorem 2: singletons for `s ≤ k`, and
`⌊s/k⌋` / `⌊s/k⌋ + 1` with exact mean `s/k` and total weight `k` for `s > k`. -/
def handQ (k s t : ℕ) : ℚ :=
  if s = 0 then 0
  else if s ≤ k then (if t = 1 then (s : ℚ) else 0)
  else
    let f := s / k
    let rem := s % k
    if t = f then ((k - rem : ℕ) : ℚ)
    else if t = f + 1 then (rem : ℚ)
    else 0

lemma handG_formula_ge_pred {k r : ℕ} (hk : 2 ≤ k) (hr : k - 1 ≤ r) :
    handG k r = (2 * k - 1 : ℚ) - (k : ℚ) * ((k : ℚ) - 1) / (r : ℚ) := by
  unfold handG
  split_ifs with hle
  · have hcases : r = k - 1 ∨ r = k := by omega
    rcases hcases with rfl | rfl
    · have hne : ((k - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
      have hsub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
      rw [hsub] at hne ⊢
      field_simp [hne]; ring
    · have hne : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      field_simp [hne]; ring
  · rfl

lemma handQ_nonneg (k s t : ℕ) : 0 ≤ handQ k s t := by
  unfold handQ
  split_ifs <;> positivity

lemma handQ_sum {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∑ t ∈ Icc 1 s, handQ k s t = (min s k : ℚ) := by
  have hs0 : s ≠ 0 := by omega
  by_cases hsk : s ≤ k
  · have hrew : ∀ t ∈ Icc 1 s, handQ k s t = if t = 1 then (s : ℚ) else 0 := fun t _ => by
      simp [handQ, hs0, hsk]
    have h1mem : (1 : ℕ) ∈ Icc 1 s := mem_Icc.mpr ⟨le_rfl, hs⟩
    rw [sum_congr rfl hrew, sum_ite_eq', ite_eq_left_iff.mpr fun hm => absurd h1mem hm,
      min_eq_left (by exact_mod_cast hsk : (s : ℚ) ≤ (k : ℚ))]
  · have hgt : k < s := by omega
    set f := s / k
    set rem := s % k
    have hf1 : 1 ≤ f := Nat.div_pos (by omega) (by omega)
    have hfle : f ≤ s := Nat.div_le_self s k
    have hrem_lt : rem < k := Nat.mod_lt s (by omega)
    have hfmem : f ∈ Icc 1 s := mem_Icc.mpr ⟨hf1, hfle⟩
    have hrew : ∀ t ∈ Icc 1 s, handQ k s t =
        (if t = f then ((k - rem : ℕ) : ℚ) else 0) +
        (if t = f + 1 then (rem : ℚ) else 0) := fun t _ => by
      simp only [handQ, hs0, hsk, ↓reduceIte]
      by_cases htf : t = f
      · subst htf; simp [f, rem]
      · by_cases htf1 : t = f + 1
        · subst htf1; simp [f, rem]
        · simp [htf, htf1, f]
    rw [sum_congr rfl hrew, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left_iff.mpr fun hm => absurd hfmem hm,
      min_eq_right (by exact_mod_cast le_of_lt hgt : (k : ℚ) ≤ (s : ℚ))]
    by_cases hrem0 : rem = 0
    · simp [hrem0]
    · have hf1_le : f + 1 ≤ s := by
        have hk2 : 2 ≤ k := by omega
        have hdiv : k * f + rem = s := Nat.div_add_mod s k
        nlinarith
      have hf1mem : f + 1 ∈ Icc 1 s := mem_Icc.mpr ⟨by omega, hf1_le⟩
      rw [ite_eq_left_iff.mpr fun hm => absurd hf1mem hm, Nat.cast_sub (le_of_lt hrem_lt)]
      ring

lemma handQ_mean {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∑ t ∈ Icc 1 s, handQ k s t * (t : ℚ) = (s : ℚ) := by
  have hs0 : s ≠ 0 := by omega
  by_cases hsk : s ≤ k
  · have hrew : ∀ t ∈ Icc 1 s, handQ k s t * (t : ℚ) = if t = 1 then (s : ℚ) else 0 := fun t _ => by
      simp only [handQ, hs0, hsk, ↓reduceIte]
      split_ifs with ht <;> simp [ht]
    have h1mem : (1 : ℕ) ∈ Icc 1 s := mem_Icc.mpr ⟨le_rfl, hs⟩
    rw [sum_congr rfl hrew, sum_ite_eq', ite_eq_left_iff.mpr fun hm => absurd h1mem hm]
  · have hgt : k < s := by omega
    set f := s / k
    set rem := s % k
    have hf1 : 1 ≤ f := Nat.div_pos (by omega) (by omega)
    have hfle : f ≤ s := Nat.div_le_self s k
    have hrem_lt : rem < k := Nat.mod_lt s (by omega)
    have hdiv : k * f + rem = s := Nat.div_add_mod s k
    have hfmem : f ∈ Icc 1 s := mem_Icc.mpr ⟨hf1, hfle⟩
    have hrew : ∀ t ∈ Icc 1 s, handQ k s t * (t : ℚ) =
        (if t = f then ((k - rem : ℕ) : ℚ) * (f : ℚ) else 0) +
        (if t = f + 1 then (rem : ℚ) * ((f + 1 : ℕ) : ℚ) else 0) := fun t _ => by
      simp only [handQ, hs0, hsk, ↓reduceIte]
      by_cases htf : t = f
      · subst htf; simp [f, rem]
      · by_cases htf1 : t = f + 1
        · subst htf1; simp [f, rem]
        · simp [htf, htf1, f]
    rw [sum_congr rfl hrew, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left_iff.mpr fun hm => absurd hfmem hm]
    by_cases hrem0 : rem = 0
    · simp only [hrem0, Nat.sub_zero, Nat.cast_zero, zero_mul, ite_self, add_zero]
      have hmul : k * f = s := by omega
      exact_mod_cast hmul
    · have hf1_le : f + 1 ≤ s := by
        have hk2 : 2 ≤ k := by omega
        nlinarith
      have hf1mem : f + 1 ∈ Icc 1 s := mem_Icc.mpr ⟨by omega, hf1_le⟩
      rw [ite_eq_left_iff.mpr fun hm => absurd hf1mem hm, Nat.cast_sub (le_of_lt hrem_lt)]
      have hdivQ : (k : ℚ) * (f : ℚ) + (rem : ℚ) = (s : ℚ) := by exact_mod_cast hdiv
      push_cast; linarith

/-- **Inequality (2) of Wave 23B §2 (`k ≥ 2`, `s > k`, `0 ≤ x ≤ 1`):**
`((s - 1)/(k - 1)) * (1/k) * ∑ t, handQ k s t * (1 - x) * x^(t - 1) ≤ 1`. -/
lemma hand_ineq2 {k s : ℕ} (hk : 2 ≤ k) (hs : k < s) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (((s - 1 : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ)) *
      ((1 / (k : ℚ)) * ∑ t ∈ Icc 1 s, handQ k s t * ((1 - x) * x ^ (t - 1))) ≤ 1 := by
  have hs0 : s ≠ 0 := by omega
  have hsk : ¬ s ≤ k := by omega
  set f := s / k
  set rem := s % k
  have hf1 : 1 ≤ f := Nat.div_pos (by omega) (by omega)
  have hfle : f ≤ s := Nat.div_le_self s k
  have hrem_lt : rem < k := Nat.mod_lt s (by omega)
  have hdiv : k * f + rem = s := Nat.div_add_mod s k
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hkm1_eq : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
  have hsm1_eq : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := Nat.cast_sub (by omega)
  -- Evaluate the finite sum `∑ t ∈ Icc 1 s, handQ k s t * ((1 - x) * x^(t - 1))`.
  have hsum_eval : (∑ t ∈ Icc 1 s, handQ k s t * ((1 - x) * x ^ (t - 1))) =
      ((k - rem : ℕ) : ℚ) * ((1 - x) * x ^ (f - 1)) +
      (rem : ℚ) * ((1 - x) * x ^ f) := by
    have hfmem : f ∈ Icc 1 s := mem_Icc.mpr ⟨hf1, hfle⟩
    have hrew : ∀ t ∈ Icc 1 s, handQ k s t * ((1 - x) * x ^ (t - 1)) =
        (if t = f then ((k - rem : ℕ) : ℚ) * ((1 - x) * x ^ (f - 1)) else 0) +
        (if t = f + 1 then (rem : ℚ) * ((1 - x) * x ^ f) else 0) := fun t _ => by
      simp only [handQ, hs0, hsk, ↓reduceIte]
      by_cases htf : t = f
      · subst htf; simp [f, rem]
      · by_cases htf1 : t = f + 1
        · subst htf1; simp [f, rem]
        · simp [htf, htf1, f]
    rw [sum_congr rfl hrew, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left_iff.mpr fun hm => absurd hfmem hm]
    by_cases hrem0 : rem = 0
    · simp [hrem0]
    · have hf1_le : f + 1 ≤ s := by nlinarith
      have hf1mem : f + 1 ∈ Icc 1 s := mem_Icc.mpr ⟨by omega, hf1_le⟩
      rw [ite_eq_left_iff.mpr fun hm => absurd hf1mem hm]
  rw [hsum_eval]
  -- Case split: `s ≤ 2 * k` (`1 < y ≤ 2`) vs `2 * k < s` (`y > 2`).
  by_cases hs2k : s ≤ 2 * k
  · -- Subcase `1 < y ≤ 2`: rewrite with `j := s - k` (`1 ≤ j ≤ k`), `p := j / k`.
    set j : ℕ := s - k
    have hj1 : 1 ≤ j := by omega
    have hjk : j ≤ k := by omega
    have hpoly : ((k - rem : ℕ) : ℚ) * ((1 - x) * x ^ (f - 1)) +
        (rem : ℚ) * ((1 - x) * x ^ f) =
        (1 - x) * (((k - j : ℕ) : ℚ) + (j : ℚ) * x) := by
      by_cases hlt2k : s < 2 * k
      · have hf_eq : f = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hrem_eq : rem = j := by rw [hf_eq, mul_one] at hdiv; omega
        rw [hf_eq, hrem_eq]; simp; ring
      · have hs_eq : s = 2 * k := by omega
        have hf_eq : f = 2 := by dsimp only [f]; rw [hs_eq]; exact Nat.mul_div_left 2 (by omega)
        have hrem_eq : rem = 0 := by dsimp only [rem]; rw [hs_eq]; exact Nat.mul_mod_left 2 k
        have hj_eq : j = k := by omega
        rw [hf_eq, hrem_eq, hj_eq]; simp; ring
    rw [hpoly, hsm1_eq, hkm1_eq]
    have hs_eq_kj : (s : ℚ) = (k : ℚ) + (j : ℚ) := by exact_mod_cast (by omega : s = k + j)
    have hkj_sub : ((k - j : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) := Nat.cast_sub hjk
    rw [hs_eq_kj, hkj_sub]
    have hkm1_pos' : (0 : ℚ) < (k : ℚ) - 1 := by linarith [hkm1_eq, hkm1_pos]
    have hden_pos : (0 : ℚ) < ((k : ℚ) - 1) * (k : ℚ) := mul_pos hkm1_pos' hk_pos
    have hgoal_eq : ((k : ℚ) + (j : ℚ) - 1) / ((k : ℚ) - 1) *
        (1 / (k : ℚ) * ((1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x))) =
        (((k : ℚ) + (j : ℚ) - 1) * (1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x)) /
          (((k : ℚ) - 1) * (k : ℚ)) := by
      field_simp [ne_of_gt hkm1_pos', ne_of_gt hk_pos]
    rw [hgoal_eq, div_le_one hden_pos]
    by_cases h2j : 2 * j ≤ k
    · -- `p = j/k ≤ 1/2`: maximum of `(1-x)(k-j+jx)` on `[0,1]` is at `x = 0`!
      have h2jQ : 2 * (j : ℚ) ≤ (k : ℚ) := by exact_mod_cast h2j
      have hjQ : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
      have hmax : (1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x) ≤ (k : ℚ) - (j : ℚ) := by
        have : ((k : ℚ) - (j : ℚ)) - (1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x) =
            x * ((k : ℚ) - 2 * (j : ℚ)) + (j : ℚ) * x ^ 2 := by ring
        nlinarith [sq_nonneg x]
      have hprod : ((k : ℚ) + (j : ℚ) - 1) * ((1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x)) ≤
          ((k : ℚ) + (j : ℚ) - 1) * ((k : ℚ) - (j : ℚ)) :=
        mul_le_mul_of_nonneg_left hmax (by linarith)
      have hdiff : ((k : ℚ) - 1) * (k : ℚ) - ((k : ℚ) + (j : ℚ) - 1) * ((k : ℚ) - (j : ℚ)) =
          (j : ℚ) * ((j : ℚ) - 1) := by ring
      nlinarith
    · -- `p = j/k > 1/2`: `4*j*(1-x)*(k-j+jx) ≤ k^2` and `(k+j-1)*k ≤ 4*j*(k-1)`!
      have h2jQ : (k : ℚ) ≤ 2 * (j : ℚ) := by exact_mod_cast (by omega : k ≤ 2 * j)
      have hk2Q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hjQ_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (by omega : 0 < j)
      have hquad : 4 * (j : ℚ) * ((1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x)) ≤ (k : ℚ) ^ 2 := by
        have : (k : ℚ) ^ 2 - 4 * (j : ℚ) * ((1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x)) =
            ((k : ℚ) - 2 * (j : ℚ) + 2 * (j : ℚ) * x) ^ 2 := by ring
        nlinarith [sq_nonneg ((k : ℚ) - 2 * (j : ℚ) + 2 * (j : ℚ) * x)]
      have hcoef : ((k : ℚ) + (j : ℚ) - 1) * (k : ℚ) ^ 2 ≤ 4 * (j : ℚ) * (((k : ℚ) - 1) * (k : ℚ)) := by
        have h1 : (k : ℚ) * ((k : ℚ) + (j : ℚ) - 1) ≤ 4 * (j : ℚ) * ((k : ℚ) - 1) := by
          have : 4 * (j : ℚ) * ((k : ℚ) - 1) - (k : ℚ) * ((k : ℚ) + (j : ℚ) - 1) =
              (2 * (j : ℚ) - (k : ℚ)) * ((k : ℚ) - 1) + (j : ℚ) * ((k : ℚ) - 2) := by ring
          nlinarith
        nlinarith
      have hmul : 4 * (j : ℚ) * (((k : ℚ) + (j : ℚ) - 1) * (1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x)) ≤
          4 * (j : ℚ) * (((k : ℚ) - 1) * (k : ℚ)) := by
        have hstep1 : ((k : ℚ) + (j : ℚ) - 1) * (4 * (j : ℚ) * ((1 - x) * ((k : ℚ) - (j : ℚ) + (j : ℚ) * x))) ≤
            ((k : ℚ) + (j : ℚ) - 1) * (k : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_left hquad (by linarith)
        linarith
      nlinarith
  · -- Subcase `y > 2` (`f ≥ 2`): use `one_sub_mul_pow_le_inv_two_mul`!
    have hf2 : 2 ≤ f := by
      have : 2 * k ≤ s := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hbf : (1 - x) * x ^ (f - 1) ≤ 1 / (2 * (f : ℚ)) :=
      one_sub_mul_pow_le_inv_two_mul hf2 hx0
    have hbf1 : (1 - x) * x ^ f ≤ 1 / (2 * ((f + 1 : ℕ) : ℚ)) := by
      simpa using one_sub_mul_pow_le_inv_two_mul (t := f + 1) (by omega) hx0
    have hf_pos : (0 : ℚ) < (f : ℚ) := by exact_mod_cast (by omega : 0 < f)
    have hf1_pos : (0 : ℚ) < (f : ℚ) + 1 := by linarith
    have hf2Q : (2 : ℚ) ≤ (f : ℚ) := by exact_mod_cast hf2
    set p : ℚ := (rem : ℚ) / (k : ℚ)
    have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg rem) (le_of_lt hk_pos)
    have hp1 : p ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast le_of_lt hrem_lt)
    have hE_le : (1 / (k : ℚ)) *
        (((k - rem : ℕ) : ℚ) * ((1 - x) * x ^ (f - 1)) + (rem : ℚ) * ((1 - x) * x ^ f)) ≤
        ((f : ℚ) + 1 - p) / (2 * (f : ℚ) * ((f : ℚ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hbf (Nat.cast_nonneg (k - rem))
      have h2 := mul_le_mul_of_nonneg_left hbf1 (Nat.cast_nonneg rem)
      have hsum_le : (1 / (k : ℚ)) *
          (((k - rem : ℕ) : ℚ) * ((1 - x) * x ^ (f - 1)) + (rem : ℚ) * ((1 - x) * x ^ f)) ≤
          (1 / (k : ℚ)) * (((k - rem : ℕ) : ℚ) * (1 / (2 * (f : ℚ))) +
            (rem : ℚ) * (1 / (2 * ((f + 1 : ℕ) : ℚ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      have hsimp : (1 / (k : ℚ)) * (((k - rem : ℕ) : ℚ) * (1 / (2 * (f : ℚ))) +
            (rem : ℚ) * (1 / (2 * ((f + 1 : ℕ) : ℚ)))) =
          ((f : ℚ) + 1 - p) / (2 * (f : ℚ) * ((f : ℚ) + 1)) := by
        rw [Nat.cast_sub (le_of_lt hrem_lt)]
        dsimp only [p]; push_cast
        field_simp [ne_of_gt hk_pos, ne_of_gt hf_pos, ne_of_gt hf1_pos]; ring
      linarith
    -- Upper bound `(s - 1)/(k - 1) ≤ 2 * (f + p) - 1`.
    have hfactor_le : ((s - 1 : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ) ≤ 2 * ((f : ℚ) + p) - 1 := by
      rw [hsm1_eq, hkm1_eq]
      have hkm1_pos' : (0 : ℚ) < (k : ℚ) - 1 := by linarith [hkm1_eq, hkm1_pos]
      rw [div_le_iff₀ hkm1_pos']
      have hsQ : (s : ℚ) = (k : ℚ) * ((f : ℚ) + p) := by
        dsimp only [p]; field_simp [ne_of_gt hk_pos]
        exact_mod_cast hdiv.symm
      rw [hsQ]
      have hk2Q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have : (2 * ((f : ℚ) + p) - 1) * ((k : ℚ) - 1) - ((k : ℚ) * ((f : ℚ) + p) - 1) =
          ((k : ℚ) - 2) * ((f : ℚ) + p - 1) := by ring
      nlinarith
    have hE_nn : 0 ≤ (1 / (k : ℚ)) *
        (((k - rem : ℕ) : ℚ) * ((1 - x) * x ^ (f - 1)) + (rem : ℚ) * ((1 - x) * x ^ f)) := by
      have hnn1 : 0 ≤ (1 - x) * x ^ (f - 1) := mul_nonneg (sub_nonneg.mpr hx1) (pow_nonneg hx0 _)
      have hnn2 : 0 ≤ (1 - x) * x ^ f := mul_nonneg (sub_nonneg.mpr hx1) (pow_nonneg hx0 _)
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn1) (mul_nonneg (Nat.cast_nonneg _) hnn2))
    have hprod_le : (((s - 1 : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ)) *
        ((1 / (k : ℚ)) * (((k - rem : ℕ) : ℚ) * ((1 - x) * x ^ (f - 1)) +
          (rem : ℚ) * ((1 - x) * x ^ f))) ≤
        (2 * ((f : ℚ) + p) - 1) * (((f : ℚ) + 1 - p) / (2 * (f : ℚ) * ((f : ℚ) + 1))) :=
      mul_le_mul hfactor_le hE_le hE_nn (by linarith)
    have hden_pos : (0 : ℚ) < 2 * (f : ℚ) * ((f : ℚ) + 1) := by positivity
    have hfinal : (2 * ((f : ℚ) + p) - 1) * (((f : ℚ) + 1 - p) / (2 * (f : ℚ) * ((f : ℚ) + 1))) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hden_pos]
      have hsq : 0 ≤ 2 * (p - 3 / 4) ^ 2 := by positivity
      nlinarith
    exact hprod_le.trans hfinal

/-- **Inequality (1) of Wave 23B §2:**
For EVERY integer `k ≥ 1`, `s ≥ 1`, and `0 ≤ r < s`,
`∑ t ∈ Icc 1 s, handQ k s t * (C(s - r, t) / C(s, t)) ≤ handG k s - handG k r`. -/
lemma hand_ineq1 {k s r : ℕ} (hk : 1 ≤ k) (hr : r < s) :
    ∑ t ∈ Icc 1 s, handQ k s t * (((s - r).choose t : ℚ) / (s.choose t : ℚ)) ≤
      handG k s - handG k r := by
  have hs1 : 1 ≤ s := by omega
  have hs0 : s ≠ 0 := by omega
  by_cases hsk : s ≤ k
  · -- Case `s ≤ k`: both sides equal `s - r`.
    have hrew : ∀ t ∈ Icc 1 s, handQ k s t * (((s - r).choose t : ℚ) / (s.choose t : ℚ)) =
        if t = 1 then ((s - r : ℕ) : ℚ) else 0 := fun t _ => by
      simp only [handQ, hs0, hsk, ↓reduceIte]
      split_ifs with ht
      · subst ht
        simp only [Nat.choose_one_right]
        have hsne : (s : ℚ) ≠ 0 := by exact_mod_cast hs0
        field_simp [hsne]
      · simp
    have h1mem : (1 : ℕ) ∈ Icc 1 s := mem_Icc.mpr ⟨le_rfl, hs1⟩
    rw [sum_congr rfl hrew, sum_ite_eq', ite_eq_left_iff.mpr fun hm => absurd h1mem hm]
    have hrk : r ≤ k := by omega
    simp only [handG, hsk, hrk, ↓reduceIte]
    rw [Nat.cast_sub (le_of_lt hr)]
  · -- Case `s > k`.
    have hgt : k < s := by omega
    by_cases hk1 : k = 1
    · -- Case `k = 1`: `f = s`, `rem = 0`, `handQ 1 s s = 1`.
      subst hk1
      have hrew : ∀ t ∈ Icc 1 s, handQ 1 s t * (((s - r).choose t : ℚ) / (s.choose t : ℚ)) =
          if t = s then (((s - r).choose s : ℚ) / (s.choose s : ℚ)) else 0 := fun t _ => by
        simp only [handQ, hs0, hsk, Nat.div_one, Nat.mod_one, Nat.sub_zero, Nat.cast_one,
          Nat.cast_zero, ↓reduceIte]
        by_cases hts : t = s
        · subst hts; simp
        · by_cases hts1 : t = s + 1 <;> simp [hts, hts1]
      have hsmem : s ∈ Icc 1 s := mem_Icc.mpr ⟨hs1, le_rfl⟩
      rw [sum_congr rfl hrew, sum_ite_eq', ite_eq_left_iff.mpr fun hm => absurd hsmem hm,
        Nat.choose_self, Nat.cast_one, div_one]
      by_cases hr0 : r = 0
      · subst hr0; simp [handG, hsk]; norm_num
      · have h0 : (s - r).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hnot1 : ¬ r ≤ 1 ∨ r = 1 := by omega
        rw [h0, Nat.cast_zero]
        rcases hnot1 with hgt1 | rfl
        · simp [handG, hsk, hgt1]
        · simp [handG, hsk]; norm_num
    · -- Case `k ≥ 2` and `s > k`.
      have hk2 : 2 ≤ k := by omega
      -- First prove the Large-`r` case (`k - 1 ≤ r < s`)!
      have hlarge : ∀ r' : ℕ, k - 1 ≤ r' → r' < s →
          ∑ t ∈ Icc 1 s, handQ k s t * (((s - r').choose t : ℚ) / (s.choose t : ℚ)) ≤
            handG k s - handG k r' := by
        intro r' hr'_ge hr'_lt
        set v' := s - r'
        have hv'1 : 1 ≤ v' := by omega
        have hr'1 : 1 ≤ r' := by omega
        have hsm1_pos : (0 : ℚ) < ((s - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < s - 1)
        have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
        have hr'_pos : (0 : ℚ) < (r' : ℚ) := by exact_mod_cast (by omega : 0 < r')
        have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
        have hkm1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < k - 1)
        set x : ℚ := ((v' - 1 : ℕ) : ℚ) / ((s - 1 : ℕ) : ℚ)
        have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (le_of_lt hsm1_pos)
        have hx1 : x ≤ 1 := (div_le_one hsm1_pos).mpr (by exact_mod_cast (by omega : v' - 1 ≤ s - 1))
        have h1subx : 1 - x = (r' : ℚ) / ((s - 1 : ℕ) : ℚ) := by
          dsimp only [x]
          rw [one_sub_div (ne_of_gt hsm1_pos)]
          congr 1
          have : (s - 1 : ℕ) = (v' - 1) + r' := by omega
          have hQ : ((s - 1 : ℕ) : ℚ) = ((v' - 1 : ℕ) : ℚ) + (r' : ℚ) := by exact_mod_cast this
          linarith
        -- Pointwise term bound: `C(v', t) / C(s, t) ≤ (v' / s) * x^(t - 1)`.
        have hterm : ∀ t ∈ Icc 1 s,
            handQ k s t * ((v'.choose t : ℚ) / (s.choose t : ℚ)) ≤
            ((v' : ℚ) / (s : ℚ)) * (handQ k s t * x ^ (t - 1)) := by
          intro t ht
          have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
          have htle : t ≤ s := (mem_Icc.mp ht).2
          have hch_s_pos : (0 : ℚ) < (s.choose t : ℚ) := by exact_mod_cast Nat.choose_pos htle
          have hch_s1_pos : (0 : ℚ) < ((s - 1).choose (t - 1) : ℚ) := by
            exact_mod_cast Nat.choose_pos (by omega : t - 1 ≤ s - 1)
          have hfactor : (v'.choose t : ℚ) / (s.choose t : ℚ) =
              ((v' : ℚ) / (s : ℚ)) * (((v' - 1).choose (t - 1) : ℚ) / ((s - 1).choose (t - 1) : ℚ)) := by
            have hvnat : v' * (v' - 1).choose (t - 1) = t * v'.choose t := by
              have h := Nat.add_one_mul_choose_eq (v' - 1) (t - 1)
              rw [show v' - 1 + 1 = v' by omega, show t - 1 + 1 = t by omega] at h; linarith
            have hsnat : s * (s - 1).choose (t - 1) = t * s.choose t := by
              have h := Nat.add_one_mul_choose_eq (s - 1) (t - 1)
              rw [show s - 1 + 1 = s by omega, show t - 1 + 1 = t by omega] at h; linarith
            have hvQ : (v' : ℚ) * ((v' - 1).choose (t - 1) : ℚ) = (t : ℚ) * (v'.choose t : ℚ) := by
              exact_mod_cast hvnat
            have hsQ : (s : ℚ) * ((s - 1).choose (t - 1) : ℚ) = (t : ℚ) * (s.choose t : ℚ) := by
              exact_mod_cast hsnat
            have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
            field_simp [ne_of_gt hs_pos, ne_of_gt hch_s_pos, ne_of_gt hch_s1_pos]
            nlinarith
          have hpow := choose_div_choose_le_pow (a := v' - 1) (b := s - 1) (m := t - 1)
            (by omega) (by omega) (by omega)
          have hcomb : (v'.choose t : ℚ) / (s.choose t : ℚ) ≤ ((v' : ℚ) / (s : ℚ)) * x ^ (t - 1) := by
            rw [hfactor]
            exact mul_le_mul_of_nonneg_left hpow (div_nonneg (Nat.cast_nonneg _) (le_of_lt hs_pos))
          calc handQ k s t * ((v'.choose t : ℚ) / (s.choose t : ℚ))
              ≤ handQ k s t * (((v' : ℚ) / (s : ℚ)) * x ^ (t - 1)) :=
                mul_le_mul_of_nonneg_left hcomb (handQ_nonneg k s t)
            _ = ((v' : ℚ) / (s : ℚ)) * (handQ k s t * x ^ (t - 1)) := by ring
        -- RHS identity: `handG k s - handG k r' = k * (k - 1) * v' / (r' * s)`.
        have hRHS : handG k s - handG k r' =
            (k : ℚ) * ((k - 1 : ℕ) : ℚ) * (v' : ℚ) / ((r' : ℚ) * (s : ℚ)) := by
          rw [handG_formula_ge_pred hk2 (by omega : k - 1 ≤ s), handG_formula_ge_pred hk2 hr'_ge,
            Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          have hv'Q : (v' : ℚ) = (s : ℚ) - (r' : ℚ) := Nat.cast_sub (le_of_lt hr'_lt)
          rw [hv'Q]
          field_simp [ne_of_gt hr'_pos, ne_of_gt hs_pos]; ring
        have hi2 := hand_ineq2 hk2 hgt hx0 hx1
        have hsum_eq : (∑ t ∈ Icc 1 s, handQ k s t * ((1 - x) * x ^ (t - 1))) =
            ((r' : ℚ) / ((s - 1 : ℕ) : ℚ)) * (∑ t ∈ Icc 1 s, handQ k s t * x ^ (t - 1)) := by
          rw [mul_sum]
          apply sum_congr rfl; intro t _; rw [h1subx]; ring
        rw [hsum_eq] at hi2
        have hsum_bound : ∑ t ∈ Icc 1 s, handQ k s t * x ^ (t - 1) ≤
            (k : ℚ) * ((k - 1 : ℕ) : ℚ) / (r' : ℚ) := by
          have hsimp : (((s - 1 : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ)) *
              ((1 / (k : ℚ)) * (((r' : ℚ) / ((s - 1 : ℕ) : ℚ)) *
                (∑ t ∈ Icc 1 s, handQ k s t * x ^ (t - 1)))) =
              ((r' : ℚ) / ((k : ℚ) * ((k - 1 : ℕ) : ℚ))) *
                (∑ t ∈ Icc 1 s, handQ k s t * x ^ (t - 1)) := by
            field_simp [ne_of_gt hsm1_pos, ne_of_gt hkm1_pos, ne_of_gt hk_pos]
          rw [hsimp] at hi2
          rw [le_div_iff₀ hr'_pos]
          have hkk_pos : (0 : ℚ) < (k : ℚ) * ((k - 1 : ℕ) : ℚ) := mul_pos hk_pos hkm1_pos
          have := (div_mul_eq_mul_div (r' : ℚ) ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) _).symm.trans_le hi2
          rw [div_le_one hkk_pos] at this
          linarith
        calc ∑ t ∈ Icc 1 s, handQ k s t * ((v'.choose t : ℚ) / (s.choose t : ℚ))
            ≤ ∑ t ∈ Icc 1 s, ((v' : ℚ) / (s : ℚ)) * (handQ k s t * x ^ (t - 1)) :=
              sum_le_sum hterm
          _ = ((v' : ℚ) / (s : ℚ)) * ∑ t ∈ Icc 1 s, handQ k s t * x ^ (t - 1) := by rw [← mul_sum]
          _ ≤ ((v' : ℚ) / (s : ℚ)) * ((k : ℚ) * ((k - 1 : ℕ) : ℚ) / (r' : ℚ)) :=
              mul_le_mul_of_nonneg_left hsum_bound (div_nonneg (Nat.cast_nonneg _) (le_of_lt hs_pos))
          _ = handG k s - handG k r' := by rw [hRHS]; ring
      -- Now handle Small `r` (`r < k - 1`) via monotonicity of `F(r) = P_r + r`!
      by_cases hrlarge : k - 1 ≤ r
      · exact hlarge r hrlarge hr
      · -- Show `F(m) ≤ F(m + 1)` for all `m < s`, hence `F(r) ≤ F(k - 1) ≤ handG k s`!
        let F : ℕ → ℚ := fun m =>
          (∑ t ∈ Icc 1 s, handQ k s t * (((s - m).choose t : ℚ) / (s.choose t : ℚ))) + (m : ℚ)
        have hstep : ∀ m : ℕ, m < s → F m ≤ F (m + 1) := by
          intro m hm
          have hdiff : F m - F (m + 1) =
              (∑ t ∈ Icc 1 s, handQ k s t * (((s - (m + 1)).choose (t - 1) : ℚ) / (s.choose t : ℚ))) - 1 := by
            dsimp only [F]
            have hsub_sum :
                (∑ t ∈ Icc 1 s, handQ k s t * (((s - m).choose t : ℚ) / (s.choose t : ℚ))) -
                (∑ t ∈ Icc 1 s, handQ k s t * (((s - (m + 1)).choose t : ℚ) / (s.choose t : ℚ))) =
                ∑ t ∈ Icc 1 s, handQ k s t * (((s - (m + 1)).choose (t - 1) : ℚ) / (s.choose t : ℚ)) := by
              rw [← sum_sub_distrib]
              apply sum_congr rfl; intro t ht
              have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
              have hpascal : (s - m).choose t = (s - (m + 1)).choose t + (s - (m + 1)).choose (t - 1) := by
                have h1 : s - m = (s - (m + 1)) + 1 := by omega
                have h2 : t = (t - 1) + 1 := by omega
                conv_lhs => rw [h1, h2]
                rw [Nat.choose_succ_succ, add_comm]; simp [← h2]
              have hQ : ((s - m).choose t : ℚ) =
                  ((s - (m + 1)).choose t : ℚ) + ((s - (m + 1)).choose (t - 1) : ℚ) := by
                exact_mod_cast hpascal
              rw [hQ]; ring
            push_cast; linarith
          have hle1 : (∑ t ∈ Icc 1 s, handQ k s t * (((s - (m + 1)).choose (t - 1) : ℚ) / (s.choose t : ℚ))) ≤ 1 := by
            calc _ ≤ ∑ t ∈ Icc 1 s, handQ k s t * (((s - 1).choose (t - 1) : ℚ) / (s.choose t : ℚ)) := by
                  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (handQ_nonneg k s t)
                  exact div_le_div_of_nonneg_right
                    (by exact_mod_cast Nat.choose_le_choose (t - 1) (by omega : s - (m + 1) ≤ s - 1))
                    (Nat.cast_nonneg _)
              _ = ∑ t ∈ Icc 1 s, handQ k s t * ((t : ℚ) / (s : ℚ)) :=
                  sum_congr rfl fun t ht => by
                    rw [choose_pred_div_choose (mem_Icc.mp ht).1 (mem_Icc.mp ht).2]
              _ = (∑ t ∈ Icc 1 s, handQ k s t * (t : ℚ)) / (s : ℚ) := by
                  rw [sum_div]; apply sum_congr rfl; intro t _; ring
              _ = 1 := by rw [handQ_mean hk hs1, div_self (by exact_mod_cast hs0)]
          linarith
        have hmono : ∀ d : ℕ, r + d ≤ k - 1 → F r ≤ F (r + d) := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hle
            exact (ih (by omega)).trans (hstep (r + d) (by omega))
        have hFr : F r ≤ F (k - 1) := by
          have := hmono (k - 1 - r) (by omega)
          rwa [show r + (k - 1 - r) = k - 1 by omega] at this
        have hbase := hlarge (k - 1) le_rfl (by omega)
        have hgr : handG k r = (r : ℚ) := by simp [handG, show r ≤ k by omega]
        have hgk1 : handG k (k - 1) = ((k - 1 : ℕ) : ℚ) := by simp [handG, show k - 1 ≤ k by omega]
        rw [hgr]
        dsimp only [F] at hFr
        linarith

/-- **Wave 23B Theorem 2 Design (`handDesign k hk`, `C_k = 3 - 1/k`):**
Every integer `k ≥ 1` admits an explicit, computer-free `StarSwapDesign k` with `a = k` and
`Γ = 2k - 1` (`a + Γ = 3k - 1`). -/
def handDesign (k : ℕ) (hk : 1 ≤ k) : StarSwapDesign k where
  a := (k : ℚ)
  Γ := (2 * k - 1 : ℚ)
  g := handG k
  q := handQ k
  g_zero := by simp [handG]
  g_one := by simp [handG, hk]
  g_le := fun s => by
    unfold handG
    split_ifs with hle
    · have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hsle : (s : ℚ) ≤ (k : ℚ) := by exact_mod_cast hle
      linarith
    · have hnn : 0 ≤ (k : ℚ) * ((k : ℚ) - 1) / (s : ℚ) := by
        have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg s)
      linarith
  q_nonneg := handQ_nonneg k
  q_sum := fun _ hs => handQ_sum hk hs
  star_cond := fun s v d hv1 hvs hdv => by
    have hs1 : 1 ≤ s := hv1.trans hvs
    have hsne : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    -- Bound first term by `k * d` via `one_sub_choose_div_le` + `handQ_mean`.
    have hterm1 : (k : ℚ) * (∑ t ∈ Icc 1 s,
        handQ k s t * (1 - ((s - d).choose t : ℚ) / (s.choose t : ℚ))) ≤ (k : ℚ) * (d : ℚ) := by
      have hsum_le : (∑ t ∈ Icc 1 s,
          handQ k s t * (1 - ((s - d).choose t : ℚ) / (s.choose t : ℚ))) ≤ (d : ℚ) := by
        calc _ ≤ ∑ t ∈ Icc 1 s, handQ k s t * ((d : ℚ) * (t : ℚ) / (s : ℚ)) := by
              refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (handQ_nonneg k s t)
              exact one_sub_choose_div_le (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 (hdv.trans hvs)
          _ = ((d : ℚ) / (s : ℚ)) * ∑ t ∈ Icc 1 s, handQ k s t * (t : ℚ) := by
              rw [mul_sum]; apply sum_congr rfl; intro t _; ring
          _ = (d : ℚ) := by rw [handQ_mean hk hs1, div_mul_cancel₀ _ hsne]
      exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg k)
    -- Bound second term by `hand_ineq1` using `C(v - d, t) ≤ C(v, t)` and `s - (s - v) = v`.
    have hterm2 : (∑ t ∈ Icc 1 s, handQ k s t * (((v - d).choose t : ℚ) / (s.choose t : ℚ))) ≤
        handG k s - handG k (s - v) := by
      have hmono : (∑ t ∈ Icc 1 s, handQ k s t * (((v - d).choose t : ℚ) / (s.choose t : ℚ))) ≤
          ∑ t ∈ Icc 1 s, handQ k s t * ((v.choose t : ℚ) / (s.choose t : ℚ)) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose t (Nat.sub_le v d))
            (Nat.cast_nonneg _))
          (handQ_nonneg k s t)
      have h1 := hand_ineq1 hk (r := s - v) (by omega : s - v < s)
      rw [show s - (s - v) = v by omega] at h1
      exact hmono.trans h1
    linarith

/-! ## 4. Wave 23B Flagship Theorems & Corollaries (ALL Finite Mathlib `SimpleGraph`s!) -/

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Wave 23B Theorem 2 (Exact Integer Form, ALL Finite `SimpleGraph`s & ALL `k ≥ 1`):**
For ALL finite simple graphs `G, H`, every integer `k ≥ 1`, and every `D ⊆ V(G □ H)`,
`τ_k(G) * τ_k(H) ≤ (3 * k - 1) * |D| + |V(G □ H) \ N[D]|`. -/
theorem tauK_star_swap_hand (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 1 ≤ k) (D : Finset (V × W)) :
    tauK G k * tauK H k ≤ (3 * k - 1) * D.card + (univ \ closedNbhdSet (G □ H) D).card := by
  have hQ := star_swap_ineq G H hk (handDesign k hk) D
  dsimp only [handDesign] at hQ
  have hcoef : ((k : ℚ) + (2 * (k : ℚ) - 1)) = ((3 * k - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]; push_cast; ring
  rw [hcoef] at hQ
  exact_mod_cast hQ

/-- **Wave 23B Corollary 2.1 (Roman Domination `2/5` for ALL Finite Simple Graphs!):**
For ALL finite simple graphs `G` and `H`,
`2 * γ_R(G) * γ_R(H) ≤ 5 * γ_R(G □ H)` (equivalently `γ_R(G □ H) ≥ (2 / 5) * γ_R(G) * γ_R(H)`). -/
theorem roman_vizing_two_fifths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    2 * gammaRoman G * gammaRoman H ≤ 5 * gammaRoman (G □ H) := by
  obtain ⟨D, hD⟩ := exists_min_tauK (G □ H) 2
  have h := tauK_star_swap_hand G H (k := 2) (by omega) D
  rw [tauK_two_eq_gammaRoman, tauK_two_eq_gammaRoman] at h
  rw [tauK_two_eq_gammaRoman] at hD
  nlinarith

/-- Real-valued form of **Corollary 2.1**: `(2 / 5) * γ_R(G) * γ_R(H) ≤ γ_R(G □ H)`. -/
theorem roman_vizing_two_fifths_real (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    (2 / 5 : ℝ) * (gammaRoman G : ℝ) * (gammaRoman H : ℝ) ≤ (gammaRoman (G □ H) : ℝ) := by
  have h : (2 : ℝ) * (gammaRoman G : ℝ) * (gammaRoman H : ℝ) ≤ 5 * (gammaRoman (G □ H) : ℝ) := by
    exact_mod_cast roman_vizing_two_fifths G H
  linarith

/-- **Wave 23B Corollary 2.2 (Universal `O(1)` Rainbow Vizing `4 - 2/k` for ALL Graphs & ALL `k ≥ 1`!):**
For ALL finite simple graphs `G, H` and EVERY integer `k ≥ 1`,
`k * γ_{rk}(G) * γ_{rk}(H) ≤ (4 * k - 2) * γ_{rk}(G □ H)`. -/
theorem rainbow_vizing_four_minus_two_div_k (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    k * gammaRainbow G k * gammaRainbow H k ≤ (4 * k - 2) * gammaRainbow (G □ H) k := by
  obtain ⟨f, hf, hfsum⟩ := exists_min_rainbowDom (G □ H) k
  obtain ⟨hDsum, hUsum⟩ := rainbow_color_class_bounds hf
  let Dc : Fin k → Finset (V × W) := fun c => univ.filter fun v => c ∈ f v
  let Uc : Fin k → Finset (V × W) := fun c => univ \ closedNbhdSet (G □ H) (Dc c)
  have hper_c : ∀ c : Fin k, gammaRainbow G k * gammaRainbow H k ≤
      (3 * k - 1) * (Dc c).card + (Uc c).card := fun c =>
    (Nat.mul_le_mul (gammaRainbow_le_tauK G hk) (gammaRainbow_le_tauK H hk)).trans
      (tauK_star_swap_hand G H hk (Dc c))
  calc k * gammaRainbow G k * gammaRainbow H k
      = ∑ _c : Fin k, gammaRainbow G k * gammaRainbow H k := by simp [mul_assoc]
    _ ≤ ∑ c : Fin k, ((3 * k - 1) * (Dc c).card + (Uc c).card) := sum_le_sum fun c _ => hper_c c
    _ = (3 * k - 1) * (∑ c : Fin k, (Dc c).card) + ∑ c : Fin k, (Uc c).card := by
          rw [sum_add_distrib, ← mul_sum]
    _ ≤ (3 * k - 1) * (∑ v : V × W, (f v).card) + (k - 1) * (∑ v : V × W, (f v).card) := by
          rw [hDsum]; exact Nat.add_le_add_left hUsum _
    _ = (4 * k - 2) * (∑ v : V × W, (f v).card) := by
          rw [← add_mul, show (3 * k - 1) + (k - 1) = 4 * k - 2 by omega]
    _ = (4 * k - 2) * gammaRainbow (G □ H) k := by rw [hfsum]

/-- Real-valued form of **Corollary 2.2**:
`γ_{rk}(G) * γ_{rk}(H) ≤ (4 - 2 / k) * γ_{rk}(G □ H)` for ALL `k ≥ 1`. -/
theorem rainbow_vizing_four_minus_two_div_k_real (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (gammaRainbow G k : ℝ) * (gammaRainbow H k : ℝ) ≤
      (4 - 2 / (k : ℝ)) * (gammaRainbow (G □ H) k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnat := rainbow_vizing_four_minus_two_div_k G H hk
  have hR : (k : ℝ) * (gammaRainbow G k : ℝ) * (gammaRainbow H k : ℝ) ≤
      ((4 * k - 2 : ℕ) : ℝ) * (gammaRainbow (G □ H) k : ℝ) := by exact_mod_cast hnat
  have hcoef : ((4 * k - 2 : ℕ) : ℝ) = (k : ℝ) * (4 - 2 / (k : ℝ)) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 4 * k)]; push_cast
    field_simp [ne_of_gt hk_pos]
  rw [hcoef] at hR
  nlinarith

/-- **Wave 23B Equation (3) (General `τ_k` Bound on Ordinary Domination `γ(G □ H)`):**
For ALL finite simple graphs `G, H` and EVERY integer `k ≥ 1`,
`τ_k(G) * τ_k(H) ≤ (3 * k - 1) * γ(G □ H)`. -/
theorem tauK_mul_le_gamma_box (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    tauK G k * tauK H k ≤ (3 * k - 1) * gamma (G □ H) := by
  obtain ⟨D, hDdom, hDcard⟩ := exists_min_cover (G □ H) univ
  change D.card = gamma (G □ H) at hDcard
  have hemp : univ \ closedNbhdSet (G □ H) D = ∅ := by
    rw [sdiff_eq_empty_iff_subset]; exact hDdom
  have h := tauK_star_swap_hand G H hk D
  simpa [hemp, hDcard] using h

/-- **Wave 23B Corollary 2.3a (`τ_3` Vizing Inequality):**
For ALL finite simple graphs `G, H`, `τ_3(G) * τ_3(H) ≤ 8 * γ(G □ H)`. -/
theorem tau3_mul_le_eight_gamma_box (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    tauK G 3 * tauK H 3 ≤ 8 * gamma (G □ H) :=
  tauK_mul_le_gamma_box G H (k := 3) (by omega)

/-- **Wave 23B Corollary 2.3b (Original Vizing's Conjecture for ALL `τ_3`-Robust Pairs!):**
Whenever `8 * γ(G) * γ(H) ≤ τ_3(G) * τ_3(H)` (in particular, whenever `τ_3(G) = 3 γ(G)` and
`τ_3(H) = 3 γ(H)`), Vizing's conjecture `γ(G) * γ(H) ≤ γ(G □ H)` holds unconditionally! -/
theorem vizing_of_tau3_robust (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hrob : 8 * gamma G * gamma H ≤ tauK G 3 * tauK H 3) :
    gamma G * gamma H ≤ gamma (G □ H) := by
  have h := hrob.trans (tau3_mul_le_eight_gamma_box G H)
  nlinarith

/-- **Wave 23B Corollary 2.3c (Strict `9/8` Vizing for `τ_3 = 3 γ` Factors!):**
If `τ_3(G) = 3 * γ(G)` and `τ_3(H) = 3 * γ(H)`, then `9 * γ(G) * γ(H) ≤ 8 * γ(G □ H)`
and hence `γ(G) * γ(H) ≤ γ(G □ H)`! -/
theorem vizing_of_tau3_eq_three_gamma (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hG : tauK G 3 = 3 * gamma G) (hH : tauK H 3 = 3 * gamma H) :
    9 * gamma G * gamma H ≤ 8 * gamma (G □ H) ∧ gamma G * gamma H ≤ gamma (G □ H) := by
  have h := tau3_mul_le_eight_gamma_box G H
  rw [hG, hH] at h
  exact ⟨by linarith, by nlinarith⟩

/-- **Wave 23B Corollary (`γ_R = 2 γ` ⇒ `4/5` Vizing):**
If `γ_R(G) = 2 * γ(G)` and `γ_R(H) = 2 * γ(H)`, then `4 * γ(G) * γ(H) ≤ 5 * γ(G □ H)`. -/
theorem vizing_four_fifths_of_roman_eq_two_gamma (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hG : gammaRoman G = 2 * gamma G) (hH : gammaRoman H = 2 * gamma H) :
    4 * gamma G * gamma H ≤ 5 * gamma (G □ H) := by
  have h := tauK_mul_le_gamma_box G H (k := 2) (by omega)
  rw [tauK_two_eq_gammaRoman, tauK_two_eq_gammaRoman, hG, hH] at h
  linarith

end HandDesign

/-! ## 5. Wave 22F Theorem A: Rainbow Vizing Constant `1` for ALL `k ≥ 4` (All Finite `SimpleGraph`s!) -/

section Wave22FRainbowK4

/-! ### 5.1 Exponential Bounds and the 17-Interval Row-Cost Verification -/

/-- Upper bound on `exp (-x)` for `x ≥ 0` via the 8-term Taylor lower bound on `exp x`. -/
private lemma exp_neg_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (∑ j ∈ range 8, x ^ j / (j.factorial : ℝ))⁻¹ := by
  have hsum_pos : 0 < ∑ j ∈ range 8, x ^ j / (j.factorial : ℝ) := by
    have h0 : (1 : ℝ) ≤ ∑ j ∈ range 8, x ^ j / (j.factorial : ℝ) := by
      have := single_le_sum (f := fun j => x ^ j / (j.factorial : ℝ))
        (fun j _ => div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _))
        (mem_range.mpr (by omega : 0 < 8))
      simpa using this
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ hsum_pos (Real.sum_le_exp_of_nonneg hx 8)

/-- Lower bound on `exp (-x)` for `0 ≤ x ≤ 1` via Mathlib's `Real.exp_bound'`. -/
private lemma exp_neg_ge_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((∑ j ∈ range 6, x ^ j / (j.factorial : ℝ)) +
      x ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)))⁻¹ ≤ Real.exp (-x) := by
  have hup := Real.exp_bound' hx0 hx1 (n := 6) (by omega)
  have h1 : Real.exp x ≤ (∑ j ∈ range 6, x ^ j / (j.factorial : ℝ)) +
      x ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
    refine hup.trans_eq ?_
    push_cast
    ring
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos x) h1

/-- Wave 22F row selection cost function `u(t) = 1 - exp(-t/3) * (1 - t/4)`. -/
noncomputable def wave22fU (t : ℝ) : ℝ :=
  1 - Real.exp (-t / 3) * (1 - t / 4)

/-- Wave 22F missed-row cost `κ(t) = min(t, max(0, 1 - t/4))`. -/
noncomputable def wave22fKappa (t : ℝ) : ℝ :=
  min t (max 0 (1 - t / 4))

private lemma hasDerivAt_wave22fU (t : ℝ) :
    HasDerivAt wave22fU (Real.exp (-t / 3) * (7 / 12 - t / 12)) t := by
  unfold wave22fU
  have h1 : HasDerivAt (fun s : ℝ => -s / 3) (-1 / 3) t := by
    have := (hasDerivAt_id t).neg.div_const (3 : ℝ)
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s / 3)) (Real.exp (-t / 3) * (-1 / 3)) t :=
    h1.exp
  have h3 : HasDerivAt (fun s : ℝ => 1 - s / 4) (-1 / 4) t := by
    have h := ((hasDerivAt_id t).div_const (4 : ℝ)).const_sub (1 : ℝ)
    rwa [show -(1 / 4 : ℝ) = -1 / 4 by ring] at h
  have h4 := (hasDerivAt_const t (1 : ℝ)).sub (h2.mul h3)
  convert h4 using 1
  ring

/-- `u(t) ≤ (7 / 12) * t` for all `t ≥ 0`. -/
private lemma wave22fU_le_seven_twelfths {t : ℝ} (ht : 0 ≤ t) :
    wave22fU t ≤ (7 / 12 : ℝ) * t := by
  let g : ℝ → ℝ := fun s => wave22fU s - (7 / 12 : ℝ) * s
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-s / 3) * (7 / 12 - s / 12) - 7 / 12) s := by
    intro s _
    have h1 := hasDerivAt_wave22fU s
    have h2 : HasDerivAt (fun x : ℝ => (7 / 12 : ℝ) * x) (7 / 12) s := by
      simpa using (hasDerivAt_id s).const_mul (7 / 12 : ℝ)
    exact h1.sub h2
  have hanti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      rw [(hderiv s hs0).deriv]
      have hexp_le : Real.exp (-s / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-s / 3) := Real.exp_pos _
      by_cases h7 : 7 / 12 - s / 12 ≥ 0
      · nlinarith
      · nlinarith
  have hg0 : g 0 = 0 := by simp [g, wave22fU]
  have hle := hanti (le_refl (0 : ℝ)) ht ht
  dsimp only [g] at hle hg0
  linarith

/-- `u(t) / t` is antitone on `(0, ∞)`: for `0 < a ≤ t`, `u(t) / t ≤ u(a) / a`. -/
private lemma wave22fU_div_antitone {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    wave22fU t / t ≤ wave22fU a / a := by
  let h : ℝ → ℝ := fun s => wave22fU s / s
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h ((Real.exp (-s / 3) * (1 + s / 3 - s ^ 2 / 12) - 1) / s ^ 2) s := by
    intro s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    have hd := (hasDerivAt_wave22fU s).div (hasDerivAt_id s) hsne
    have heq : (Real.exp (-s / 3) * (7 / 12 - s / 12) * id s - wave22fU s * 1) / id s ^ 2 =
        (Real.exp (-s / 3) * (1 + s / 3 - s ^ 2 / 12) - 1) / s ^ 2 := by
      dsimp only [wave22fU, id]
      field_simp [hsne]
      ring
    rw [heq] at hd
    exact hd
  have hanti : AntitoneOn h (Set.Ioi (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hspos : 0 < s := by simpa [interior_Ioi] using hs
      rw [(hderiv s hspos).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg s)
      have h1 : 1 + s / 3 ≤ Real.exp (s / 3) := by linarith [Real.add_one_le_exp (s / 3)]
      have h2 : 1 + s / 3 - s ^ 2 / 12 ≤ Real.exp (s / 3) := by nlinarith [sq_nonneg s]
      have h3 : Real.exp (-s / 3) * (1 + s / 3 - s ^ 2 / 12) ≤ Real.exp (-s / 3) * Real.exp (s / 3) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
      have h4 : Real.exp (-s / 3) * Real.exp (s / 3) = 1 := by
        rw [← Real.exp_add, show -s / 3 + s / 3 = 0 by ring, Real.exp_zero]
      linarith
  exact hanti ha (lt_of_lt_of_le ha hat) hat

/-- Helper to bound `wave22fU t ≤ U_bound * t` on `[a, b]` (`0 < a ≤ t`, `a ≤ 1`). -/
private lemma wave22fU_le_on_pos {a t U_bound : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hat : a ≤ t)
    (hchk : (1 - ((∑ j ∈ range 6, (a / 3) ^ j / (j.factorial : ℝ)) +
        (a / 3) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)))⁻¹ * (1 - a / 4)) / a ≤ U_bound) :
    wave22fU t ≤ U_bound * t := by
  have htpos : 0 < t := lt_of_lt_of_le ha hat
  have hexp := exp_neg_ge_taylor6 (x := a / 3) (by linarith) (by linarith)
  have hu_le : wave22fU a / a ≤ U_bound := by
    have hnum : wave22fU a ≤ 1 - ((∑ j ∈ range 6, (a / 3) ^ j / (j.factorial : ℝ)) +
        (a / 3) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)))⁻¹ * (1 - a / 4) := by
      unfold wave22fU
      rw [show -a / 3 = -(a / 3) by ring]
      nlinarith
    exact (div_le_div_of_nonneg_right hnum (le_of_lt ha)).trans hchk
  have hdiv := (wave22fU_div_antitone ha hat).trans hu_le
  exact (div_le_iff₀ htpos).mp hdiv

/-- Elementary two-point convexity of `Real.exp` directly from `1 + u ≤ exp(u)`. -/
private lemma exp_convex_comb {a b α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    Real.exp (α * a + β * b) ≤ α * Real.exp a + β * Real.exp b := by
  set m := α * a + β * b
  have ha : 1 + (a - m) ≤ Real.exp (a - m) := by linarith [Real.add_one_le_exp (a - m)]
  have hb : 1 + (b - m) ≤ Real.exp (b - m) := by linarith [Real.add_one_le_exp (b - m)]
  have h1 : α * (1 + (a - m)) + β * (1 + (b - m)) ≤
      α * Real.exp (a - m) + β * Real.exp (b - m) :=
    add_le_add (mul_le_mul_of_nonneg_left ha hα) (mul_le_mul_of_nonneg_left hb hβ)
  have hLHS : α * (1 + (a - m)) + β * (1 + (b - m)) = 1 := by
    have : α * (1 + (a - m)) + β * (1 + (b - m)) = (α + β) * (1 - m) + (α * a + β * b) := by ring
    rw [this, hsum]; dsimp only [m]; ring
  have hpos : 0 < Real.exp m := Real.exp_pos m
  have hmul : Real.exp m * 1 ≤ Real.exp m * (α * Real.exp (a - m) + β * Real.exp (b - m)) := by
    rw [← hLHS]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
  have hRHS : Real.exp m * (α * Real.exp (a - m) + β * Real.exp (b - m)) =
      α * Real.exp a + β * Real.exp b := by
    have he1 : Real.exp m * Real.exp (a - m) = Real.exp a := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp m * Real.exp (b - m) = Real.exp b := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp m * (α * Real.exp (a - m) + β * Real.exp (b - m))
        = α * (Real.exp m * Real.exp (a - m)) + β * (Real.exp m * Real.exp (b - m)) := by ring
      _ = α * Real.exp a + β * Real.exp b := by rw [he1, he2]
  linarith

/-- **Wave 22F Claim 1 (Packing Rows `1/2 ≤ t < 1`):**
`(2/5) * (t/4 + (1/2) * exp(-4(1 - t)/3) + κ(t) - 1/2) + 3/5 ≤ t + (4/5) * (1 - t)`. -/
private lemma wave22f_packing_row_ineq {t : ℝ} (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    (2 / 5 : ℝ) * (t / 4 + (1 / 2) * Real.exp (-(4 * (1 - t)) / 3) + wave22fKappa t - 1 / 2) + 3 / 5 ≤
      t + (4 / 5) * (1 - t) := by
  by_cases h45 : t ≤ 4 / 5
  · have hkap : wave22fKappa t = t := by
      unfold wave22fKappa
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    rw [hkap]
    -- Convexity of `exp(-4(1-t)/3)` on `[1/2, 4/5]`:
    set α : ℝ := (4 / 5 - t) / (3 / 10)
    set β : ℝ := (t - 1 / 2) / (3 / 10)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by norm_num)
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by norm_num)
    have hαβ : α + β = 1 := by dsimp only [α, β]; ring
    have hcomb : -(4 * (1 - t)) / 3 = α * (-(2 / 3 : ℝ)) + β * (-(4 / 15 : ℝ)) := by
      dsimp only [α, β]; ring
    have hconv : Real.exp (-(4 * (1 - t)) / 3) ≤
        α * Real.exp (-(2 / 3 : ℝ)) + β * Real.exp (-(4 / 15 : ℝ)) := by
      rw [hcomb]
      exact exp_convex_comb hα0 hβ0 hαβ
    have he1 : Real.exp (-(2 / 3 : ℝ)) ≤ (52 / 100 : ℝ) := by
      have h := exp_neg_le_taylor8 (x := 2 / 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have he2 : Real.exp (-(4 / 15 : ℝ)) ≤ (77 / 100 : ℝ) := by
      have h := exp_neg_le_taylor8 (x := 4 / 15) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hlin : Real.exp (-(4 * (1 - t)) / 3) ≤ α * (52 / 100) + β * (77 / 100) :=
      hconv.trans (add_le_add (mul_le_mul_of_nonneg_left he1 hα0) (mul_le_mul_of_nonneg_left he2 hβ0))
    dsimp only [α, β] at hlin
    linarith
  · have hkap : wave22fKappa t = 1 - t / 4 := by
      unfold wave22fKappa
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    rw [hkap]
    -- Reduces to `exp(-4d/3) ≤ 1 - d` for `d = 1 - t ∈ [0, 1/5]`!
    set d : ℝ := 1 - t
    have hd0 : 0 ≤ d := by linarith
    have hd1 : d ≤ 1 / 5 := by linarith
    have hcomb : -(4 * (1 - t)) / 3 = (1 - 5 * d) * (0 : ℝ) + (5 * d) * (-(4 / 15 : ℝ)) := by
      dsimp only [d]; ring
    have hconv : Real.exp (-(4 * (1 - t)) / 3) ≤
        (1 - 5 * d) * Real.exp 0 + (5 * d) * Real.exp (-(4 / 15 : ℝ)) := by
      rw [hcomb]
      exact exp_convex_comb (by linarith) (by linarith) (by ring)
    have he2 : Real.exp (-(4 / 15 : ℝ)) ≤ (4 / 5 : ℝ) := by
      have h := exp_neg_le_taylor8 (x := 4 / 15) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    rw [Real.exp_zero, mul_one] at hconv
    have hexp_le : Real.exp (-(4 * (1 - t)) / 3) ≤ 1 - d := by nlinarith
    dsimp only [d] at hexp_le
    linarith

/-- Helper for one interval `[a, b]` of Ordinary rows (`0 < a ≤ t ≤ b ≤ 1`). -/
private lemma wave22f_ord_interval {a b t χ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hat : a ≤ t) (htb : t ≤ b) (hb1 : b ≤ 1)
    (hχ_bound : χ ≤ ((if b ≤ 1 / 2 then 1 else if b ≤ 4 / 5 then 1 / (5 * a) + 3 / 5
        else (4 / 5 - 3 * a / 20) / a) : ℝ) * t)
    (hχ_nn : 0 ≤ χ)
    (hcheck : (1 - ((∑ j ∈ range 6, (a / 3) ^ j / (j.factorial : ℝ)) +
        (a / 3) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)))⁻¹ * (1 - a / 4)) / a +
      (if b ≤ 1 / 2 then (1 : ℝ) else if b ≤ 4 / 5 then 1 / (5 * a) + 3 / 5
        else (4 / 5 - 3 * a / 20) / a) *
      (∑ j ∈ range 8, (4 / 3 - b) ^ j / (j.factorial : ℝ))⁻¹ ≤ 1) :
    wave22fU t + χ * Real.exp (-(t + 4 * max 0 (1 - t)) / 3) ≤ t := by
  have htpos : 0 < t := lt_of_lt_of_le ha hat
  have hmax : max (0 : ℝ) (1 - t) = 1 - t := max_eq_right (by linarith)
  rw [hmax]
  have hexp_arg : -(t + 4 * (1 - t)) / 3 ≤ -(4 / 3 - b) := by linarith
  have hexp_le : Real.exp (-(t + 4 * (1 - t)) / 3) ≤
      (∑ j ∈ range 8, (4 / 3 - b) ^ j / (j.factorial : ℝ))⁻¹ :=
    (Real.exp_le_exp.mpr hexp_arg).trans (exp_neg_le_taylor8 (by linarith))
  set U_val := (1 - ((∑ j ∈ range 6, (a / 3) ^ j / (j.factorial : ℝ)) +
      (a / 3) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)))⁻¹ * (1 - a / 4)) / a
  have hu := wave22fU_le_on_pos ha ha1 hat (le_refl U_val)
  have hE_nn : 0 ≤ (∑ j ∈ range 8, (4 / 3 - b) ^ j / (j.factorial : ℝ))⁻¹ :=
    le_trans (le_of_lt (Real.exp_pos _)) hexp_le
  have hterm2 : χ * Real.exp (-(t + 4 * (1 - t)) / 3) ≤
      ((if b ≤ 1 / 2 then (1 : ℝ) else if b ≤ 4 / 5 then 1 / (5 * a) + 3 / 5
        else (4 / 5 - 3 * a / 20) / a) *
      (∑ j ∈ range 8, (4 / 3 - b) ^ j / (j.factorial : ℝ))⁻¹) * t := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le hχ_nn
    have h2 := mul_le_mul_of_nonneg_right hχ_bound hE_nn
    linarith
  nlinarith

/-- **Wave 22F Claim 2 (Ordinary Rows, ALL `t ≥ 0`):**
`u(t) + χ(t) * exp(-(t + 4 * max 0 (1 - t)) / 3) ≤ t`! -/
private lemma wave22f_ordinary_row_ineq {t : ℝ} (ht0 : 0 ≤ t) :
    wave22fU t +
      (if (1 / 2 : ℝ) ≤ t ∧ t < 1 then (1 / 5 : ℝ) + (3 / 5) * wave22fKappa t else wave22fKappa t) *
        Real.exp (-(t + 4 * max 0 (1 - t)) / 3) ≤ t := by
  by_cases ht1 : 1 ≤ t
  · -- Case `t ≥ 1`: `u(t) + κ(t) * exp(-t/3) ≤ max(1, t/4) ≤ t`.
    have hnotD : ¬ ((1 / 2 : ℝ) ≤ t ∧ t < 1) := by intro h; linarith
    simp only [hnotD, ↓reduceIte]
    rw [max_eq_left (by linarith)]
    unfold wave22fU wave22fKappa
    have hexp_pos : 0 < Real.exp (-t / 3) := Real.exp_pos _
    have hexp_le1 : Real.exp (-t / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [show -(t + 4 * 0) / 3 = -t / 3 by ring]
    by_cases ht4 : t ≤ 4
    · have hmax : max (0 : ℝ) (1 - t / 4) = 1 - t / 4 := max_eq_right (by linarith)
      rw [hmax]
      have hkap_le : min t (1 - t / 4) ≤ 1 - t / 4 := min_le_right _ _
      nlinarith
    · have hmax : max (0 : ℝ) (1 - t / 4) = 0 := max_eq_left (by linarith)
      rw [hmax, min_eq_right ht0]
      nlinarith
  · push Not at ht1
    -- Split `[0, 1)` into Wave 22F's 12 certified intervals!
    have hkap_eq_t : t ≤ 4 / 5 → wave22fKappa t = t := fun h => by
      unfold wave22fKappa; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hkap_eq_lin : 4 / 5 ≤ t → wave22fKappa t = 1 - t / 4 := fun h => by
      unfold wave22fKappa; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    by_cases h1 : t ≤ 2 / 5
    · have hnotD : ¬ ((1 / 2 : ℝ) ≤ t ∧ t < 1) := by intro h; linarith
      simp only [hnotD, ↓reduceIte]
      rw [hkap_eq_t (by linarith), max_eq_right (by linarith)]
      have hu := wave22fU_le_seven_twelfths ht0
      have hexp : Real.exp (-(t + 4 * (1 - t)) / 3) ≤ (4 / 10 : ℝ) := by
        have hle := Real.exp_le_exp.mpr (show -(t + 4 * (1 - t)) / 3 ≤ -(14 / 15 : ℝ) by linarith)
        have htay := exp_neg_le_taylor8 (x := 14 / 15) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at htay
        linarith
      nlinarith
    · push Not at h1
      by_cases h2 : t ≤ 1 / 2
      · by_cases heq : t = 1 / 2
        · subst heq
          have hD : ((1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1) := ⟨le_rfl, by norm_num⟩
          simp only [hD, and_self, ↓reduceIte]
          rw [hkap_eq_t (by norm_num)]
          exact wave22f_ord_interval (a := 2 / 5) (b := 1 / 2) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [Finset.sum_range_succ, Nat.factorial])
        · have hnotD' : ¬ ((1 / 2 : ℝ) ≤ t ∧ t < 1) := fun h => heq (le_antisymm h2 h.1)
          simp only [hnotD', ↓reduceIte]
          rw [hkap_eq_t (by linarith)]
          exact wave22f_ord_interval (a := 2 / 5) (b := 1 / 2) (by norm_num) (by norm_num)
            (le_of_lt h1) h2 (by norm_num) (by norm_num) ht0
            (by norm_num [Finset.sum_range_succ, Nat.factorial])
      · push Not at h2
        have hD : (1 / 2 : ℝ) ≤ t ∧ t < 1 := ⟨le_of_lt h2, ht1⟩
        simp only [hD, and_self, ↓reduceIte]
        by_cases h3 : t ≤ 23 / 40
        · rw [hkap_eq_t (by linarith)]
          exact wave22f_ord_interval (a := 1 / 2) (b := 23 / 40) (by norm_num) (by norm_num)
            (le_of_lt h2) h3 (by norm_num) (by norm_num; linarith) (by linarith)
            (by norm_num [Finset.sum_range_succ, Nat.factorial])
        · push Not at h3
          by_cases h4 : t ≤ 13 / 20
          · rw [hkap_eq_t (by linarith)]
            exact wave22f_ord_interval (a := 23 / 40) (b := 13 / 20) (by norm_num) (by norm_num)
              (le_of_lt h3) h4 (by norm_num) (by norm_num; linarith) (by linarith)
              (by norm_num [Finset.sum_range_succ, Nat.factorial])
          · push Not at h4
            by_cases h5 : t ≤ 29 / 40
            · rw [hkap_eq_t (by linarith)]
              exact wave22f_ord_interval (a := 13 / 20) (b := 29 / 40) (by norm_num) (by norm_num)
                (le_of_lt h4) h5 (by norm_num) (by norm_num; linarith) (by linarith)
                (by norm_num [Finset.sum_range_succ, Nat.factorial])
            · push Not at h5
              by_cases h6 : t ≤ 61 / 80
              · rw [hkap_eq_t (by linarith)]
                exact wave22f_ord_interval (a := 29 / 40) (b := 61 / 80) (by norm_num) (by norm_num)
                  (le_of_lt h5) h6 (by norm_num) (by norm_num; linarith) (by linarith)
                  (by norm_num [Finset.sum_range_succ, Nat.factorial])
              · push Not at h6
                by_cases h7 : t ≤ 4 / 5
                · rw [hkap_eq_t h7]
                  exact wave22f_ord_interval (a := 61 / 80) (b := 4 / 5) (by norm_num) (by norm_num)
                    (le_of_lt h6) h7 (by norm_num) (by norm_num; linarith) (by linarith)
                    (by norm_num [Finset.sum_range_succ, Nat.factorial])
                · push Not at h7
                  rw [hkap_eq_lin (le_of_lt h7)]
                  by_cases h8 : t ≤ 33 / 40
                  · exact wave22f_ord_interval (a := 4 / 5) (b := 33 / 40) (by norm_num) (by norm_num)
                      (le_of_lt h7) h8 (by norm_num) (by norm_num; linarith) (by linarith)
                      (by norm_num [Finset.sum_range_succ, Nat.factorial])
                  · push Not at h8
                    by_cases h9 : t ≤ 17 / 20
                    · exact wave22f_ord_interval (a := 33 / 40) (b := 17 / 20) (by norm_num) (by norm_num)
                        (le_of_lt h8) h9 (by norm_num) (by norm_num; linarith) (by linarith)
                        (by norm_num [Finset.sum_range_succ, Nat.factorial])
                    · push Not at h9
                      by_cases h10 : t ≤ 9 / 10
                      · exact wave22f_ord_interval (a := 17 / 20) (b := 9 / 10) (by norm_num) (by norm_num)
                          (le_of_lt h9) h10 (by norm_num) (by norm_num; linarith) (by linarith)
                          (by norm_num [Finset.sum_range_succ, Nat.factorial])
                      · push Not at h10
                        by_cases h11 : t ≤ 19 / 20
                        · exact wave22f_ord_interval (a := 9 / 10) (b := 19 / 20) (by norm_num) (by norm_num)
                            (le_of_lt h10) h11 (by norm_num) (by norm_num; linarith) (by linarith)
                            (by norm_num [Finset.sum_range_succ, Nat.factorial])
                        · push Not at h11
                          exact wave22f_ord_interval (a := 19 / 20) (b := 1) (by norm_num) (by norm_num)
                            (le_of_lt h11) (le_of_lt ht1) (by norm_num) (by norm_num; linarith) (by linarith)
                            (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Helper for one interval `[a, b]` of Boundary rows (`0 < a ≤ t ≤ b ≤ 1`). -/
private lemma wave22f_bdry_interval {a b t κ' : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hat : a ≤ t) (htb : t ≤ b) (_hb1 : b ≤ 1)
    (hκ_bound : κ' ≤ (if b ≤ 1 / 2 then (1 : ℝ) else 1 / (2 * a)) * t)
    (hκ_nn : 0 ≤ κ')
    (hcheck : (1 - ((∑ j ∈ range 6, (a / 3) ^ j / (j.factorial : ℝ)) +
        (a / 3) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)))⁻¹ * (1 - a / 4)) / a +
      (2 / 5) * (if b ≤ 1 / 2 then (1 : ℝ) else 1 / (2 * a)) *
      (∑ j ∈ range 8, (if b ≤ 3 / 4 then 1 - b else a / 3) ^ j / (j.factorial : ℝ))⁻¹ ≤ 4 / 5) :
    wave22fU t + (2 / 5) * κ' * Real.exp (-(t + max 0 (4 * (1 - t) - 1)) / 3) ≤ (4 / 5) * t := by
  have htpos : 0 < t := lt_of_lt_of_le ha hat
  have hexp_arg : -(t + max (0 : ℝ) (4 * (1 - t) - 1)) / 3 ≤ -(if b ≤ 3 / 4 then 1 - b else a / 3) := by
    split_ifs with hb34
    · have : max (0 : ℝ) (4 * (1 - t) - 1) = 4 * (1 - t) - 1 := max_eq_right (by linarith)
      rw [this]; linarith
    · have : (0 : ℝ) ≤ max 0 (4 * (1 - t) - 1) := le_max_left _ _
      linarith
  have harg_nn : 0 ≤ (if b ≤ 3 / 4 then 1 - b else a / 3) := by split_ifs <;> linarith
  have hexp_le : Real.exp (-(t + max (0 : ℝ) (4 * (1 - t) - 1)) / 3) ≤
      (∑ j ∈ range 8, (if b ≤ 3 / 4 then 1 - b else a / 3) ^ j / (j.factorial : ℝ))⁻¹ :=
    (Real.exp_le_exp.mpr hexp_arg).trans (exp_neg_le_taylor8 harg_nn)
  set U_val := (1 - ((∑ j ∈ range 6, (a / 3) ^ j / (j.factorial : ℝ)) +
      (a / 3) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)))⁻¹ * (1 - a / 4)) / a
  have hu := wave22fU_le_on_pos ha ha1 hat (le_refl U_val)
  have hE_nn : 0 ≤ (∑ j ∈ range 8, (if b ≤ 3 / 4 then 1 - b else a / 3) ^ j / (j.factorial : ℝ))⁻¹ :=
    le_trans (le_of_lt (Real.exp_pos _)) hexp_le
  have hterm2 : (2 / 5) * κ' * Real.exp (-(t + max (0 : ℝ) (4 * (1 - t) - 1)) / 3) ≤
      ((2 / 5) * (if b ≤ 1 / 2 then (1 : ℝ) else 1 / (2 * a)) *
      (∑ j ∈ range 8, (if b ≤ 3 / 4 then 1 - b else a / 3) ^ j / (j.factorial : ℝ))⁻¹) * t := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le (by linarith : 0 ≤ (2 / 5 : ℝ) * κ')
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_bound (by norm_num : (0 : ℝ) ≤ 2 / 5)) hE_nn
    linarith
  nlinarith

/-- **Wave 22F Claim 3 (Boundary Rows, ALL `t ≥ 0`):**
`u(t) + (2/5) * κ'(t) * exp(-(t + max 0 (4(1-t) - 1)) / 3) ≤ (4/5) * t`! -/
private lemma wave22f_boundary_row_ineq {t : ℝ} (ht0 : 0 ≤ t) :
    wave22fU t +
      (2 / 5 : ℝ) * (if (1 / 2 : ℝ) ≤ t ∧ t < 1 then (1 / 2 : ℝ) else wave22fKappa t) *
        Real.exp (-(t + max 0 (4 * (1 - t) - 1)) / 3) ≤ (4 / 5) * t := by
  by_cases ht1 : 1 ≤ t
  · have hnotD : ¬ ((1 / 2 : ℝ) ≤ t ∧ t < 1) := by intro h; linarith
    simp only [hnotD, ↓reduceIte]
    rw [max_eq_left (by linarith), show -(t + 0) / 3 = -t / 3 by ring]
    have hexp_pos : 0 < Real.exp (-t / 3) := Real.exp_pos _
    have hexp_le1 : Real.exp (-t / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    unfold wave22fU wave22fKappa
    by_cases ht54 : t ≤ 5 / 4
    · -- `1 ≤ t ≤ 5/4`: Scheme A ≤ 1, Scheme B = u(t) ≤ u(5/4) < 0.55 ⇒ c < 0.73 < 4/5 ≤ 4t/5!
      have hkap_le : min t (max (0 : ℝ) (1 - t / 4)) ≤ 1 - t / 4 :=
        (min_le_right _ _).trans (by rw [max_eq_right (by linarith)])
      have hA : (1 - Real.exp (-t / 3) * (1 - t / 4)) + min t (max (0 : ℝ) (1 - t / 4)) * Real.exp (-t / 3) ≤ 1 := by
        nlinarith
      have hB : 1 - Real.exp (-t / 3) * (1 - t / 4) ≤ 3 / 5 := by
        have h1 : 1 - t / 4 ≥ 11 / 16 := by linarith
        have h2 : Real.exp (-(5 / 12 : ℝ)) ≤ Real.exp (-t / 3) := Real.exp_le_exp.mpr (by linarith)
        have h3 := exp_neg_ge_taylor6 (x := 5 / 12) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h3
        nlinarith
      linarith
    · -- `t > 5/4`: `max(1, t/4) ≤ 4t/5`!
      by_cases ht4 : t ≤ 4
      · have hkap_le : min t (max (0 : ℝ) (1 - t / 4)) ≤ 1 - t / 4 :=
          (min_le_right _ _).trans (by rw [max_eq_right (by linarith)])
        nlinarith
      · have hkap0 : min t (max (0 : ℝ) (1 - t / 4)) = 0 := by
          rw [max_eq_left (by linarith), min_eq_right ht0]
        rw [hkap0]; nlinarith
  · push Not at ht1
    by_cases h1 : t ≤ 1 / 4
    · have hnotD : ¬ ((1 / 2 : ℝ) ≤ t ∧ t < 1) := by intro h; linarith
      simp only [hnotD, ↓reduceIte]
      have hkap : wave22fKappa t = t := by
        unfold wave22fKappa; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hkap, max_eq_right (by linarith)]
      have hu := wave22fU_le_seven_twelfths ht0
      have hexp : Real.exp (-(t + (4 * (1 - t) - 1)) / 3) ≤ (48 / 100 : ℝ) := by
        have hle := Real.exp_le_exp.mpr (show -(t + (4 * (1 - t) - 1)) / 3 ≤ -(3 / 4 : ℝ) by linarith)
        have htay := exp_neg_le_taylor8 (x := 3 / 4) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at htay
        linarith
      nlinarith
    · push Not at h1
      by_cases h2 : t < 1 / 2
      · have hnotD : ¬ ((1 / 2 : ℝ) ≤ t ∧ t < 1) := by intro h; linarith
        simp only [hnotD, ↓reduceIte]
        have hkap : wave22fKappa t = t := by
          unfold wave22fKappa; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        rw [hkap]
        exact wave22f_bdry_interval (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
          (le_of_lt h1) (le_of_lt h2) (by norm_num) (by norm_num) ht0
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      · push Not at h2
        have hD : (1 / 2 : ℝ) ≤ t ∧ t < 1 := ⟨h2, ht1⟩
        simp only [hD, and_self, ↓reduceIte]
        by_cases h3 : t ≤ 5 / 8
        · exact wave22f_bdry_interval (a := 1 / 2) (b := 5 / 8) (by norm_num) (by norm_num)
            h2 h3 (by norm_num) (by norm_num; linarith) (by norm_num)
            (by norm_num [Finset.sum_range_succ, Nat.factorial])
        · push Not at h3
          by_cases h4 : t ≤ 3 / 4
          · exact wave22f_bdry_interval (a := 5 / 8) (b := 3 / 4) (by norm_num) (by norm_num)
              (le_of_lt h3) h4 (by norm_num) (by norm_num; linarith) (by norm_num)
              (by norm_num [Finset.sum_range_succ, Nat.factorial])
          · push Not at h4
            exact wave22f_bdry_interval (a := 3 / 4) (b := 1) (by norm_num) (by norm_num)
              (le_of_lt h4) (le_of_lt ht1) (by norm_num) (by norm_num; linarith) (by norm_num)
              (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-! ### 5.2 Finite Independent Product Probability & Greedy Peeling -/

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Exact finite product probability of subset `R ⊆ V` under independent selection rates `p : V → ℝ`. -/
noncomputable def prodProb (p : V → ℝ) (R : Finset V) : ℝ :=
  (∏ i ∈ R, p i) * (∏ i ∈ univ \ R, (1 - p i))

private lemma prodProb_nonneg {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (R : Finset V) :
    0 ≤ prodProb p R :=
  mul_nonneg (prod_nonneg fun i _ => hp0 i) (prod_nonneg fun i _ => sub_nonneg.mpr (hp1 i))

/-- Key finite product-measure identity: summing `(∏_{i ∈ R} a i) * (∏_{i ∈ S \ R} b i)` over all
`R ∈ S.powerset` equals `∏_{i ∈ S} (a i + b i)`. -/
private lemma sum_powerset_prod_mul {α : Type*} [DecidableEq α] (S : Finset α) (a b : α → ℝ) :
    ∑ R ∈ S.powerset, (∏ i ∈ R, a i) * (∏ i ∈ S \ R, b i) = ∏ i ∈ S, (a i + b i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [powerset_insert, sum_union, prod_insert hx]
    · have h1 : ∑ R ∈ s.powerset, (∏ i ∈ R, a i) * (∏ i ∈ insert x s \ R, b i) =
          b x * ∑ R ∈ s.powerset, (∏ i ∈ R, a i) * (∏ i ∈ s \ R, b i) := by
        rw [mul_sum]
        apply sum_congr rfl; intro R hR
        have hxR : x ∉ R := fun hm => hx (mem_powerset.mp hR hm)
        have hdiff : insert x s \ R = insert x (s \ R) := insert_sdiff_of_notMem s hxR
        have hx_sdiff : x ∉ s \ R := fun hm => hx (mem_sdiff.mp hm).1
        rw [hdiff, prod_insert hx_sdiff]; ring
      have h2 : ∑ R ∈ s.powerset.image (insert x), (∏ i ∈ R, a i) * (∏ i ∈ insert x s \ R, b i) =
          a x * ∑ R ∈ s.powerset, (∏ i ∈ R, a i) * (∏ i ∈ s \ R, b i) := by
        rw [sum_image, mul_sum]
        · apply sum_congr rfl; intro R hR
          have hxR : x ∉ R := fun hm => hx (mem_powerset.mp hR hm)
          have hdiff : insert x s \ insert x R = s \ R := by
            ext y; simp only [mem_sdiff, mem_insert]
            constructor
            · rintro ⟨rfl | hys, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hys, fun hyR => hnot (Or.inr hyR)⟩
            · rintro ⟨hys, hyR⟩
              refine ⟨Or.inr hys, ?_⟩
              rintro (rfl | hyR')
              · exact hx hys
              · exact hyR hyR'
          rw [prod_insert hxR, hdiff]; ring
        · intro R₁ hR₁ R₂ hR₂ heq
          have hx1 : x ∉ R₁ := fun hm => hx (mem_powerset.mp hR₁ hm)
          have hx2 : x ∉ R₂ := fun hm => hx (mem_powerset.mp hR₂ hm)
          ext y
          by_cases hyx : y = x
          · subst hyx; simp [hx1, hx2]
          · have hmem : y ∈ insert x R₁ ↔ y ∈ insert x R₂ := by rw [heq]
            simpa [mem_insert, hyx] using hmem
      rw [h1, h2, ih]; ring
    · rw [disjoint_left]
      intro R hR1 hR2
      obtain ⟨R', _, rfl⟩ := mem_image.mp hR2
      exact hx (mem_powerset.mp hR1 (mem_insert_self x R'))

private lemma sum_prodProb_disjoint (p : V → ℝ) (A : Finset V) :
    ∑ R : Finset V, (if Disjoint A R then prodProb p R else 0) = ∏ i ∈ A, (1 - p i) := by
  have hfilter : (univ.filter fun R : Finset V => Disjoint A R) = (univ \ A).powerset := by
    ext R
    simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_sdiff, subset_univ,
      disjoint_comm]
  rw [← sum_filter, hfilter]
  have hrew : ∀ R ∈ (univ \ A).powerset,
      prodProb p R = (∏ i ∈ A, (1 - p i)) * ((∏ i ∈ R, p i) * (∏ i ∈ (univ \ A) \ R, (1 - p i))) := by
    intro R hR
    have hRsub : R ⊆ univ \ A := mem_powerset.mp hR
    have hdisj : Disjoint A ((univ \ A) \ R) :=
      disjoint_sdiff_self_right.mono_right sdiff_subset
    have hunion : univ \ R = A ∪ ((univ \ A) \ R) := by
      ext i
      simp only [mem_sdiff, mem_univ, true_and, mem_union]
      by_cases hiA : i ∈ A
      · have hiR : i ∉ R := fun hm => (mem_sdiff.mp (hRsub hm)).2 hiA
        simp [hiA, hiR]
      · simp [hiA]
    unfold prodProb
    rw [hunion, prod_union hdisj]; ring
  rw [sum_congr rfl hrew, ← mul_sum, sum_powerset_prod_mul]
  have h1 : ∏ i ∈ univ \ A, (p i + (1 - p i)) = 1 :=
    prod_eq_one fun i _ => by ring
  rw [h1, mul_one]

private lemma sum_prodProb_eq_one (p : V → ℝ) :
    ∑ R : Finset V, prodProb p R = 1 := by
  have h := sum_prodProb_disjoint p ∅
  simpa using h

private lemma sum_prodProb_mem (p : V → ℝ) (v : V) :
    ∑ R : Finset V, (if v ∈ R then prodProb p R else 0) = p v := by
  have hnot := sum_prodProb_disjoint p {v}
  have hrew : ∀ R : Finset V,
      (if v ∈ R then prodProb p R else 0) + (if Disjoint ({v} : Finset V) R then prodProb p R else 0) =
      prodProb p R := fun R => by
    by_cases hv : v ∈ R
    · simp [hv]
    · simp [hv]
  have hsum : (∑ R : Finset V, if v ∈ R then prodProb p R else 0) +
      (∑ R : Finset V, if Disjoint ({v} : Finset V) R then prodProb p R else 0) =
      ∑ R : Finset V, prodProb p R := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun R _ => hrew R
  rw [hnot, prod_singleton, sum_prodProb_eq_one] at hsum
  linarith

/-- **Greedy Pair-Peeling Lemma (`Wave 22F §1.2`):**
For ANY subset `M ⊆ V`, we can peel off pairs of vertices sharing a common closed neighbor
until the remaining subset `S₀ ⊆ M` is a packing, using a set `E` of peeled centers with
`Covers G E (M \ S₀)` and `2 * E.card ≤ (M \ S₀).card`. -/
private lemma greedy_pair_peeling (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) :
    ∃ (E S₀ : Finset V), S₀ ⊆ M ∧ IsPacking G S₀ ∧ Covers G E (M \ S₀) ∧
      2 * E.card ≤ (M \ S₀).card := by
  classical
  induction hcard : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hpack : IsPacking G M
    · exact ⟨∅, M, Subset.refl M, hpack, by simp [Covers], by simp⟩
    · unfold IsPacking at hpack
      push Not at hpack
      obtain ⟨u, huM, v, hvM, huv, hnotdisj⟩ := hpack
      rw [Finset.not_disjoint_iff] at hnotdisj
      obtain ⟨z, hzu, hzv⟩ := hnotdisj
      let M' := (M.erase u).erase v
      have hv_er : v ∈ M.erase u := mem_erase.mpr ⟨huv.symm, hvM⟩
      have hcard' : M'.card + 2 = n := by
        have h1 : (M.erase u).card + 1 = M.card := card_erase_add_one huM
        have h2 : M'.card + 1 = (M.erase u).card := card_erase_add_one hv_er
        omega
      obtain ⟨E', S₀, hS₀M', hS₀pack, hE'cov, hE'card⟩ := ih M'.card (by omega) M' rfl
      have hM'sub : M' ⊆ M := (erase_subset v _).trans (erase_subset u M)
      have hS₀M : S₀ ⊆ M := hS₀M'.trans hM'sub
      have hu_notS₀ : u ∉ S₀ := fun hm => (mem_erase.mp (erase_subset v _ (hS₀M' hm))).1 rfl
      have hv_notS₀ : v ∉ S₀ := fun hm => (mem_erase.mp (hS₀M' hm)).1 rfl
      refine ⟨insert z E', S₀, hS₀M, hS₀pack, ?_, ?_⟩
      · intro w hw
        obtain ⟨hwM, hwS₀⟩ := mem_sdiff.mp hw
        by_cases hwu : w = u
        · subst hwu
          exact mem_closedNbhdSet.mpr ⟨z, mem_insert_self z E', mem_closedNbhd_comm.mp hzu⟩
        · by_cases hwv : w = v
          · subst hwv
            exact mem_closedNbhdSet.mpr ⟨z, mem_insert_self z E', mem_closedNbhd_comm.mp hzv⟩
          · have hwM' : w ∈ M' \ S₀ :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, hwM⟩⟩, hwS₀⟩
            obtain ⟨c, hcE', hwc⟩ := mem_closedNbhdSet.mp (hE'cov hwM')
            exact mem_closedNbhdSet.mpr ⟨c, mem_insert_of_mem hcE', hwc⟩
      · have hcard_diff : (M \ S₀).card = (M' \ S₀).card + 2 := by
          have h1 : (M \ S₀).card = M.card - S₀.card := card_sdiff_of_subset hS₀M
          have h2 : (M' \ S₀).card = M'.card - S₀.card := card_sdiff_of_subset hS₀M'
          have h3 : S₀.card ≤ M'.card := card_le_card hS₀M'
          omega
        have hE_le : (insert z E').card ≤ E'.card + 1 := card_insert_le z E'
        omega

/-! ### 5.3 Wave 22F Theorem A (`k = 4` Exact `1`, ALL `k ≥ 4`, and 3-Factor Corollary!) -/

/-- **Wave 22F Theorem A (`k = 4` Exact Constant `1` for ALL Finite Simple Graphs!):**
For ALL finite simple graphs `G` and `H`, `γ(G) * γ(H) ≤ γ_{r4}(G □ H)`. -/
theorem rainbow4_vizing_ge_one (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    gamma G * gamma H ≤ gammaRainbow (G □ H) 4 := by
  classical
  by_cases hγG : gamma G = 0
  · rw [hγG, zero_mul]; exact Nat.zero_le _
  by_cases hγH : gamma H = 0
  · rw [hγH, mul_zero]; exact Nat.zero_le _
  obtain ⟨f, hf, hfsum⟩ := exists_min_rainbowDom (G □ H) 4
  set m : ℝ := (gamma G : ℝ)
  set n : ℝ := (gamma H : ℝ)
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast Nat.pos_of_ne_zero hγH
  let wt : V → ℕ := fun i => ∑ h : W, (f (i, h)).card
  let t : V → ℝ := fun i => (wt i : ℝ) / n
  have ht_nn : ∀ i : V, 0 ≤ t i := fun i => div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
  let C : V → Finset W := fun i => univ.filter fun h => (f (i, h)).Nonempty
  let M : V → Finset W := fun i => univ \ closedNbhdSet H (C i)
  have hC_le_wt : ∀ i : V, (C i).card ≤ wt i := fun i => by
    calc (C i).card = ∑ _h ∈ C i, 1 := by simp
      _ ≤ ∑ h ∈ C i, (f (i, h)).card :=
            sum_le_sum fun h hh => Finset.card_pos.mpr (mem_filter.mp hh).2
      _ ≤ ∑ h : W, (f (i, h)).card := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Property (a): `∑_{j ∈ N_G(i)} t j ≥ 4 * max 0 (1 - t i)` for every row `i : V`.
  have h_miss_colors : ∀ (i : V) (h : W), h ∈ M i →
      4 ≤ ∑ j ∈ G.neighborFinset i, (f (j, h)).card := by
    intro i h hhM
    have hnotC : h ∉ closedNbhdSet H (C i) := (mem_sdiff.mp hhM).2
    have hf0 : f (i, h) = ∅ := by
      by_contra hne
      exact hnotC (mem_closedNbhdSet.mpr
        ⟨h, mem_filter.mpr ⟨mem_univ h, Finset.ne_empty_iff_nonempty.mp hne⟩,
          self_mem_closedNbhd H h⟩)
    have hcov_c : ∀ c : Fin 4, ∃ j ∈ G.neighborFinset i, c ∈ f (j, h) := by
      intro c
      obtain ⟨⟨j, h'⟩, hadj, hcj⟩ := hf (i, h) hf0 c
      rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hGadj, hheq⟩ | ⟨hHadj, hgeq⟩
      · dsimp at hGadj hheq; subst hheq
        exact ⟨j, (SimpleGraph.mem_neighborFinset G i j).mpr hGadj, hcj⟩
      · dsimp at hHadj hgeq; subst hgeq
        have hh'C : h' ∈ C i := mem_filter.mpr ⟨mem_univ h', ⟨c, hcj⟩⟩
        exact absurd (mem_closedNbhdSet.mpr ⟨h', hh'C, mem_closedNbhd.mpr (Or.inr hHadj.symm)⟩) hnotC
    calc 4 = (univ : Finset (Fin 4)).card := by simp
      _ = ∑ _c : Fin 4, 1 := by simp
      _ ≤ ∑ c : Fin 4, ∑ j ∈ G.neighborFinset i, if c ∈ f (j, h) then 1 else 0 := by
            apply sum_le_sum; intro c _
            obtain ⟨j, hj, hcj⟩ := hcov_c c
            have h1 := single_le_sum (f := fun j => if c ∈ f (j, h) then 1 else 0)
              (fun _ _ => Nat.zero_le _) hj
            simpa [hcj] using h1
      _ = ∑ j ∈ G.neighborFinset i, ∑ c : Fin 4, if c ∈ f (j, h) then 1 else 0 := sum_comm
      _ = ∑ j ∈ G.neighborFinset i, (f (j, h)).card := by
            apply sum_congr rfl; intro j _
            rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have hprop_a : ∀ i : V, 4 * max (0 : ℝ) (1 - t i) ≤ ∑ j ∈ G.neighborFinset i, t j := by
    intro i
    have hM_ge : gamma H ≤ wt i + (M i).card := by
      have hcov : Covers H (C i ∪ M i) univ := by
        intro h _
        by_cases hh : h ∈ closedNbhdSet H (C i)
        · obtain ⟨u, hu, hhu⟩ := mem_closedNbhdSet.mp hh
          exact mem_closedNbhdSet.mpr ⟨u, mem_union_left _ hu, hhu⟩
        · exact mem_closedNbhdSet.mpr
            ⟨h, mem_union_right _ (mem_sdiff.mpr ⟨mem_univ h, hh⟩), self_mem_closedNbhd H h⟩
      calc gamma H ≤ (C i ∪ M i).card := gammaSet_le_card hcov
        _ ≤ (C i).card + (M i).card := card_union_le _ _
        _ ≤ wt i + (M i).card := Nat.add_le_add_right (hC_le_wt i) _
    have h4M_le : 4 * (M i).card ≤ ∑ j ∈ G.neighborFinset i, wt j := by
      calc 4 * (M i).card = ∑ _h ∈ M i, 4 := by simp [mul_comm]
        _ ≤ ∑ h ∈ M i, ∑ j ∈ G.neighborFinset i, (f (j, h)).card :=
              sum_le_sum fun h hh => h_miss_colors i h hh
        _ = ∑ j ∈ G.neighborFinset i, ∑ h ∈ M i, (f (j, h)).card := sum_comm
        _ ≤ ∑ j ∈ G.neighborFinset i, ∑ h : W, (f (j, h)).card :=
              sum_le_sum fun j _ => sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hM_R : n * (1 - t i) ≤ ((M i).card : ℝ) := by
      have h1 : n ≤ (wt i : ℝ) + ((M i).card : ℝ) := by dsimp only [n]; exact_mod_cast hM_ge
      have h2 : n * t i = (wt i : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
      linarith
    have h4M_R : 4 * ((M i).card : ℝ) ≤ n * ∑ j ∈ G.neighborFinset i, t j := by
      have h1 : (4 : ℝ) * ((M i).card : ℝ) ≤ ∑ j ∈ G.neighborFinset i, (wt j : ℝ) := by
        exact_mod_cast h4M_le
      have h2 : n * ∑ j ∈ G.neighborFinset i, t j = ∑ j ∈ G.neighborFinset i, (wt j : ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro j _
        exact mul_div_cancel₀ _ (ne_of_gt hn_pos)
      linarith
    have hsum_nn : 0 ≤ ∑ j ∈ G.neighborFinset i, t j := sum_nonneg fun j _ => ht_nn j
    by_cases h1 : 1 - t i ≤ 0
    · rw [max_eq_left h1, mul_zero]; exact hsum_nn
    · rw [max_eq_right (le_of_not_ge h1)]
      nlinarith
  -- Property (b) Exchange: if `X` is undominated by `S`, then
  -- `gammaSet G X ≤ ∑_{i ∈ X} t i + (1/4) ∑_{j ∈ univ \ S} t j`.
  have hprop_b : ∀ (S X : Finset V), (∀ i ∈ X, Disjoint (closedNbhd G i) S) →
      (gammaSet G X : ℝ) ≤ (∑ i ∈ X, t i) + (1 / 4 : ℝ) * (∑ j ∈ univ \ S, t j) := by
    intro S X hXdisj
    obtain ⟨Z, hZcov, hZcard⟩ := exists_min_cover G X
    let owner : V → V := fun i =>
      if hi : ∃ z ∈ Z, i ∈ closedNbhd G z then hi.choose else i
    let Xz : V → Finset V := fun z => X.filter fun i => owner i = z
    let failSet : V → Finset W := fun z => univ \ closedNbhdSet H ((Xz z).biUnion C)
    -- Step b1: `gamma H ≤ (∑ i ∈ Xz z, wt i) + (failSet z).card` for each `z ∈ Z`.
    have hfail_lb : ∀ z ∈ Z, gamma H ≤ (∑ i ∈ Xz z, wt i) + (failSet z).card := by
      intro z _
      let Cz := (Xz z).biUnion C
      have hcov : Covers H (Cz ∪ failSet z) univ := by
        intro h _
        by_cases hh : h ∈ closedNbhdSet H Cz
        · obtain ⟨u, hu, hhu⟩ := mem_closedNbhdSet.mp hh
          exact mem_closedNbhdSet.mpr ⟨u, mem_union_left _ hu, hhu⟩
        · exact mem_closedNbhdSet.mpr
            ⟨h, mem_union_right _ (mem_sdiff.mpr ⟨mem_univ h, hh⟩), self_mem_closedNbhd H h⟩
      calc gamma H ≤ (Cz ∪ failSet z).card := gammaSet_le_card hcov
        _ ≤ Cz.card + (failSet z).card := card_union_le _ _
        _ ≤ (∑ i ∈ Xz z, (C i).card) + (failSet z).card := Nat.add_le_add_right card_biUnion_le _
        _ ≤ (∑ i ∈ Xz z, wt i) + (failSet z).card :=
              Nat.add_le_add_right (sum_le_sum fun i _ => hC_le_wt i) _
    -- Step b2: For each `(h, c)`, failing centers `Fh` can be exchanged for `{j ∉ S | c ∈ f(j, h)}`.
    have hexch : ∀ (h : W) (c : Fin 4),
        (Z.filter fun z => h ∈ failSet z).card ≤ ((univ \ S).filter fun j => c ∈ f (j, h)).card := by
      intro h c
      let Fh := Z.filter fun z => h ∈ failSet z
      let Rhc := (univ \ S).filter fun j => c ∈ f (j, h)
      have hcov' : Covers G ((Z \ Fh) ∪ Rhc) X := by
        intro i hiX
        have hex : ∃ z ∈ Z, i ∈ closedNbhd G z := mem_closedNbhdSet.mp (hZcov hiX)
        have hown_spec : owner i ∈ Z ∧ i ∈ closedNbhd G (owner i) := by
          simp only [owner, hex, ↓reduceDIte]; exact hex.choose_spec
        by_cases hfail : owner i ∈ Fh
        · have hhF : h ∈ failSet (owner i) := (mem_filter.mp hfail).2
          have hiXz : i ∈ Xz (owner i) := mem_filter.mpr ⟨hiX, rfl⟩
          have hhMi : h ∈ M i := by
            refine mem_sdiff.mpr ⟨mem_univ h, fun hmem => (mem_sdiff.mp hhF).2 ?_⟩
            obtain ⟨u, huC, hhu⟩ := mem_closedNbhdSet.mp hmem
            exact mem_closedNbhdSet.mpr ⟨u, mem_biUnion.mpr ⟨i, hiXz, huC⟩, hhu⟩
          have hnotC : h ∉ closedNbhdSet H (C i) := (mem_sdiff.mp hhMi).2
          have hf0 : f (i, h) = ∅ := by
            by_contra hne
            exact hnotC (mem_closedNbhdSet.mpr
              ⟨h, mem_filter.mpr ⟨mem_univ h, Finset.ne_empty_iff_nonempty.mp hne⟩,
                self_mem_closedNbhd H h⟩)
          obtain ⟨⟨j, h'⟩, hadj, hcj⟩ := hf (i, h) hf0 c
          rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hGadj, hheq⟩ | ⟨hHadj, hgeq⟩
          · dsimp at hGadj hheq; subst hheq
            have hj_notS : j ∉ S :=
              disjoint_left.mp (hXdisj i hiX) (mem_closedNbhd.mpr (Or.inr hGadj))
            have hjR : j ∈ Rhc := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ j, hj_notS⟩, hcj⟩
            exact mem_closedNbhdSet.mpr
              ⟨j, mem_union_right _ hjR, mem_closedNbhd.mpr (Or.inr hGadj.symm)⟩
          · dsimp at hHadj hgeq; subst hgeq
            have hh'C : h' ∈ C i := mem_filter.mpr ⟨mem_univ h', ⟨c, hcj⟩⟩
            exact absurd (mem_closedNbhdSet.mpr ⟨h', hh'C, mem_closedNbhd.mpr (Or.inr hHadj.symm)⟩) hnotC
        · exact mem_closedNbhdSet.mpr
            ⟨owner i, mem_union_left _ (mem_sdiff.mpr ⟨hown_spec.1, hfail⟩), hown_spec.2⟩
      have hmin : Z.card ≤ ((Z \ Fh) ∪ Rhc).card := hZcard.symm ▸ gammaSet_le_card hcov'
      have hle1 : ((Z \ Fh) ∪ Rhc).card ≤ (Z \ Fh).card + Rhc.card := card_union_le _ _
      have hsub : Fh ⊆ Z := filter_subset _ _
      have hdiff : (Z \ Fh).card = Z.card - Fh.card := card_sdiff_of_subset hsub
      have hFle : Fh.card ≤ Z.card := card_le_card hsub
      change Fh.card ≤ Rhc.card
      omega
    -- Step b3: Sum over `h : W`, `c : Fin 4`, and `z ∈ Z`.
    have hsum_fail : 4 * (∑ z ∈ Z, (failSet z).card) ≤ ∑ j ∈ univ \ S, wt j := by
      have hLHS_eq : 4 * (∑ z ∈ Z, (failSet z).card) =
          ∑ h : W, ∑ _c : Fin 4, (Z.filter fun z => h ∈ failSet z).card := by
        calc 4 * (∑ z ∈ Z, (failSet z).card)
            = 4 * ∑ z ∈ Z, ∑ h : W, if h ∈ failSet z then 1 else 0 := by
                congr 1; apply sum_congr rfl; intro z _
                rw [← card_filter, filter_mem_eq_inter, univ_inter]
          _ = 4 * ∑ h : W, ∑ z ∈ Z, if h ∈ failSet z then 1 else 0 := by rw [sum_comm]
          _ = ∑ h : W, 4 * (Z.filter fun z => h ∈ failSet z).card := by
                rw [mul_sum]; apply sum_congr rfl; intro h _; rw [card_filter]
          _ = ∑ h : W, ∑ _c : Fin 4, (Z.filter fun z => h ∈ failSet z).card := by
                apply sum_congr rfl; intro h _; simp
      have hRHS_eq : ∑ h : W, ∑ c : Fin 4, ((univ \ S).filter fun j => c ∈ f (j, h)).card =
          ∑ j ∈ univ \ S, wt j := by
        calc ∑ h : W, ∑ c : Fin 4, ((univ \ S).filter fun j => c ∈ f (j, h)).card
            = ∑ h : W, ∑ c : Fin 4, ∑ j ∈ univ \ S, if c ∈ f (j, h) then 1 else 0 := by
                apply sum_congr rfl; intro h _; apply sum_congr rfl; intro c _; rw [card_filter]
          _ = ∑ h : W, ∑ j ∈ univ \ S, ∑ c : Fin 4, if c ∈ f (j, h) then 1 else 0 := by
                apply sum_congr rfl; intro h _; exact sum_comm
          _ = ∑ j ∈ univ \ S, ∑ h : W, (f (j, h)).card := by
                rw [sum_comm]
                apply sum_congr rfl; intro j _; apply sum_congr rfl; intro h _
                rw [← card_filter, filter_mem_eq_inter, univ_inter]
          _ = ∑ j ∈ univ \ S, wt j := rfl
      rw [hLHS_eq, ← hRHS_eq]
      exact sum_le_sum fun h _ => sum_le_sum fun c _ => hexch h c
    have hsum_Xz : ∑ z ∈ Z, ∑ i ∈ Xz z, wt i = ∑ i ∈ X, wt i := by
      have hdisj : (Z : Set V).PairwiseDisjoint Xz := by
        intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]; intro i hi1 hi2
        exact hne ((mem_filter.mp hi1).2.symm.trans (mem_filter.mp hi2).2)
      rw [← sum_biUnion hdisj]
      congr 1; ext i
      simp only [mem_biUnion, Xz, mem_filter]
      constructor
      · rintro ⟨_, _, hiX, _⟩; exact hiX
      · intro hiX
        have hex : ∃ z ∈ Z, i ∈ closedNbhd G z := mem_closedNbhdSet.mp (hZcov hiX)
        have hownZ : owner i ∈ Z := by simp only [owner, hex, ↓reduceDIte]; exact hex.choose_spec.1
        exact ⟨owner i, hownZ, hiX, rfl⟩
    have htot_nat : 4 * (gamma H * gammaSet G X) ≤
        4 * (∑ i ∈ X, wt i) + ∑ j ∈ univ \ S, wt j := by
      have h1 : gamma H * Z.card ≤ (∑ i ∈ X, wt i) + ∑ z ∈ Z, (failSet z).card := by
        calc gamma H * Z.card = ∑ _z ∈ Z, gamma H := by simp [mul_comm]
          _ ≤ ∑ z ∈ Z, ((∑ i ∈ Xz z, wt i) + (failSet z).card) := sum_le_sum hfail_lb
          _ = (∑ z ∈ Z, ∑ i ∈ Xz z, wt i) + ∑ z ∈ Z, (failSet z).card := sum_add_distrib
          _ = (∑ i ∈ X, wt i) + ∑ z ∈ Z, (failSet z).card := by rw [hsum_Xz]
      rw [← hZcard]
      omega
    have htot_R : 4 * n * (gammaSet G X : ℝ) ≤
        4 * (∑ i ∈ X, (wt i : ℝ)) + ∑ j ∈ univ \ S, (wt j : ℝ) := by
      have h : ((4 * (gamma H * gammaSet G X) : ℕ) : ℝ) ≤
          ((4 * (∑ i ∈ X, wt i) + ∑ j ∈ univ \ S, wt j : ℕ) : ℝ) := by exact_mod_cast htot_nat
      push_cast at h; linarith
    have hrew1 : ∑ i ∈ X, (wt i : ℝ) = n * ∑ i ∈ X, t i := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; exact (mul_div_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hrew2 : ∑ j ∈ univ \ S, (wt j : ℝ) = n * ∑ j ∈ univ \ S, t j := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; exact (mul_div_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hrew1, hrew2] at htot_R
    nlinarith
  -- Heavy rows `D_h = {i | 1/2 ≤ t i < 1}`, excess `ω i = κ(t i) - 1/2 ≥ 0`, and max-weight packing `P ⊆ D_h`.
  let Dh : Finset V := univ.filter fun i => (1 / 2 : ℝ) ≤ t i ∧ t i < 1
  let ω : V → ℝ := fun i => wave22fKappa (t i) - 1 / 2
  let packs : Finset (Finset V) := Dh.powerset.filter (IsPacking G)
  have hpacks_ne : packs.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Dh, fun _ h => by simp at h⟩⟩
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image packs (fun S => ∑ i ∈ S, ω i) hpacks_ne
  have hPsub : P ⊆ Dh := mem_powerset.mp (mem_filter.mp hPmem).1
  have hPpack : IsPacking G P := (mem_filter.mp hPmem).2
  -- Partition `V` into `P`, `Bdry`, and `Ord`.
  let Bdry : Finset V := (univ \ P).filter fun i => ∃ u ∈ P, G.Adj i u
  let Ord : Finset V := (univ \ P).filter fun i => ¬ ∃ u ∈ P, G.Adj i u
  -- Independent selection rates for Scheme A and Scheme B:
  let pA : V → ℝ := fun i => if i ∈ P then 0 else 1 - Real.exp (-t i / 3)
  let pB : V → ℝ := fun i => if i ∈ P then 1 else 1 - Real.exp (-t i / 3)
  have hpA0 : ∀ i, 0 ≤ pA i := fun i => by
    dsimp only [pA]; split_ifs
    · exact le_rfl
    · linarith [Real.exp_le_one_iff.mpr (show -t i / 3 ≤ 0 by linarith [ht_nn i])]
  have hpA1 : ∀ i, pA i ≤ 1 := fun i => by
    dsimp only [pA]; split_ifs
    · exact zero_le_one
    · linarith [Real.exp_pos (-t i / 3)]
  have hpB0 : ∀ i, 0 ≤ pB i := fun i => by
    dsimp only [pB]; split_ifs
    · exact zero_le_one
    · linarith [Real.exp_le_one_iff.mpr (show -t i / 3 ≤ 0 by linarith [ht_nn i])]
  have hpB1 : ∀ i, pB i ≤ 1 := fun i => by
    dsimp only [pB]; split_ifs
    · exact le_rfl
    · linarith [Real.exp_pos (-t i / 3)]
  -- Scheme A expectation bound:
  have hSchemeA : m ≤
      (∑ i ∈ P, (t i / 4 + (1 / 2) * Real.exp (-(4 * (1 - t i)) / 3) + ω i)) +
      (∑ i ∈ Bdry, (wave22fU (t i) +
        (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
          Real.exp (-(t i + max 0 (4 * (1 - t i) - 1)) / 3))) +
      (∑ i ∈ Ord, (wave22fU (t i) +
        (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
          Real.exp (-(t i + 4 * max 0 (1 - t i)) / 3))) := by
    -- Pointwise bound for every sample `R : Finset V` with `Disjoint P R`:
    have hptA : ∀ R : Finset V, Disjoint P R →
        m ≤ (∑ i : V, (if i ∈ R then (1 : ℝ) else t i / 4)) +
          (∑ i ∈ P, ω i) +
          (∑ i : V, if Disjoint (closedNbhd G i) R then
            (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) else 0) := by
      intro R _
      let Missed := univ.filter fun i : V => Disjoint (closedNbhd G i) R
      obtain ⟨E, S₀, hS₀sub, hS₀pack, hEcov, hEcard⟩ := greedy_pair_peeling G (Missed ∩ Dh)
      let Rem := (Missed ∩ Dh) \ S₀
      let Unpeeled := Missed \ Rem
      let Q := Unpeeled.filter fun i => (4 / 5 : ℝ) ≤ t i
      let X := Unpeeled.filter fun i => t i < 4 / 5
      let S := R ∪ E ∪ Q
      let X' := univ \ closedNbhdSet G S
      have hX'disj : ∀ i ∈ X', Disjoint (closedNbhd G i) S := by
        intro i hiX'
        rw [disjoint_left]; intro j hji hjS
        exact (mem_sdiff.mp hiX').2 (mem_closedNbhdSet.mpr ⟨j, hjS, mem_closedNbhd_comm.mp hji⟩)
      have hX'subX : X' ⊆ X := by
        intro i hiX'
        have hnotS : i ∉ closedNbhdSet G S := (mem_sdiff.mp hiX').2
        have hiMissed : i ∈ Missed := by
          refine mem_filter.mpr ⟨mem_univ i, ?_⟩
          exact (hX'disj i hiX').mono_right (subset_union_left.trans subset_union_left)
        have hiNotRem : i ∉ Rem := fun hm =>
          hnotS (by
            obtain ⟨c, hcE, hic⟩ := mem_closedNbhdSet.mp (hEcov hm)
            exact mem_closedNbhdSet.mpr ⟨c, mem_union_left _ (mem_union_right _ hcE), hic⟩)
        have hiUnp : i ∈ Unpeeled := mem_sdiff.mpr ⟨hiMissed, hiNotRem⟩
        have hiNotQ : i ∉ Q := fun hm =>
          hnotS (mem_closedNbhdSet.mpr ⟨i, mem_union_right _ hm, self_mem_closedNbhd G i⟩)
        have hlt45 : t i < 4 / 5 := by
          by_contra hge; push Not at hge
          exact hiNotQ (mem_filter.mpr ⟨hiUnp, hge⟩)
        exact mem_filter.mpr ⟨hiUnp, hlt45⟩
      have hQdisjR : Disjoint Q R := by
        rw [disjoint_left]; intro i hiQ hiR
        have hiMissed : i ∈ Missed := (mem_sdiff.mp (mem_filter.mp hiQ).1).1
        exact disjoint_left.mp (mem_filter.mp hiMissed).2 (self_mem_closedNbhd G i) hiR
      obtain ⟨Z, hZcov, hZcard⟩ := exists_min_cover G X'
      have hdom : Covers G (S ∪ Z) univ := by
        intro i _
        by_cases hi : i ∈ closedNbhdSet G S
        · obtain ⟨u, hu, hiu⟩ := mem_closedNbhdSet.mp hi
          exact mem_closedNbhdSet.mpr ⟨u, mem_union_left _ hu, hiu⟩
        · obtain ⟨u, hu, hiu⟩ := mem_closedNbhdSet.mp (hZcov (mem_sdiff.mpr ⟨mem_univ i, hi⟩))
          exact mem_closedNbhdSet.mpr ⟨u, mem_union_right _ hu, hiu⟩
      have hm_le_nat : gamma G ≤ R.card + E.card + Q.card + gammaSet G X' := by
        calc gamma G ≤ (S ∪ Z).card := gammaSet_le_card hdom
          _ ≤ S.card + Z.card := card_union_le _ _
          _ ≤ (R ∪ E).card + Q.card + Z.card := Nat.add_le_add_right (card_union_le _ _) _
          _ ≤ R.card + E.card + Q.card + gammaSet G X' := by
                rw [hZcard]; exact Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
      have hm_le : m ≤ (R.card : ℝ) + (E.card : ℝ) + (Q.card : ℝ) + (gammaSet G X' : ℝ) := by
        dsimp only [m]; exact_mod_cast hm_le_nat
      have hexch := hprop_b S X' hX'disj
      have hsub_uS : univ \ S ⊆ (univ \ R) \ Q := by
        intro j hj
        have hjS := (mem_sdiff.mp hj).2
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ j, fun h => hjS (mem_union_left _ (mem_union_left _ h))⟩,
          fun h => hjS (mem_union_right _ h)⟩
      have hQsub_uR : Q ⊆ univ \ R := fun j hj =>
        mem_sdiff.mpr ⟨mem_univ j, disjoint_left.mp hQdisjR hj⟩
      have hsum_uS : ∑ j ∈ univ \ S, t j ≤ (∑ j ∈ univ \ R, t j) - ∑ j ∈ Q, t j := by
        have h1 : ∑ j ∈ univ \ S, t j ≤ ∑ j ∈ (univ \ R) \ Q, t j :=
          sum_le_sum_of_subset_of_nonneg hsub_uS fun j _ _ => ht_nn j
        have h2 : (∑ j ∈ (univ \ R) \ Q, t j) + ∑ j ∈ Q, t j = ∑ j ∈ univ \ R, t j :=
          sum_sdiff hQsub_uR
        linarith
      have hsum_X' : ∑ i ∈ X', t i ≤ ∑ i ∈ X, t i :=
        sum_le_sum_of_subset_of_nonneg hX'subX fun i _ _ => ht_nn i
      have hE_R : (E.card : ℝ) ≤ (1 / 2 : ℝ) * (Rem.card : ℝ) := by
        have h : ((2 * E.card : ℕ) : ℝ) ≤ (Rem.card : ℝ) := by exact_mod_cast hEcard
        push_cast at h; linarith
      -- Combine `Q` and `X` into `Unpeeled` with cost `≤ wave22fKappa (t i)`.
      have hQX_le : (Q.card : ℝ) - (1 / 4 : ℝ) * (∑ j ∈ Q, t j) + (∑ i ∈ X, t i) ≤
          ∑ i ∈ Unpeeled, wave22fKappa (t i) := by
        have hdisjQX : Disjoint Q X := by
          rw [disjoint_left]; intro i hiQ hiX
          have h1 := (mem_filter.mp hiQ).2
          have h2 := (mem_filter.mp hiX).2
          linarith
        have hunionQX : Q ∪ X = Unpeeled := by
          ext i; simp only [Q, X, mem_union, mem_filter]
          by_cases h45 : (4 / 5 : ℝ) ≤ t i
          · have hnot : ¬ t i < 4 / 5 := not_lt.mpr h45
            simp [h45, hnot]
          · have hlt : t i < 4 / 5 := lt_of_not_ge h45
            simp [h45, hlt]
        rw [← hunionQX, sum_union hdisjQX]
        have hQterm : (Q.card : ℝ) - (1 / 4 : ℝ) * (∑ j ∈ Q, t j) ≤ ∑ i ∈ Q, wave22fKappa (t i) := by
          have h1 : (Q.card : ℝ) - (1 / 4 : ℝ) * (∑ j ∈ Q, t j) = ∑ i ∈ Q, (1 - t i / 4) := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
            congr 1; apply sum_congr rfl; intro i _; ring
          rw [h1]
          apply sum_le_sum; intro i hiQ
          have h45 := (mem_filter.mp hiQ).2
          unfold wave22fKappa
          exact le_min (by linarith) (le_max_right 0 (1 - t i / 4))
        have hXterm : ∑ i ∈ X, t i ≤ ∑ i ∈ X, wave22fKappa (t i) := by
          apply sum_le_sum; intro i hiX
          have h45 := (mem_filter.mp hiX).2
          unfold wave22fKappa
          rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        linarith
      -- Split `Missed` into `Rem ⊔ S₀` (`= Missed ∩ Dh`) and `Missed \ Dh`, using `∑_{S₀} ω ≤ ∑_P ω`!
      have hS₀_max : ∑ i ∈ S₀, ω i ≤ ∑ i ∈ P, ω i :=
        hPmax S₀ (mem_filter.mpr ⟨mem_powerset.mpr (hS₀sub.trans inter_subset_right), hS₀pack⟩)
      have hMissed_split : (1 / 2 : ℝ) * (Rem.card : ℝ) + ∑ i ∈ Unpeeled, wave22fKappa (t i) ≤
          (∑ i ∈ P, ω i) + ∑ i ∈ Missed, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) := by
        have hS₀subU : S₀ ⊆ Unpeeled := fun i hi =>
          mem_sdiff.mpr ⟨(mem_inter.mp (hS₀sub hi)).1, fun hm => (mem_sdiff.mp hm).2 hi⟩
        have hU_sdiff_S₀ : Unpeeled \ S₀ = Missed \ Dh := by
          ext i
          simp only [Unpeeled, Rem, mem_sdiff, mem_inter]
          have hiS_D : i ∈ S₀ → i ∈ Dh := fun h => (mem_inter.mp (hS₀sub h)).2
          tauto
        have hUnp_sum : ∑ i ∈ Unpeeled, wave22fKappa (t i) =
            (∑ i ∈ S₀, wave22fKappa (t i)) + ∑ i ∈ Missed \ Dh, wave22fKappa (t i) := by
          rw [← sum_sdiff hS₀subU, hU_sdiff_S₀, add_comm]
        have hRem_S₀ : (1 / 2 : ℝ) * (Rem.card : ℝ) + ∑ i ∈ S₀, wave22fKappa (t i) =
            (∑ i ∈ S₀, ω i) + (1 / 2 : ℝ) * ((Missed ∩ Dh).card : ℝ) := by
          have hcard_split : (Rem.card : ℝ) + (S₀.card : ℝ) = ((Missed ∩ Dh).card : ℝ) := by
            have h := card_sdiff_add_card_eq_card hS₀sub
            exact_mod_cast h
          have hS₀_rw : ∑ i ∈ S₀, wave22fKappa (t i) = (∑ i ∈ S₀, ω i) + (1 / 2 : ℝ) * (S₀.card : ℝ) := by
            have h1 : ∀ i ∈ S₀, wave22fKappa (t i) = ω i + 1 / 2 := fun i _ => by dsimp only [ω]; ring
            rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
          linarith
        have hRHS_split : ∑ i ∈ Missed, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) =
            (1 / 2 : ℝ) * ((Missed ∩ Dh).card : ℝ) + ∑ i ∈ Missed \ Dh, wave22fKappa (t i) := by
          rw [← sum_filter_add_sum_filter_not Missed (fun i => i ∈ Dh)]
          have h1 : (Missed.filter fun i => i ∈ Dh) = Missed ∩ Dh := by ext i; simp [mem_inter]
          have h2 : (Missed.filter fun i => i ∉ Dh) = Missed \ Dh := by ext i; simp [mem_sdiff]
          rw [h1, h2]
          congr 1
          · calc ∑ i ∈ Missed ∩ Dh, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i))
                = ∑ _i ∈ Missed ∩ Dh, (1 / 2 : ℝ) :=
                  sum_congr rfl fun i hi => by simp [(mem_inter.mp hi).2]
              _ = (1 / 2 : ℝ) * ((Missed ∩ Dh).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
          · exact sum_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2]
        linarith
      have hR_sum : (R.card : ℝ) + (1 / 4 : ℝ) * (∑ j ∈ univ \ R, t j) =
          ∑ i : V, if i ∈ R then (1 : ℝ) else t i / 4 := by
        rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ R)]
        have h1 : univ.filter (fun i => i ∈ R) = R := by ext i; simp
        have h2 : univ.filter (fun i => i ∉ R) = univ \ R := by ext i; simp
        rw [h1, h2, mul_sum]
        congr 1
        · calc (R.card : ℝ) = ∑ _i ∈ R, (1 : ℝ) := by simp
            _ = ∑ i ∈ R, if i ∈ R then (1 : ℝ) else t i / 4 :=
                sum_congr rfl fun i hi => by simp [hi]
        · apply sum_congr rfl; intro i hi
          have hni : i ∉ R := (mem_sdiff.mp hi).2
          simp only [hni, ↓reduceIte]; ring
      have hMissed_ite : ∑ i ∈ Missed, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) =
          ∑ i : V, if Disjoint (closedNbhd G i) R then
            (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) else 0 := by
        rw [← sum_filter]
      linarith
    -- Average `hptA` over `R` with weight `prodProb pA R`!
    have havgA : m ≤
        (∑ i : V, (pA i + (1 - pA i) * (t i / 4))) + (∑ i ∈ P, ω i) +
        ∑ i : V, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
          (∏ j ∈ closedNbhd G i, (1 - pA j)) := by
      have hsum_le : (∑ R : Finset V, prodProb pA R) * m ≤
          ∑ R : Finset V, prodProb pA R *
            ((∑ i : V, (if i ∈ R then (1 : ℝ) else t i / 4)) + (∑ i ∈ P, ω i) +
             (∑ i : V, if Disjoint (closedNbhd G i) R then
               (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) else 0)) := by
        rw [sum_mul]
        apply sum_le_sum; intro R _
        by_cases hdisj : Disjoint P R
        · exact mul_le_mul_of_nonneg_left (hptA R hdisj) (prodProb_nonneg hpA0 hpA1 R)
        · -- If `¬ Disjoint P R`, then some `u ∈ P ∩ R` has `pA u = 0`, so `prodProb pA R = 0`!
          rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨u, huP, huR⟩ := hdisj
          have hzero : prodProb pA R = 0 := by
            unfold prodProb
            have h0 : ∏ i ∈ R, pA i = 0 := prod_eq_zero huR (by simp [pA, huP])
            rw [h0, zero_mul]
          rw [hzero, zero_mul, zero_mul]
      rw [sum_prodProb_eq_one, one_mul] at hsum_le
      have hterm1 : ∑ R : Finset V, prodProb pA R * (∑ i : V, if i ∈ R then (1 : ℝ) else t i / 4) =
          ∑ i : V, (pA i + (1 - pA i) * (t i / 4)) := by
        simp_rw [mul_sum]; rw [sum_comm]
        apply sum_congr rfl; intro i _
        have hrew : ∀ R : Finset V,
            prodProb pA R * (if i ∈ R then (1 : ℝ) else t i / 4) =
            (if i ∈ R then prodProb pA R else 0) * (1 - t i / 4) + prodProb pA R * (t i / 4) := by
          intro R; split_ifs <;> ring
        rw [sum_congr rfl fun R _ => hrew R, sum_add_distrib, ← sum_mul, ← sum_mul,
          sum_prodProb_mem, sum_prodProb_eq_one]
        ring
      have hterm2 : ∑ R : Finset V, prodProb pA R * (∑ i ∈ P, ω i) = ∑ i ∈ P, ω i := by
        rw [← sum_mul, sum_prodProb_eq_one, one_mul]
      have hterm3 : ∑ R : Finset V, prodProb pA R *
            (∑ i : V, if Disjoint (closedNbhd G i) R then
              (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) else 0) =
          ∑ i : V, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)) := by
        simp_rw [mul_sum]; rw [sum_comm]
        apply sum_congr rfl; intro i _
        have hrew : ∀ R : Finset V,
            prodProb pA R * (if Disjoint (closedNbhd G i) R then
              (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) else 0) =
            (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
              (if Disjoint (closedNbhd G i) R then prodProb pA R else 0) := by
          intro R; split_ifs <;> ring
        rw [sum_congr rfl fun R _ => hrew R, ← mul_sum, sum_prodProb_disjoint]
      have hsplit : ∑ R : Finset V, prodProb pA R *
            ((∑ i : V, (if i ∈ R then (1 : ℝ) else t i / 4)) + (∑ i ∈ P, ω i) +
             (∑ i : V, if Disjoint (closedNbhd G i) R then
               (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) else 0)) =
          (∑ i : V, (pA i + (1 - pA i) * (t i / 4))) + (∑ i ∈ P, ω i) +
          ∑ i : V, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)) := by
        simp_rw [mul_add]
        rw [sum_add_distrib, sum_add_distrib, hterm1, hterm2, hterm3]
      linarith
    -- Evaluate `∏_{j ∈ N[i]} (1 - pA j)` on `P`, `Bdry`, `Ord` and split the sum over `V = P ⊔ Bdry ⊔ Ord`!
    have hprod_pA : ∀ i : V, ∏ j ∈ closedNbhd G i, (1 - pA j) =
        Real.exp (-(∑ j ∈ closedNbhd G i \ P, t j) / 3) := by
      intro i
      rw [← prod_filter_mul_prod_filter_not (closedNbhd G i) (fun j => j ∈ P)]
      have h1 : ∏ j ∈ (closedNbhd G i).filter (fun j => j ∈ P), (1 - pA j) = 1 :=
        prod_eq_one fun j hj => by simp [pA, (mem_filter.mp hj).2]
      have h2 : (closedNbhd G i).filter (fun j => j ∉ P) = closedNbhd G i \ P := by
        ext j; simp [mem_sdiff]
      rw [h1, one_mul, h2]
      have h3 : ∀ j ∈ closedNbhd G i \ P, 1 - pA j = Real.exp (-t j / 3) := fun j hj => by
        simp [pA, (mem_sdiff.mp hj).2]
      rw [prod_congr rfl h3, ← Real.exp_sum]
      congr 1
      rw [← sum_div, sum_neg_distrib, neg_div]
    have hpartV : ∀ g : V → ℝ, ∑ i : V, g i = (∑ i ∈ P, g i) + (∑ i ∈ Bdry, g i) + ∑ i ∈ Ord, g i := by
      intro g
      have h1 : ∑ i : V, g i = (∑ i ∈ P, g i) + ∑ i ∈ univ \ P, g i := by
        rw [add_comm, sum_sdiff (subset_univ P)]
      have h2 : ∑ i ∈ univ \ P, g i = (∑ i ∈ Bdry, g i) + ∑ i ∈ Ord, g i :=
        (sum_filter_add_sum_filter_not (univ \ P) (fun i => ∃ u ∈ P, G.Adj i u) g).symm
      rw [h1, h2, add_assoc]
    have hkap_nn : ∀ i : V, 0 ≤ (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) := fun i => by
      split_ifs
      · norm_num
      · exact le_min (ht_nn i) (le_max_left 0 _)
    -- Bound each of the three classes `P`, `Bdry`, `Ord`:
    have hclassP : ∀ i ∈ P,
        (pA i + (1 - pA i) * (t i / 4)) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)) + ω i ≤
        t i / 4 + (1 / 2) * Real.exp (-(4 * (1 - t i)) / 3) + ω i := by
      intro i hiP
      have hiD : i ∈ Dh := hPsub hiP
      have ht_lt1 : t i < 1 := (mem_filter.mp hiD).2.2
      simp only [hiD, ↓reduceIte]
      rw [hprod_pA i]
      have hpA_i : pA i = 0 := by simp [pA, hiP]
      rw [hpA_i]
      -- No neighbor of `i ∈ P` lies in `P` (since `P` is a packing!).
      have hsubN : G.neighborFinset i ⊆ closedNbhd G i \ P := by
        intro j hj
        have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset G i j).mp hj
        refine mem_sdiff.mpr ⟨mem_closedNbhd.mpr (Or.inr hadj), fun hjP => ?_⟩
        have hne : i ≠ j := hadj.ne
        exact disjoint_left.mp (hPpack i hiP j hjP hne)
          (self_mem_closedNbhd G i) (mem_closedNbhd.mpr (Or.inr hadj.symm))
      have hsum_ge : 4 * (1 - t i) ≤ ∑ j ∈ closedNbhd G i \ P, t j := by
        have ha := hprop_a i
        rw [max_eq_right (by linarith)] at ha
        exact ha.trans (sum_le_sum_of_subset_of_nonneg hsubN fun j _ _ => ht_nn j)
      have hexp := Real.exp_le_exp.mpr (show -(∑ j ∈ closedNbhd G i \ P, t j) / 3 ≤ -(4 * (1 - t i)) / 3 by linarith)
      linarith
    have hclassBdry : ∀ i ∈ Bdry,
        (pA i + (1 - pA i) * (t i / 4)) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)) ≤
        wave22fU (t i) + (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
          Real.exp (-(t i + max 0 (4 * (1 - t i) - 1)) / 3) := by
      intro i hiB
      have hi_notP : i ∉ P := (mem_sdiff.mp (mem_filter.mp hiB).1).2
      obtain ⟨u, huP, hiu⟩ := (mem_filter.mp hiB).2
      have hu_lt1 : t u < 1 := (mem_filter.mp (hPsub huP)).2.2
      have hu_uniq : ∀ v ∈ P, G.Adj i v → v = u := by
        intro v hvP hiv
        by_contra hne
        exact disjoint_left.mp (hPpack v hvP u huP hne)
          (mem_closedNbhd.mpr (Or.inr hiv.symm)) (mem_closedNbhd.mpr (Or.inr hiu.symm))
      have hsub_eq : insert i (G.neighborFinset i \ {u}) ⊆ closedNbhd G i \ P := by
        intro j hj
        rcases mem_insert.mp hj with hji | hjN
        · rw [hji]; exact mem_sdiff.mpr ⟨self_mem_closedNbhd G i, hi_notP⟩
        · obtain ⟨hjG, hjneu⟩ := mem_sdiff.mp hjN
          have hij : G.Adj i j := (SimpleGraph.mem_neighborFinset G i j).mp hjG
          refine mem_sdiff.mpr ⟨mem_closedNbhd.mpr (Or.inr hij), fun hjP => ?_⟩
          exact hjneu (mem_singleton.mpr (hu_uniq j hjP hij))
      have hi_not_N : i ∉ G.neighborFinset i \ {u} := fun hm =>
        (G.loopless.irrefl i) ((SimpleGraph.mem_neighborFinset G i i).mp (mem_sdiff.mp hm).1)
      have hu_in_N : u ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i u).mpr hiu
      have hsum_ge : t i + max (0 : ℝ) (4 * (1 - t i) - 1) ≤ ∑ j ∈ closedNbhd G i \ P, t j := by
        have h1 : t i + ∑ j ∈ G.neighborFinset i \ {u}, t j ≤ ∑ j ∈ closedNbhd G i \ P, t j := by
          rw [← sum_insert hi_not_N]
          exact sum_le_sum_of_subset_of_nonneg hsub_eq fun j _ _ => ht_nn j
        have h2 : ∑ j ∈ G.neighborFinset i \ {u}, t j = (∑ j ∈ G.neighborFinset i, t j) - t u := by
          have := sum_sdiff (singleton_subset_iff.mpr hu_in_N) (f := t)
          rw [sum_singleton] at this; linarith
        have h3 : 0 ≤ ∑ j ∈ G.neighborFinset i \ {u}, t j := sum_nonneg fun j _ => ht_nn j
        have h4 : 4 * (1 - t i) - 1 ≤ ∑ j ∈ G.neighborFinset i \ {u}, t j := by
          have ha := hprop_a i
          have hm : 1 - t i ≤ max (0 : ℝ) (1 - t i) := le_max_right _ _
          linarith
        have hmax : max (0 : ℝ) (4 * (1 - t i) - 1) ≤ ∑ j ∈ G.neighborFinset i \ {u}, t j :=
          max_le h3 h4
        linarith
      have hpA_u : pA i + (1 - pA i) * (t i / 4) = wave22fU (t i) := by
        simp only [pA, hi_notP, ↓reduceIte, wave22fU]; ring
      rw [hpA_u, hprod_pA i]
      have hexp := Real.exp_le_exp.mpr
        (show -(∑ j ∈ closedNbhd G i \ P, t j) / 3 ≤ -(t i + max 0 (4 * (1 - t i) - 1)) / 3 by linarith)
      have := mul_le_mul_of_nonneg_left hexp (hkap_nn i)
      linarith
    have hclassOrd : ∀ i ∈ Ord,
        (pA i + (1 - pA i) * (t i / 4)) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)) ≤
        wave22fU (t i) + (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
          Real.exp (-(t i + 4 * max 0 (1 - t i)) / 3) := by
      intro i hiO
      have hi_notP : i ∉ P := (mem_sdiff.mp (mem_filter.mp hiO).1).2
      have hi_noP : ¬ ∃ u ∈ P, G.Adj i u := (mem_filter.mp hiO).2
      have hdisjP : closedNbhd G i \ P = closedNbhd G i := by
        rw [Finset.sdiff_eq_self_iff_disjoint, disjoint_left]
        intro j hji hjP
        rcases mem_closedNbhd.mp hji with rfl | hadj
        · exact hi_notP hjP
        · exact hi_noP ⟨j, hjP, hadj⟩
      have hsplitN : closedNbhd G i = insert i (G.neighborFinset i) := by
        ext j; simp only [mem_closedNbhd, mem_insert, SimpleGraph.mem_neighborFinset]
      have hi_notN : i ∉ G.neighborFinset i := fun hm =>
        G.loopless.irrefl i ((SimpleGraph.mem_neighborFinset G i i).mp hm)
      have hsum_ge : t i + 4 * max (0 : ℝ) (1 - t i) ≤ ∑ j ∈ closedNbhd G i \ P, t j := by
        rw [hdisjP, hsplitN, sum_insert hi_notN]
        linarith [hprop_a i]
      have hpA_u : pA i + (1 - pA i) * (t i / 4) = wave22fU (t i) := by
        simp only [pA, hi_notP, ↓reduceIte, wave22fU]; ring
      rw [hpA_u, hprod_pA i]
      have hexp := Real.exp_le_exp.mpr
        (show -(∑ j ∈ closedNbhd G i \ P, t j) / 3 ≤ -(t i + 4 * max 0 (1 - t i)) / 3 by linarith)
      have := mul_le_mul_of_nonneg_left hexp (hkap_nn i)
      linarith
    have hsplit_avg : (∑ i : V, (pA i + (1 - pA i) * (t i / 4))) + (∑ i ∈ P, ω i) +
          ∑ i : V, (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)) =
        (∑ i ∈ P, ((pA i + (1 - pA i) * (t i / 4)) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)) + ω i)) +
        (∑ i ∈ Bdry, ((pA i + (1 - pA i) * (t i / 4)) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)))) +
        (∑ i ∈ Ord, ((pA i + (1 - pA i) * (t i / 4)) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            (∏ j ∈ closedNbhd G i, (1 - pA j)))) := by
      rw [hpartV (fun i => pA i + (1 - pA i) * (t i / 4)),
        hpartV (fun i => (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
          (∏ j ∈ closedNbhd G i, (1 - pA j)))]
      simp only [sum_add_distrib]
      ring
    linarith [havgA, sum_le_sum hclassP, sum_le_sum hclassBdry, sum_le_sum hclassOrd]
  -- Scheme B expectation bound:
  have hSchemeB : m ≤
      (∑ _i ∈ P, (1 : ℝ)) +
      (∑ i ∈ Bdry, wave22fU (t i)) +
      (∑ i ∈ Ord, (wave22fU (t i) + wave22fKappa (t i) *
        Real.exp (-(t i + 4 * max 0 (1 - t i)) / 3))) := by
    have hptB : ∀ R : Finset V,
        m ≤ (∑ i : V, (if i ∈ R then (1 : ℝ) else t i / 4)) +
          (∑ i : V, if Disjoint (closedNbhd G i) R then wave22fKappa (t i) else 0) := by
      intro R
      let Missed := univ.filter fun i : V => Disjoint (closedNbhd G i) R
      let Q := Missed.filter fun i => (4 / 5 : ℝ) ≤ t i
      let X := Missed.filter fun i => t i < 4 / 5
      let S := R ∪ Q
      let X' := univ \ closedNbhdSet G S
      have hX'disj : ∀ i ∈ X', Disjoint (closedNbhd G i) S := by
        intro i hiX'
        rw [disjoint_left]; intro j hji hjS
        exact (mem_sdiff.mp hiX').2 (mem_closedNbhdSet.mpr ⟨j, hjS, mem_closedNbhd_comm.mp hji⟩)
      have hX'subX : X' ⊆ X := by
        intro i hiX'
        have hnotS : i ∉ closedNbhdSet G S := (mem_sdiff.mp hiX').2
        have hiMissed : i ∈ Missed :=
          mem_filter.mpr ⟨mem_univ i, (hX'disj i hiX').mono_right subset_union_left⟩
        have hiNotQ : i ∉ Q := fun hm =>
          hnotS (mem_closedNbhdSet.mpr ⟨i, mem_union_right _ hm, self_mem_closedNbhd G i⟩)
        have hlt45 : t i < 4 / 5 := by
          by_contra hge; push Not at hge
          exact hiNotQ (mem_filter.mpr ⟨hiMissed, hge⟩)
        exact mem_filter.mpr ⟨hiMissed, hlt45⟩
      have hQdisjR : Disjoint Q R := by
        rw [disjoint_left]; intro i hiQ hiR
        exact disjoint_left.mp (mem_filter.mp (mem_filter.mp hiQ).1).2 (self_mem_closedNbhd G i) hiR
      obtain ⟨Z, hZcov, hZcard⟩ := exists_min_cover G X'
      have hdom : Covers G (S ∪ Z) univ := by
        intro i _
        by_cases hi : i ∈ closedNbhdSet G S
        · obtain ⟨u, hu, hiu⟩ := mem_closedNbhdSet.mp hi
          exact mem_closedNbhdSet.mpr ⟨u, mem_union_left _ hu, hiu⟩
        · obtain ⟨u, hu, hiu⟩ := mem_closedNbhdSet.mp (hZcov (mem_sdiff.mpr ⟨mem_univ i, hi⟩))
          exact mem_closedNbhdSet.mpr ⟨u, mem_union_right _ hu, hiu⟩
      have hm_le_nat : gamma G ≤ R.card + Q.card + gammaSet G X' := by
        calc gamma G ≤ (S ∪ Z).card := gammaSet_le_card hdom
          _ ≤ S.card + Z.card := card_union_le _ _
          _ ≤ R.card + Q.card + gammaSet G X' := by
                rw [hZcard]; exact Nat.add_le_add_right (card_union_le _ _) _
      have hm_le : m ≤ (R.card : ℝ) + (Q.card : ℝ) + (gammaSet G X' : ℝ) := by
        dsimp only [m]; exact_mod_cast hm_le_nat
      have hexch := hprop_b S X' hX'disj
      have hsub_uS : univ \ S ⊆ (univ \ R) \ Q := by
        intro j hj
        have hjS := (mem_sdiff.mp hj).2
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ j, fun h => hjS (mem_union_left _ h)⟩,
          fun h => hjS (mem_union_right _ h)⟩
      have hQsub_uR : Q ⊆ univ \ R := fun j hj =>
        mem_sdiff.mpr ⟨mem_univ j, disjoint_left.mp hQdisjR hj⟩
      have hsum_uS : ∑ j ∈ univ \ S, t j ≤ (∑ j ∈ univ \ R, t j) - ∑ j ∈ Q, t j := by
        have h1 : ∑ j ∈ univ \ S, t j ≤ ∑ j ∈ (univ \ R) \ Q, t j :=
          sum_le_sum_of_subset_of_nonneg hsub_uS fun j _ _ => ht_nn j
        have h2 : (∑ j ∈ (univ \ R) \ Q, t j) + ∑ j ∈ Q, t j = ∑ j ∈ univ \ R, t j :=
          sum_sdiff hQsub_uR
        linarith
      have hsum_X' : ∑ i ∈ X', t i ≤ ∑ i ∈ X, t i :=
        sum_le_sum_of_subset_of_nonneg hX'subX fun i _ _ => ht_nn i
      have hQX_le : (Q.card : ℝ) - (1 / 4 : ℝ) * (∑ j ∈ Q, t j) + (∑ i ∈ X, t i) ≤
          ∑ i ∈ Missed, wave22fKappa (t i) := by
        have hdisjQX : Disjoint Q X := by
          rw [disjoint_left]; intro i hiQ hiX
          linarith [(mem_filter.mp hiQ).2, (mem_filter.mp hiX).2]
        have hunionQX : Q ∪ X = Missed := by
          ext i; simp only [Q, X, mem_union, mem_filter]
          by_cases h45 : (4 / 5 : ℝ) ≤ t i
          · have hnot : ¬ t i < 4 / 5 := not_lt.mpr h45
            simp [h45, hnot]
          · have hlt : t i < 4 / 5 := lt_of_not_ge h45
            simp [h45, hlt]
        rw [← hunionQX, sum_union hdisjQX]
        have hQterm : (Q.card : ℝ) - (1 / 4 : ℝ) * (∑ j ∈ Q, t j) ≤ ∑ i ∈ Q, wave22fKappa (t i) := by
          have h1 : (Q.card : ℝ) - (1 / 4 : ℝ) * (∑ j ∈ Q, t j) = ∑ i ∈ Q, (1 - t i / 4) := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
            congr 1; apply sum_congr rfl; intro i _; ring
          rw [h1]
          apply sum_le_sum; intro i hiQ
          have h45 := (mem_filter.mp hiQ).2
          unfold wave22fKappa
          exact le_min (by linarith) (le_max_right 0 (1 - t i / 4))
        have hXterm : ∑ i ∈ X, t i ≤ ∑ i ∈ X, wave22fKappa (t i) := by
          apply sum_le_sum; intro i hiX
          have h45 := (mem_filter.mp hiX).2
          unfold wave22fKappa
          rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        linarith
      have hR_sum : (R.card : ℝ) + (1 / 4 : ℝ) * (∑ j ∈ univ \ R, t j) =
          ∑ i : V, if i ∈ R then (1 : ℝ) else t i / 4 := by
        rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ R)]
        have h1 : univ.filter (fun i => i ∈ R) = R := by ext i; simp
        have h2 : univ.filter (fun i => i ∉ R) = univ \ R := by ext i; simp
        rw [h1, h2, mul_sum]
        congr 1
        · calc (R.card : ℝ) = ∑ _i ∈ R, (1 : ℝ) := by simp
            _ = ∑ i ∈ R, if i ∈ R then (1 : ℝ) else t i / 4 :=
                sum_congr rfl fun i hi => by simp [hi]
        · apply sum_congr rfl; intro i hi
          have hni : i ∉ R := (mem_sdiff.mp hi).2
          simp only [hni, ↓reduceIte]; ring
      have hMissed_ite : ∑ i ∈ Missed, wave22fKappa (t i) =
          ∑ i : V, if Disjoint (closedNbhd G i) R then wave22fKappa (t i) else 0 := by
        rw [← sum_filter]
      linarith
    -- Average `hptB` over `R` with weight `prodProb pB R`!
    have havgB : m ≤
        (∑ i : V, (pB i + (1 - pB i) * (t i / 4))) +
        ∑ i : V, wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)) := by
      have hsum_le : (∑ R : Finset V, prodProb pB R) * m ≤
          ∑ R : Finset V, prodProb pB R *
            ((∑ i : V, (if i ∈ R then (1 : ℝ) else t i / 4)) +
             (∑ i : V, if Disjoint (closedNbhd G i) R then wave22fKappa (t i) else 0)) := by
        rw [sum_mul]
        exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hptB R) (prodProb_nonneg hpB0 hpB1 R)
      rw [sum_prodProb_eq_one, one_mul] at hsum_le
      have hterm1 : ∑ R : Finset V, prodProb pB R * (∑ i : V, if i ∈ R then (1 : ℝ) else t i / 4) =
          ∑ i : V, (pB i + (1 - pB i) * (t i / 4)) := by
        simp_rw [mul_sum]; rw [sum_comm]
        apply sum_congr rfl; intro i _
        have hrew : ∀ R : Finset V,
            prodProb pB R * (if i ∈ R then (1 : ℝ) else t i / 4) =
            (if i ∈ R then prodProb pB R else 0) * (1 - t i / 4) + prodProb pB R * (t i / 4) := by
          intro R; split_ifs <;> ring
        rw [sum_congr rfl fun R _ => hrew R, sum_add_distrib, ← sum_mul, ← sum_mul,
          sum_prodProb_mem, sum_prodProb_eq_one]
        ring
      have hterm2 : ∑ R : Finset V, prodProb pB R *
            (∑ i : V, if Disjoint (closedNbhd G i) R then wave22fKappa (t i) else 0) =
          ∑ i : V, wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)) := by
        simp_rw [mul_sum]; rw [sum_comm]
        apply sum_congr rfl; intro i _
        have hrew : ∀ R : Finset V,
            prodProb pB R * (if Disjoint (closedNbhd G i) R then wave22fKappa (t i) else 0) =
            wave22fKappa (t i) * (if Disjoint (closedNbhd G i) R then prodProb pB R else 0) := by
          intro R; split_ifs <;> ring
        rw [sum_congr rfl fun R _ => hrew R, ← mul_sum, sum_prodProb_disjoint]
      have hsplit : ∑ R : Finset V, prodProb pB R *
            ((∑ i : V, (if i ∈ R then (1 : ℝ) else t i / 4)) +
             (∑ i : V, if Disjoint (closedNbhd G i) R then wave22fKappa (t i) else 0)) =
          (∑ i : V, (pB i + (1 - pB i) * (t i / 4))) +
          ∑ i : V, wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)) := by
        simp_rw [mul_add]
        rw [sum_add_distrib, hterm1, hterm2]
      linarith
    have hpartV : ∀ g : V → ℝ, ∑ i : V, g i = (∑ i ∈ P, g i) + (∑ i ∈ Bdry, g i) + ∑ i ∈ Ord, g i := by
      intro g
      have h1 : ∑ i : V, g i = (∑ i ∈ P, g i) + ∑ i ∈ univ \ P, g i := by
        rw [add_comm, sum_sdiff (subset_univ P)]
      have h2 : ∑ i ∈ univ \ P, g i = (∑ i ∈ Bdry, g i) + ∑ i ∈ Ord, g i :=
        (sum_filter_add_sum_filter_not (univ \ P) (fun i => ∃ u ∈ P, G.Adj i u) g).symm
      rw [h1, h2, add_assoc]
    have hclassP : ∀ i ∈ P,
        (pB i + (1 - pB i) * (t i / 4)) + wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)) ≤ 1 := by
      intro i hiP
      have h0 : ∏ j ∈ closedNbhd G i, (1 - pB j) = 0 :=
        prod_eq_zero (self_mem_closedNbhd G i) (by simp [pB, hiP])
      simp [pB, hiP, h0]
    have hclassBdry : ∀ i ∈ Bdry,
        (pB i + (1 - pB i) * (t i / 4)) + wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)) ≤
        wave22fU (t i) := by
      intro i hiB
      have hi_notP : i ∉ P := (mem_sdiff.mp (mem_filter.mp hiB).1).2
      obtain ⟨u, huP, hiu⟩ := (mem_filter.mp hiB).2
      have h0 : ∏ j ∈ closedNbhd G i, (1 - pB j) = 0 :=
        prod_eq_zero (mem_closedNbhd.mpr (Or.inr hiu)) (by simp [pB, huP])
      have hpB_u : pB i + (1 - pB i) * (t i / 4) = wave22fU (t i) := by
        simp only [pB, hi_notP, ↓reduceIte, wave22fU]; ring
      rw [hpB_u, h0, mul_zero, add_zero]
    have hclassOrd : ∀ i ∈ Ord,
        (pB i + (1 - pB i) * (t i / 4)) + wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)) ≤
        wave22fU (t i) + wave22fKappa (t i) * Real.exp (-(t i + 4 * max 0 (1 - t i)) / 3) := by
      intro i hiO
      have hi_notP : i ∉ P := (mem_sdiff.mp (mem_filter.mp hiO).1).2
      have hi_noP : ¬ ∃ u ∈ P, G.Adj i u := (mem_filter.mp hiO).2
      have hprod : ∏ j ∈ closedNbhd G i, (1 - pB j) = Real.exp (-(∑ j ∈ closedNbhd G i, t j) / 3) := by
        have h3 : ∀ j ∈ closedNbhd G i, 1 - pB j = Real.exp (-t j / 3) := fun j hj => by
          have hj_notP : j ∉ P := fun hjP => by
            rcases mem_closedNbhd.mp hj with rfl | hadj
            · exact hi_notP hjP
            · exact hi_noP ⟨j, hjP, hadj⟩
          simp [pB, hj_notP]
        rw [prod_congr rfl h3, ← Real.exp_sum]
        congr 1
        rw [← sum_div, sum_neg_distrib, neg_div]
      have hsplitN : closedNbhd G i = insert i (G.neighborFinset i) := by
        ext j; simp only [mem_closedNbhd, mem_insert, SimpleGraph.mem_neighborFinset]
      have hi_notN : i ∉ G.neighborFinset i := fun hm =>
        G.loopless.irrefl i ((SimpleGraph.mem_neighborFinset G i i).mp hm)
      have hsum_ge : t i + 4 * max (0 : ℝ) (1 - t i) ≤ ∑ j ∈ closedNbhd G i, t j := by
        rw [hsplitN, sum_insert hi_notN]
        linarith [hprop_a i]
      have hpB_u : pB i + (1 - pB i) * (t i / 4) = wave22fU (t i) := by
        simp only [pB, hi_notP, ↓reduceIte, wave22fU]; ring
      rw [hpB_u, hprod]
      have hexp := Real.exp_le_exp.mpr
        (show -(∑ j ∈ closedNbhd G i, t j) / 3 ≤ -(t i + 4 * max 0 (1 - t i)) / 3 by linarith)
      have hkap_nn : 0 ≤ wave22fKappa (t i) := le_min (ht_nn i) (le_max_left 0 _)
      have := mul_le_mul_of_nonneg_left hexp hkap_nn
      linarith
    have hsplit_avg : (∑ i : V, (pB i + (1 - pB i) * (t i / 4))) +
          ∑ i : V, wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)) =
        (∑ i ∈ P, ((pB i + (1 - pB i) * (t i / 4)) +
          wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)))) +
        (∑ i ∈ Bdry, ((pB i + (1 - pB i) * (t i / 4)) +
          wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)))) +
        (∑ i ∈ Ord, ((pB i + (1 - pB i) * (t i / 4)) +
          wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)))) := by
      rw [hpartV (fun i => pB i + (1 - pB i) * (t i / 4)),
        hpartV (fun i => wave22fKappa (t i) * (∏ j ∈ closedNbhd G i, (1 - pB j)))]
      simp only [sum_add_distrib]
      ring
    linarith [havgB, sum_le_sum hclassP, sum_le_sum hclassBdry, sum_le_sum hclassOrd]
  -- Combine `(2/5) * Scheme A + (3/5) * Scheme B` and apply the 3 row-cost claims!
  have hmix : m ≤
      (∑ i ∈ P, (t i + (4 / 5) * (1 - t i))) +
      (∑ i ∈ Bdry, (4 / 5) * t i) +
      (∑ i ∈ Ord, t i) := by
    have hP_comb : (2 / 5 : ℝ) * (∑ i ∈ P, (t i / 4 + (1 / 2) * Real.exp (-(4 * (1 - t i)) / 3) + ω i)) +
        (3 / 5 : ℝ) * (∑ _i ∈ P, (1 : ℝ)) ≤ ∑ i ∈ P, (t i + (4 / 5) * (1 - t i)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro i hiP
      have hD := (mem_filter.mp (hPsub hiP)).2
      have h := wave22f_packing_row_ineq hD.1 (le_of_lt hD.2)
      dsimp only [ω]; linarith
    have hB_comb : (2 / 5 : ℝ) * (∑ i ∈ Bdry, (wave22fU (t i) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            Real.exp (-(t i + max 0 (4 * (1 - t i) - 1)) / 3))) +
        (3 / 5 : ℝ) * (∑ i ∈ Bdry, wave22fU (t i)) ≤ ∑ i ∈ Bdry, (4 / 5) * t i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro i _
      have h := wave22f_boundary_row_ineq (ht_nn i)
      have hiff : i ∈ Dh ↔ (1 / 2 : ℝ) ≤ t i ∧ t i < 1 := by simp [Dh]
      simp only [hiff]
      linarith
    have hO_comb : (2 / 5 : ℝ) * (∑ i ∈ Ord, (wave22fU (t i) +
          (if i ∈ Dh then (1 / 2 : ℝ) else wave22fKappa (t i)) *
            Real.exp (-(t i + 4 * max 0 (1 - t i)) / 3))) +
        (3 / 5 : ℝ) * (∑ i ∈ Ord, (wave22fU (t i) + wave22fKappa (t i) *
            Real.exp (-(t i + 4 * max 0 (1 - t i)) / 3))) ≤ ∑ i ∈ Ord, t i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro i _
      have h := wave22f_ordinary_row_ineq (ht_nn i)
      have hiff : i ∈ Dh ↔ (1 / 2 : ℝ) ≤ t i ∧ t i < 1 := by simp [Dh]
      simp only [hiff]
      by_cases hcond : (1 / 2 : ℝ) ≤ t i ∧ t i < 1
      · simp only [hcond, and_self, ↓reduceIte] at h ⊢
        linarith
      · simp only [hcond, ↓reduceIte] at h ⊢
        linarith
    linarith
  -- Transfer `(1/5) t_j` from every boundary row `j ∈ Bdry` to its unique neighbor `u ∈ P`!
  have htransfer : ∑ u ∈ P, (4 / 5 : ℝ) * (1 - t u) ≤ ∑ j ∈ Bdry, (1 / 5 : ℝ) * t j := by
    have hdisjN : (P : Set V).PairwiseDisjoint (fun u => G.neighborFinset u) := by
      intro u hu v hv hne
      dsimp only [Function.onFun]
      rw [disjoint_left]; intro j hju hjv
      exact disjoint_left.mp (hPpack u hu v hv hne)
        (mem_closedNbhd.mpr (Or.inr ((SimpleGraph.mem_neighborFinset G u j).mp hju)))
        (mem_closedNbhd.mpr (Or.inr ((SimpleGraph.mem_neighborFinset G v j).mp hjv)))
    have hbiU_eq : P.biUnion (fun u => G.neighborFinset u) = Bdry := by
      ext j
      simp only [mem_biUnion, SimpleGraph.mem_neighborFinset, Bdry, mem_filter, mem_sdiff,
        mem_univ, true_and]
      constructor
      · rintro ⟨u, huP, huj⟩
        refine ⟨fun hjP => ?_, ⟨u, huP, huj.symm⟩⟩
        exact disjoint_left.mp (hPpack u huP j hjP huj.ne)
          (self_mem_closedNbhd G u) (mem_closedNbhd.mpr (Or.inr huj.symm))
      · rintro ⟨_, u, huP, hju⟩
        exact ⟨u, huP, hju.symm⟩
    rw [← hbiU_eq, sum_biUnion hdisjN]
    apply sum_le_sum; intro u huP
    have hD := (mem_filter.mp (hPsub huP)).2
    have ha := hprop_a u
    rw [max_eq_right (by linarith)] at ha
    rw [← mul_sum]
    linarith
  -- Sum over all three classes: `m ≤ ∑ i : V, t i = W / n`!
  have hm_le_sumt : m ≤ ∑ i : V, t i := by
    have hpartV : ∑ i : V, t i = (∑ i ∈ P, t i) + (∑ i ∈ Bdry, t i) + ∑ i ∈ Ord, t i := by
      have h1 : ∑ i : V, t i = (∑ i ∈ P, t i) + ∑ i ∈ univ \ P, t i := by
        rw [add_comm, sum_sdiff (subset_univ P)]
      have h2 : ∑ i ∈ univ \ P, t i = (∑ i ∈ Bdry, t i) + ∑ i ∈ Ord, t i :=
        (sum_filter_add_sum_filter_not (univ \ P) (fun i => ∃ u ∈ P, G.Adj i u) t).symm
      rw [h1, h2, add_assoc]
    have hB_split : (∑ i ∈ Bdry, (4 / 5 : ℝ) * t i) + (∑ i ∈ Bdry, (1 / 5 : ℝ) * t i) =
        ∑ i ∈ Bdry, t i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hP_split : ∑ i ∈ P, (t i + (4 / 5 : ℝ) * (1 - t i)) =
        (∑ i ∈ P, t i) + ∑ i ∈ P, (4 / 5 : ℝ) * (1 - t i) := sum_add_distrib
    linarith
  have hsum_t : n * (∑ i : V, t i) = (gammaRainbow (G □ H) 4 : ℝ) := by
    rw [mul_sum]
    have h1 : ∀ i : V, n * t i = (wt i : ℝ) := fun i => mul_div_cancel₀ _ (ne_of_gt hn_pos)
    rw [sum_congr rfl fun i _ => h1 i]
    have hnat : ∑ i : V, wt i = gammaRainbow (G □ H) 4 := by
      rw [← hfsum, Fintype.sum_prod_type]
    exact_mod_cast hnat
  have hfinal_R : (gamma G : ℝ) * (gamma H : ℝ) ≤ (gammaRainbow (G □ H) 4 : ℝ) := by
    have : n * m ≤ n * ∑ i : V, t i := mul_le_mul_of_nonneg_left hm_le_sumt (le_of_lt hn_pos)
    linarith
  exact_mod_cast hfinal_R

omit [DecidableEq V] in
/-- Monotonicity of `γ_{rk}` in `k`: for `k₁ ≤ k₂`, `γ_{rk₁}(G) ≤ γ_{rk₂}(G)`. -/
theorem gammaRainbow_mono (G : SimpleGraph V) [DecidableRel G.Adj] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    gammaRainbow G k₁ ≤ gammaRainbow G k₂ := by
  classical
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · have hdom0 : IsRainbowDom G 0 (fun _ => ∅) := fun _ _ c => Fin.elim0 c
    have h0 : gammaRainbow G 0 = 0 :=
      Nat.eq_zero_of_le_zero ((gammaRainbow_le_sum hdom0).trans (by simp))
    omega
  · obtain ⟨f, hf, hfsum⟩ := exists_min_rainbowDom G k₂
    let clamp : Fin k₂ → Fin k₁ := fun c =>
      if h : c.val < k₁ then ⟨c.val, h⟩ else ⟨0, hk₁⟩
    let f' : V → Finset (Fin k₁) := fun v => (f v).image clamp
    have hf'_card : ∀ v : V, (f' v).card ≤ (f v).card := fun v => Finset.card_image_le
    have hf'_dom : IsRainbowDom G k₁ f' := by
      intro v hv0 c
      have hfv : f v = ∅ := Finset.image_eq_empty.mp hv0
      obtain ⟨u, hadj, hcu⟩ := hf v hfv (Fin.castLE hle c)
      refine ⟨u, hadj, mem_image.mpr ⟨Fin.castLE hle c, hcu, ?_⟩⟩
      simp only [clamp, Fin.val_castLE, c.isLt, ↓reduceDIte, Fin.eta]
    exact (gammaRainbow_le_sum hf'_dom).trans ((sum_le_sum fun v _ => hf'_card v).trans_eq hfsum)

/-- **Wave 22F Theorem A (All `k ≥ 4`):** For EVERY finite `SimpleGraph G`, `SimpleGraph H`
and EVERY integer `k ≥ 4`, `γ(G) * γ(H) ≤ γ_{rk}(G □ H)`. -/
theorem rainbow_vizing_ge_one_of_four_le (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] {k : ℕ} (hk : 4 ≤ k) :
    gamma G * gamma H ≤ gammaRainbow (G □ H) k :=
  (rainbow4_vizing_ge_one G H).trans (gammaRainbow_mono (G □ H) hk)

/-- For any finite simple graphs `X` and `K`, `γ_{r,|V(K)|}(X) ≤ γ(X □ K)`:
projecting a minimum dominating set `S` of `X □ K` onto `V(X)` gives a `|V(K)|`-rainbow
dominating function of equal total weight! -/
theorem gammaRainbow_le_gamma_box {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (X : SimpleGraph α) (K : SimpleGraph β)
    [DecidableRel X.Adj] [DecidableRel K.Adj] [DecidableRel (X □ K).Adj] :
    gammaRainbow X (Fintype.card β) ≤ gamma (X □ K) := by
  classical
  let e : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  obtain ⟨S, hSdom, hScard⟩ := exists_min_cover (X □ K) univ
  let f : α → Finset (Fin (Fintype.card β)) := fun x =>
    univ.filter fun c => (x, e.symm c) ∈ S
  have hfdom : IsRainbowDom X (Fintype.card β) f := by
    intro x hfx c
    have hnone : ∀ b : β, (x, b) ∉ S := by
      intro b hb
      have hmem : e b ∈ f x := by
        simp only [f, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
        exact hb
      rw [hfx] at hmem
      exact notMem_empty _ hmem
    obtain ⟨⟨x', b'⟩, hmemS, hcov⟩ := mem_closedNbhdSet.mp (hSdom (mem_univ (x, e.symm c)))
    rcases mem_closedNbhd.mp hcov with heq | hadj
    · exfalso
      have hx' : x = x' := congrArg Prod.fst heq
      rw [← hx'] at hmemS
      exact hnone b' hmemS
    · rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hX, hb⟩ | ⟨_, hx⟩
      · dsimp at hX hb
        refine ⟨x', hX.symm, mem_filter.mpr ⟨mem_univ c, ?_⟩⟩
        rw [← hb]; exact hmemS
      · exfalso
        dsimp at hx
        rw [hx] at hmemS
        exact hnone b' hmemS
  have hfsum : ∑ x : α, (f x).card = S.card := by
    have hprod : ∑ x : α, ∑ b : β, (if (x, b) ∈ S then (1 : ℕ) else 0) =
        ∑ p : α × β, if p ∈ S then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type (fun p : α × β => if p ∈ S then (1 : ℕ) else 0)).symm
    calc ∑ x : α, (f x).card
        = ∑ x : α, ∑ c : Fin (Fintype.card β), if (x, e.symm c) ∈ S then 1 else 0 := by
            apply sum_congr rfl; intro x _; rw [card_filter]
      _ = ∑ x : α, ∑ b : β, if (x, b) ∈ S then 1 else 0 := by
            apply sum_congr rfl; intro x _
            exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = ∑ p : α × β, if p ∈ S then 1 else 0 := hprod
      _ = S.card := by rw [← card_filter, filter_mem_eq_inter, univ_inter]
  calc gammaRainbow X (Fintype.card β)
      ≤ ∑ x : α, (f x).card := gammaRainbow_le_sum hfdom
    _ = S.card := hfsum
    _ = gamma (X □ K) := hScard

/-- **Wave 22F 3-Factor Vizing Corollary:** For ALL finite simple graphs `G, H, K` with
`|V(K)| ≥ 4`, `γ(G) * γ(H) ≤ γ((G □ H) □ K)`. -/
theorem gamma_box_box_ge_of_four_le {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph U)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    [DecidableRel (G □ H).Adj] [DecidableRel ((G □ H) □ K).Adj]
    (hK : 4 ≤ Fintype.card U) :
    gamma G * gamma H ≤ gamma ((G □ H) □ K) :=
  (rainbow_vizing_ge_one_of_four_le G H hK).trans (gammaRainbow_le_gamma_box (G □ H) K)

end Wave22FRainbowK4

/-! ## 6. Wave 26C Theorem H1: 8-Line By-Hand Universal Vizing Bound (`0.58574 > 7/12 > Steiner 0.5643`) -/

section TheoremH1

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The 2-packing number `ρ₁(G)`: maximum cardinality of a packing `P ⊆ V(G)`
(pairwise disjoint closed neighborhoods). -/
noncomputable def rho1 (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup {m : ℕ | ∃ P : Finset V, IsPacking G P ∧ P.card = m}

lemma rho1_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove {m : ℕ | ∃ P : Finset V, IsPacking G P ∧ P.card = m} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨P, _, rfl⟩
  exact P.card_le_univ

lemma card_le_rho1 {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V} (hP : IsPacking G P) :
    P.card ≤ rho1 G :=
  le_csSup (rho1_bddAbove G) ⟨P, hP, rfl⟩

lemma exists_max_packing (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Finset V, IsPacking G P ∧ P.card = rho1 G := by
  have hne : {m : ℕ | ∃ P : Finset V, IsPacking G P ∧ P.card = m}.Nonempty :=
    ⟨0, ∅, fun _ h => by simp at h, rfl⟩
  exact Nat.sSup_mem hne (rho1_bddAbove G)

/-- `ρ₁(G) ≤ γ(G)` for every finite simple graph `G`. -/
theorem rho1_le_gamma (G : SimpleGraph V) [DecidableRel G.Adj] : rho1 G ≤ gamma G := by
  classical
  obtain ⟨P, hPpack, hPcard⟩ := exists_max_packing G
  obtain ⟨S, hSdom, hScard⟩ := exists_min_cover G univ
  unfold gamma
  rw [← hPcard, ← hScard]
  have hex : ∀ p ∈ P, ∃ s ∈ S, s ∈ closedNbhd G p := fun p _ => by
    obtain ⟨s, hsS, hps⟩ := mem_closedNbhdSet.mp (hSdom (mem_univ p))
    exact ⟨s, hsS, mem_closedNbhd_comm.mp hps⟩
  let pick : V → V := fun p => if h : p ∈ P then (hex p h).choose else p
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro p hp
    have hp' : p ∈ P := hp
    simp only [pick, hp', ↓reduceDIte]
    exact (hex p hp').choose_spec.1
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ P := hp₁
    have hp₂' : p₂ ∈ P := hp₂
    by_contra hne
    have hs1 : pick p₁ ∈ closedNbhd G p₁ := by
      simp only [pick, hp₁', ↓reduceDIte]; exact (hex p₁ hp₁').choose_spec.2
    have hs2 : pick p₂ ∈ closedNbhd G p₂ := by
      simp only [pick, hp₂', ↓reduceDIte]; exact (hex p₂ hp₂').choose_spec.2
    rw [heq] at hs1
    exact disjoint_left.mp (hPpack p₁ hp₁' p₂ hp₂' hne) hs1 hs2

/-- `ρ₂(G) ≤ 2 * γ(G)` for every finite simple graph `G`. -/
theorem rho2_le_two_mul_gamma (G : SimpleGraph V) [DecidableRel G.Adj] :
    rho2 G ≤ 2 * gamma G := by
  classical
  obtain ⟨w, hw, hwsum⟩ := twoMax G univ
  obtain ⟨S, hSdom, hScard⟩ := exists_min_cover G univ
  unfold rho2 gamma
  rw [← hwsum, ← hScard]
  have h1 : ∀ v : V, w v ≤ ∑ s ∈ S, if v ∈ closedNbhd G s then w v else 0 := fun v => by
    obtain ⟨s, hsS, hvs⟩ := mem_closedNbhdSet.mp (hSdom (mem_univ v))
    have hle := single_le_sum (f := fun s => if v ∈ closedNbhd G s then w v else 0)
      (fun _ _ => Nat.zero_le _) hsS
    simpa [hvs] using hle
  calc ∑ v : V, w v
      ≤ ∑ v : V, ∑ s ∈ S, if v ∈ closedNbhd G s then w v else 0 := sum_le_sum fun v _ => h1 v
    _ = ∑ s ∈ S, ∑ v : V, if v ∈ closedNbhd G s then w v else 0 := sum_comm
    _ = ∑ s ∈ S, ∑ v ∈ closedNbhd G s, w v := by
          apply sum_congr rfl; intro s _
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ ≤ ∑ _s ∈ S, 2 := sum_le_sum fun s _ => hw.1 s
    _ = 2 * S.card := by simp [mul_comm]

/-- **2-Line Roman-Packing Bound (`τ_2(G) ≥ 2 γ(G) - ρ₁(G)`):**
Choosing `S₀` minimizing `2|S₀| + |V \ N[S₀]| = τ_2(G)` with `|S₀|` maximum forces `V \ N[S₀]`
to be a 2-packing! -/
theorem two_mul_gamma_le_tau2_add_rho1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * gamma G ≤ tauK G 2 + rho1 G := by
  classical
  let optSets : Finset (Finset V) :=
    univ.powerset.filter fun S => 2 * S.card + (univ \ closedNbhdSet G S).card = tauK G 2
  obtain ⟨S₀_init, hS₀_init⟩ := exists_min_tauK G 2
  have hopt_ne : optSets.Nonempty :=
    ⟨S₀_init, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hS₀_init⟩⟩
  obtain ⟨S₀, hS₀mem, hS₀max⟩ := Finset.exists_max_image optSets Finset.card hopt_ne
  have hS₀eq : 2 * S₀.card + (univ \ closedNbhdSet G S₀).card = tauK G 2 :=
    (mem_filter.mp hS₀mem).2
  let U₀ : Finset V := univ \ closedNbhdSet G S₀
  change 2 * S₀.card + U₀.card = tauK G 2 at hS₀eq
  have hU₀pack : IsPacking G U₀ := by
    intro u hu v hv huv
    by_contra hnotdisj
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨z, hzu, hzv⟩ := hnotdisj
    have hz_notS₀ : z ∉ S₀ := fun hzS =>
      (mem_sdiff.mp hu).2 (mem_closedNbhdSet.mpr ⟨z, hzS, mem_closedNbhd_comm.mp hzu⟩)
    let S₁ := insert z S₀
    let U₁ := univ \ closedNbhdSet G S₁
    have hS₁card : S₁.card = S₀.card + 1 := card_insert_of_notMem hz_notS₀
    have hU₁sub : U₁ ⊆ (U₀.erase u).erase v := by
      intro x hx
      obtain ⟨_, hxnot⟩ := mem_sdiff.mp hx
      have hxU₀ : x ∈ U₀ := mem_sdiff.mpr ⟨mem_univ x, fun hm => hxnot (by
        obtain ⟨s, hsS, hxs⟩ := mem_closedNbhdSet.mp hm
        exact mem_closedNbhdSet.mpr ⟨s, mem_insert_of_mem hsS, hxs⟩)⟩
      have hxu : x ≠ u := fun h => by
        subst h
        exact hxnot (mem_closedNbhdSet.mpr ⟨z, mem_insert_self z S₀, mem_closedNbhd_comm.mp hzu⟩)
      have hxv : x ≠ v := fun h => by
        subst h
        exact hxnot (mem_closedNbhdSet.mpr ⟨z, mem_insert_self z S₀, mem_closedNbhd_comm.mp hzv⟩)
      exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxU₀⟩⟩
    have hv_er : v ∈ U₀.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    have hU₀card : ((U₀.erase u).erase v).card + 2 = U₀.card := by
      have h1 := card_erase_add_one hu
      have h2 := card_erase_add_one hv_er
      omega
    have hU₁le : U₁.card + 2 ≤ U₀.card := by
      have := card_le_card hU₁sub
      omega
    have htau_le : tauK G 2 ≤ 2 * S₁.card + U₁.card := tauK_le 2 S₁
    have hS₁eq : 2 * S₁.card + U₁.card = tauK G 2 := by omega
    have hS₁mem : S₁ ∈ optSets := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hS₁eq⟩
    have hle_max := hS₀max S₁ hS₁mem
    omega
  have hU₀_le_rho1 : U₀.card ≤ rho1 G := card_le_rho1 hU₀pack
  have hcov : Covers G (S₀ ∪ U₀) univ := by
    intro v _
    by_cases hv : v ∈ closedNbhdSet G S₀
    · obtain ⟨s, hs, hvs⟩ := mem_closedNbhdSet.mp hv
      exact mem_closedNbhdSet.mpr ⟨s, mem_union_left _ hs, hvs⟩
    · exact mem_closedNbhdSet.mpr ⟨v, mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, hv⟩),
        self_mem_closedNbhd G v⟩
  have hγ_le : gamma G ≤ S₀.card + U₀.card :=
    (gammaSet_le_card hcov).trans (card_union_le S₀ U₀)
  omega

/-- **2-Line `τ_3`-Capacity-2-Packing Bound (`τ_3(G) ≥ 3 γ(G) - ρ₂(G)`):**
Immediate from Steiner's `Vizing.three_mul_gammaSet_le`. -/
theorem three_mul_gamma_le_tau3_add_rho2 (G : SimpleGraph V) [DecidableRel G.Adj] :
    3 * gamma G ≤ tauK G 3 + rho2 G := by
  classical
  obtain ⟨C, hCeq⟩ := exists_min_tauK G 3
  let U : Finset V := univ \ closedNbhdSet G C
  obtain ⟨Z, hZcov, hZcard⟩ := exists_min_cover G U
  have hcov : Covers G (C ∪ Z) univ := by
    intro v _
    by_cases hv : v ∈ closedNbhdSet G C
    · obtain ⟨c, hc, hvc⟩ := mem_closedNbhdSet.mp hv
      exact mem_closedNbhdSet.mpr ⟨c, mem_union_left _ hc, hvc⟩
    · obtain ⟨z, hz, hvz⟩ := mem_closedNbhdSet.mp (hZcov (mem_sdiff.mpr ⟨mem_univ v, hv⟩))
      exact mem_closedNbhdSet.mpr ⟨z, mem_union_right _ hz, hvz⟩
  have hγ_le : gamma G ≤ C.card + gammaSet G U := by
    calc gamma G ≤ (C ∪ Z).card := gammaSet_le_card hcov
      _ ≤ C.card + Z.card := card_union_le C Z
      _ = C.card + gammaSet G U := by rw [hZcard]
  have hSteiner : 3 * gammaSet G U ≤ U.card + rho2 G :=
    (three_mul_gammaSet_le G U).trans (Nat.add_le_add_left (rho2Set_mono G (subset_univ U)) _)
  change 3 * C.card + U.card = tauK G 3 at hCeq
  omega

/-- **Self-Contained Hou–Lu (2009) + Capacity-2 Packing Bound over Mathlib `SimpleGraph`:**
For ALL finite simple graphs `G, H`,
`2 * ρ₁(G) * γ(H) + (γ(G) - ρ₁(G)) * ρ₂(H) ≤ 2 * γ(G □ H)`. -/
theorem hou_lu_rho2_bound (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    2 * rho1 G * gamma H + (gamma G - rho1 G) * rho2 H ≤ 2 * gamma (G □ H) := by
  classical
  obtain ⟨P, hPpack, hPcard⟩ := exists_max_packing G
  obtain ⟨D, hDdom, hDcard⟩ := exists_min_cover (G □ H) univ
  let Dcol : W → Finset V := fun h => univ.filter fun x => (x, h) ∈ D
  let Ap : V → Finset W := fun p => univ.filter fun h => (p, h) ∈ D
  -- For each `p ∈ P`, choose a maximal independent subset `Ip p ⊆ univ \ closedNbhdSet H (Ap p)`.
  have hexIp : ∀ p : V, ∃ I : Finset W,
      I ⊆ univ \ closedNbhdSet H (Ap p) ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) ∧
      (∀ h ∈ univ \ closedNbhdSet H (Ap p), h ∈ I ∨ ∃ u ∈ I, H.Adj h u) := by
    intro p
    let Rem := univ \ closedNbhdSet H (Ap p)
    let indep := Rem.powerset.filter fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v
    have hne : indep.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Rem, by simp⟩⟩
    obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image indep Finset.card hne
    have hIsub : I ⊆ Rem := mem_powerset.mp (mem_filter.mp hImem).1
    have hIind : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v := (mem_filter.mp hImem).2
    refine ⟨I, hIsub, hIind, fun h hh => ?_⟩
    by_cases hhI : h ∈ I
    · exact Or.inl hhI
    · right
      by_contra hno
      push Not at hno
      have hsub' : insert h I ⊆ Rem := insert_subset hh hIsub
      have hind' : ∀ u ∈ insert h I, ∀ v ∈ insert h I, ¬ H.Adj u v := by
        intro u hu v hv
        rcases mem_insert.mp hu with huh | huI <;> rcases mem_insert.mp hv with hvh | hvI
        · rw [huh, hvh]; exact H.loopless.irrefl h
        · rw [huh]; exact hno v hvI
        · rw [hvh]; exact fun hadj => hno u huI hadj.symm
        · exact hIind u huI v hvI
      have hmem' : insert h I ∈ indep := mem_filter.mpr ⟨mem_powerset.mpr hsub', hind'⟩
      have hle := hImax (insert h I) hmem'
      rw [card_insert_of_notMem hhI] at hle
      omega
  let Ip : V → Finset W := fun p => (hexIp p).choose
  have hIp_spec : ∀ p : V,
      Ip p ⊆ univ \ closedNbhdSet H (Ap p) ∧
      (∀ u ∈ Ip p, ∀ v ∈ Ip p, ¬ H.Adj u v) ∧
      (∀ h ∈ univ \ closedNbhdSet H (Ap p), h ∈ Ip p ∨ ∃ u ∈ Ip p, H.Adj h u) :=
    fun p => (hexIp p).choose_spec
  let Tp : V → Finset W := fun p => Ap p ∪ Ip p
  -- Step 1: `Tp p` dominates `H` (`gamma H ≤ (Tp p).card`), and every `h ∈ Tp p` meets `Dcol h ∩ N[p]`.
  have hTp_ge : ∀ p : V, gamma H ≤ (Tp p).card := fun p => by
    apply gammaSet_le_card
    intro h _
    by_cases hh : h ∈ closedNbhdSet H (Ap p)
    · obtain ⟨u, hu, hhu⟩ := mem_closedNbhdSet.mp hh
      exact mem_closedNbhdSet.mpr ⟨u, mem_union_left _ hu, hhu⟩
    · rcases (hIp_spec p).2.2 h (mem_sdiff.mpr ⟨mem_univ h, hh⟩) with hhI | ⟨u, huI, hhu⟩
      · exact mem_closedNbhdSet.mpr ⟨h, mem_union_right _ hhI, self_mem_closedNbhd H h⟩
      · exact mem_closedNbhdSet.mpr ⟨u, mem_union_right _ huI, mem_closedNbhd.mpr (Or.inr hhu.symm)⟩
  have hTp_meets : ∀ (p : V) (h : W), h ∈ Tp p → 1 ≤ (Dcol h ∩ closedNbhd G p).card := by
    intro p h hhT
    rcases mem_union.mp hhT with hhA | hhI
    · exact Finset.card_pos.mpr ⟨p, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hhA).2⟩,
        self_mem_closedNbhd G p⟩⟩
    · have hnotA : h ∉ closedNbhdSet H (Ap p) := (mem_sdiff.mp ((hIp_spec p).1 hhI)).2
      obtain ⟨⟨x, h'⟩, hxD, hcov⟩ := mem_closedNbhdSet.mp (hDdom (mem_univ (p, h)))
      rcases mem_closedNbhd.mp hcov with heq | hadj
      · exfalso
        have hp : p = x := congrArg Prod.fst heq
        have hh' : h = h' := congrArg Prod.snd heq
        rw [← hp, ← hh'] at hxD
        exact hnotA (mem_closedNbhdSet.mpr ⟨h, mem_filter.mpr ⟨mem_univ h, hxD⟩, self_mem_closedNbhd H h⟩)
      · rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hG, hheq⟩ | ⟨hH, hpeq⟩
        · dsimp at hG hheq
          rw [hheq] at hxD
          exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hxD⟩,
            mem_closedNbhd.mpr (Or.inr hG.symm)⟩⟩
        · exfalso
          dsimp at hH hpeq
          rw [hpeq] at hxD
          exact hnotA (mem_closedNbhdSet.mpr ⟨h', mem_filter.mpr ⟨mem_univ h', hxD⟩,
            mem_closedNbhd.mpr (Or.inr hH)⟩)
  -- Step 2: Decompose `Dcol h` across `V \ N[P]` and the pairwise disjoint balls `N[p]` (`p ∈ P`).
  let gOut : W → ℕ := fun h => (Dcol h \ closedNbhdSet G P).card
  let gIn : V → W → ℕ := fun p h => (Dcol h ∩ closedNbhd G p).card - if h ∈ Tp p then 1 else 0
  let g : W → ℕ := fun h => gOut h + ∑ p ∈ P, gIn p h
  have hDcol_split : ∀ h : W, (Dcol h).card =
      gOut h + ∑ p ∈ P, (Dcol h ∩ closedNbhd G p).card := fun h => by
    have hdisj : (P : Set V).PairwiseDisjoint (fun p => Dcol h ∩ closedNbhd G p) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      exact (hPpack p₁ hp₁ p₂ hp₂ hne).mono inter_subset_right inter_subset_right
    have hbiU : P.biUnion (fun p => Dcol h ∩ closedNbhd G p) = Dcol h ∩ closedNbhdSet G P := by
      ext x
      simp only [mem_biUnion, mem_inter, mem_closedNbhdSet]
      tauto
    have h1 := card_sdiff_add_card_inter (Dcol h) (closedNbhdSet G P)
    rw [← hbiU, card_biUnion hdisj] at h1
    exact h1.symm
  have hsum_g : (∑ h : W, g h) + P.card * gamma H ≤ D.card := by
    have hrow_eq : ∀ h : W, g h + (∑ p ∈ P, if h ∈ Tp p then 1 else 0) = (Dcol h).card := fun h => by
      have hsub : ∀ p ∈ P, (if h ∈ Tp p then 1 else 0) ≤ (Dcol h ∩ closedNbhd G p).card := fun p _ => by
        by_cases hh : h ∈ Tp p
        · simp only [hh, ↓reduceIte]; exact hTp_meets p h hh
        · simp only [hh, ↓reduceIte]; exact Nat.zero_le _
      have hsum_p : (∑ p ∈ P, gIn p h) + (∑ p ∈ P, if h ∈ Tp p then 1 else 0) =
          ∑ p ∈ P, (Dcol h ∩ closedNbhd G p).card := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun p hp => Nat.sub_add_cancel (hsub p hp)
      dsimp only [g]
      rw [hDcol_split h]; omega
    have hsum_Dcol : ∑ h : W, (Dcol h).card = D.card := by
      have hprod : ∑ h : W, ∑ x : V, (if (x, h) ∈ D then (1 : ℕ) else 0) =
          ∑ q : V × W, if q ∈ D then (1 : ℕ) else 0 := by
        rw [sum_comm]
        exact (Fintype.sum_prod_type (fun q : V × W => if q ∈ D then (1 : ℕ) else 0)).symm
      calc ∑ h : W, (Dcol h).card
          = ∑ h : W, ∑ x : V, if (x, h) ∈ D then 1 else 0 := by
              apply sum_congr rfl; intro h _; rw [card_filter]
        _ = ∑ q : V × W, if q ∈ D then 1 else 0 := hprod
        _ = D.card := by rw [← card_filter, filter_mem_eq_inter, univ_inter]
    have hsum_T : P.card * gamma H ≤ ∑ h : W, ∑ p ∈ P, if h ∈ Tp p then 1 else 0 := by
      rw [sum_comm]
      calc P.card * gamma H = ∑ _p ∈ P, gamma H := by simp
        _ ≤ ∑ p ∈ P, (Tp p).card := sum_le_sum fun p _ => hTp_ge p
        _ = ∑ p ∈ P, ∑ h : W, if h ∈ Tp p then 1 else 0 := by
              apply sum_congr rfl; intro p _
              rw [← card_filter, filter_mem_eq_inter, univ_inter]
    have htot : (∑ h : W, g h) + (∑ h : W, ∑ p ∈ P, if h ∈ Tp p then 1 else 0) = D.card := by
      rw [← sum_add_distrib, ← hsum_Dcol]
      exact sum_congr rfl fun h _ => hrow_eq h
    omega
  -- Step 3: Demand bound `gamma G ≤ (∑ h' ∈ closedNbhd H h, g h') + P.card` for every `h : W`!
  have hdemand : ∀ h : W, gamma G ≤ (∑ h' ∈ closedNbhd H h, g h') + P.card := by
    intro h
    let Z2 : Finset V := (univ \ closedNbhdSet G P).filter fun x =>
      ∃ h' ∈ H.neighborFinset h, (x, h') ∈ D
    let Z3 : Finset V := P.filter fun p =>
      p ∉ Dcol h ∧ ∃ x ∈ closedNbhd G p, ∃ h' ∈ H.neighborFinset h, (x, h') ∈ D
    have hcov : Covers G (Dcol h ∪ Z2 ∪ Z3) univ := by
      intro x _
      by_cases hx1 : x ∈ closedNbhdSet G (Dcol h)
      · obtain ⟨u, hu, hxu⟩ := mem_closedNbhdSet.mp hx1
        exact mem_closedNbhdSet.mpr ⟨u, mem_union_left _ (mem_union_left _ hu), hxu⟩
      · -- `(x, h)` is not dominated along `G`, so it must be dominated by some `(x, h') ∈ D` with `H.Adj h h'`.
        obtain ⟨⟨u, h'⟩, huD, hcov_xh⟩ := mem_closedNbhdSet.mp (hDdom (mem_univ (x, h)))
        have hh'adj : ∃ h' ∈ H.neighborFinset h, (x, h') ∈ D := by
          rcases mem_closedNbhd.mp hcov_xh with heq | hadj
          · exfalso
            have hx_eq : x = u := congrArg Prod.fst heq
            have hh_eq : h = h' := congrArg Prod.snd heq
            rw [← hx_eq, ← hh_eq] at huD
            exact hx1 (mem_closedNbhdSet.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, huD⟩,
              self_mem_closedNbhd G x⟩)
          · rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hG, hheq⟩ | ⟨hH, hxeq⟩
            · exfalso
              dsimp at hG hheq
              rw [hheq] at huD
              exact hx1 (mem_closedNbhdSet.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, huD⟩,
                mem_closedNbhd.mpr (Or.inr hG)⟩)
            · dsimp at hH hxeq
              rw [hxeq] at huD
              exact ⟨h', (SimpleGraph.mem_neighborFinset H h h').mpr hH.symm, huD⟩
        by_cases hxP : x ∈ closedNbhdSet G P
        · obtain ⟨p, hpP, hxp⟩ := mem_closedNbhdSet.mp hxP
          have hp_notD : p ∉ Dcol h := fun hpD =>
            hx1 (mem_closedNbhdSet.mpr ⟨p, hpD, hxp⟩)
          have hpZ3 : p ∈ Z3 := mem_filter.mpr ⟨hpP, hp_notD, x, hxp, hh'adj⟩
          exact mem_closedNbhdSet.mpr ⟨p, mem_union_right _ hpZ3, hxp⟩
        · have hxZ2 : x ∈ Z2 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxP⟩, hh'adj⟩
          exact mem_closedNbhdSet.mpr ⟨x, mem_union_left _ (mem_union_right _ hxZ2),
            self_mem_closedNbhd G x⟩
    have hγ_le : gamma G ≤ (Dcol h).card + Z2.card + Z3.card := by
      calc gamma G ≤ (Dcol h ∪ Z2 ∪ Z3).card := gammaSet_le_card hcov
        _ ≤ (Dcol h ∪ Z2).card + Z3.card := card_union_le _ _
        _ ≤ (Dcol h).card + Z2.card + Z3.card := Nat.add_le_add_right (card_union_le _ _) _
    -- Outside `N[P]`: `gOut h + Z2.card ≤ ∑ h' ∈ closedNbhd H h, gOut h'`.
    have hout_le : gOut h + Z2.card ≤ ∑ h' ∈ closedNbhd H h, gOut h' := by
      have hsplitN : closedNbhd H h = insert h (H.neighborFinset h) := by
        ext h'; simp only [mem_closedNbhd, mem_insert, SimpleGraph.mem_neighborFinset]
      have hh_notN : h ∉ H.neighborFinset h := fun hm =>
        H.loopless.irrefl h ((SimpleGraph.mem_neighborFinset H h h).mp hm)
      rw [hsplitN, sum_insert hh_notN]
      apply Nat.add_le_add_left
      calc Z2.card = ∑ _x ∈ Z2, 1 := by simp
        _ ≤ ∑ x ∈ Z2, ∑ h' ∈ H.neighborFinset h, if x ∈ Dcol h' \ closedNbhdSet G P then 1 else 0 := by
              apply sum_le_sum; intro x hxZ2
              obtain ⟨hx_notP, h', hh'N, hxh'D⟩ := mem_filter.mp hxZ2
              have hmem : x ∈ Dcol h' \ closedNbhdSet G P :=
                mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, hxh'D⟩, (mem_sdiff.mp hx_notP).2⟩
              have h1 := single_le_sum
                (f := fun h' => if x ∈ Dcol h' \ closedNbhdSet G P then 1 else 0)
                (fun _ _ => Nat.zero_le _) hh'N
              simpa [hmem] using h1
        _ ≤ ∑ x : V, ∑ h' ∈ H.neighborFinset h, if x ∈ Dcol h' \ closedNbhdSet G P then 1 else 0 :=
              sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ h' ∈ H.neighborFinset h, gOut h' := by
              rw [sum_comm]
              apply sum_congr rfl; intro h' _
              rw [← card_filter, filter_mem_eq_inter, univ_inter]
    -- Inside `N[p]` for each `p ∈ P`: `(Dcol h ∩ N[p]).card + 1_{p ∈ Z3} ≤ (∑ h' ∈ N[h], gIn p h') + 1`.
    have hin_le : ∀ p ∈ P, (Dcol h ∩ closedNbhd G p).card + (if p ∈ Z3 then 1 else 0) ≤
        (∑ h' ∈ closedNbhd H h, gIn p h') + 1 := by
      intro p _
      have hh_self : h ∈ closedNbhd H h := self_mem_closedNbhd H h
      have hterm_h : gIn p h ≤ ∑ h' ∈ closedNbhd H h, gIn p h' :=
        single_le_sum (fun _ _ => Nat.zero_le _) hh_self
      have hgIn_h : gIn p h = (Dcol h ∩ closedNbhd G p).card - if h ∈ Tp p then 1 else 0 := rfl
      by_cases hpZ3 : p ∈ Z3
      · simp only [hpZ3, ↓reduceIte]
        by_cases hhT : h ∈ Tp p
        · -- Case 3: `p ∈ Z3` and `h ∈ Tp p`. Then `p ∉ Dcol h`, so `h ∈ Ip p`,
          -- and the witness `h' ∈ N_H(h)` cannot lie in `Tp p = Ap p ∪ Ip p`!
          obtain ⟨_, hp_notD, x, hxp, h', hh'N, hxh'D⟩ := mem_filter.mp hpZ3
          have hhh' : H.Adj h h' := (SimpleGraph.mem_neighborFinset H h h').mp hh'N
          have hh_notA : h ∉ Ap p := fun hA => hp_notD (mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hA).2⟩)
          have hh_I : h ∈ Ip p := (mem_union.mp hhT).resolve_left hh_notA
          have hh'_notA : h' ∉ Ap p := fun hA =>
            (mem_sdiff.mp ((hIp_spec p).1 hh_I)).2
              (mem_closedNbhdSet.mpr ⟨h', hA, mem_closedNbhd.mpr (Or.inr hhh'.symm)⟩)
          have hh'_notI : h' ∉ Ip p := fun hI => (hIp_spec p).2.1 h hh_I h' hI hhh'
          have hh'_notT : h' ∉ Tp p := fun hT =>
            (mem_union.mp hT).elim hh'_notA hh'_notI
          have hgIn_h' : 1 ≤ gIn p h' := by
            dsimp only [gIn]
            simp only [hh'_notT, ↓reduceIte, Nat.sub_zero]
            exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hxh'D⟩, hxp⟩⟩
          have hh'_mem : h' ∈ closedNbhd H h := mem_closedNbhd.mpr (Or.inr hhh')
          have hh'_ne : h' ≠ h := hhh'.ne.symm
          have htwo : gIn p h + gIn p h' ≤ ∑ y ∈ closedNbhd H h, gIn p y := by
            have hsub2 : ({h, h'} : Finset W) ⊆ closedNbhd H h := by
              intro y hy
              rcases mem_insert.mp hy with rfl | hy'
              · exact hh_self
              · rw [mem_singleton.mp hy']; exact hh'_mem
            have hsum2 : ∑ y ∈ ({h, h'} : Finset W), gIn p y = gIn p h + gIn p h' := by
              rw [sum_pair hh'_ne.symm]
            rw [← hsum2]
            exact sum_le_sum_of_subset hsub2
          simp only [hhT, ↓reduceIte] at hgIn_h
          have hpos : 1 ≤ (Dcol h ∩ closedNbhd G p).card := hTp_meets p h hhT
          omega
        · -- Case 2: `p ∈ Z3` and `h ∉ Tp p`: `gIn p h = (Dcol h ∩ N[p]).card`.
          simp only [hhT, ↓reduceIte, Nat.sub_zero] at hgIn_h
          omega
      · -- Case 1: `p ∉ Z3`.
        simp only [hpZ3, ↓reduceIte, add_zero]
        split_ifs at hgIn_h <;> omega
    have hZ3_eq : Z3.card = ∑ p ∈ P, if p ∈ Z3 then 1 else 0 := by
      have hsub : Z3 ⊆ P := filter_subset _ _
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    have hsum_in : (∑ p ∈ P, (Dcol h ∩ closedNbhd G p).card) + Z3.card ≤
        (∑ h' ∈ closedNbhd H h, ∑ p ∈ P, gIn p h') + P.card := by
      rw [hZ3_eq, ← sum_add_distrib, sum_comm]
      calc ∑ p ∈ P, ((Dcol h ∩ closedNbhd G p).card + if p ∈ Z3 then 1 else 0)
          ≤ ∑ p ∈ P, ((∑ h' ∈ closedNbhd H h, gIn p h') + 1) := sum_le_sum hin_le
        _ = (∑ p ∈ P, ∑ h' ∈ closedNbhd H h, gIn p h') + P.card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have hsum_g_nbhd : ∑ h' ∈ closedNbhd H h, g h' =
        (∑ h' ∈ closedNbhd H h, gOut h') + ∑ h' ∈ closedNbhd H h, ∑ p ∈ P, gIn p h' :=
      sum_add_distrib
    rw [hDcol_split h] at hγ_le
    omega
  -- Step 4: Pair `g` with an optimal capacity-2 packing `w` of `H` (`∑ w = ρ₂(H)`)!
  obtain ⟨w, hw, hwsum⟩ := twoMax H univ
  have hpair : (gamma G - P.card) * (∑ h : W, w h) ≤ 2 * ∑ h : W, g h := by
    calc (gamma G - P.card) * (∑ h : W, w h)
        = ∑ h : W, w h * (gamma G - P.card) := by rw [mul_sum]; apply sum_congr rfl; intro h _; ring
      _ ≤ ∑ h : W, w h * (∑ h' ∈ closedNbhd H h, g h') := by
            apply sum_le_sum; intro h _
            apply Nat.mul_le_mul_left
            have := hdemand h; omega
      _ = ∑ h : W, ∑ h' ∈ closedNbhd H h, w h * g h' := by
            apply sum_congr rfl; intro h _; rw [mul_sum]
      _ = ∑ h' : W, ∑ h ∈ closedNbhd H h', w h * g h' := transposeSum H (fun h h' => w h * g h')
      _ = ∑ h' : W, (∑ h ∈ closedNbhd H h', w h) * g h' := by
            apply sum_congr rfl; intro h' _; rw [sum_mul]
      _ ≤ ∑ h' : W, 2 * g h' := sum_le_sum fun h' _ => Nat.mul_le_mul_right _ (hw.1 h')
      _ = 2 * ∑ h' : W, g h' := (mul_sum _ _ _).symm
  change D.card = gamma (G □ H) at hDcard
  unfold rho2
  rw [← hPcard, ← hDcard, ← hwsum]
  linarith

/-- Elementary AM–GM identity: for `a, b ≥ 1` and `a * b ≤ M`, `(a - 1) * (b - 1) ≤ (√M - 1)^2`. -/
private lemma amgm_sub_one_sq {a b M : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : a * b ≤ M) :
    (a - 1) * (b - 1) ≤ (Real.sqrt M - 1) ^ 2 := by
  have hab : 1 ≤ a * b := by nlinarith
  have hsq_ab : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by linarith)
  have hamgm : 2 * Real.sqrt (a * b) ≤ a + b := by
    have hnn : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := (Real.sqrt_mul (by linarith) b).symm
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
    have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt (by linarith)
    nlinarith
  have h1 : (a - 1) * (b - 1) ≤ (Real.sqrt (a * b) - 1) ^ 2 := by nlinarith
  have hmono : Real.sqrt (a * b) - 1 ≤ Real.sqrt M - 1 := by linarith [Real.sqrt_le_sqrt hM]
  have hnn : 0 ≤ Real.sqrt (a * b) - 1 := by
    have : (1 : ℝ) ≤ Real.sqrt (a * b) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hab
    linarith
  nlinarith

/-- **Wave 26C Theorem H1 (General Parametric Form):**
For ALL finite simple graphs `G, H` with `γ(G), γ(H) > 0` and ANY `C₂, C₃ ≥ 0` such that
`τ₂(G) τ₂(H) ≤ 2 C₂ γ(G □ H)` and `τ₃(G) τ₃(H) ≤ 3 C₃ γ(G □ H)`, letting
`d := γ(G □ H) / (γ(G) γ(H))` (assuming `d ≤ 1`):
`2 * (1 - d) ≤ (√(2 C₂ d) - 1) * (√(3 C₃ d) - 1)`. -/
theorem vizing_theorem_H1_general (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {C2 C3 : ℝ} (hC2 : ((tauK G 2 * tauK H 2 : ℕ) : ℝ) ≤ 2 * C2 * (gamma (G □ H) : ℝ))
    (hC3 : ((tauK G 3 * tauK H 3 : ℕ) : ℝ) ≤ 3 * C3 * (gamma (G □ H) : ℝ))
    (hγG : 0 < gamma G) (hγH : 0 < gamma H)
    (hd_le1 : (gamma (G □ H) : ℝ) / ((gamma G : ℝ) * (gamma H : ℝ)) ≤ 1) :
    let d := (gamma (G □ H) : ℝ) / ((gamma G : ℝ) * (gamma H : ℝ))
    2 * (1 - d) ≤ (Real.sqrt (2 * C2 * d) - 1) * (Real.sqrt (3 * C3 * d) - 1) := by
  classical
  set gG : ℝ := (gamma G : ℝ)
  set gH : ℝ := (gamma H : ℝ)
  set gP : ℝ := (gamma (G □ H) : ℝ)
  have hgG : 0 < gG := by dsimp only [gG]; exact_mod_cast hγG
  have hgH : 0 < gH := by dsimp only [gH]; exact_mod_cast hγH
  have hgGH : 0 < gG * gH := mul_pos hgG hgH
  set d : ℝ := gP / (gG * gH)
  set x1 : ℝ := (rho1 G : ℝ) / gG
  set y1 : ℝ := (rho1 H : ℝ) / gH
  set x2 : ℝ := (rho2 G : ℝ) / (2 * gG)
  set y2 : ℝ := (rho2 H : ℝ) / (2 * gH)
  have hx1_le : x1 ≤ 1 := (div_le_one hgG).mpr (by dsimp only [gG]; exact_mod_cast rho1_le_gamma G)
  have hy1_le : y1 ≤ 1 := (div_le_one hgH).mpr (by dsimp only [gH]; exact_mod_cast rho1_le_gamma H)
  have hx2_le : x2 ≤ 1 := (div_le_one (by linarith)).mpr (by
    dsimp only [gG]; exact_mod_cast rho2_le_two_mul_gamma G)
  have hy2_le : y2 ≤ 1 := (div_le_one (by linarith)).mpr (by
    dsimp only [gH]; exact_mod_cast rho2_le_two_mul_gamma H)
  -- Step 1: Hou–Lu on `(G, H)` and symmetrically on `(H, G)`.
  have hHL_GH : 1 - d ≤ (1 - x1) * (1 - y2) := by
    have hnat := hou_lu_rho2_bound G H
    have hsub : rho1 G ≤ gamma G := rho1_le_gamma G
    have hR : 2 * (rho1 G : ℝ) * gH + (gG - (rho1 G : ℝ)) * (rho2 H : ℝ) ≤ 2 * gP := by
      have h : ((2 * rho1 G * gamma H + (gamma G - rho1 G) * rho2 H : ℕ) : ℝ) ≤
          ((2 * gamma (G □ H) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at h
      push_cast at h
      dsimp only [gG, gH, gP]; linarith
    have hmul : 2 * (gG * gH) * (1 - d) ≤ 2 * (gG * gH) * ((1 - x1) * (1 - y2)) := by
      have h1 : gG * gH * d = gP := mul_div_cancel₀ gP (ne_of_gt hgGH)
      have h2 : gG * x1 = (rho1 G : ℝ) := mul_div_cancel₀ _ (ne_of_gt hgG)
      have h3 : 2 * gH * y2 = (rho2 H : ℝ) := mul_div_cancel₀ _ (by linarith)
      have hLHS : 2 * (gG * gH) * (1 - d) = 2 * gG * gH - 2 * gP := by nlinarith
      have hRHS : 2 * (gG * gH) * ((1 - x1) * (1 - y2)) =
          (gG - (rho1 G : ℝ)) * (2 * gH - (rho2 H : ℝ)) := by nlinarith
      rw [hLHS, hRHS]; nlinarith
    nlinarith
  have hHL_HG : 1 - d ≤ (1 - y1) * (1 - x2) := by
    have hnat := hou_lu_rho2_bound H G
    -- Symmetry `gamma (H □ G) = gamma (G □ H)` via `Equiv.prodComm`.
    have hsym : gamma (H □ G) = gamma (G □ H) := by
      apply le_antisymm
      · obtain ⟨S, hSdom, hScard⟩ := exists_min_cover (G □ H) univ
        let S' : Finset (W × V) := S.image Prod.swap
        have hcov' : Covers (H □ G) S' univ := by
          intro ⟨h, g⟩ _
          obtain ⟨⟨g', h'⟩, hmem, hcov⟩ := mem_closedNbhdSet.mp (hSdom (mem_univ (g, h)))
          refine mem_closedNbhdSet.mpr ⟨(h', g'), mem_image.mpr ⟨(g', h'), hmem, rfl⟩, ?_⟩
          rcases mem_closedNbhd.mp hcov with heq | hadj
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact self_mem_closedNbhd _ _
          · refine mem_closedNbhd.mpr (Or.inr ?_)
            rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hG, hheq⟩ | ⟨hH, hgeq⟩
            · exact (SimpleGraph.boxProd_adj).mpr (Or.inr ⟨hG, hheq⟩)
            · exact (SimpleGraph.boxProd_adj).mpr (Or.inl ⟨hH, hgeq⟩)
        calc gamma (H □ G) ≤ S'.card := gammaSet_le_card hcov'
          _ ≤ S.card := card_image_le
          _ = gamma (G □ H) := hScard
      · obtain ⟨S, hSdom, hScard⟩ := exists_min_cover (H □ G) univ
        let S' : Finset (V × W) := S.image Prod.swap
        have hcov' : Covers (G □ H) S' univ := by
          intro ⟨g, h⟩ _
          obtain ⟨⟨h', g'⟩, hmem, hcov⟩ := mem_closedNbhdSet.mp (hSdom (mem_univ (h, g)))
          refine mem_closedNbhdSet.mpr ⟨(g', h'), mem_image.mpr ⟨(h', g'), hmem, rfl⟩, ?_⟩
          rcases mem_closedNbhd.mp hcov with heq | hadj
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact self_mem_closedNbhd _ _
          · refine mem_closedNbhd.mpr (Or.inr ?_)
            rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hH, hgeq⟩ | ⟨hG, hheq⟩
            · exact (SimpleGraph.boxProd_adj).mpr (Or.inr ⟨hH, hgeq⟩)
            · exact (SimpleGraph.boxProd_adj).mpr (Or.inl ⟨hG, hheq⟩)
        calc gamma (G □ H) ≤ S'.card := gammaSet_le_card hcov'
          _ ≤ S.card := card_image_le
          _ = gamma (H □ G) := hScard
    rw [hsym] at hnat
    have hsub : rho1 H ≤ gamma H := rho1_le_gamma H
    have hR : 2 * (rho1 H : ℝ) * gG + (gH - (rho1 H : ℝ)) * (rho2 G : ℝ) ≤ 2 * gP := by
      have h : ((2 * rho1 H * gamma G + (gamma H - rho1 H) * rho2 G : ℕ) : ℝ) ≤
          ((2 * gamma (G □ H) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at h
      push_cast at h
      dsimp only [gG, gH, gP]; linarith
    have hmul : 2 * (gG * gH) * (1 - d) ≤ 2 * (gG * gH) * ((1 - y1) * (1 - x2)) := by
      have h1 : gG * gH * d = gP := mul_div_cancel₀ gP (ne_of_gt hgGH)
      have h2 : gH * y1 = (rho1 H : ℝ) := mul_div_cancel₀ _ (ne_of_gt hgH)
      have h3 : 2 * gG * x2 = (rho2 G : ℝ) := mul_div_cancel₀ _ (by linarith)
      have hLHS : 2 * (gG * gH) * (1 - d) = 2 * gG * gH - 2 * gP := by nlinarith
      have hRHS : 2 * (gG * gH) * ((1 - y1) * (1 - x2)) =
          (gH - (rho1 H : ℝ)) * (2 * gG - (rho2 G : ℝ)) := by nlinarith
      rw [hLHS, hRHS]; nlinarith
    nlinarith
  -- Step 2: `(2 - x1) * (2 - y1) ≤ 2 * C2 * d` ⇒ `(1 - x1) * (1 - y1) ≤ (√(2 C2 d) - 1)^2`.
  have ha1b1 : (2 - x1) * (2 - y1) ≤ 2 * C2 * d := by
    have hG2 : (2 - x1) * gG ≤ (tauK G 2 : ℝ) := by
      have h : ((2 * gamma G : ℕ) : ℝ) ≤ ((tauK G 2 + rho1 G : ℕ) : ℝ) := by
        exact_mod_cast two_mul_gamma_le_tau2_add_rho1 G
      have h2 : gG * x1 = (rho1 G : ℝ) := mul_div_cancel₀ _ (ne_of_gt hgG)
      push_cast at h; dsimp only [gG] at h2 ⊢; nlinarith
    have hH2 : (2 - y1) * gH ≤ (tauK H 2 : ℝ) := by
      have h : ((2 * gamma H : ℕ) : ℝ) ≤ ((tauK H 2 + rho1 H : ℕ) : ℝ) := by
        exact_mod_cast two_mul_gamma_le_tau2_add_rho1 H
      have h2 : gH * y1 = (rho1 H : ℝ) := mul_div_cancel₀ _ (ne_of_gt hgH)
      push_cast at h; dsimp only [gH] at h2 ⊢; nlinarith
    have hmul : ((2 - x1) * gG) * ((2 - y1) * gH) ≤ 2 * C2 * gP := by
      have hprod := mul_le_mul hG2 hH2 (mul_nonneg (by linarith) (le_of_lt hgH)) (Nat.cast_nonneg _)
      push_cast at hC2; dsimp only [gP]; linarith
    have hd_eq : gG * gH * d = gP := mul_div_cancel₀ gP (ne_of_gt hgGH)
    have hrew : (2 - x1) * (2 - y1) * (gG * gH) ≤ (2 * C2 * d) * (gG * gH) := by
      rw [← hd_eq] at hmul; linarith
    exact le_of_mul_le_mul_right hrew hgGH
  have hsq1 : (1 - x1) * (1 - y1) ≤ (Real.sqrt (2 * C2 * d) - 1) ^ 2 := by
    have h := amgm_sub_one_sq (a := 2 - x1) (b := 2 - y1) (by linarith) (by linarith) ha1b1
    linarith
  -- Step 3: `(3 - 2 x2) * (3 - 2 y2) ≤ 3 * C3 * d` ⇒ `4 * (1 - x2) * (1 - y2) ≤ (√(3 C3 d) - 1)^2`.
  have ha2b2 : (3 - 2 * x2) * (3 - 2 * y2) ≤ 3 * C3 * d := by
    have hG3 : (3 - 2 * x2) * gG ≤ (tauK G 3 : ℝ) := by
      have h : ((3 * gamma G : ℕ) : ℝ) ≤ ((tauK G 3 + rho2 G : ℕ) : ℝ) := by
        exact_mod_cast three_mul_gamma_le_tau3_add_rho2 G
      have h2 : 2 * gG * x2 = (rho2 G : ℝ) := mul_div_cancel₀ _ (by linarith)
      push_cast at h; dsimp only [gG] at h2 ⊢; nlinarith
    have hH3 : (3 - 2 * y2) * gH ≤ (tauK H 3 : ℝ) := by
      have h : ((3 * gamma H : ℕ) : ℝ) ≤ ((tauK H 3 + rho2 H : ℕ) : ℝ) := by
        exact_mod_cast three_mul_gamma_le_tau3_add_rho2 H
      have h2 : 2 * gH * y2 = (rho2 H : ℝ) := mul_div_cancel₀ _ (by linarith)
      push_cast at h; dsimp only [gH] at h2 ⊢; nlinarith
    have hmul : ((3 - 2 * x2) * gG) * ((3 - 2 * y2) * gH) ≤ 3 * C3 * gP := by
      have hprod := mul_le_mul hG3 hH3 (mul_nonneg (by linarith) (le_of_lt hgH)) (Nat.cast_nonneg _)
      push_cast at hC3; dsimp only [gP]; linarith
    have hd_eq : gG * gH * d = gP := mul_div_cancel₀ gP (ne_of_gt hgGH)
    have hrew : (3 - 2 * x2) * (3 - 2 * y2) * (gG * gH) ≤ (3 * C3 * d) * (gG * gH) := by
      rw [← hd_eq] at hmul; linarith
    exact le_of_mul_le_mul_right hrew hgGH
  have hsq2 : 4 * (1 - x2) * (1 - y2) ≤ (Real.sqrt (3 * C3 * d) - 1) ^ 2 := by
    have h := amgm_sub_one_sq (a := 3 - 2 * x2) (b := 3 - 2 * y2) (by linarith) (by linarith) ha2b2
    linarith
  -- Step 4: Multiply Step 1, substitute Steps 2 & 3, and take square roots!
  have hprod_sq : (2 * (1 - d)) ^ 2 ≤ ((Real.sqrt (2 * C2 * d) - 1) * (Real.sqrt (3 * C3 * d) - 1)) ^ 2 := by
    have h1 : (1 - d) ^ 2 ≤ ((1 - x1) * (1 - y2)) * ((1 - y1) * (1 - x2)) := by
      have hnn : 0 ≤ 1 - d := by linarith
      have := mul_le_mul hHL_GH hHL_HG hnn (mul_nonneg (by linarith) (by linarith))
      linarith
    have h2 : (2 * (1 - d)) ^ 2 ≤ ((1 - x1) * (1 - y1)) * (4 * (1 - x2) * (1 - y2)) := by linarith
    have h3 : ((1 - x1) * (1 - y1)) * (4 * (1 - x2) * (1 - y2)) ≤
        (Real.sqrt (2 * C2 * d) - 1) ^ 2 * (Real.sqrt (3 * C3 * d) - 1) ^ 2 :=
      mul_le_mul hsq1 hsq2 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
        (sq_nonneg _)
    linarith
  have hR1 : 0 ≤ Real.sqrt (2 * C2 * d) - 1 := by
    have hge : (1 : ℝ) ≤ 2 * C2 * d := le_trans (by nlinarith : (1 : ℝ) ≤ (2 - x1) * (2 - y1)) ha1b1
    have : (1 : ℝ) ≤ Real.sqrt (2 * C2 * d) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge
    linarith
  have hR2 : 0 ≤ Real.sqrt (3 * C3 * d) - 1 := by
    have hge : (1 : ℝ) ≤ 3 * C3 * d := le_trans (by nlinarith : (1 : ℝ) ≤ (3 - 2 * x2) * (3 - 2 * y2)) ha2b2
    have : (1 : ℝ) ≤ Real.sqrt (3 * C3 * d) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge
    linarith
  have hR_nn : 0 ≤ (Real.sqrt (2 * C2 * d) - 1) * (Real.sqrt (3 * C3 * d) - 1) := mul_nonneg hR1 hR2
  nlinarith

/-- **Wave 26C Theorem H1 (Unconditional Purely-By-Hand Universal Vizing Bound `0.58574 > 7/12`!):**
For ALL finite Mathlib `SimpleGraph`s `G, H` (zero computer certificates, zero unrefereed preprints):
`58574 * (γ(G) * γ(H)) ≤ 100000 * γ(G □ H)` (strictly beating Steiner's `0.5643`!). -/
theorem vizing_hand_universal_058574 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    58574 * (gamma G * gamma H) ≤ 100000 * gamma (G □ H) := by
  by_cases hγG : gamma G = 0
  · rw [hγG, zero_mul, mul_zero]; exact Nat.zero_le _
  by_cases hγH : gamma H = 0
  · rw [hγH, mul_zero, mul_zero]; exact Nat.zero_le _
  have hposG : 0 < gamma G := Nat.pos_of_ne_zero hγG
  have hposH : 0 < gamma H := Nat.pos_of_ne_zero hγH
  by_contra hlt
  push Not at hlt
  have hgG : (0 : ℝ) < (gamma G : ℝ) := by exact_mod_cast hposG
  have hgH : (0 : ℝ) < (gamma H : ℝ) := by exact_mod_cast hposH
  have hgGH : (0 : ℝ) < (gamma G : ℝ) * (gamma H : ℝ) := mul_pos hgG hgH
  set d : ℝ := (gamma (G □ H) : ℝ) / ((gamma G : ℝ) * (gamma H : ℝ))
  have hd_lt : d < 58574 / 100000 := by
    rw [div_lt_iff₀ hgGH]
    have hR : (100000 : ℝ) * (gamma (G □ H) : ℝ) < 58574 * ((gamma G : ℝ) * (gamma H : ℝ)) := by
      exact_mod_cast hlt
    linarith
  have hC2 : ((tauK G 2 * tauK H 2 : ℕ) : ℝ) ≤ 2 * (5 / 2 : ℝ) * (gamma (G □ H) : ℝ) := by
    have h := tauK_mul_le_gamma_box G H (k := 2) (by omega)
    have hR : ((tauK G 2 * tauK H 2 : ℕ) : ℝ) ≤ ((5 * gamma (G □ H) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR ⊢; linarith
  have hC3 : ((tauK G 3 * tauK H 3 : ℕ) : ℝ) ≤ 3 * (8 / 3 : ℝ) * (gamma (G □ H) : ℝ) := by
    have h := tau3_mul_le_eight_gamma_box G H
    have hR : ((tauK G 3 * tauK H 3 : ℕ) : ℝ) ≤ ((8 * gamma (G □ H) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR ⊢; linarith
  have hH1 := vizing_theorem_H1_general G H hC2 hC3 hposG hposH (by linarith : d ≤ 1)
  dsimp only at hH1
  have hs1 : Real.sqrt (2 * (5 / 2 : ℝ) * d) ≤ 171135 / 100000 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hs2 : Real.sqrt (3 * (8 / 3 : ℝ) * d) ≤ 216470 / 100000 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hLHS : (82852 / 100000 : ℝ) < 2 * (1 - d) := by linarith
  have hR1 : Real.sqrt (2 * (5 / 2 : ℝ) * d) - 1 ≤ 71135 / 100000 := by linarith
  have hR2 : Real.sqrt (3 * (8 / 3 : ℝ) * d) - 1 ≤ 116470 / 100000 := by linarith
  have hnn1 : 0 ≤ Real.sqrt (2 * (5 / 2 : ℝ) * d) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (3 * (8 / 3 : ℝ) * d) := Real.sqrt_nonneg _
  by_cases hge1 : 1 ≤ Real.sqrt (2 * (5 / 2 : ℝ) * d)
  · by_cases hge2 : 1 ≤ Real.sqrt (3 * (8 / 3 : ℝ) * d)
    · have hprod : (Real.sqrt (2 * (5 / 2 : ℝ) * d) - 1) * (Real.sqrt (3 * (8 / 3 : ℝ) * d) - 1) ≤
          (71135 / 100000 : ℝ) * (116470 / 100000) :=
        mul_le_mul hR1 hR2 (by linarith) (by norm_num)
      linarith
    · have hneg : (Real.sqrt (2 * (5 / 2 : ℝ) * d) - 1) * (Real.sqrt (3 * (8 / 3 : ℝ) * d) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
  · by_cases hge2 : 1 ≤ Real.sqrt (3 * (8 / 3 : ℝ) * d)
    · have hneg : (Real.sqrt (2 * (5 / 2 : ℝ) * d) - 1) * (Real.sqrt (3 * (8 / 3 : ℝ) * d) - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    · -- Both factors in `[-1, 0]` — impossible since `2*(5/2)*d = 5d` and `3*(8/3)*d = 8d`,
      -- wait: if both `< 1`, then `8d < 1`, so `d < 1/8`, while `(-1)*(-1) = 1 < 2*(1 - 1/8) = 7/4`!
      have hd8 : d < 1 / 8 := by
        have hlt2 : Real.sqrt (3 * (8 / 3 : ℝ) * d) < 1 := lt_of_not_ge hge2
        have hsq := mul_self_lt_mul_self hnn2 hlt2
        have hd0 : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (le_of_lt hgGH)
        rw [Real.mul_self_sqrt (by linarith)] at hsq
        linarith
      have hprod_le1 : (Real.sqrt (2 * (5 / 2 : ℝ) * d) - 1) * (Real.sqrt (3 * (8 / 3 : ℝ) * d) - 1) ≤ 1 := by
        nlinarith
      linarith

/-- Clean rational corollary: `7 * (γ(G) * γ(H)) ≤ 12 * γ(G □ H)` purely by hand for ALL finite
simple graphs `G, H`! -/
theorem vizing_hand_universal_seven_twelfths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    7 * (gamma G * gamma H) ≤ 12 * gamma (G □ H) := by
  have h := vizing_hand_universal_058574 G H
  omega

end TheoremH1

end Vizing
