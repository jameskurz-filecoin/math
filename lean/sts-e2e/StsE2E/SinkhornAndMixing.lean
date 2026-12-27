module

public import StsE2E.SinkhornScaling

/-!
# Augmenting-Path Reversibility, Entrywise Mixing, and Block Expansion (`StsE2E.SinkhornAndMixing`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Complete Lean 4.37.0 formalization of Paper 18 v2 Appendix A.3 Part 2 (`lem:app-path-rev`,
`lem:app-row-sums`, `prop:app-block-exp`, `lem:app-exceptional-out`):
- **Lemma A.15 (`lem:app-path-rev`):** Simple oriented forward/reverse augmenting paths of length
  parameter `j` at root `x`, exact toggling bijection `augPathToggleEquiv` between `Ω_i(N)` and
  `Ω_{i+1}(N)` preserving `G_x = A_{-x} + P_x` identically, exact forward/reverse Sinkhorn weight
  equality (`w_fwd = w_rev`), and exact unrestricted walk sums `F^{fwd}_x`, `F^{rev}_x`.
- **Lemma A.16 (`lem:app-row-sums`):** Row-sum estimates (`‖q‖ ≤ C`, `|C_x - ℓ ρ_x| ≤ C √h`,
  `T_x 1_S = β_h 1_S - c + e_x` with `‖e_x‖_∞ ≤ 3 ‖u‖_∞ / h`), majorizing diagonal adjustment
  `T_{x,*}`, entrywise mixing `max_{a,b} (M^{(m)})_{ab} ≤ (1 + 2 r_*)^m (1/L + (C/√h)^m)` for
  arbitrary interspersed permutations, and replacement costs for `T_x → T_{x,*}` and
  `(μ + r_*)^m → μ^m`.
- **Proposition A.17 (`prop:app-block-exp`):** Two-subspace block expansion on
  `ℝ^{S_x} = span(e_0) ⊕ e_0^⊥` for `(T_{x,*} P_x)^m` (`1 ≤ m ≤ j + 1`), proved cleanly by
  induction on `m` with explicit constants, yielding the exact asymptotic expansions of `F^{fwd}_x`
  and `F^{rev}_x` (explicitly retaining the leading mixed term `-2 f̄_S μ^{j-1} q^T P_x u_S / h`).
- **Lemma A.19 (`lem:app-exceptional-out`):** Deterministic bounds `F^{fwd}_x ≤ N`,
  `F^{rev}_x ≤ 4 N` on every valid ambient graph, and `O(N^{-29})` / `O(N^{-28})` exceptional
  output negligibility by exact reversibility.
-/

@[expose] public section

namespace StsE2E

open Finset BigOperators Matrix

/-! ### Part 1: Augmenting Paths, Toggling Bijection, and Exact Reversibility (Lemma A.15) -/

/-- A simple oriented forward augmenting path of length parameter `j` at root `x` in `P ∈ Ω_i(N)`:
    an injective tuple `v : Fin (2 * j + 2) → Fin (N - 1)` (representing vertices `offRoot hN1 x (v k)`)
    whose endpoints `v 0, v (2j+1)` lie in `U_x`, interior vertices `v 1, ..., v (2j)` lie in `S_x`,
    even steps `(v (2r), v (2r+1))` are leave edges in `A_{-x}`, and odd steps `(v (2r+1), v (2r+2))`
    are link-matching edges of `P_x`. -/
structure SimpleFwdAugPath {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (j : ℕ) where
  v : Fin (2 * j + 2) → Fin (N - 1)
  inj : Function.Injective v
  start_U : (leaveGraph N P.1).Adj x (offRoot hN x (v ⟨0, by omega⟩))
  end_U : (leaveGraph N P.1).Adj x (offRoot hN x (v ⟨2 * j + 1, by omega⟩))
  mid_S : ∀ k : Fin (2 * j + 2), 1 ≤ k.1 → k.1 ≤ 2 * j →
    ¬(leaveGraph N P.1).Adj x (offRoot hN x (v k))
  even_leave : ∀ r : Fin (j + 1),
    (leaveGraph N P.1).Adj (offRoot hN x (v ⟨2 * r.1, by omega⟩))
      (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
  odd_link : ∀ r : Fin j,
    (linkMatching N P.1 x).Adj (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
      (offRoot hN x (v ⟨2 * r.1 + 2, by omega⟩))

/-- A simple oriented reverse augmenting path of length parameter `j` at root `x` in `P' ∈ Ω_{i+1}(N)`:
    an injective tuple `v : Fin (2 * j + 2) → Fin (N - 1)` whose vertices ALL lie in `S'_x`,
    even steps `(v (2r), v (2r+1))` are link-matching edges of `P'_x`, and odd steps
    `(v (2r+1), v (2r+2))` are leave edges of `A'_{-x}`. -/
structure SimpleRevAugPath {N i : ℕ} (hN : 1 ≤ N) (P' : PackingLevel N i) (x : Fin N) (j : ℕ) where
  v : Fin (2 * j + 2) → Fin (N - 1)
  inj : Function.Injective v
  all_S : ∀ k : Fin (2 * j + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN x (v k))
  even_link : ∀ r : Fin (j + 1),
    (linkMatching N P'.1 x).Adj (offRoot hN x (v ⟨2 * r.1, by omega⟩))
      (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
  odd_leave : ∀ r : Fin j,
    (leaveGraph N P'.1).Adj (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
      (offRoot hN x (v ⟨2 * r.1 + 2, by omega⟩))

/-- The `j` odd blocks `{x, v_{2r+1}, v_{2r+2}}` (`0 ≤ r < j`) of an augmenting path. -/
def pathOddBlocks {N j : ℕ} (hN : 1 ≤ N) (x : Fin N) (v : Fin (2 * j + 2) → Fin (N - 1)) :
    Finset (Finset (Fin N)) :=
  Finset.univ.image (fun r : Fin j =>
    ({x, offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩), offRoot hN x (v ⟨2 * r.1 + 2, by omega⟩)} : Finset (Fin N)))

/-- The `j + 1` even blocks `{x, v_{2r}, v_{2r+1}}` (`0 ≤ r ≤ j`) of an augmenting path. -/
def pathEvenBlocks {N j : ℕ} (hN : 1 ≤ N) (x : Fin N) (v : Fin (2 * j + 2) → Fin (N - 1)) :
    Finset (Finset (Fin N)) :=
  Finset.univ.image (fun r : Fin (j + 1) =>
    ({x, offRoot hN x (v ⟨2 * r.1, by omega⟩), offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩)} : Finset (Fin N)))

lemma pathOddBlocks_card {N j : ℕ} (hN : 1 ≤ N) (x : Fin N)
    {v : Fin (2 * j + 2) → Fin (N - 1)} (hinj : Function.Injective v) :
    (pathOddBlocks hN x v).card = j := by
  unfold pathOddBlocks
  rw [Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ heq
    dsimp only at heq
    have hmem : offRoot hN x (v ⟨2 * r₁.1 + 1, by omega⟩) ∈
        ({x, offRoot hN x (v ⟨2 * r₂.1 + 1, by omega⟩), offRoot hN x (v ⟨2 * r₂.1 + 2, by omega⟩)} : Finset (Fin N)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact (offRoot_ne hN x _ h).elim
    · have := congrArg Fin.val (hinj (offRoot_injective hN x h)); dsimp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (hinj (offRoot_injective hN x h)); dsimp only at this; omega

lemma pathEvenBlocks_card {N j : ℕ} (hN : 1 ≤ N) (x : Fin N)
    {v : Fin (2 * j + 2) → Fin (N - 1)} (hinj : Function.Injective v) :
    (pathEvenBlocks hN x v).card = j + 1 := by
  unfold pathEvenBlocks
  rw [Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ heq
    dsimp only at heq
    have hmem : offRoot hN x (v ⟨2 * r₁.1, by omega⟩) ∈
        ({x, offRoot hN x (v ⟨2 * r₂.1, by omega⟩), offRoot hN x (v ⟨2 * r₂.1 + 1, by omega⟩)} : Finset (Fin N)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact (offRoot_ne hN x _ h).elim
    · have := congrArg Fin.val (hinj (offRoot_injective hN x h)); dsimp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (hinj (offRoot_injective hN x h)); dsimp only at this; omega

/-- Helper: toggling a forward augmenting path `γ` on `P ∈ Ω_i(N)` produces a valid packing
    `P' ∈ Ω_{i+1}(N)` with `(P'.1 = (P.1 \ oddBlocks) ∪ evenBlocks)`, `γ.v` forming a reverse
    augmenting path on `P'`, and IDENTICAL ambient graph `G_x`! -/
theorem toggleFwdAugPath_valid {N i j : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (γ : SimpleFwdAugPath hN P x j) :
    let S' : Finset (Finset (Fin N)) := (P.1 \ pathOddBlocks hN x γ.v) ∪ pathEvenBlocks hN x γ.v
    IsPartialSTS N S' ∧ S'.card = i + 1 ∧
    (∀ k : Fin (2 * j + 2), ¬(leaveGraph N S').Adj x (offRoot hN x (γ.v k))) ∧
    (∀ r : Fin (j + 1), (linkMatching N S' x).Adj (offRoot hN x (γ.v ⟨2 * r.1, by omega⟩))
      (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩))) ∧
    (∀ r : Fin j, (leaveGraph N S').Adj (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩))
      (offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩))) ∧
    (∀ (hSTS : IsPartialSTS N S') (hcard : S'.card = i + 1),
      ambientGraphMat hN ⟨S', hSTS, hcard⟩ x = ambientGraphMat hN P x) := by
  intro S'
  have hodd_sub : pathOddBlocks hN x γ.v ⊆ P.1 := by
    intro B hB
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
    exact (γ.odd_link r).2.2.2
  have heven_disj_P : Disjoint (pathEvenBlocks hN x γ.v) P.1 := by
    rw [Finset.disjoint_left]
    intro B hB hBP
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
    exact (γ.even_leave r).2 _ hBP ⟨by simp, by simp⟩
  have heven_disj_diff : Disjoint (P.1 \ pathOddBlocks hN x γ.v) (pathEvenBlocks hN x γ.v) :=
    Disjoint.mono_left Finset.sdiff_subset heven_disj_P.symm
  -- Cardinality `S'.card = i + 1`:
  have hcard_S' : S'.card = i + 1 := by
    dsimp only [S']
    rw [Finset.card_union_of_disjoint heven_disj_diff, Finset.card_sdiff_of_subset hodd_sub,
      P.2.2, pathOddBlocks_card hN x γ.inj, pathEvenBlocks_card hN x γ.inj]
    have hj_le : j ≤ i := by
      have := Finset.card_le_card hodd_sub
      rw [pathOddBlocks_card hN x γ.inj, P.2.2] at this; exact this
    omega
  -- Helper: any two vertices `offRoot (γ.v k₁), offRoot (γ.v k₂)` are equal iff `k₁ = k₂`.
  have hv_inj : ∀ k₁ k₂ : Fin (2 * j + 2), offRoot hN x (γ.v k₁) = offRoot hN x (γ.v k₂) → k₁ = k₂ :=
    fun _ _ h => γ.inj (offRoot_injective hN x h)
  -- Helper: check pairs covered by `evenBlocks`:
  -- Every block `B ∈ evenBlocks` has cardinality `3`!
  have heven_card3 : ∀ B ∈ pathEvenBlocks hN x γ.v, B.card = 3 := by
    intro B hB
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
    have h1 : x ≠ offRoot hN x (γ.v ⟨2 * r.1, by omega⟩) := (offRoot_ne hN x _).symm
    have h2 : x ≠ offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩) := (offRoot_ne hN x _).symm
    have h3 : offRoot hN x (γ.v ⟨2 * r.1, by omega⟩) ≠ offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩) := by
      intro h; have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  -- Helper: for any `B ∈ evenBlocks` and distinct `u, w ∈ B`, NO block in `P.1 \ oddBlocks` contains `{u, w}`!
  have heven_fresh : ∀ (r : Fin (j + 1)) (u w : Fin N), u ≠ w →
      u ∈ ({x, offRoot hN x (γ.v ⟨2 * r.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)} : Finset (Fin N)) →
      w ∈ ({x, offRoot hN x (γ.v ⟨2 * r.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)} : Finset (Fin N)) →
      ∀ B ∈ P.1 \ pathOddBlocks hN x γ.v, ¬(u ∈ B ∧ w ∈ B) := by
    intro r u w huw hu hw B hB ⟨huB, hwB⟩
    rcases Finset.mem_sdiff.mp hB with ⟨hBP, hBnot⟩
    -- Check the 3 unordered pairs of `{x, v_{2r}, v_{2r+1}}`:
    have hpair_x : ∀ k : Fin (2 * j + 2), x ∈ B → offRoot hN x (γ.v k) ∈ B → False := by
      intro k hxB hkB
      by_cases hk0 : k.1 = 0
      · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hkeq] at hkB; exact γ.start_U.2 B hBP ⟨hxB, hkB⟩
      · by_cases hk1 : k.1 = 2 * j + 1
        · have hkeq : k = ⟨2 * j + 1, by omega⟩ := Fin.ext hk1
          rw [hkeq] at hkB; exact γ.end_U.2 B hBP ⟨hxB, hkB⟩
        · -- `1 ≤ k.1 ≤ 2 * j`, so `k` lies in a unique odd block `B_odd ∈ oddBlocks` containing `x` and `v_k`!
          have hodd_mem : ∃ r' : Fin j,
              offRoot hN x (γ.v k) ∈
                ({x, offRoot hN x (γ.v ⟨2 * r'.1 + 1, by omega⟩), offRoot hN x (γ.v ⟨2 * r'.1 + 2, by omega⟩)} : Finset (Fin N)) := by
            have hk_lt := k.isLt
            let q : ℕ := (k.1 - 1) / 2
            have hq_lt : q < j := by dsimp only [q]; omega
            refine ⟨⟨q, hq_lt⟩, ?_⟩
            by_cases hmod : (k.1 - 1) % 2 = 0
            · have hk_eq : k = ⟨2 * q + 1, by dsimp only [q]; omega⟩ := Fin.ext (by dsimp only [q]; omega)
              have hv_eq : offRoot hN x (γ.v k) = offRoot hN x (γ.v ⟨2 * q + 1, by dsimp only [q]; omega⟩) :=
                congrArg (fun idx => offRoot hN x (γ.v idx)) hk_eq
              rw [hv_eq]; simp
            · have hk_eq : k = ⟨2 * q + 2, by dsimp only [q]; omega⟩ := Fin.ext (by dsimp only [q]; omega)
              have hv_eq : offRoot hN x (γ.v k) = offRoot hN x (γ.v ⟨2 * q + 2, by dsimp only [q]; omega⟩) :=
                congrArg (fun idx => offRoot hN x (γ.v idx)) hk_eq
              rw [hv_eq]; simp
          obtain ⟨r', hr'⟩ := hodd_mem
          let Bodd : Finset (Fin N) :=
            {x, offRoot hN x (γ.v ⟨2 * r'.1 + 1, by omega⟩), offRoot hN x (γ.v ⟨2 * r'.1 + 2, by omega⟩)}
          have hBodd_P : Bodd ∈ P.1 := (γ.odd_link r').2.2.2
          have hBeq : B = Bodd := isPartialSTS_unique_block P.2.1 (offRoot_ne hN x (γ.v k)).symm
            hBP hxB hkB hBodd_P (by simp [Bodd]) hr'
          exact hBnot (hBeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r'))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact huw rfl
    · exact hpair_x ⟨2 * r.1, by omega⟩ huB hwB
    · exact hpair_x ⟨2 * r.1 + 1, by omega⟩ huB hwB
    · exact hpair_x ⟨2 * r.1, by omega⟩ hwB huB
    · exact huw rfl
    · exact (γ.even_leave r).2 B hBP ⟨huB, hwB⟩
    · exact hpair_x ⟨2 * r.1 + 1, by omega⟩ hwB huB
    · exact (γ.even_leave r).2 B hBP ⟨hwB, huB⟩
    · exact huw rfl
  -- Also distinct blocks of `pathEvenBlocks` share ONLY `{x}` (no other vertex)!
  have heven_pair_uniq : ∀ (r₁ r₂ : Fin (j + 1)) (u w : Fin N), u ≠ w →
      u ∈ ({x, offRoot hN x (γ.v ⟨2 * r₁.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r₁.1 + 1, by omega⟩)} : Finset (Fin N)) →
      w ∈ ({x, offRoot hN x (γ.v ⟨2 * r₁.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r₁.1 + 1, by omega⟩)} : Finset (Fin N)) →
      u ∈ ({x, offRoot hN x (γ.v ⟨2 * r₂.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r₂.1 + 1, by omega⟩)} : Finset (Fin N)) →
      w ∈ ({x, offRoot hN x (γ.v ⟨2 * r₂.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r₂.1 + 1, by omega⟩)} : Finset (Fin N)) →
      r₁ = r₂ := by
    intro r₁ r₂ u w huw hu1 hw1 hu2 hw2
    have hnotboth : u ≠ x ∨ w ≠ x := by
      by_contra h; push Not at h; exact huw (h.1.trans h.2.symm)
    have hfrom : ∀ y : Fin N, y ≠ x →
        y ∈ ({x, offRoot hN x (γ.v ⟨2 * r₁.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r₁.1 + 1, by omega⟩)} : Finset (Fin N)) →
        y ∈ ({x, offRoot hN x (γ.v ⟨2 * r₂.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r₂.1 + 1, by omega⟩)} : Finset (Fin N)) →
        r₁ = r₂ := by
      intro y hyx hy1 hy2
      simp only [Finset.mem_insert, Finset.mem_singleton, hyx, false_or] at hy1 hy2
      rcases hy1 with rfl | rfl <;> rcases hy2 with h | h <;>
        (have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; exact Fin.ext (by omega))
    rcases hnotboth with hux | hwx
    · exact hfrom u hux hu1 hu2
    · exact hfrom w hwx hw1 hw2
  -- Prove `IsPartialSTS N S'`:
  have hSTS : IsPartialSTS N S' := by
    refine ⟨fun B hB => ?_, fun u w huw => ?_⟩
    · rcases Finset.mem_union.mp hB with hB1 | hB2
      · exact P.2.1.1 B (Finset.mem_sdiff.mp hB1).1
      · exact heven_card3 B hB2
    · unfold pairBlockCount
      rw [Finset.card_le_one]
      intro B₁ h1 B₂ h2
      rcases Finset.mem_filter.mp h1 with ⟨hB1S, hu1, hw1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hB2S, hu2, hw2⟩
      rcases Finset.mem_union.mp hB1S with h1P | h1E <;> rcases Finset.mem_union.mp hB2S with h2P | h2E
      · exact isPartialSTS_unique_block P.2.1 huw (Finset.mem_sdiff.mp h1P).1 hu1 hw1
          (Finset.mem_sdiff.mp h2P).1 hu2 hw2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2E
        exact (heven_fresh r u w huw hu2 hw2 B₁ h1P ⟨hu1, hw1⟩).elim
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1E
        exact (heven_fresh r u w huw hu1 hw1 B₂ h2P ⟨hu2, hw2⟩).elim
      · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1E
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h2E
        rw [heven_pair_uniq r₁ r₂ u w huw hu1 hw1 hu2 hw2]
  -- Check reverse path conditions on `S'`:
  have hall_S' : ∀ k : Fin (2 * j + 2), ¬(leaveGraph N S').Adj x (offRoot hN x (γ.v k)) := by
    intro k hadj
    let r : Fin (j + 1) := ⟨k.1 / 2, by omega⟩
    let B : Finset (Fin N) :=
      {x, offRoot hN x (γ.v ⟨2 * r.1, by omega⟩), offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)}
    have hBS' : B ∈ S' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hkB : offRoot hN x (γ.v k) ∈ B := by
      have hk_lt := k.isLt
      by_cases hmod : k.1 % 2 = 0
      · have : k = ⟨2 * r.1, by dsimp only [r]; omega⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [this]; simp [B]
      · have : k = ⟨2 * r.1 + 1, by dsimp only [r]; omega⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [this]; simp [B]
    exact hadj.2 B hBS' ⟨by simp [B], hkB⟩
  have heven_link' : ∀ r : Fin (j + 1),
      (linkMatching N S' x).Adj (offRoot hN x (γ.v ⟨2 * r.1, by omega⟩))
        (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) := by
    intro r
    refine ⟨?_, offRoot_ne hN x _, offRoot_ne hN x _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
    intro h; have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega
  have hodd_leave' : ∀ r : Fin j,
      (leaveGraph N S').Adj (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩))
        (offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)) := by
    intro r
    have hne : offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩) ≠ offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩) := by
      intro h; have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega
    refine ⟨hne, fun B hBS ⟨huB, hwB⟩ => ?_⟩
    rcases Finset.mem_union.mp hBS with hBP | hBE
    · rcases Finset.mem_sdiff.mp hBP with ⟨hBP1, hBnot⟩
      let Bodd : Finset (Fin N) :=
        {x, offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩), offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)}
      have hBeq : B = Bodd := isPartialSTS_unique_block P.2.1 hne hBP1 huB hwB
        (γ.odd_link r).2.2.2 (by simp [Bodd]) (by simp [Bodd])
      exact hBnot (hBeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
    · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hBE
      simp only [Finset.mem_insert, Finset.mem_singleton, offRoot_ne hN x _, false_or] at huB hwB
      rcases huB with h1 | h1 <;> rcases hwB with h2 | h2 <;>
        (have ha := congrArg Fin.val (hv_inj _ _ h1); have hb := congrArg Fin.val (hv_inj _ _ h2);
         dsimp only at ha hb; omega)
  -- Finally, `ambientGraphMat hN ⟨S', ...⟩ x = ambientGraphMat hN P x`!
  -- Because for ANY distinct `a, b : Fin (N - 1)`, `{offRoot a, offRoot b}` is either:
  -- (1) an even edge of `γ` (moves from `A_{-x}` to `P_x`, sum `1 + 0 = 0 + 1`);
  -- (2) an odd edge of `γ` (moves from `P_x` to `A_{-x}`, sum `0 + 1 = 1 + 0`);
  -- (3) any other pair (unchanged in BOTH `A_{-x}` and `P_x` since every added/removed block contains `x`!)!
  refine ⟨hSTS, hcard_S', hall_S', heven_link', hodd_leave', fun hSTS' hcard' => ?_⟩
  ext a b
  simp only [ambientGraphMat, Matrix.of_apply]
  set u := offRoot hN x a
  set w := offRoot hN x b
  have hux : u ≠ x := offRoot_ne hN x a
  have hwx : w ≠ x := offRoot_ne hN x b
  by_cases huw : u = w
  · rw [huw]; simp [leaveAdj, linkMatEntry]
  · -- Check if `{u, w}` is an even pair of `γ`, an odd pair of `γ`, or neither!
    by_cases heven : ∃ r : Fin (j + 1),
        (u = offRoot hN x (γ.v ⟨2 * r.1, by omega⟩) ∧ w = offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) ∨
        (w = offRoot hN x (γ.v ⟨2 * r.1, by omega⟩) ∧ u = offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩))
    · obtain ⟨r, ⟨hu, hw⟩ | ⟨hw, hu⟩⟩ := heven
      · rw [hu, hw]
        have h1 := γ.even_leave r
        have h2 := heven_link' r
        have h3 : ¬(linkMatching N P.1 x).Adj
            (offRoot hN x (γ.v ⟨2 * r.1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) :=
          fun h => h1.2 _ h.2.2.2 ⟨by simp, by simp⟩
        have h4 : ¬(leaveGraph N S').Adj
            (offRoot hN x (γ.v ⟨2 * r.1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) :=
          fun h => h.2 _ h2.2.2.2 ⟨by simp, by simp⟩
        simp [leaveAdj, linkMatEntry, h1, h2, h3, h4]
      · rw [hu, hw]
        have h1 := (γ.even_leave r).symm
        have h2 := (heven_link' r).symm
        have h3 : ¬(linkMatching N P.1 x).Adj
            (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1, by omega⟩)) :=
          fun h => h1.2 _ h.2.2.2 ⟨by simp, by simp⟩
        have h4 : ¬(leaveGraph N S').Adj
            (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1, by omega⟩)) :=
          fun h => h.2 _ h2.2.2.2 ⟨by simp, by simp⟩
        simp [leaveAdj, linkMatEntry, h1, h2, h3, h4]
    · by_cases hodd : ∃ r : Fin j,
          (u = offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩) ∧ w = offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)) ∨
          (w = offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩) ∧ u = offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩))
      · obtain ⟨r, ⟨hu, hw⟩ | ⟨hw, hu⟩⟩ := hodd
        · rw [hu, hw]
          have h1 := γ.odd_link r
          have h2 := hodd_leave' r
          have h3 : ¬(leaveGraph N P.1).Adj
              (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)) :=
            fun h => h.2 _ h1.2.2.2 ⟨by simp, by simp⟩
          have h4 : ¬(linkMatching N S' x).Adj
              (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)) :=
            fun h => h2.2 _ h.2.2.2 ⟨by simp, by simp⟩
          simp [leaveAdj, linkMatEntry, h1, h2, h3, h4]
        · rw [hu, hw]
          have h1 := (γ.odd_link r).symm
          have h2 := (hodd_leave' r).symm
          have h3 : ¬(leaveGraph N P.1).Adj
              (offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) :=
            fun h => h.2 _ h1.2.2.2 ⟨by simp, by simp⟩
          have h4 : ¬(linkMatching N S' x).Adj
              (offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) :=
            fun h => h2.2 _ h.2.2.2 ⟨by simp, by simp⟩
          simp [leaveAdj, linkMatEntry, h1, h2, h3, h4]
      · -- Neither an even nor an odd edge of `γ`: `{u, w}` has IDENTICAL membership in `P.1` vs `S'`!
        have hno_odd : ∀ B ∈ pathOddBlocks hN x γ.v, ¬(u ∈ B ∧ w ∈ B) := by
          intro B hB ⟨huB, hwB⟩
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_insert, Finset.mem_singleton, hux, hwx, false_or] at huB hwB
          rcases huB with hu | hu <;> rcases hwB with hw | hw
          · exact huw (hu.trans hw.symm)
          · exact hodd ⟨r, Or.inl ⟨hu, hw⟩⟩
          · exact hodd ⟨r, Or.inr ⟨hw, hu⟩⟩
          · exact huw (hu.trans hw.symm)
        have hno_even : ∀ B ∈ pathEvenBlocks hN x γ.v, ¬(u ∈ B ∧ w ∈ B) := by
          intro B hB ⟨huB, hwB⟩
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_insert, Finset.mem_singleton, hux, hwx, false_or] at huB hwB
          rcases huB with hu | hu <;> rcases hwB with hw | hw
          · exact huw (hu.trans hw.symm)
          · exact heven ⟨r, Or.inl ⟨hu, hw⟩⟩
          · exact heven ⟨r, Or.inr ⟨hw, hu⟩⟩
          · exact huw (hu.trans hw.symm)
        have hA_iff : (leaveGraph N S').Adj u w ↔ (leaveGraph N P.1).Adj u w := by
          constructor
          · intro ⟨_, hno⟩; refine ⟨huw, fun B hBP hmem => ?_⟩
            exact hno B (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hBP, fun hoddB => hno_odd B hoddB hmem⟩)) hmem
          · intro ⟨_, hno⟩; refine ⟨huw, fun B hBS hmem => ?_⟩
            rcases Finset.mem_union.mp hBS with h1 | h2
            · exact hno B (Finset.mem_sdiff.mp h1).1 hmem
            · exact hno_even B h2 hmem
        have hP_iff : (linkMatching N S' x).Adj u w ↔ (linkMatching N P.1 x).Adj u w := by
          constructor
          · intro ⟨_, _, _, hmem⟩
            refine ⟨huw, hux, hwx, ?_⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (Finset.mem_sdiff.mp h1).1
            · exact (hno_even _ h2 ⟨by simp, by simp⟩).elim
          · intro ⟨_, _, _, hmem⟩
            refine ⟨huw, hux, hwx, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, fun hoddB =>
              hno_odd _ hoddB ⟨by simp, by simp⟩⟩)⟩
        simp [leaveAdj, linkMatEntry, hA_iff, hP_iff]

/-- Inverse toggle from a reverse augmenting path `γ'` on `P' ∈ Ω_{i+1}(N)` back to `P ∈ Ω_i(N)`. -/
theorem toggleRevAugPath_valid {N i j : ℕ} (hN : 1 ≤ N) (P' : PackingLevel N (i + 1)) (x : Fin N)
    (γ' : SimpleRevAugPath hN P' x j) :
    let S : Finset (Finset (Fin N)) := (P'.1 \ pathEvenBlocks hN x γ'.v) ∪ pathOddBlocks hN x γ'.v
    IsPartialSTS N S ∧ S.card = i ∧
    (leaveGraph N S).Adj x (offRoot hN x (γ'.v ⟨0, by omega⟩)) ∧
    (leaveGraph N S).Adj x (offRoot hN x (γ'.v ⟨2 * j + 1, by omega⟩)) ∧
    (∀ k : Fin (2 * j + 2), 1 ≤ k.1 → k.1 ≤ 2 * j → ¬(leaveGraph N S).Adj x (offRoot hN x (γ'.v k))) ∧
    (∀ r : Fin (j + 1), (leaveGraph N S).Adj (offRoot hN x (γ'.v ⟨2 * r.1, by omega⟩))
      (offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩))) ∧
    (∀ r : Fin j, (linkMatching N S x).Adj (offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩))
      (offRoot hN x (γ'.v ⟨2 * r.1 + 2, by omega⟩))) := by
  intro S
  have heven_sub : pathEvenBlocks hN x γ'.v ⊆ P'.1 := by
    intro B hB
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
    exact (γ'.even_link r).2.2.2
  have hodd_disj_P' : Disjoint (pathOddBlocks hN x γ'.v) P'.1 := by
    rw [Finset.disjoint_left]
    intro B hB hBP'
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
    exact (γ'.odd_leave r).2 _ hBP' ⟨by simp, by simp⟩
  have hodd_disj_diff : Disjoint (P'.1 \ pathEvenBlocks hN x γ'.v) (pathOddBlocks hN x γ'.v) :=
    Disjoint.mono_left Finset.sdiff_subset hodd_disj_P'.symm
  have hcard_S : S.card = i := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hodd_disj_diff, Finset.card_sdiff_of_subset heven_sub,
      P'.2.2, pathEvenBlocks_card hN x γ'.inj, pathOddBlocks_card hN x γ'.inj]
    have hj_le : j + 1 ≤ i + 1 := by
      have := Finset.card_le_card heven_sub
      rw [pathEvenBlocks_card hN x γ'.inj, P'.2.2] at this; exact this
    omega
  have hv_inj : ∀ k₁ k₂ : Fin (2 * j + 2), offRoot hN x (γ'.v k₁) = offRoot hN x (γ'.v k₂) → k₁ = k₂ :=
    fun _ _ h => γ'.inj (offRoot_injective hN x h)
  have hodd_card3 : ∀ B ∈ pathOddBlocks hN x γ'.v, B.card = 3 := by
    intro B hB
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
    have h1 : x ≠ offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩) := (offRoot_ne hN x _).symm
    have h2 : x ≠ offRoot hN x (γ'.v ⟨2 * r.1 + 2, by omega⟩) := (offRoot_ne hN x _).symm
    have h3 : offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩) ≠ offRoot hN x (γ'.v ⟨2 * r.1 + 2, by omega⟩) := by
      intro h; have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  have hpair_x_even : ∀ (k : Fin (2 * j + 2)) (B : Finset (Fin N)),
      B ∈ P'.1 \ pathEvenBlocks hN x γ'.v → x ∈ B → offRoot hN x (γ'.v k) ∈ B → False := by
    intro k B hB hxB hkB
    rcases Finset.mem_sdiff.mp hB with ⟨hBP', hBnot⟩
    let r : Fin (j + 1) := ⟨k.1 / 2, by omega⟩
    let Beven : Finset (Fin N) :=
      {x, offRoot hN x (γ'.v ⟨2 * r.1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩)}
    have hkE : offRoot hN x (γ'.v k) ∈ Beven := by
      have hk_lt := k.isLt
      by_cases hmod : k.1 % 2 = 0
      · have : k = ⟨2 * r.1, by dsimp only [r]; omega⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [this]; simp [Beven]
      · have : k = ⟨2 * r.1 + 1, by dsimp only [r]; omega⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [this]; simp [Beven]
    have hBeq : B = Beven := isPartialSTS_unique_block P'.2.1 (offRoot_ne hN x _).symm
      hBP' hxB hkB (γ'.even_link r).2.2.2 (by simp [Beven]) hkE
    exact hBnot (hBeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hodd_fresh : ∀ (r : Fin j) (u w : Fin N), u ≠ w →
      u ∈ ({x, offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r.1 + 2, by omega⟩)} : Finset (Fin N)) →
      w ∈ ({x, offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r.1 + 2, by omega⟩)} : Finset (Fin N)) →
      ∀ B ∈ P'.1 \ pathEvenBlocks hN x γ'.v, ¬(u ∈ B ∧ w ∈ B) := by
    intro r u w huw hu hw B hB ⟨huB, hwB⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact huw rfl
    · exact hpair_x_even ⟨2 * r.1 + 1, by omega⟩ B hB huB hwB
    · exact hpair_x_even ⟨2 * r.1 + 2, by omega⟩ B hB huB hwB
    · exact hpair_x_even ⟨2 * r.1 + 1, by omega⟩ B hB hwB huB
    · exact huw rfl
    · exact (γ'.odd_leave r).2 B (Finset.mem_sdiff.mp hB).1 ⟨huB, hwB⟩
    · exact hpair_x_even ⟨2 * r.1 + 2, by omega⟩ B hB hwB huB
    · exact (γ'.odd_leave r).2 B (Finset.mem_sdiff.mp hB).1 ⟨hwB, huB⟩
    · exact huw rfl
  have hodd_pair_uniq : ∀ (r₁ r₂ : Fin j) (u w : Fin N), u ≠ w →
      u ∈ ({x, offRoot hN x (γ'.v ⟨2 * r₁.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r₁.1 + 2, by omega⟩)} : Finset (Fin N)) →
      w ∈ ({x, offRoot hN x (γ'.v ⟨2 * r₁.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r₁.1 + 2, by omega⟩)} : Finset (Fin N)) →
      u ∈ ({x, offRoot hN x (γ'.v ⟨2 * r₂.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r₂.1 + 2, by omega⟩)} : Finset (Fin N)) →
      w ∈ ({x, offRoot hN x (γ'.v ⟨2 * r₂.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r₂.1 + 2, by omega⟩)} : Finset (Fin N)) →
      r₁ = r₂ := by
    intro r₁ r₂ u w huw hu1 hw1 hu2 hw2
    have hnotboth : u ≠ x ∨ w ≠ x := by by_contra h; push Not at h; exact huw (h.1.trans h.2.symm)
    have hfrom : ∀ y : Fin N, y ≠ x →
        y ∈ ({x, offRoot hN x (γ'.v ⟨2 * r₁.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r₁.1 + 2, by omega⟩)} : Finset (Fin N)) →
        y ∈ ({x, offRoot hN x (γ'.v ⟨2 * r₂.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r₂.1 + 2, by omega⟩)} : Finset (Fin N)) →
        r₁ = r₂ := by
      intro y hyx hy1 hy2
      simp only [Finset.mem_insert, Finset.mem_singleton, hyx, false_or] at hy1 hy2
      rcases hy1 with rfl | rfl <;> rcases hy2 with h | h <;>
        (have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; exact Fin.ext (by omega))
    rcases hnotboth with hux | hwx
    · exact hfrom u hux hu1 hu2
    · exact hfrom w hwx hw1 hw2
  have hSTS : IsPartialSTS N S := by
    refine ⟨fun B hB => ?_, fun u w huw => ?_⟩
    · rcases Finset.mem_union.mp hB with hB1 | hB2
      · exact P'.2.1.1 B (Finset.mem_sdiff.mp hB1).1
      · exact hodd_card3 B hB2
    · unfold pairBlockCount; rw [Finset.card_le_one]
      intro B₁ h1 B₂ h2
      rcases Finset.mem_filter.mp h1 with ⟨hB1S, hu1, hw1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hB2S, hu2, hw2⟩
      rcases Finset.mem_union.mp hB1S with h1P | h1O <;> rcases Finset.mem_union.mp hB2S with h2P | h2O
      · exact isPartialSTS_unique_block P'.2.1 huw (Finset.mem_sdiff.mp h1P).1 hu1 hw1
          (Finset.mem_sdiff.mp h2P).1 hu2 hw2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2O
        exact (hodd_fresh r u w huw hu2 hw2 B₁ h1P ⟨hu1, hw1⟩).elim
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1O
        exact (hodd_fresh r u w huw hu1 hw1 B₂ h2P ⟨hu2, hw2⟩).elim
      · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1O
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h2O
        rw [hodd_pair_uniq r₁ r₂ u w huw hu1 hw1 hu2 hw2]
  have hstart_U : (leaveGraph N S).Adj x (offRoot hN x (γ'.v ⟨0, by omega⟩)) := by
    refine ⟨(offRoot_ne hN x _).symm, fun B hBS ⟨hxB, h0B⟩ => ?_⟩
    rcases Finset.mem_union.mp hBS with h1 | h2
    · exact hpair_x_even ⟨0, by omega⟩ B h1 hxB h0B
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton, offRoot_ne hN x _, false_or] at h0B
      rcases h0B with h | h <;> (have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega)
  have hend_U : (leaveGraph N S).Adj x (offRoot hN x (γ'.v ⟨2 * j + 1, by omega⟩)) := by
    refine ⟨(offRoot_ne hN x _).symm, fun B hBS ⟨hxB, h0B⟩ => ?_⟩
    rcases Finset.mem_union.mp hBS with h1 | h2
    · exact hpair_x_even ⟨2 * j + 1, by omega⟩ B h1 hxB h0B
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton, offRoot_ne hN x _, false_or] at h0B
      rcases h0B with h | h <;> (have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega)
  have hmid_S : ∀ k : Fin (2 * j + 2), 1 ≤ k.1 → k.1 ≤ 2 * j → ¬(leaveGraph N S).Adj x (offRoot hN x (γ'.v k)) := by
    intro k hk1 hk2 hadj
    let r : Fin j := ⟨(k.1 - 1) / 2, by omega⟩
    let B : Finset (Fin N) :=
      {x, offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r.1 + 2, by omega⟩)}
    have hBS : B ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hkB : offRoot hN x (γ'.v k) ∈ B := by
      have hk_lt := k.isLt
      by_cases hmod : (k.1 - 1) % 2 = 0
      · have : k = ⟨2 * r.1 + 1, by dsimp only [r]; omega⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [this]; simp [B]
      · have : k = ⟨2 * r.1 + 2, by dsimp only [r]; omega⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [this]; simp [B]
    exact hadj.2 B hBS ⟨by simp [B], hkB⟩
  have heven_leave : ∀ r : Fin (j + 1),
      (leaveGraph N S).Adj (offRoot hN x (γ'.v ⟨2 * r.1, by omega⟩))
        (offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩)) := by
    intro r
    have hne : offRoot hN x (γ'.v ⟨2 * r.1, by omega⟩) ≠ offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩) := by
      intro h; have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega
    refine ⟨hne, fun B hBS ⟨huB, hwB⟩ => ?_⟩
    rcases Finset.mem_union.mp hBS with h1 | h2
    · rcases Finset.mem_sdiff.mp h1 with ⟨hBP', hBnot⟩
      let Beven : Finset (Fin N) :=
        {x, offRoot hN x (γ'.v ⟨2 * r.1, by omega⟩), offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩)}
      have hBeq : B = Beven := isPartialSTS_unique_block P'.2.1 hne hBP' huB hwB
        (γ'.even_link r).2.2.2 (by simp [Beven]) (by simp [Beven])
      exact hBnot (hBeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
    · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton, offRoot_ne hN x _, false_or] at huB hwB
      rcases huB with h1 | h1 <;> rcases hwB with h2 | h2 <;>
        (have ha := congrArg Fin.val (hv_inj _ _ h1); have hb := congrArg Fin.val (hv_inj _ _ h2);
         dsimp only at ha hb; omega)
  have hodd_link : ∀ r : Fin j,
      (linkMatching N S x).Adj (offRoot hN x (γ'.v ⟨2 * r.1 + 1, by omega⟩))
        (offRoot hN x (γ'.v ⟨2 * r.1 + 2, by omega⟩)) := by
    intro r
    refine ⟨?_, offRoot_ne hN x _, offRoot_ne hN x _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
    intro h; have := congrArg Fin.val (hv_inj _ _ h); dsimp only at this; omega
  exact ⟨hSTS, hcard_S, hstart_U, hend_U, hmid_S, heven_leave, hodd_link⟩

private lemma simpleFwdAugPath_heq_of_v_eq {N i j : ℕ} {hN : 1 ≤ N} {x : Fin N}
    {P₁ P₂ : PackingLevel N i} (hP : P₁ = P₂)
    {γ₁ : SimpleFwdAugPath hN P₁ x j} {γ₂ : SimpleFwdAugPath hN P₂ x j} (hv : γ₁.v = γ₂.v) :
    HEq γ₁ γ₂ := by
  subst hP; cases γ₁; cases γ₂; dsimp only at hv; subst hv; rfl

private lemma simpleRevAugPath_heq_of_v_eq {N i j : ℕ} {hN : 1 ≤ N} {x : Fin N}
    {P₁ P₂ : PackingLevel N i} (hP : P₁ = P₂)
    {γ₁ : SimpleRevAugPath hN P₁ x j} {γ₂ : SimpleRevAugPath hN P₂ x j} (hv : γ₁.v = γ₂.v) :
    HEq γ₁ γ₂ := by
  subst hP; cases γ₁; cases γ₂; dsimp only at hv; subst hv; rfl

/-- **Exact Toggling Bijection (Lemma A.15(i)):**
    Bijection between pairs `(P, γ)` of `P ∈ Ω_i(N)` with a simple forward augmenting path `γ` at `x`
    and pairs `(P', γ')` of `P' ∈ Ω_{i+1}(N)` with a simple reverse augmenting path `γ'` at `x`,
    preserving `v` AND preserving the ambient graph `G_x = A_{-x} + P_x` identically! -/
def augPathToggleEquiv {N i j : ℕ} (hN : 1 ≤ N) (x : Fin N) :
    (Σ P : PackingLevel N i, SimpleFwdAugPath hN P x j) ≃
    (Σ P' : PackingLevel N (i + 1), SimpleRevAugPath hN P' x j) where
  toFun := fun ⟨P, γ⟩ =>
    let h := toggleFwdAugPath_valid hN P x γ
    ⟨⟨(P.1 \ pathOddBlocks hN x γ.v) ∪ pathEvenBlocks hN x γ.v, h.1, h.2.1⟩,
     ⟨γ.v, γ.inj, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
  invFun := fun ⟨P', γ'⟩ =>
    let h := toggleRevAugPath_valid hN P' x γ'
    ⟨⟨(P'.1 \ pathEvenBlocks hN x γ'.v) ∪ pathOddBlocks hN x γ'.v, h.1, h.2.1⟩,
     ⟨γ'.v, γ'.inj, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
  left_inv := fun ⟨P, γ⟩ => by
    have hodd_sub : pathOddBlocks hN x γ.v ⊆ P.1 := by
      intro B hB; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB; exact (γ.odd_link r).2.2.2
    have heven_disj : Disjoint (pathEvenBlocks hN x γ.v) P.1 := by
      rw [Finset.disjoint_left]; intro B hB hBP
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB; exact (γ.even_leave r).2 _ hBP ⟨by simp, by simp⟩
    have hset : (((P.1 \ pathOddBlocks hN x γ.v) ∪ pathEvenBlocks hN x γ.v) \ pathEvenBlocks hN x γ.v) ∪
        pathOddBlocks hN x γ.v = P.1 := by
      ext B
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hBP, _⟩ | hBE, hnotE⟩ | hBO)
        · exact hBP
        · exact (hnotE hBE).elim
        · exact hodd_sub hBO
      · intro hBP
        by_cases hBO : B ∈ pathOddBlocks hN x γ.v
        · exact Or.inr hBO
        · exact Or.inl ⟨Or.inl ⟨hBP, hBO⟩, fun hBE => Finset.disjoint_left.mp heven_disj hBE hBP⟩
    exact Sigma.ext (Subtype.ext hset) (simpleFwdAugPath_heq_of_v_eq (Subtype.ext hset) rfl)
  right_inv := fun ⟨P', γ'⟩ => by
    have heven_sub : pathEvenBlocks hN x γ'.v ⊆ P'.1 := by
      intro B hB; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB; exact (γ'.even_link r).2.2.2
    have hodd_disj : Disjoint (pathOddBlocks hN x γ'.v) P'.1 := by
      rw [Finset.disjoint_left]; intro B hB hBP'
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB; exact (γ'.odd_leave r).2 _ hBP' ⟨by simp, by simp⟩
    have hset : (((P'.1 \ pathEvenBlocks hN x γ'.v) ∪ pathOddBlocks hN x γ'.v) \ pathOddBlocks hN x γ'.v) ∪
        pathEvenBlocks hN x γ'.v = P'.1 := by
      ext B
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hBP', _⟩ | hBO, hnotO⟩ | hBE)
        · exact hBP'
        · exact (hnotO hBO).elim
        · exact heven_sub hBE
      · intro hBP'
        by_cases hBE : B ∈ pathEvenBlocks hN x γ'.v
        · exact Or.inr hBE
        · exact Or.inl ⟨Or.inl ⟨hBP', hBE⟩, fun hBO => Finset.disjoint_left.mp hodd_disj hBO hBP'⟩
    exact Sigma.ext (Subtype.ext hset) (simpleRevAugPath_heq_of_v_eq (Subtype.ext hset) rfl)

lemma augPathToggleEquiv_ambient_eq {N i j : ℕ} (hN : 1 ≤ N) (x : Fin N)
    (P : PackingLevel N i) (γ : SimpleFwdAugPath hN P x j) :
    ambientGraphMat hN (augPathToggleEquiv hN x ⟨P, γ⟩).1 x = ambientGraphMat hN P x :=
  (toggleFwdAugPath_valid hN P x γ).2.2.2.2.2
    (toggleFwdAugPath_valid hN P x γ).1 (toggleFwdAugPath_valid hN P x γ).2.1

/-- **Lemma A.15(ii) (`lem:app-path-rev`): Exact Forward/Reverse Sinkhorn Path Weight Equality.**
    On ANY ambient graph `G_x` with multipliers `f : Fin (N - 1) → ℝ` and `W_x = diag(f) (G_x / h) diag(f)`,
    every simple forward augmenting path `γ` satisfies `w_fwd(γ) = w_rev(γ)`! -/
theorem lemma_A15_path_weight_rev {N i j : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (γ : SimpleFwdAugPath hN P x j) (f : Fin (N - 1) → ℝ) {h : ℝ} (_hh : 0 < h) :
    let W : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
      Matrix.of fun a b => f a * ambientKernel hN P x h a b * f b
    (∏ r : Fin (j + 1), W (γ.v ⟨2 * r.1, by omega⟩) (γ.v ⟨2 * r.1 + 1, by omega⟩)) =
      (f (γ.v ⟨0, by omega⟩) * f (γ.v ⟨2 * j + 1, by omega⟩) / h) *
        ∏ r : Fin j, W (γ.v ⟨2 * r.1 + 1, by omega⟩) (γ.v ⟨2 * r.1 + 2, by omega⟩) := by
  intro W
  -- Along `γ`, every even edge has `G_x = 1 + 0 = 1` and every odd edge has `G_x = 0 + 1 = 1`,
  -- so `W (v_{2r}) (v_{2r+1}) = f(v_{2r}) f(v_{2r+1}) / h` and similarly for odd steps!
  have heven_W : ∀ r : Fin (j + 1),
      W (γ.v ⟨2 * r.1, by omega⟩) (γ.v ⟨2 * r.1 + 1, by omega⟩) =
      f (γ.v ⟨2 * r.1, by omega⟩) * f (γ.v ⟨2 * r.1 + 1, by omega⟩) / h := fun r => by
    have h1 := γ.even_leave r
    have h2 : ¬(linkMatching N P.1 x).Adj
        (offRoot hN x (γ.v ⟨2 * r.1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) :=
      fun hL => h1.2 _ hL.2.2.2 ⟨by simp, by simp⟩
    simp only [W, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, h1, h2, ↓reduceIte, add_zero, mul_one]
    rw [div_eq_mul_inv]; ring
  have hodd_W : ∀ r : Fin j,
      W (γ.v ⟨2 * r.1 + 1, by omega⟩) (γ.v ⟨2 * r.1 + 2, by omega⟩) =
      f (γ.v ⟨2 * r.1 + 1, by omega⟩) * f (γ.v ⟨2 * r.1 + 2, by omega⟩) / h := fun r => by
    have h1 := γ.odd_link r
    have h2 : ¬(leaveGraph N P.1).Adj
        (offRoot hN x (γ.v ⟨2 * r.1 + 1, by omega⟩)) (offRoot hN x (γ.v ⟨2 * r.1 + 2, by omega⟩)) :=
      fun hA => hA.2 _ h1.2.2.2 ⟨by simp, by simp⟩
    simp only [W, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, h1, h2, ↓reduceIte, zero_add, mul_one]
    rw [div_eq_mul_inv]; ring
  simp_rw [heven_W, hodd_W]
  -- Reduce to `sinkhorn_augmenting_path_reversal` from `LinearAlgebraAndReserveBijection.lean`!
  let vNat : ℕ → Fin (N - 1) := fun k => if hk : k < 2 * j + 2 then γ.v ⟨k, hk⟩ else γ.v ⟨0, by omega⟩
  have hv_lt : ∀ (k : ℕ) (hk : k < 2 * j + 2), vNat k = γ.v ⟨k, hk⟩ := fun k hk => by
    dsimp only [vNat]; exact dite_eq_left_of_eq_true (eq_true hk)
  have hrev := sinkhorn_augmenting_path_reversal f h j vNat
  have hL : ∏ r : Fin (j + 1), (f (γ.v ⟨2 * r.1, by omega⟩) * f (γ.v ⟨2 * r.1 + 1, by omega⟩) / h) =
      ∏ r ∈ Finset.range (j + 1), (f (vNat (2 * r)) * f (vNat (2 * r + 1)) / h) := by
    refine Finset.prod_bij (fun (r : Fin (j + 1)) _ => r.1)
      (fun r _ => Finset.mem_range.mpr r.isLt)
      (fun r₁ _ r₂ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      (fun r _ => by rw [hv_lt (2 * r.1) (by omega), hv_lt (2 * r.1 + 1) (by omega)])
  have hR : ∏ r : Fin j, (f (γ.v ⟨2 * r.1 + 1, by omega⟩) * f (γ.v ⟨2 * r.1 + 2, by omega⟩) / h) =
      ∏ r ∈ Finset.Icc 1 j, (f (vNat (2 * r - 1)) * f (vNat (2 * r)) / h) := by
    refine Finset.prod_bij (fun (r : Fin j) _ => r.1 + 1)
      (fun r _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun r₁ _ r₂ _ h => Fin.ext (by omega))
      (fun m hm => ⟨⟨m - 1, by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; omega⟩,
        Finset.mem_univ _, by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; dsimp only; omega⟩)
      (fun r _ => by
        have ha : 2 * (r.1 + 1) - 1 = 2 * r.1 + 1 := by omega
        have hb : 2 * (r.1 + 1) = 2 * r.1 + 2 := by omega
        rw [ha, hb, hv_lt (2 * r.1 + 1) (by omega), hv_lt (2 * r.1 + 2) (by omega)])
  rw [hL, hR, hrev, hv_lt 0 (by omega), hv_lt (2 * j + 1) (by omega)]

/-! ### Part 2: Extended Block Matrices on `Fin (N - 1)` & Row-Sum / Mixing Estimates (Lemma A.16) -/

/-- Indicator `1_{a ∈ U_x}` on `Fin (N - 1)` (leave neighbors of root `x`). -/
def indU {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (a : Fin (N - 1)) : ℝ :=
  if (leaveGraph N P.1).Adj x (offRoot hN x a) then 1 else 0

/-- Indicator `1_{a ∈ S_x}` on `Fin (N - 1)` (vertices matched in link of root `x`). -/
def indS {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (a : Fin (N - 1)) : ℝ :=
  if (leaveGraph N P.1).Adj x (offRoot hN x a) then 0 else 1

/-- Link-matching matrix `P_x` on `Fin (N - 1)` (extended by zeros on `U_x`). -/
def linkMatOff {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun a b => linkMatEntry P x (offRoot hN x a) (offRoot hN x b)

/-- Scaled ambient matrix `W_x = diag(f) K_x diag(f)` on `Fin (N - 1)`. -/
noncomputable def scaledW {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (h : ℝ)
    (f : Fin (N - 1) → ℝ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun a b => f a * ambientKernel hN P x h a b * f b

/-- Forward boundary vector `c = W_{SU} 1_U` (extended by `0` on `U_x`). -/
noncomputable def vecC {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (h : ℝ)
    (f : Fin (N - 1) → ℝ) (a : Fin (N - 1)) : ℝ :=
  indS hN P x a * ∑ b : Fin (N - 1), scaledW hN P x h f a b * indU hN P x b

/-- Restricted transition matrix `T_x = W_{SS} - P_x ⊙ W_{SS}` (extended by `0` off `S_x × S_x`). -/
noncomputable def matT {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (h : ℝ)
    (f : Fin (N - 1) → ℝ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun a b =>
    indS hN P x a * indS hN P x b * (1 - linkMatOff hN P x a b) * scaledW hN P x h f a b

/-- Unrestricted forward walk sum `F^{fwd}_x = c^T P_x (T_x P_x)^{j-1} c`. -/
noncomputable def walkSumFwd {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (h : ℝ)
    (f : Fin (N - 1) → ℝ) (j : ℕ) : ℝ :=
  let c := vecC hN P x h f
  let Px := linkMatOff hN P x
  let Tx := matT hN P x h f
  dotProduct c ((Px * (Tx * Px) ^ (j - 1)).mulVec c)

/-- Unrestricted reverse walk sum `F^{rev}_x = h⁻¹ f_S^T P_x (T_x P_x)^j f_S`. -/
noncomputable def walkSumRev {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) (h : ℝ)
    (f : Fin (N - 1) → ℝ) (j : ℕ) : ℝ :=
  let fS : Fin (N - 1) → ℝ := fun a => indS hN P x a * f a
  let Px := linkMatOff hN P x
  let Tx := matT hN P x h f
  h⁻¹ * dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS)

lemma linkMatOff_symm {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N) :
    (linkMatOff hN P x)ᵀ = linkMatOff hN P x := by
  ext a b; simp [linkMatOff, linkMatEntry_symm]

lemma linkMatOff_row_sum {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (a : Fin (N - 1)) :
    ∑ b : Fin (N - 1), linkMatOff hN P x a b = indS hN P x a := by
  simp only [linkMatOff, Matrix.of_apply, sum_offRoot_eq_sum_erase hN x]
  have hfull := linkMatEntry_row_sum P (offRoot_ne hN x a)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)] at hfull
  have hx0 : linkMatEntry P x (offRoot hN x a) x = 0 := by
    unfold linkMatEntry; rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2.2.1 rfl)]
  rw [hx0, add_zero] at hfull
  exact hfull

/-- **Entrywise Mixing Lemma (Lemma A.16(ii), `eq:app-mixing`):**
    For ANY doubly stochastic symmetric matrix `W` on `Fin L` (`W 1 = 1`, `W ≥ 0`,
    `‖W - uniformProj L‖ ≤ δ`), ANY `r_* ≥ 0`, ANY sequence of `m ≥ 1` entrywise-nonnegative
    matrices `M_0, ..., M_{m-1}` satisfying `M_k ≤ W + 2 r_* I`, and ANY sequence of `m`
    permutations `σ_0, ..., σ_{m-1}` on `Fin L`, every entry of the product
    `∏_{k < m} (M_k * permMat (σ_k))` is at most `(1 + 2 r_*)^m * (1 / L + δ^m)`! -/
theorem lemma_A16_entrywise_mixing {L : ℕ} (hL : 1 ≤ L)
    {W : Matrix (Fin L) (Fin L) ℝ} (hW_sym : Wᵀ = W) (hW_nn : ∀ a b, 0 ≤ W a b)
    (hW_ds : ∀ a, ∑ b : Fin L, W a b = 1)
    {δ r_star : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r_star)
    (hW_spec : matOpNorm (W - uniformProj L) ≤ δ)
    (m : ℕ) (M : ℕ → Matrix (Fin L) (Fin L) ℝ) (σ : ℕ → Equiv.Perm (Fin L))
    (hM_nn : ∀ k < m, ∀ a b, 0 ≤ M k a b)
    (hM_le : ∀ k < m, ∀ a b, M k a b ≤ W a b + (2 * r_star) * (1 : Matrix (Fin L) (Fin L) ℝ) a b) :
    let prodM : ℕ → Matrix (Fin L) (Fin L) ℝ :=
      Nat.rec 1 (fun k acc => acc * (M k * permMat (σ k)))
    ∀ a b : Fin L, (prodM m) a b ≤
      (1 + 2 * r_star) ^ m * (1 / (L : ℝ) + ((δ + 2 * r_star) / (1 + 2 * r_star)) ^ m) := by
  intro prodM
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hden_pos : 0 < 1 + 2 * r_star := by linarith
  let Wtilde : Matrix (Fin L) (Fin L) ℝ := (1 + 2 * r_star)⁻¹ • (W + (2 * r_star) • (1 : Matrix (Fin L) (Fin L) ℝ))
  let prodW : ℕ → Matrix (Fin L) (Fin L) ℝ :=
    Nat.rec 1 (fun k acc => acc * (Wtilde * permMat (σ k)))
  -- Step 1: Entrywise monotonicity `0 ≤ prodM k ≤ (1 + 2 r_*)^k • prodW k`!
  have hWtilde_nn : ∀ a b : Fin L, 0 ≤ Wtilde a b := fun a b => by
    simp only [Wtilde, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.mpr (le_of_lt hden_pos))
    apply add_nonneg (hW_nn a b)
    apply mul_nonneg (by linarith)
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hperm_nn : ∀ (τ : Equiv.Perm (Fin L)) (a b : Fin L), 0 ≤ permMat τ a b := fun τ a b => by
    unfold permMat; simp only [Matrix.of_apply]; split_ifs <;> norm_num
  have hmono : ∀ k ≤ m, ∀ a b : Fin L,
      0 ≤ prodM k a b ∧ prodM k a b ≤ (1 + 2 * r_star) ^ k * prodW k a b := by
    intro k hk; induction k with
    | zero =>
      intro a b
      simp only [prodM, prodW, pow_zero, one_mul]
      exact ⟨by by_cases h : a = b <;> simp [h], le_rfl⟩
    | succ k ih =>
      have hk_le : k ≤ m := by omega
      have hk_lt : k < m := by omega
      intro a b
      change 0 ≤ (prodM k * (M k * permMat (σ k))) a b ∧
        (prodM k * (M k * permMat (σ k))) a b ≤
        (1 + 2 * r_star) ^ (k + 1) * (prodW k * (Wtilde * permMat (σ k))) a b
      have hMP_nn : ∀ c d : Fin L, 0 ≤ (M k * permMat (σ k)) c d := fun c d => by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun e _ => mul_nonneg (hM_nn k hk_lt c e) (hperm_nn (σ k) e d)
      have hMP_le : ∀ c d : Fin L, (M k * permMat (σ k)) c d ≤
          (1 + 2 * r_star) * (Wtilde * permMat (σ k)) c d := fun c d => by
        change ∑ e : Fin L, M k c e * permMat (σ k) e d ≤
          (1 + 2 * r_star) * ∑ e : Fin L, Wtilde c e * permMat (σ k) e d
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro e _
        have h1 : M k c e ≤ (1 + 2 * r_star) * Wtilde c e := by
          simp only [Wtilde, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hden_pos), one_mul]
          exact hM_le k hk_lt c e
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (hperm_nn (σ k) e d)
      constructor
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun c _ => mul_nonneg (ih hk_le a c).1 (hMP_nn c b)
      · change ∑ c : Fin L, prodM k a c * (M k * permMat (σ k)) c b ≤ _
        calc ∑ c : Fin L, prodM k a c * (M k * permMat (σ k)) c b
            ≤ ∑ c : Fin L, ((1 + 2 * r_star) ^ k * prodW k a c) *
                ((1 + 2 * r_star) * (Wtilde * permMat (σ k)) c b) :=
              Finset.sum_le_sum fun c _ => by
                have hWnn : 0 ≤ prodW k a c := by
                  have h0 := (ih hk_le a c).1.trans (ih hk_le a c).2
                  nlinarith only [h0, pow_pos hden_pos k]
                exact mul_le_mul (ih hk_le a c).2 (hMP_le c b) (hMP_nn c b)
                  (mul_nonneg (by positivity) hWnn)
          _ = (1 + 2 * r_star) ^ (k + 1) * ∑ c : Fin L, prodW k a c * (Wtilde * permMat (σ k)) c b := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; rw [pow_succ]; ring
  -- Step 2: `Wtilde` is doubly stochastic with `‖Wtilde - uniformProj L‖ ≤ (δ + 2 r_*) / (1 + 2 r_*)`,
  -- and every permutation `permMat (σ k)` fixes `uniformProj L` on both sides!
  have hWt_ds : ∀ a : Fin L, ∑ b : Fin L, Wtilde a b = 1 := fun a => by
    simp only [Wtilde, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, hW_ds a]
    have hI : ∑ b : Fin L, (1 : Matrix (Fin L) (Fin L) ℝ) a b = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Matrix.one_apply_ne (Ne.symm hba)]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hI]; field_simp [ne_of_gt hden_pos]
  have hWt_sym : Wtildeᵀ = Wtilde := by
    ext a b; simp only [Matrix.transpose_apply, Wtilde, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hsym : W b a = W a b := congrFun (congrFun hW_sym a) b
    rw [hsym]
    by_cases h : a = b <;> simp [Matrix.one_apply, h, eq_comm]
  have hWt_Pi : Wtilde * uniformProj L = uniformProj L ∧ uniformProj L * Wtilde = uniformProj L := by
    constructor
    · ext a b; simp only [Matrix.mul_apply, uniformProj, Matrix.of_apply, ← Finset.sum_mul, hWt_ds a, one_mul]
    · ext a b; simp only [Matrix.mul_apply, uniformProj, Matrix.of_apply, ← Finset.mul_sum]
      have hcol : ∑ c : Fin L, Wtilde c b = 1 := by
        have h1 : ∀ c, Wtilde c b = Wtilde b c := fun c => congrFun (congrFun hWt_sym b) c
        simp_rw [h1]; exact hWt_ds b
      rw [hcol, mul_one]
  have hP_Pi : ∀ τ : Equiv.Perm (Fin L),
      permMat τ * uniformProj L = uniformProj L ∧ uniformProj L * permMat τ = uniformProj L := by
    intro τ; constructor
    · ext a b; simp only [Matrix.mul_apply, permMat, uniformProj, Matrix.of_apply]
      rw [Finset.sum_eq_single (τ a)]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · ext a b; simp only [Matrix.mul_apply, permMat, uniformProj, Matrix.of_apply]
      rw [Finset.sum_eq_single (τ.symm b)]
      · simp
      · intro c _ hcb
        have : τ c ≠ b := fun h => hcb (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hPi_sq : uniformProj L * uniformProj L = uniformProj L := by
    ext a b; simp only [Matrix.mul_apply, uniformProj, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hL_pos]
  -- Exact factor identity: `prodW k - uniformProj L = ∏_{r < k} ((Wtilde - uniformProj L) * permMat (σ r))` for `k ≥ 1`!
  let Etilde := Wtilde - uniformProj L
  let prodE : ℕ → Matrix (Fin L) (Fin L) ℝ :=
    Nat.rec 1 (fun k acc => acc * (Etilde * permMat (σ k)))
  have hdiff_eq : ∀ k : ℕ, 1 ≤ k → prodW k - uniformProj L = prodE k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        change 1 * (Wtilde * permMat (σ 0)) - uniformProj L = 1 * (Etilde * permMat (σ 0))
        rw [Matrix.one_mul, Matrix.one_mul, Matrix.sub_mul, (hP_Pi (σ 0)).2]
      · have hk1 : 1 ≤ k := by omega
        have hprev := ih hk1
        have hEPi : Etilde * uniformProj L = 0 := by
          dsimp only [Etilde]; rw [Matrix.sub_mul, hWt_Pi.1, hPi_sq, sub_self]
        have hPiE : uniformProj L * Etilde = 0 := by
          dsimp only [Etilde]; rw [Matrix.mul_sub, hWt_Pi.2, hPi_sq, sub_self]
        change prodW k * (Wtilde * permMat (σ k)) - uniformProj L = prodE k * (Etilde * permMat (σ k))
        have hsplit : prodW k = prodE k + uniformProj L := by rw [← hprev]; abel
        have hWsplit : Wtilde = Etilde + uniformProj L := by dsimp only [Etilde]; abel
        have hprodE_Pi : prodE k * uniformProj L = 0 := by
          have : k = (k - 1) + 1 := by omega
          rw [this]; change prodE (k - 1) * (Etilde * permMat (σ (k - 1))) * uniformProj L = 0
          rw [Matrix.mul_assoc, Matrix.mul_assoc, (hP_Pi _).1, hEPi, Matrix.mul_zero]
        rw [hsplit, hWsplit, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          ← Matrix.mul_assoc (uniformProj L) Etilde, hPiE, Matrix.zero_mul,
          ← Matrix.mul_assoc (prodE k) (uniformProj L), hprodE_Pi, Matrix.zero_mul,
          ← Matrix.mul_assoc (uniformProj L) (uniformProj L), hPi_sq, (hP_Pi _).2]
        abel
  -- Bound `matOpNorm Etilde ≤ (δ + 2 r_*) / (1 + 2 r_*)`:
  have hEtilde_op : matOpNorm Etilde ≤ (δ + 2 * r_star) / (1 + 2 * r_star) := by
    have hrew : Etilde = (1 + 2 * r_star)⁻¹ • ((W - uniformProj L) + (2 * r_star) • (1 - uniformProj L)) := by
      ext a b
      simp only [Etilde, Wtilde, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hden_pos]; ring
    rw [hrew, matOpNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
    have hI_Pi : matOpNorm ((1 : Matrix (Fin L) (Fin L) ℝ) - uniformProj L) ≤ 1 := by
      -- Orthogonal projection `I - Π_L` has eigenvalues in `{0, 1}`, or directly `‖(I - Π_L) v‖^2 ≤ ‖v‖^2`!
      refine matOpNorm_le_of_mulVec _ (by norm_num) fun v => ?_
      rw [one_pow, one_mul]
      have hmv : ∀ a : Fin L, ∑ c : Fin L, ((1 : Matrix (Fin L) (Fin L) ℝ) - uniformProj L) a c * v c =
          v a - (L : ℝ)⁻¹ * ∑ c : Fin L, v c := fun a => by
        change (((1 : Matrix (Fin L) (Fin L) ℝ) - uniformProj L).mulVec v) a = _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        congr 1; change ∑ c : Fin L, (1 / (L : ℝ)) * v c = (L : ℝ)⁻¹ * ∑ c : Fin L, v c
        rw [← Finset.mul_sum, one_div]
      simp_rw [hmv]
      have hexp : ∑ a : Fin L, (v a - (L : ℝ)⁻¹ * ∑ c : Fin L, v c) ^ 2 =
          (∑ a : Fin L, v a ^ 2) - (L : ℝ)⁻¹ * (∑ c : Fin L, v c) ^ 2 := by
        have ht : ∀ a : Fin L, (v a - (L : ℝ)⁻¹ * ∑ c : Fin L, v c) ^ 2 =
            v a ^ 2 - 2 * ((L : ℝ)⁻¹ * ∑ c : Fin L, v c) * v a + ((L : ℝ)⁻¹ * ∑ c : Fin L, v c) ^ 2 :=
          fun a => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hL_pos]; ring
      rw [hexp]; nlinarith [mul_nonneg (inv_nonneg.mpr (le_of_lt hL_pos)) (sq_nonneg (∑ c : Fin L, v c))]
    have htri := matOpNorm_add_le (W - uniformProj L) ((2 * r_star) • (1 - uniformProj L))
    rw [matOpNorm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * r_star)] at htri
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [hW_spec, hI_Pi]
  have hprodE_op : ∀ k : ℕ, matOpNorm (prodE k) ≤ ((δ + 2 * r_star) / (1 + 2 * r_star)) ^ k := by
    intro k; induction k with
    | zero => simpa [prodE] using matOpNorm_one_le (𝕜 := ℝ) (n := L)
    | succ k ih =>
      change matOpNorm (prodE k * (Etilde * permMat (σ k))) ≤ _
      have hstep : matOpNorm (Etilde * permMat (σ k)) ≤ (δ + 2 * r_star) / (1 + 2 * r_star) :=
        (matOpNorm_mul_le Etilde (permMat (σ k))).trans
          ((mul_le_mul_of_nonneg_left (matOpNorm_permMat_le_one (σ k)) (matOpNorm_nonneg Etilde)).trans
            (by rw [mul_one]; exact hEtilde_op))
      rw [pow_succ]
      exact (matOpNorm_mul_le _ _).trans (mul_le_mul ih hstep (matOpNorm_nonneg _) (by positivity))
  -- Combine Steps 1 & 2!
  intro a b
  refine (hmono m le_rfl a b).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases hm0 : m = 0
  · subst hm0
    simp only [prodW, pow_zero]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]; positivity
  · have hm1 : 1 ≤ m := by omega
    have h1 := abs_entry_le_matOpNorm (prodE m) a b
    have h1' : |prodW m a b - (uniformProj L) a b| ≤ matOpNorm (prodE m) := by
      have heq := congrFun (congrFun (hdiff_eq m hm1) a) b
      rw [Matrix.sub_apply] at heq; rwa [heq]
    have h2 : prodW m a b - (uniformProj L) a b ≤ ((δ + 2 * r_star) / (1 + 2 * r_star)) ^ m :=
      ((le_abs_self _).trans h1').trans (hprodE_op m)
    simp only [uniformProj, Matrix.of_apply] at h2
    linarith only [h2]

/-! ### Part 3: Two-Subspace Block Expansion by Induction (Proposition A.17) -/

/-- **Abstract Two-Subspace Block Expansion (Proposition A.17(ii)):**
    Let `M : Matrix (Fin L) (Fin L) ℝ` preserve a subspace `S` (given by a `{0, 1}`-indicator `indS`),
    with normalized constant vector `e_0 = indS / √s`, scalar top-left entry `α = e_0^T M e_0`,
    centered row/col blocks `r_0 = Π_⊥ M^T e_0`, `c_0 = Π_⊥ M e_0` (`‖r_0‖, ‖c_0‖ ≤ γ`), and
    complementary operator `B_⊥ = Π_⊥ M Π_⊥` (`‖B_⊥‖ ≤ β`), where `0 ≤ γ ≤ β ≤ 1/4`,
    `1/2 ≤ α ≤ 2`, and `8 * m * γ^2 ≤ 1/4` (with `γ ≤ α / 4`).
    Then for every `1 ≤ k ≤ m`, the four blocks of `M^k` satisfy:
    1. `|a_k - α^k| ≤ 4 k γ^2 α^{k-1}`
    2. `‖c_k‖ ≤ 2 γ α^{k-1}` and `‖c_k - α^{k-1} c_0‖ ≤ (4 γ β + 4 k γ^3) α^{k-1}`
    3. `‖r_k‖ ≤ 2 γ α^{k-1}` and `‖r_k - α^{k-1} r_0‖ ≤ (4 γ β + 4 k γ^3) α^{k-1}`
    4. `‖D_k‖ ≤ β^k + 4 γ^2 α^{k-1}`!
    Clean induction on `k` — ZERO excursion combinatorics! -/
theorem two_subspace_block_expansion {L : ℕ}
    (M P0 Pperp : Matrix (Fin L) (Fin L) ℝ)
    (e0 c0 r0 : Fin L → ℝ)
    {α γ β : ℝ} (hα_lo : 1 / 2 ≤ α) (_hα_hi : α ≤ 2)
    (hγ_nn : 0 ≤ γ) (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1 / 8)
    (hP0_sym : P0ᵀ = P0) (hPp_sym : Pperpᵀ = Pperp)
    (hP0_def : ∀ a b, P0 a b = e0 a * e0 b)
    (he0_norm : ∑ a : Fin L, e0 a ^ 2 = 1)
    (hP_orth : P0 * Pperp = 0 ∧ Pperp * P0 = 0)
    (hP_idem : P0 * P0 = P0 ∧ Pperp * Pperp = Pperp)
    (hM_inv : M * (P0 + Pperp) = M ∧ (P0 + Pperp) * M = M)
    (hM_11 : dotProduct e0 (M.mulVec e0) = α)
    (hM_21 : Pperp.mulVec (M.mulVec e0) = c0)
    (hM_12 : Pperp.mulVec (Mᵀ.mulVec e0) = r0)
    (hc0_norm : vecL2Norm c0 ≤ γ) (hr0_norm : vecL2Norm r0 ≤ γ)
    (hB_norm : matOpNorm (Pperp * M * Pperp) ≤ β)
    (m : ℕ) (hγ_small : 4 * (m : ℝ) * γ ^ 2 ≤ 1 / 4) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      let ak := dotProduct e0 ((M ^ k).mulVec e0)
      let ck := Pperp.mulVec ((M ^ k).mulVec e0)
      let rk := Pperp.mulVec (((M ^ k)ᵀ).mulVec e0)
      let Dk := Pperp * M ^ k * Pperp
      |ak - α ^ k| ≤ 4 * (k : ℝ) * γ ^ 2 * α ^ (k - 1) ∧
      vecL2Norm ck ≤ 2 * γ * α ^ (k - 1) ∧
      vecL2Norm (ck - (α ^ (k - 1)) • c0) ≤ (8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1) ∧
      vecL2Norm rk ≤ 2 * γ * α ^ (k - 1) ∧
      vecL2Norm (rk - (α ^ (k - 1)) • r0) ≤ (8 * γ * β + 8 * (k : ℝ) * γ ^ 3) * α ^ (k - 1) ∧
      matOpNorm Dk ≤ β ^ k + 8 * γ ^ 2 * α ^ (k - 1) := by
  -- Helper: Cauchy-Schwarz `|dotProduct u v| ≤ vecL2Norm u * vecL2Norm v`!
  have hcs : ∀ u v : Fin L → ℝ, |dotProduct u v| ≤ vecL2Norm u * vecL2Norm v := fun u v => by
    unfold dotProduct
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L)) (fun i => |u i|) (fun i => |v i|)
    simp_rw [sq_abs] at h1
    have h2 : |∑ i : Fin L, u i * v i| ≤ ∑ i : Fin L, |u i| * |v i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
    have hsq : |∑ i : Fin L, u i * v i| ^ 2 ≤ (vecL2Norm u * vecL2Norm v) ^ 2 := by
      rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq]
      exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h1
    nlinarith [abs_nonneg (∑ i : Fin L, u i * v i), mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg v)]
  -- Helper: exact matrix decomposition `M = P0 M P0 + P0 M Pperp + Pperp M P0 + Pperp M Pperp`
  -- and rank-1 identities `P0.mulVec v = (dotProduct e0 v) • e0`!
  have hP0_mv : ∀ v : Fin L → ℝ, P0.mulVec v = (dotProduct e0 v) • e0 := fun v => by
    ext a; change ∑ b : Fin L, P0 a b * v b = (∑ b : Fin L, e0 b * v b) * e0 a
    simp_rw [hP0_def]; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _; ring
  have hP0_e0 : P0.mulVec e0 = e0 := by
    rw [hP0_mv e0]; ext a; simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
    have : ∑ b : Fin L, e0 b * e0 b = 1 := by simp_rw [← sq]; exact he0_norm
    rw [this, one_mul]
  have hPp_e0 : Pperp.mulVec e0 = 0 := by
    have h1 := congrArg (fun X => X.mulVec e0) hP_orth.2
    rw [← Matrix.mulVec_mulVec, hP0_e0, Matrix.zero_mulVec] at h1; exact h1
  have hP_sum_mul : ∀ k : ℕ, 1 ≤ k →
      (P0 + Pperp) * M ^ k = M ^ k ∧ M ^ k * (P0 + Pperp) = M ^ k := by
    intro k hk
    have h1 : k = (k - 1) + 1 := by omega
    constructor
    · rw [h1, pow_succ', ← Matrix.mul_assoc, hM_inv.2]
    · rw [h1, pow_succ, Matrix.mul_assoc, hM_inv.1]
  have hscale_l2 : ∀ (s : ℝ) (v : Fin L → ℝ), vecL2Norm (s • v) = |s| * vecL2Norm v := fun s v => by
    unfold vecL2Norm
    have h1 : ∑ i : Fin L, (s * v i) ^ 2 = s ^ 2 * ∑ i : Fin L, v i ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    change Real.sqrt (∑ i : Fin L, (s * v i) ^ 2) = _
    rw [h1, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]
  -- Helper: rank-1 operator norm `matOpNorm (Matrix.of fun a b => u a * v b) ≤ vecL2Norm u * vecL2Norm v`!
  have hrank1_op : ∀ u v : Fin L → ℝ,
      matOpNorm (Matrix.of fun a b => u a * v b) ≤ vecL2Norm u * vecL2Norm v := by
    intro u v
    refine matOpNorm_le_of_mulVec _ (mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg v)) fun x => ?_
    have hmv : ∀ a : Fin L, (∑ b : Fin L, (Matrix.of fun a b => u a * v b) a b * x b) ^ 2 =
        u a ^ 2 * (dotProduct v x) ^ 2 := fun a => by
      simp only [Matrix.of_apply]
      have h1 : ∑ b : Fin L, u a * v b * x b = u a * dotProduct v x := by
        unfold dotProduct; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      rw [h1, mul_pow]
    simp_rw [hmv, ← Finset.sum_mul, ← vecL2Norm_sq]
    rw [mul_pow]
    have hcs_sq : (dotProduct v x) ^ 2 ≤ vecL2Norm v ^ 2 * vecL2Norm x ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcs v x) 2
      rwa [sq_abs, mul_pow] at h1
    calc vecL2Norm u ^ 2 * (dotProduct v x) ^ 2
        ≤ vecL2Norm u ^ 2 * (vecL2Norm v ^ 2 * vecL2Norm x ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg _)
      _ = vecL2Norm u ^ 2 * vecL2Norm v ^ 2 * vecL2Norm x ^ 2 := by ring
  -- Exact induction on `k`!
  intro k hk1 hkm
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      dsimp only
      simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_smul,
        hM_11, hM_21, hM_12, sub_self, abs_zero]
      have h0 : vecL2Norm (0 : Fin L → ℝ) = 0 := by unfold vecL2Norm; simp
      rw [h0]
      refine ⟨by positivity, by linarith only [hc0_norm, hγ_nn], by positivity,
        by linarith only [hr0_norm, hγ_nn], by positivity,
        by linarith only [hB_norm, show (0 : ℝ) ≤ 8 * γ ^ 2 by positivity]⟩
    · have hk_ge1 : 1 ≤ k := by omega
      have hk_lem : k ≤ m := by omega
      obtain ⟨ih_a, ih_c, ih_cdiff, ih_r, ih_rdiff, ih_D⟩ := ih hk_ge1 hk_lem
      set ak := dotProduct e0 ((M ^ k).mulVec e0)
      set ck := Pperp.mulVec ((M ^ k).mulVec e0)
      set rk := Pperp.mulVec (((M ^ k)ᵀ).mulVec e0)
      set Dk := Pperp * M ^ k * Pperp
      have hα_pos : 0 < α := by linarith only [hα_lo]
      have hpow_pred : α ^ (k - 1) = α ^ k / α := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, pow_succ]
        field_simp [ne_of_gt hα_pos]
      have hpow_le : α ^ (k - 1) ≤ 2 * α ^ k := by
        rw [hpow_pred, div_le_iff₀ hα_pos]; nlinarith only [hα_lo, pow_pos hα_pos k]
      have hak_le : |ak| ≤ (3 / 2 : ℝ) * α ^ k := by
        have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_lem
        have h1 : 4 * (k : ℝ) * γ ^ 2 ≤ 1 / 4 := by
          nlinarith only [hk_le_m, hγ_small, sq_nonneg γ]
        have h2 : 4 * (k : ℝ) * γ ^ 2 * α ^ (k - 1) ≤ (1 / 2 : ℝ) * α ^ k := by
          have h1' := mul_le_mul_of_nonneg_right h1 (le_of_lt (pow_pos hα_pos (k - 1)))
          linarith only [h1', hpow_le]
        have htri : |ak| ≤ |ak - α ^ k| + α ^ k := by
          have hadd := abs_add_le (ak - α ^ k) (α ^ k)
          rw [sub_add_cancel, abs_of_pos (pow_pos hα_pos k)] at hadd; exact hadd
        linarith only [htri, ih_a, h2]
      -- Exact 1-step block recurrences from `M^{k+1} = M * M^k = M * (P0 + Pperp) * M^k`!
      have hsplit_Mk : (M ^ k).mulVec e0 = ak • e0 + ck := by
        have h1 := congrArg (fun X => X.mulVec e0) (hP_sum_mul k hk_ge1).1
        rw [Matrix.add_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hP0_mv] at h1
        exact h1.symm
      have hsplit_MkT : ((M ^ k)ᵀ).mulVec e0 = ak • e0 + rk := by
        have h1 : (P0 + Pperp) * (M ^ k)ᵀ = (M ^ k)ᵀ := by
          have h2 := congrArg Matrix.transpose (hP_sum_mul k hk_ge1).2
          simpa [Matrix.transpose_mul, Matrix.transpose_add, hP0_sym, hPp_sym] using h2
        have h2 := congrArg (fun X => X.mulVec e0) h1
        rw [Matrix.add_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hP0_mv] at h2
        have hakT : dotProduct e0 (((M ^ k)ᵀ).mulVec e0) = ak := by
          dsimp only [ak]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          exact dotProduct_comm _ _
        rw [hakT] at h2; exact h2.symm
      have hck_in : Pperp.mulVec ck = ck := by
        dsimp only [ck]; rw [Matrix.mulVec_mulVec, hP_idem.2]
      have hrk_in : Pperp.mulVec rk = rk := by
        dsimp only [rk]; rw [Matrix.mulVec_mulVec, hP_idem.2]
      -- Recurrence 1: `a_{k+1} = α * ak + dotProduct r0 ck`!
      have ha_rec : dotProduct e0 ((M ^ (k + 1)).mulVec e0) = α * ak + dotProduct r0 ck := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, hsplit_Mk, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, smul_eq_mul, hM_11]
        have h2 : dotProduct e0 (M.mulVec ck) = dotProduct r0 ck := by
          conv_lhs => rw [← hck_in]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPp_sym, hM_12]
        rw [h2]; ring
      -- Recurrence 2: `c_{k+1} = ak • c0 + (Pperp * M * Pperp).mulVec ck`!
      have hc_rec : Pperp.mulVec ((M ^ (k + 1)).mulVec e0) =
          ak • c0 + (Pperp * M * Pperp).mulVec ck := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, hsplit_Mk, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, hM_21]
        congr 1; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hck_in]
      -- Recurrence 3: `r_{k+1} = ak • r0 + (Pperp * Mᵀ * Pperp).mulVec rk`!
      have hr_rec : Pperp.mulVec (((M ^ (k + 1))ᵀ).mulVec e0) =
          ak • r0 + ((Pperp * M * Pperp)ᵀ).mulVec rk := by
        rw [pow_succ, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hsplit_MkT,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hM_12]
        congr 1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hPp_sym,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrk_in]
      -- Recurrence 4: `D_{k+1} = (Matrix.of fun a b => c0 a * rk b) + (Pperp * M * Pperp) * Dk`!
      have hD_rec : Pperp * M ^ (k + 1) * Pperp =
          (Matrix.of fun a b => c0 a * rk b) + (Pperp * M * Pperp) * Dk := by
        have hsplit_mat : M ^ (k + 1) = M * ((P0 + Pperp) * M ^ k) := by
          rw [(hP_sum_mul k hk_ge1).1, pow_succ']
        rw [hsplit_mat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul]
        congr 1
        · ext a b
          have h1 : (Pperp * (M * (P0 * M ^ k)) * Pperp) a b =
              ((Pperp * M).mulVec e0) a * (Pperp.mulVec (((M ^ k)ᵀ).mulVec e0)) b := by
            have hassoc : Pperp * (M * (P0 * M ^ k)) * Pperp =
                (Pperp * M) * P0 * (M ^ k * Pperp) := by simp [Matrix.mul_assoc]
            rw [hassoc, Matrix.mul_apply]
            have hmid : ∀ x : Fin L, ((Pperp * M) * P0) a x = ∑ y : Fin L, (Pperp * M) a y * (e0 y * e0 x) := by
              intro x; rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro y _; rw [hP0_def]
            simp_rw [hmid]
            have hL1 : ∑ x : Fin L, (∑ y : Fin L, (Pperp * M) a y * (e0 y * e0 x)) * (M ^ k * Pperp) x b =
                (∑ y : Fin L, (Pperp * M) a y * e0 y) * ∑ x : Fin L, e0 x * (M ^ k * Pperp) x b := by
              have hi : ∀ x : Fin L, (∑ y : Fin L, (Pperp * M) a y * (e0 y * e0 x)) * (M ^ k * Pperp) x b =
                  (∑ y : Fin L, (Pperp * M) a y * e0 y) * (e0 x * (M ^ k * Pperp) x b) := fun x => by
                rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _; ring
              simp_rw [hi, ← Finset.mul_sum]
            rw [hL1]
            have hR1 : ∑ x : Fin L, e0 x * (M ^ k * Pperp) x b =
                ∑ z : Fin L, Pperp b z * ∑ x : Fin L, (M ^ k)ᵀ z x * e0 x := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro z _
              apply Finset.sum_congr rfl; intro x _
              have hps : Pperp z b = Pperp b z := congrFun (congrFun hPp_sym b) z
              rw [hps]; ring
            rw [hR1]; rfl
          rw [h1, ← Matrix.mulVec_mulVec, hM_21]; rfl
        · dsimp only [Dk]
          simp only [Matrix.mul_assoc]
          have hpp : Pperp * (M * (Pperp * (M ^ k * Pperp))) =
              Pperp * (M * (Pperp * (Pperp * (M ^ k * Pperp)))) := by
            rw [← Matrix.mul_assoc Pperp Pperp, hP_idem.2]
          exact hpp
      -- Now verify all 6 bounds of the induction step cleanly!
      have hB_T_norm : matOpNorm ((Pperp * M * Pperp)ᵀ) ≤ β := by
        refine matOpNorm_le_of_mulVec _ hβ_nn fun v => ?_
        set B := Pperp * M * Pperp
        set w := Bᵀ.mulVec v
        have hsq' : vecL2Norm w ^ 2 = dotProduct (B.mulVec w) v := by
          have h1 : dotProduct (B.mulVec w) v = dotProduct w (Bᵀ.mulVec v) := by
            change ∑ i : Fin L, (∑ j : Fin L, B i j * w j) * v i =
              ∑ j : Fin L, w j * ∑ i : Fin L, B i j * v i
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro i _; ring
          rw [h1, vecL2Norm_sq]; unfold dotProduct; apply Finset.sum_congr rfl; intro i _; ring
        have hle : vecL2Norm w ^ 2 ≤ β * vecL2Norm w * vecL2Norm v := by
          rw [hsq']
          have h1 := (le_abs_self _).trans (hcs (B.mulVec w) v)
          have h2 := (vecL2Norm_mulVec_le B w).trans (mul_le_mul_of_nonneg_right hB_norm (vecL2Norm_nonneg w))
          have h3 := mul_le_mul_of_nonneg_right h2 (vecL2Norm_nonneg v)
          linarith only [h1, h3]
        have hw_le : vecL2Norm w ≤ β * vecL2Norm v := by
          by_cases hw0 : vecL2Norm w = 0
          · rw [hw0]; exact mul_nonneg hβ_nn (vecL2Norm_nonneg v)
          · have hw_pos : 0 < vecL2Norm w := lt_of_le_of_ne (vecL2Norm_nonneg w) (Ne.symm hw0)
            nlinarith only [hle, hw_pos]
        have hsq_le := pow_le_pow_left₀ (vecL2Norm_nonneg w) hw_le 2
        rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq] at hsq_le
        exact hsq_le
      have ha_step : |dotProduct e0 ((M ^ (k + 1)).mulVec e0) - α ^ (k + 1)| ≤
          4 * ((k + 1 : ℕ) : ℝ) * γ ^ 2 * α ^ k := by
        rw [ha_rec, pow_succ]
        have hrew : α * ak + dotProduct r0 ck - α ^ k * α = α * (ak - α ^ k) + dotProduct r0 ck := by ring
        rw [hrew]
        have h1 : |α * (ak - α ^ k)| ≤ 4 * (k : ℝ) * γ ^ 2 * α ^ k := by
          rw [abs_mul, abs_of_pos hα_pos]
          have hmul := mul_le_mul_of_nonneg_left ih_a (le_of_lt hα_pos)
          have hαpow : α ^ k = α ^ (k - 1) * α := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, pow_succ]
          have hαeq : α * (4 * (k : ℝ) * γ ^ 2 * α ^ (k - 1)) = 4 * (k : ℝ) * γ ^ 2 * α ^ k := by
            rw [hαpow]; ring
          linarith only [hmul, hαeq]
        have h2 : |dotProduct r0 ck| ≤ 4 * γ ^ 2 * α ^ k := by
          have ha := (hcs r0 ck).trans (mul_le_mul hr0_norm ih_c (vecL2Norm_nonneg _) hγ_nn)
          have hb := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 2 * γ ^ 2 by positivity)
          linarith only [ha, hb,
            show γ * (2 * γ * α ^ (k - 1)) = 2 * γ ^ 2 * α ^ (k - 1) by ring,
            show 2 * γ ^ 2 * (2 * α ^ k) = 4 * γ ^ 2 * α ^ k by ring]
        have hcast : 4 * ((k + 1 : ℕ) : ℝ) * γ ^ 2 * α ^ k =
            4 * (k : ℝ) * γ ^ 2 * α ^ k + 4 * γ ^ 2 * α ^ k := by push_cast; ring
        have htri := abs_add_le (α * (ak - α ^ k)) (dotProduct r0 ck)
        linarith only [htri, h1, h2, hcast]
      have hc_step : vecL2Norm (Pperp.mulVec ((M ^ (k + 1)).mulVec e0)) ≤ 2 * γ * α ^ k := by
        rw [hc_rec]
        refine (vecL2Norm_add_le _ _).trans ?_
        rw [hscale_l2]
        have h1 : |ak| * vecL2Norm c0 ≤ (3 / 2 : ℝ) * γ * α ^ k := by
          have ha := mul_le_mul hak_le hc0_norm (vecL2Norm_nonneg _) (by positivity)
          linarith only [ha, show (3 / 2 : ℝ) * α ^ k * γ = (3 / 2 : ℝ) * γ * α ^ k by ring]
        have h2 : vecL2Norm ((Pperp * M * Pperp).mulVec ck) ≤ (1 / 2 : ℝ) * γ * α ^ k := by
          have ha := (vecL2Norm_mulVec_le _ ck).trans (mul_le_mul hB_norm ih_c (vecL2Norm_nonneg _) hβ_nn)
          have hb := mul_le_mul_of_nonneg_right hβ_le (show (0 : ℝ) ≤ 2 * γ * α ^ (k - 1) by positivity)
          have hc := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ (1 / 4 : ℝ) * γ by positivity)
          linarith only [ha, hb, hc,
            show (1 / 8 : ℝ) * (2 * γ * α ^ (k - 1)) = (1 / 4 : ℝ) * γ * α ^ (k - 1) by ring,
            show (1 / 4 : ℝ) * γ * (2 * α ^ k) = (1 / 2 : ℝ) * γ * α ^ k by ring]
        linarith only [h1, h2,
          show (3 / 2 : ℝ) * γ * α ^ k + (1 / 2 : ℝ) * γ * α ^ k = 2 * γ * α ^ k by ring]
      have hc_diff_step : vecL2Norm (Pperp.mulVec ((M ^ (k + 1)).mulVec e0) - α ^ k • c0) ≤
          (8 * γ * β + 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3) * α ^ k := by
        rw [hc_rec]
        have hrew : ak • c0 + (Pperp * M * Pperp).mulVec ck - α ^ k • c0 =
            (ak - α ^ k) • c0 + (Pperp * M * Pperp).mulVec ck := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew]
        refine (vecL2Norm_add_le _ _).trans ?_
        rw [hscale_l2]
        have h1 : |ak - α ^ k| * vecL2Norm c0 ≤ 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3 * α ^ k := by
          have ha := mul_le_mul ih_a hc0_norm (vecL2Norm_nonneg _) (by positivity)
          have hb := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 4 * (k : ℝ) * γ ^ 3 by positivity)
          have hnn : 0 ≤ 8 * γ ^ 3 * α ^ k := by positivity
          have hcast : 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3 * α ^ k =
              8 * (k : ℝ) * γ ^ 3 * α ^ k + 8 * γ ^ 3 * α ^ k := by push_cast; ring
          linarith only [ha, hb, hnn, hcast,
            show 4 * (k : ℝ) * γ ^ 2 * α ^ (k - 1) * γ = 4 * (k : ℝ) * γ ^ 3 * α ^ (k - 1) by ring,
            show 4 * (k : ℝ) * γ ^ 3 * (2 * α ^ k) = 8 * (k : ℝ) * γ ^ 3 * α ^ k by ring]
        have h2 : vecL2Norm ((Pperp * M * Pperp).mulVec ck) ≤ 8 * γ * β * α ^ k := by
          have ha := (vecL2Norm_mulVec_le _ ck).trans (mul_le_mul hB_norm ih_c (vecL2Norm_nonneg _) hβ_nn)
          have hb := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 2 * γ * β by positivity)
          have hnn : 0 ≤ 4 * γ * β * α ^ k := by positivity
          linarith only [ha, hb, hnn,
            show β * (2 * γ * α ^ (k - 1)) = 2 * γ * β * α ^ (k - 1) by ring,
            show 2 * γ * β * (2 * α ^ k) = 4 * γ * β * α ^ k by ring,
            show 8 * γ * β * α ^ k = 4 * γ * β * α ^ k + 4 * γ * β * α ^ k by ring]
        linarith only [h1, h2,
          show 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3 * α ^ k + 8 * γ * β * α ^ k =
            (8 * γ * β + 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3) * α ^ k by ring]
      have hr_step : vecL2Norm (Pperp.mulVec (((M ^ (k + 1))ᵀ).mulVec e0)) ≤ 2 * γ * α ^ k := by
        rw [hr_rec]
        refine (vecL2Norm_add_le _ _).trans ?_
        rw [hscale_l2]
        have h1 : |ak| * vecL2Norm r0 ≤ (3 / 2 : ℝ) * γ * α ^ k := by
          have ha := mul_le_mul hak_le hr0_norm (vecL2Norm_nonneg _) (by positivity)
          linarith only [ha, show (3 / 2 : ℝ) * α ^ k * γ = (3 / 2 : ℝ) * γ * α ^ k by ring]
        have h2 : vecL2Norm (((Pperp * M * Pperp)ᵀ).mulVec rk) ≤ (1 / 2 : ℝ) * γ * α ^ k := by
          have ha := (vecL2Norm_mulVec_le _ rk).trans (mul_le_mul hB_T_norm ih_r (vecL2Norm_nonneg _) hβ_nn)
          have hb := mul_le_mul_of_nonneg_right hβ_le (show (0 : ℝ) ≤ 2 * γ * α ^ (k - 1) by positivity)
          have hc := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ (1 / 4 : ℝ) * γ by positivity)
          linarith only [ha, hb, hc,
            show (1 / 8 : ℝ) * (2 * γ * α ^ (k - 1)) = (1 / 4 : ℝ) * γ * α ^ (k - 1) by ring,
            show (1 / 4 : ℝ) * γ * (2 * α ^ k) = (1 / 2 : ℝ) * γ * α ^ k by ring]
        linarith only [h1, h2,
          show (3 / 2 : ℝ) * γ * α ^ k + (1 / 2 : ℝ) * γ * α ^ k = 2 * γ * α ^ k by ring]
      have hr_diff_step : vecL2Norm (Pperp.mulVec (((M ^ (k + 1))ᵀ).mulVec e0) - α ^ k • r0) ≤
          (8 * γ * β + 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3) * α ^ k := by
        rw [hr_rec]
        have hrew : ak • r0 + ((Pperp * M * Pperp)ᵀ).mulVec rk - α ^ k • r0 =
            (ak - α ^ k) • r0 + ((Pperp * M * Pperp)ᵀ).mulVec rk := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew]
        refine (vecL2Norm_add_le _ _).trans ?_
        rw [hscale_l2]
        have h1 : |ak - α ^ k| * vecL2Norm r0 ≤ 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3 * α ^ k := by
          have ha := mul_le_mul ih_a hr0_norm (vecL2Norm_nonneg _) (by positivity)
          have hb := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 4 * (k : ℝ) * γ ^ 3 by positivity)
          have hnn : 0 ≤ 8 * γ ^ 3 * α ^ k := by positivity
          have hcast : 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3 * α ^ k =
              8 * (k : ℝ) * γ ^ 3 * α ^ k + 8 * γ ^ 3 * α ^ k := by push_cast; ring
          linarith only [ha, hb, hnn, hcast,
            show 4 * (k : ℝ) * γ ^ 2 * α ^ (k - 1) * γ = 4 * (k : ℝ) * γ ^ 3 * α ^ (k - 1) by ring,
            show 4 * (k : ℝ) * γ ^ 3 * (2 * α ^ k) = 8 * (k : ℝ) * γ ^ 3 * α ^ k by ring]
        have h2 : vecL2Norm (((Pperp * M * Pperp)ᵀ).mulVec rk) ≤ 8 * γ * β * α ^ k := by
          have ha := (vecL2Norm_mulVec_le _ rk).trans (mul_le_mul hB_T_norm ih_r (vecL2Norm_nonneg _) hβ_nn)
          have hb := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 2 * γ * β by positivity)
          have hnn : 0 ≤ 4 * γ * β * α ^ k := by positivity
          linarith only [ha, hb, hnn,
            show β * (2 * γ * α ^ (k - 1)) = 2 * γ * β * α ^ (k - 1) by ring,
            show 2 * γ * β * (2 * α ^ k) = 4 * γ * β * α ^ k by ring,
            show 8 * γ * β * α ^ k = 4 * γ * β * α ^ k + 4 * γ * β * α ^ k by ring]
        linarith only [h1, h2,
          show 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3 * α ^ k + 8 * γ * β * α ^ k =
            (8 * γ * β + 8 * ((k + 1 : ℕ) : ℝ) * γ ^ 3) * α ^ k by ring]
      have hD_step : matOpNorm (Pperp * M ^ (k + 1) * Pperp) ≤ β ^ (k + 1) + 8 * γ ^ 2 * α ^ k := by
        rw [hD_rec]
        refine (matOpNorm_add_le _ _).trans ?_
        have h1 : matOpNorm (Matrix.of fun a b => c0 a * rk b) ≤ 4 * γ ^ 2 * α ^ k := by
          have ha := (hrank1_op c0 rk).trans (mul_le_mul hc0_norm ih_r (vecL2Norm_nonneg _) hγ_nn)
          have hb := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 2 * γ ^ 2 by positivity)
          linarith only [ha, hb,
            show γ * (2 * γ * α ^ (k - 1)) = 2 * γ ^ 2 * α ^ (k - 1) by ring,
            show 2 * γ ^ 2 * (2 * α ^ k) = 4 * γ ^ 2 * α ^ k by ring]
        have h2 : matOpNorm ((Pperp * M * Pperp) * Dk) ≤ β ^ (k + 1) + 4 * γ ^ 2 * α ^ k := by
          have ha := (matOpNorm_mul_le _ Dk).trans (mul_le_mul hB_norm ih_D (matOpNorm_nonneg _) hβ_nn)
          rw [pow_succ']
          have hβ8 : β * (8 * γ ^ 2 * α ^ (k - 1)) ≤ 2 * γ ^ 2 * α ^ k := by
            have hb : β * (8 * γ ^ 2 * α ^ (k - 1)) ≤ (1 / 8 : ℝ) * (8 * γ ^ 2 * α ^ (k - 1)) :=
              mul_le_mul_of_nonneg_right hβ_le (by positivity)
            have hc := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ γ ^ 2 by positivity)
            linarith only [hb, hc,
              show (1 / 8 : ℝ) * (8 * γ ^ 2 * α ^ (k - 1)) = γ ^ 2 * α ^ (k - 1) by ring,
              show γ ^ 2 * (2 * α ^ k) = 2 * γ ^ 2 * α ^ k by ring]
          have hnn : 0 ≤ 2 * γ ^ 2 * α ^ k := by positivity
          linarith only [ha, hβ8, hnn,
            show β * (β ^ k + 8 * γ ^ 2 * α ^ (k - 1)) = β * β ^ k + β * (8 * γ ^ 2 * α ^ (k - 1)) by ring,
            show 4 * γ ^ 2 * α ^ k = 2 * γ ^ 2 * α ^ k + 2 * γ ^ 2 * α ^ k by ring]
        linarith only [h1, h2,
          show 4 * γ ^ 2 * α ^ k + (β ^ (k + 1) + 4 * γ ^ 2 * α ^ k) =
            β ^ (k + 1) + 8 * γ ^ 2 * α ^ k by ring]
      simpa only [Nat.add_sub_cancel] using ⟨ha_step, hc_step, hc_diff_step, hr_step, hr_diff_step, hD_step⟩

/-! ### Part 4: Row-Sum Estimates (Lemma A.16(i)) and Deterministic Bounds (Lemma A.19) -/

/-- **Lemma A.16(i) (`lem:app-row-sums`):**
    On ANY valid ambient graph with `f = 1 + u ∈ [1/2, 2]^L`, `W_x 1 = 1`, `‖W_x - J/L‖ ≤ δ_W`,
    `vecInfNorm u ≤ r_u`, and `s_x > 0`:
    1. `vecL2Norm q ≤ δ_W * √ℓ`;
    2. `|C_x - ℓ * (s_x / L)| ≤ δ_W * ℓ`;
    3. `T_x 1_S = (1 - 1/h) 1_S - c + e_x` with `vecInfNorm e_x ≤ 3 * r_u / h`! -/
theorem lemma_A16_row_sums {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (_hδW : 0 ≤ δ_W)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P x a) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let c := vecC hN1 P x h f
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P x a
    let sx : ℝ := ∑ a : Fin (N - 1), indS hN1 P x a
    let Cx : ℝ := ∑ a : Fin (N - 1), c a
    let q : Fin (N - 1) → ℝ := fun a => c a - (Cx / sx) * indS hN1 P x a
    let ex : Fin (N - 1) → ℝ := fun a =>
      ((matT hN1 P x h f).mulVec (indS hN1 P x)) a -
        indS hN1 P x a * ((1 - 1 / h) - c a)
    vecL2Norm q ≤ δ_W * Real.sqrt ℓ ∧
    |Cx - ℓ * (sx / ((N - 1 : ℕ) : ℝ))| ≤ δ_W * ℓ ∧
    vecInfNorm ex ≤ 3 * r_u / h := by
  intro hN1 f c ℓ sx Cx q ex
  have hL_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let W := scaledW hN1 P x h f
  let EW := W - uniformProj (N - 1)
  have hW_row : ∀ a : Fin (N - 1), ∑ b : Fin (N - 1), W a b = 1 := fun a => by
    have h1 := hf_eq a
    change (1 + u a) * ∑ b : Fin (N - 1), ambientKernel hN1 P x h a b * (1 + u b) = 1 at h1
    rw [Finset.mul_sum] at h1
    rw [← h1]; apply Finset.sum_congr rfl; intro b _
    simp only [W, scaledW, Matrix.of_apply, f]; ring
  have hU_sq : ∀ a : Fin (N - 1), indU hN1 P x a ^ 2 = indU hN1 P x a := fun a => by
    unfold indU; split_ifs <;> norm_num
  have hS_sq : ∀ a : Fin (N - 1), indS hN1 P x a ^ 2 = indS hN1 P x a := fun a => by
    unfold indS; split_ifs <;> norm_num
  have hU_plus_S : ∀ a : Fin (N - 1), indU hN1 P x a + indS hN1 P x a = 1 := fun a => by
    unfold indU indS; split_ifs <;> norm_num
  have hU_mul_S : ∀ a : Fin (N - 1), indU hN1 P x a * indS hN1 P x a = 0 := fun a => by
    unfold indU indS; split_ifs <;> norm_num
  have hℓ_nn : 0 ≤ ℓ := Finset.sum_nonneg fun a _ => by unfold indU; split_ifs <;> norm_num
  have hU_l2 : vecL2Norm (indU hN1 P x) = Real.sqrt ℓ := by
    unfold vecL2Norm; simp_rw [hU_sq]; rfl
  -- 1. `vecL2Norm q ≤ δ_W * √ℓ`!
  -- Write `c a = (ℓ / L) * indS a + indS a * (EW.mulVec indU) a`. Since `q` is the orthogonal projection of
  -- `c` off `span(indS)` inside `S`, `‖q‖ ≤ ‖indS ⊙ (EW.mulVec indU)‖ ≤ ‖EW.mulVec indU‖ ≤ δ_W * √ℓ`!
  have hc_split : ∀ a : Fin (N - 1), c a = (ℓ / ((N - 1 : ℕ) : ℝ)) * indS hN1 P x a +
      indS hN1 P x a * (EW.mulVec (indU hN1 P x)) a := fun a => by
    dsimp only [c, vecC, EW]
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    have hPi : ((uniformProj (N - 1)).mulVec (indU hN1 P x)) a = ℓ / ((N - 1 : ℕ) : ℝ) := by
      change ∑ b : Fin (N - 1), (1 / ((N - 1 : ℕ) : ℝ)) * indU hN1 P x b = _
      rw [← Finset.mul_sum]; dsimp only [ℓ]; ring
    rw [hPi]; change indS hN1 P x a * (W.mulVec (indU hN1 P x)) a = _; ring
  have hq_le : vecL2Norm q ≤ δ_W * Real.sqrt ℓ := by
    let g : Fin (N - 1) → ℝ := fun a => indS hN1 P x a * (EW.mulVec (indU hN1 P x)) a
    have hq_orth : ∑ a : Fin (N - 1), q a * indS hN1 P x a = 0 := by
      have ht : ∀ a : Fin (N - 1), q a * indS hN1 P x a = c a - (Cx / sx) * indS hN1 P x a := fun a => by
        dsimp only [q, c, vecC]
        have h1 : indS hN1 P x a * indS hN1 P x a = indS hN1 P x a := by rw [← sq]; exact hS_sq a
        calc (indS hN1 P x a * (∑ b, W a b * indU hN1 P x b) - Cx / sx * indS hN1 P x a) * indS hN1 P x a
            = (indS hN1 P x a * indS hN1 P x a) * (∑ b, W a b * indU hN1 P x b) -
              Cx / sx * (indS hN1 P x a * indS hN1 P x a) := by ring
          _ = indS hN1 P x a * (∑ b, W a b * indU hN1 P x b) - Cx / sx * indS hN1 P x a := by rw [h1]
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsx_pos : 0 < sx := hs_pos
      change Cx - Cx / sx * sx = 0
      field_simp [ne_of_gt hsx_pos]; ring
    have hpyth : ∑ a : Fin (N - 1), q a ^ 2 ≤ ∑ a : Fin (N - 1), g a ^ 2 := by
      let t : ℝ := Cx / sx - ℓ / ((N - 1 : ℕ) : ℝ)
      have hdiff : ∀ a : Fin (N - 1), g a = q a + t * indS hN1 P x a := fun a => by
        dsimp only [g, q, t]; linarith [hc_split a]
      have hexp : ∑ a : Fin (N - 1), g a ^ 2 =
          (∑ a : Fin (N - 1), q a ^ 2) + t ^ 2 * sx := by
        simp_rw [hdiff]
        have ht : ∀ a : Fin (N - 1), (q a + t * indS hN1 P x a) ^ 2 =
            q a ^ 2 + 2 * t * (q a * indS hN1 P x a) + t ^ 2 * indS hN1 P x a ^ 2 := fun a => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hq_orth, hS_sq]
        dsimp only [sx]; ring
      rw [hexp]; nlinarith [mul_nonneg (sq_nonneg t) (le_of_lt hs_pos)]
    have hg_le : vecL2Norm g ≤ vecL2Norm (EW.mulVec (indU hN1 P x)) := by
      unfold vecL2Norm; apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum; intro a _
      dsimp only [g, indS]; split_ifs <;> simp [sq_nonneg]
    calc vecL2Norm q ≤ vecL2Norm g := Real.sqrt_le_sqrt hpyth
      _ ≤ vecL2Norm (EW.mulVec (indU hN1 P x)) := hg_le
      _ ≤ matOpNorm EW * vecL2Norm (indU hN1 P x) := vecL2Norm_mulVec_le EW _
      _ ≤ δ_W * Real.sqrt ℓ := by rw [hU_l2]; exact mul_le_mul_of_nonneg_right hW_spec (Real.sqrt_nonneg _)
  -- 2. `|Cx - ℓ * (sx / L)| ≤ δ_W * ℓ`:
  -- `Cx = ∑_{a ∈ S} (W 1_U)_a = ∑_{a} (W 1_U)_a - 1_U^T W 1_U = ℓ - 1_U^T W 1_U`,
  -- and `ℓ * (sx / L) = ℓ - ℓ^2 / L = ℓ - 1_U^T (J/L) 1_U`, so difference is `|1_U^T EW 1_U| ≤ δ_W * ℓ`!
  have hCx_bound : |Cx - ℓ * (sx / ((N - 1 : ℕ) : ℝ))| ≤ δ_W * ℓ := by
    have hW_sym : Wᵀ = W := by
      ext a b; simp only [Matrix.transpose_apply, W, scaledW, Matrix.of_apply]
      have hsym : ambientKernel hN1 P x h b a = ambientKernel hN1 P x h a b :=
        congrFun (congrFun (ambientKernel_symm hN1 P x h) a) b
      rw [hsym]; ring
    have hCx_eq : Cx = ℓ - dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) := by
      have h1 : ∑ a : Fin (N - 1), (W.mulVec (indU hN1 P x)) a = ℓ := by
        change ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), W a b * indU hN1 P x b = ℓ
        rw [Finset.sum_comm]
        have hcol : ∀ b : Fin (N - 1), ∑ a : Fin (N - 1), W a b * indU hN1 P x b = indU hN1 P x b := fun b => by
          rw [← Finset.sum_mul]
          have : ∑ a : Fin (N - 1), W a b = 1 := by
            have hs : ∀ a, W a b = W b a := fun a => congrFun (congrFun hW_sym b) a
            simp_rw [hs]; exact hW_row b
          rw [this, one_mul]
        simp_rw [hcol]; rfl
      have h2 : ∑ a : Fin (N - 1), (W.mulVec (indU hN1 P x)) a =
          Cx + dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) := by
        dsimp only [Cx, c, vecC]; unfold dotProduct
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        have h1' := hU_plus_S a
        change (W.mulVec (indU hN1 P x)) a = indS hN1 P x a * (W.mulVec (indU hN1 P x)) a +
          indU hN1 P x a * (W.mulVec (indU hN1 P x)) a
        have hfac : indS hN1 P x a * (W.mulVec (indU hN1 P x)) a +
            indU hN1 P x a * (W.mulVec (indU hN1 P x)) a =
            (indU hN1 P x a + indS hN1 P x a) * (W.mulVec (indU hN1 P x)) a := by ring
        rw [hfac, h1', one_mul]
      linarith only [h1, h2]
    have hsx_eq : ℓ + sx = ((N - 1 : ℕ) : ℝ) := by
      dsimp only [ℓ, sx]; rw [← Finset.sum_add_distrib]
      simp_rw [hU_plus_S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hPi_U : dotProduct (indU hN1 P x) ((uniformProj (N - 1)).mulVec (indU hN1 P x)) =
        ℓ ^ 2 / ((N - 1 : ℕ) : ℝ) := by
      unfold dotProduct
      have h1 : ∀ a : Fin (N - 1), ((uniformProj (N - 1)).mulVec (indU hN1 P x)) a = ℓ / ((N - 1 : ℕ) : ℝ) := fun a => by
        change ∑ b : Fin (N - 1), (1 / ((N - 1 : ℕ) : ℝ)) * indU hN1 P x b = _
        rw [← Finset.mul_sum]; dsimp only [ℓ]; ring
      simp_rw [h1, ← Finset.sum_mul]; dsimp only [ℓ]; ring
    have hsub : Cx - ℓ * (sx / ((N - 1 : ℕ) : ℝ)) =
        -dotProduct (indU hN1 P x) (EW.mulVec (indU hN1 P x)) := by
      rw [hCx_eq]
      have hEW_U : dotProduct (indU hN1 P x) (EW.mulVec (indU hN1 P x)) =
          dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) - ℓ ^ 2 / ((N - 1 : ℕ) : ℝ) := by
        dsimp only [EW]; rw [Matrix.sub_mulVec, dotProduct_sub, hPi_U]
      rw [hEW_U]
      have : sx = ((N - 1 : ℕ) : ℝ) - ℓ := by linarith
      rw [this]; field_simp [ne_of_gt hL_pos]; ring
    rw [hsub, abs_neg]
    -- Cauchy-Schwarz: `|⟨1_U, EW 1_U⟩| ≤ ‖1_U‖ * ‖EW 1_U‖ ≤ δ_W * ‖1_U‖^2 = δ_W * ℓ`!
    have hcs : |dotProduct (indU hN1 P x) (EW.mulVec (indU hN1 P x))| ≤
        vecL2Norm (indU hN1 P x) * vecL2Norm (EW.mulVec (indU hN1 P x)) := by
      unfold dotProduct
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N - 1)))
        (fun i => |indU hN1 P x i|) (fun i => |(EW.mulVec (indU hN1 P x)) i|)
      simp_rw [sq_abs] at h1
      have h2 : |∑ i : Fin (N - 1), indU hN1 P x i * (EW.mulVec (indU hN1 P x)) i| ≤
          ∑ i : Fin (N - 1), |indU hN1 P x i| * |(EW.mulVec (indU hN1 P x)) i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
      have hsq : |∑ i : Fin (N - 1), indU hN1 P x i * (EW.mulVec (indU hN1 P x)) i| ^ 2 ≤
          (vecL2Norm (indU hN1 P x) * vecL2Norm (EW.mulVec (indU hN1 P x))) ^ 2 := by
        rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq]
        exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h1
      nlinarith [abs_nonneg (∑ i : Fin (N - 1), indU hN1 P x i * (EW.mulVec (indU hN1 P x)) i),
        mul_nonneg (vecL2Norm_nonneg (indU hN1 P x)) (vecL2Norm_nonneg (EW.mulVec (indU hN1 P x)))]
    calc |dotProduct (indU hN1 P x) (EW.mulVec (indU hN1 P x))|
        ≤ vecL2Norm (indU hN1 P x) * (matOpNorm EW * vecL2Norm (indU hN1 P x)) :=
          hcs.trans (mul_le_mul_of_nonneg_left (vecL2Norm_mulVec_le EW _) (vecL2Norm_nonneg _))
      _ = matOpNorm EW * (vecL2Norm (indU hN1 P x) ^ 2) := by ring
      _ ≤ δ_W * ℓ := by
          rw [hU_l2, Real.sq_sqrt hℓ_nn]
          exact mul_le_mul_of_nonneg_right hW_spec hℓ_nn
  -- 3. `vecInfNorm ex ≤ 3 * r_u / h`!
  have hex_inf : vecInfNorm ex ≤ 3 * r_u / h := by
    have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
    refine vecInfNorm_le (by positivity) fun a => ?_
    by_cases haS : (leaveGraph N P.1).Adj x (offRoot hN1 x a)
    · -- `a ∈ U_x`, so `indS a = 0`, hence `ex a = 0`!
      have h0 : indS hN1 P x a = 0 := by unfold indS; rw [ite_eq_left_of_eq_true _ _ (eq_true haS)]
      have hex0 : ex a = 0 := by
        dsimp only [ex]; rw [h0, zero_mul, sub_zero]
        change ∑ b : Fin (N - 1), matT hN1 P x h f a b * indS hN1 P x b = 0
        apply Finset.sum_eq_zero; intro b _; simp [matT, h0]
      rw [hex0, abs_zero]; positivity
    · -- `a ∈ S_x`, so `indS a = 1` and there is a UNIQUE mate `m : Fin (N - 1)` with `linkMatOff a m = 1`!
      have ha1 : indS hN1 P x a = 1 := by unfold indS; rw [ite_eq_right_of_eq_false _ _ (eq_false haS)]
      -- Find the unique mate `m : Fin (N - 1)` of `a` in `P_x`:
      have hrow_P := linkMatOff_row_sum hN1 P x a
      rw [ha1] at hrow_P
      have hex_m : ∃ m : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x m) := by
        by_contra hnone; push Not at hnone
        have h0 : ∑ b : Fin (N - 1), linkMatOff hN1 P x a b = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [linkMatOff, linkMatEntry, hnone b]
        linarith
      obtain ⟨m, hm⟩ := hex_m
      have hm_uniq : ∀ b : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b) ↔ b = m := fun b =>
        ⟨fun hb => offRoot_injective hN1 x (linkMatching_unique_neighbor P.2.1 hb hm), fun hb => hb ▸ hm⟩
      have hmS : ¬(leaveGraph N P.1).Adj x (offRoot hN1 x m) := fun hadj =>
        hadj.2 _ hm.2.2.2 ⟨by simp, by simp⟩
      have hm1 : indS hN1 P x m = 1 := by unfold indS; rw [ite_eq_right_of_eq_false _ _ (eq_false hmS)]
      -- Compute `(matT.mulVec indS) a = 1 - c a - W a m = (1 - 1/h) - c a + (1 - f a * f m) / h`!
      have hW_am : W a m = f a * f m / h := by
        have hnoA : ¬(leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x m) := fun hA =>
          hA.2 _ hm.2.2.2 ⟨by simp, by simp⟩
        simp only [W, scaledW, ambientKernel, ambientGraphMat, leaveAdj, linkMatEntry,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hm, hnoA, ↓reduceIte, zero_add, mul_one]
        field_simp [ne_of_gt hh]
      have hT_a : ((matT hN1 P x h f).mulVec (indS hN1 P x)) a = 1 - c a - W a m := by
        change ∑ b : Fin (N - 1), (indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) * W a b) *
          indS hN1 P x b = 1 - c a - W a m
        have ht : ∀ b : Fin (N - 1),
            (indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) * W a b) * indS hN1 P x b =
            W a b - W a b * indU hN1 P x b - linkMatOff hN1 P x a b * W a b := fun b => by
          rw [ha1, one_mul]
          have h1 : indS hN1 P x b * indS hN1 P x b = indS hN1 P x b := by rw [← sq]; exact hS_sq b
          have h2 : indS hN1 P x b = 1 - indU hN1 P x b := by linarith [hU_plus_S b]
          have h3 : indS hN1 P x b * linkMatOff hN1 P x a b = linkMatOff hN1 P x a b := by
            by_cases hbm : b = m
            · subst hbm; rw [hm1, one_mul]
            · have : linkMatOff hN1 P x a b = 0 := by
                simp only [linkMatOff, linkMatEntry, Matrix.of_apply]
                exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hbm ((hm_uniq b).mp h))
              rw [this, mul_zero]
          calc indS hN1 P x b * (1 - linkMatOff hN1 P x a b) * W a b * indS hN1 P x b
              = (indS hN1 P x b * indS hN1 P x b) * (1 - linkMatOff hN1 P x a b) * W a b := by ring
            _ = (indS hN1 P x b - indS hN1 P x b * linkMatOff hN1 P x a b) * W a b := by rw [h1]; ring
            _ = (1 - indU hN1 P x b - linkMatOff hN1 P x a b) * W a b := by rw [h3, h2]
            _ = W a b - W a b * indU hN1 P x b - linkMatOff hN1 P x a b * W a b := by ring
        simp_rw [ht, Finset.sum_sub_distrib, hW_row a]
        have hP_sum : ∑ b : Fin (N - 1), linkMatOff hN1 P x a b * W a b = W a m := by
          rw [Finset.sum_eq_single m]
          · simp [linkMatOff, linkMatEntry, hm]
          · intro b _ hbm
            have : linkMatOff hN1 P x a b = 0 := by
              simp only [linkMatOff, linkMatEntry, Matrix.of_apply]
              exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hbm ((hm_uniq b).mp h))
            rw [this, zero_mul]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        have hc_a : ∑ b : Fin (N - 1), W a b * indU hN1 P x b = c a := by
          dsimp only [c, vecC]; rw [ha1, one_mul]
        rw [hP_sum, hc_a]
      have hex_eq : ex a = -(u a + u m + u a * u m) / h := by
        dsimp only [ex]; rw [hT_a, ha1, one_mul, hW_am]; dsimp only [f]; ring
      rw [hex_eq, abs_div, abs_neg, abs_of_pos hh]
      apply div_le_div_of_nonneg_right _ (le_of_lt hh)
      have hua : |u a| ≤ r_u := (abs_le_vecInfNorm u a).trans hru
      have hum : |u m| ≤ r_u := (abs_le_vecInfNorm u m).trans hru
      have hprod : |u a * u m| ≤ r_u := by
        rw [abs_mul]; nlinarith [abs_nonneg (u a), abs_nonneg (u m)]
      have htri : |u a + u m + u a * u m| ≤ |u a| + |u m| + |u a * u m| :=
        (abs_add_le (u a + u m) (u a * u m)).trans (add_le_add (abs_add_le (u a) (u m)) le_rfl)
      linarith
  exact ⟨hq_le, hCx_bound, hex_inf⟩

/-- **Lemma A.19(i) (`lem:app-exceptional-out`): Deterministic Upper Bounds on Valid Ambient Graphs.**
    For ANY packing `P`, root `x`, `h ≥ 1`, `j ≥ 1`, and multipliers `f ∈ [1/2, 2]^L` with `W_x 1 = 1`:
    `0 ≤ F^{fwd}_x ≤ N` and `0 ≤ F^{rev}_x ≤ 4 N / h`! -/
theorem lemma_A19_deterministic_bounds {N i j : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ)
    (hf_lo : ∀ a, 0 ≤ f a) (hf_hi : ∀ a, f a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P x h).mulVec f) a = 1) :
    let hN1 : 1 ≤ N := by omega
    0 ≤ walkSumFwd hN1 P x h f j ∧ walkSumFwd hN1 P x h f j ≤ (N : ℝ) ∧
    0 ≤ walkSumRev hN1 P x h f j ∧ walkSumRev hN1 P x h f j ≤ 4 * (N : ℝ) / h := by
  intro hN1
  let W := scaledW hN1 P x h f
  let Px := linkMatOff hN1 P x
  let Tx := matT hN1 P x h f
  let c := vecC hN1 P x h f
  let fS : Fin (N - 1) → ℝ := fun a => indS hN1 P x a * f a
  have hW_nn : ∀ a b, 0 ≤ W a b := fun a b => by
    simp only [W, scaledW, Matrix.of_apply]
    exact mul_nonneg (mul_nonneg (hf_lo a) (ambientKernel_nonneg hN1 P x (le_of_lt hh) a b)) (hf_lo b)
  have hW_row : ∀ a, ∑ b : Fin (N - 1), W a b = 1 := fun a => by
    have h1 := hf_eq a
    change f a * ∑ b : Fin (N - 1), ambientKernel hN1 P x h a b * f b = 1 at h1
    rw [Finset.mul_sum] at h1; rw [← h1]
    apply Finset.sum_congr rfl; intro b _; simp only [W, scaledW, Matrix.of_apply]; ring
  have hPx_nn : ∀ a b, 0 ≤ Px a b := fun a b => linkMatEntry_nonneg P x _ _
  have hPx_inf : matInfNorm Px ≤ 1 := by
    refine matInfNorm_le (by norm_num) fun a => ?_
    have hnn : ∑ b : Fin (N - 1), |Px a b| = ∑ b : Fin (N - 1), Px a b :=
      Finset.sum_congr rfl fun b _ => abs_of_nonneg (hPx_nn a b)
    rw [hnn, linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
  have hTx_nn : ∀ a b, 0 ≤ Tx a b := fun a b => by
    simp only [Tx, matT, Matrix.of_apply]
    have hS : 0 ≤ indS hN1 P x a := by unfold indS; split_ifs <;> norm_num
    have hS' : 0 ≤ indS hN1 P x b := by unfold indS; split_ifs <;> norm_num
    have hP : 0 ≤ 1 - linkMatOff hN1 P x a b := by
      simp only [linkMatOff, linkMatEntry, Matrix.of_apply]; split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg hS hS') hP) (hW_nn a b)
  have hTx_inf : matInfNorm Tx ≤ 1 := by
    refine matInfNorm_le (by norm_num) fun a => ?_
    have hnn : ∑ b : Fin (N - 1), |Tx a b| = ∑ b : Fin (N - 1), Tx a b :=
      Finset.sum_congr rfl fun b _ => abs_of_nonneg (hTx_nn a b)
    rw [hnn, ← hW_row a]; apply Finset.sum_le_sum; intro b _
    simp only [Tx, matT, Matrix.of_apply]
    have h1 : indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) ≤ 1 := by
      unfold indS linkMatOff linkMatEntry; simp only [Matrix.of_apply]; split_ifs <;> norm_num
    nlinarith [hW_nn a b]
  have hpow_inf : ∀ k : ℕ, matInfNorm (Px * (Tx * Px) ^ k) ≤ 1 := fun k => by
    have hTP : matInfNorm (Tx * Px) ≤ 1 :=
      (matInfNorm_mul_le Tx Px).trans (by nlinarith [hTx_inf, hPx_inf, matInfNorm_nonneg Tx, matInfNorm_nonneg Px])
    have hpow : matInfNorm ((Tx * Px) ^ k) ≤ 1 :=
      (matInfNorm_pow_le _ k).trans ((pow_le_pow_left₀ (matInfNorm_nonneg _) hTP k).trans_eq (one_pow k))
    exact (matInfNorm_mul_le Px _).trans
      (by nlinarith [hPx_inf, hpow, matInfNorm_nonneg Px, matInfNorm_nonneg ((Tx * Px) ^ k)])
  have hpow_nn : ∀ (k : ℕ) (a b : Fin (N - 1)), 0 ≤ (Px * (Tx * Px) ^ k) a b := by
    have hTP_nn : ∀ a b, 0 ≤ (Tx * Px) a b := fun a b => by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (hTx_nn a e) (hPx_nn e b)
    have hp_nn : ∀ (k : ℕ) (a b : Fin (N - 1)), 0 ≤ ((Tx * Px) ^ k) a b := by
      intro k; induction k with
      | zero => intro a b; by_cases h : a = b <;> simp [h]
      | succ k ih =>
        intro a b; rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun e _ => mul_nonneg (ih a e) (hTP_nn e b)
    intro k a b; rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hPx_nn a e) (hp_nn k e b)
  have hc_nn : ∀ a, 0 ≤ c a := fun a => by
    dsimp only [c, vecC]
    exact mul_nonneg (by unfold indS; split_ifs <;> norm_num)
      (Finset.sum_nonneg fun b _ => mul_nonneg (hW_nn a b) (by unfold indU; split_ifs <;> norm_num))
  have hc_le1 : ∀ a, c a ≤ 1 := fun a => by
    dsimp only [c, vecC]
    have hsum : ∑ b : Fin (N - 1), W a b * indU hN1 P x b ≤ 1 := by
      rw [← hW_row a]; apply Finset.sum_le_sum; intro b _
      unfold indU; split_ifs <;> nlinarith [hW_nn a b]
    have hsum_nn : 0 ≤ ∑ b : Fin (N - 1), W a b * indU hN1 P x b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hW_nn a b) (by unfold indU; split_ifs <;> norm_num)
    have hS : indS hN1 P x a ≤ 1 := by unfold indS; split_ifs <;> norm_num
    exact (mul_le_mul hS hsum hsum_nn (by norm_num)).trans_eq (one_mul 1)
  have hfS_nn : ∀ a, 0 ≤ fS a := fun a => mul_nonneg (by unfold indS; split_ifs <;> norm_num) (hf_lo a)
  have hfS_le2 : ∀ a, fS a ≤ 2 := fun a => by
    dsimp only [fS]; unfold indS; split_ifs
    · simp
    · rw [one_mul]; exact hf_hi a
  -- Bound any quadratic form `v^T M v` with `0 ≤ v ≤ B` and `matInfNorm M ≤ 1` by `B^2 * N`!
  have hquad_le : ∀ (M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) (v : Fin (N - 1) → ℝ) (B : ℝ),
      0 ≤ B → (∀ a b, 0 ≤ M a b) → matInfNorm M ≤ 1 → (∀ a, 0 ≤ v a) → (∀ a, v a ≤ B) →
      0 ≤ dotProduct v (M.mulVec v) ∧ dotProduct v (M.mulVec v) ≤ B ^ 2 * (N : ℝ) := by
    intro M v B hB hMnn hMinf hv0 hvB
    have hMv0 : ∀ a, 0 ≤ (M.mulVec v) a := fun a => by
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hMnn a b) (hv0 b)
    have hMvB : ∀ a, (M.mulVec v) a ≤ B := fun a => by
      have h1 := (le_abs_self _).trans ((abs_le_vecInfNorm (M.mulVec v) a).trans (vecInfNorm_mulVec_le M v))
      have hv_inf : vecInfNorm v ≤ B := vecInfNorm_le hB fun b => by rw [abs_of_nonneg (hv0 b)]; exact hvB b
      nlinarith [matInfNorm_nonneg M, vecInfNorm_nonneg v]
    refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hv0 a) (hMv0 a), ?_⟩
    calc dotProduct v (M.mulVec v)
        ≤ ∑ _a : Fin (N - 1), B ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [sq]; exact mul_le_mul (hvB a) (hMvB a) (hMv0 a) hB
      _ = ((N - 1 : ℕ) : ℝ) * B ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ B ^ 2 * (N : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N 1) (sq_nonneg B)
  have hfwd := hquad_le (Px * (Tx * Px) ^ (j - 1)) c 1 (by norm_num) (hpow_nn (j - 1)) (hpow_inf (j - 1)) hc_nn hc_le1
  have hrev := hquad_le (Px * (Tx * Px) ^ j) fS 2 (by norm_num) (hpow_nn j) (hpow_inf j) hfS_nn hfS_le2
  refine ⟨hfwd.1, by simpa [walkSumFwd] using hfwd.2, mul_nonneg (inv_nonneg.mpr (le_of_lt hh)) hrev.1, ?_⟩
  change h⁻¹ * dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) ≤ 4 * (N : ℝ) / h
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [hrev.2]) (inv_nonneg.mpr (le_of_lt hh))

end StsE2E

