module

public import DKPAbsorberBarrier.MultisetTradeQ5
public import Mathlib.Tactic

/-!
# Pair-Graph Components, §6 Replacements, `60`-Scaled Charging, and `d_abs(K_5) ≥ 5`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Completes the end-to-end Lean 4.37.0 proof of the sharp closed-trade bound at `q = 5`:
- Defines pair-graph components via `Relation.ReflTransGen` for fixed disjoint low-free `2`-multisets `(S, T)`;
- Proves uniqueness of node partners, component disjointness, separation from `xyzcc` blocks,
  bipartite degree/edge bounds (`j ≤ min(3a, 3b, ab)`), and Formula (7) for every component;
- Executes all §6 local replacements (`H = K`, `(3,3,7)/(3,3,8)` with `H ≠ K`, and `(3,2,6)`)
  using fresh natural-number symbols above `(usedVerts F ∪ R).sup id`;
- Proves the `60`-scaled integer charging bound (`120 u ≤ 120 |F|`, with strict `+12` root slack
  in the open case) when no small dense component exists;
- Closes the simultaneous strong induction `multiset_simultaneous_q5` and lifts it to:
  - `multiset_closed_bound_q5`: `|V(F)| ≤ |F| + 2` (i.e. `w(F) ≥ 2 |V(F)| - 4`) for minimal closed `5`-multiset trades;
  - `closed_k5_trade_sharp_bound`: `5 |V(E)| ≤ |E| + 10` for edge-connected simple closed `K_5`-trades;
  - `k5_absorber_strict_gt_five`: `e(H) ≥ 5 |U| + 10 > 5 |U|` on any connected `4`-regular `K_5`-free
    leave with `|V_L| ≥ 10` (such as `L(5, m)`), proving `d_abs(K_5) ≥ 5` with strict non-attainment.
-/

@[expose] public section

namespace DKPAbsorberBarrier.MultisetTrade

open Finset

/-! ### Pair-Graph Component Structure and Disjoint Partition (§5.2) -/

/-- A valid `(S, T)` pair for the pair graph at `q = 5`: disjoint low-free `2`-multisets. -/
def GoodST (F F_res : SignedFamily) (R : Finset ℕ) (S T : Multiset ℕ) : Prop :=
  S.card = 2 ∧ T.card = 2 ∧ S ∩ T = 0 ∧
  (∀ w ∈ S, ¬ IsLow F F_res R w) ∧ (∀ w ∈ T, ¬ IsLow F F_res R w)

/-- `(orient, U)` is a valid pair-graph node for `(S, T)` in `F_res`. -/
def IsPairNode (F_res : SignedFamily) (S T : Multiset ℕ) (p : Bool × Multiset ℕ) : Prop :=
  p.2.card = 3 ∧
  (true, p.2 + (if p.1 then S else T)) ∈ F_res ∧
  (false, p.2 + (if p.1 then T else S)) ∈ F_res

/-- Single-step low-vertex adjacency between opposite-orientation nodes of `(S, T)`. -/
def pairNodeAdj (F F_res : SignedFamily) (R : Finset ℕ) (S T : Multiset ℕ)
    (p₁ p₂ : Bool × Multiset ℕ) : Prop :=
  IsPairNode F_res S T p₁ ∧ IsPairNode F_res S T p₂ ∧
  p₁.1 ≠ p₂.1 ∧ ∃ x, IsLow F F_res R x ∧ x ∈ p₁.2 ∧ x ∈ p₂.2

/-- A valid 3-low pair-graph component packaged as `(S, T, PosU, NegU)` with all structural invariants. -/
structure PairComp (F F_res : SignedFamily) (R : Finset ℕ) where
  S : Multiset ℕ
  T : Multiset ℕ
  PosU : Finset (Multiset ℕ)
  NegU : Finset (Multiset ℕ)
  hGood : GoodST F F_res R S T
  hPosValid : ∀ U ∈ PosU, IsPairNode F_res S T (true, U)
  hNegValid : ∀ U ∈ NegU, IsPairNode F_res S T (false, U)
  hPosStep : ∀ U ∈ PosU, ∀ x ∈ U, IsLow F F_res R x →
    ∃ U' ∈ NegU, x ∈ U' ∧ ∀ U'' ∈ NegU, x ∈ U'' → U'' = U'
  hNegStep : ∀ U' ∈ NegU, ∀ x ∈ U', IsLow F F_res R x →
    ∃ U ∈ PosU, x ∈ U ∧ ∀ U'' ∈ PosU, x ∈ U'' → U'' = U
  hSimple : ∀ U ∈ PosU, ∀ U' ∈ NegU, ∀ x y,
    IsLow F F_res R x → IsLow F F_res R y → x ∈ U → x ∈ U' → y ∈ U → y ∈ U' → x = y
  hSub : compFamily S T PosU NegU ≤ F_res
  hNodup : (compFamily S T PosU NegU).Nodup
  hLowPrivate : ∀ U ∈ PosU, ∀ x ∈ U, IsLow F F_res R x →
    ∀ sb ∈ F_res - compFamily S T PosU NegU, sb.2.count x = 0
  hNonempty : PosU.Nonempty ∨ NegU.Nonempty

lemma goodST_ne {F F_res : SignedFamily} {R : Finset ℕ} {S T : Multiset ℕ}
    (h : GoodST F F_res R S T) : S ≠ T := by
  intro heq; subst heq
  have h1 : S ∩ S = S := by ext z; simp
  rw [h.2.2.1] at h1
  have h2 := congrArg Multiset.card h1
  simp [h.1] at h2

lemma goodST_symm {F F_res : SignedFamily} {R : Finset ℕ} {S T : Multiset ℕ}
    (h : GoodST F F_res R S T) : GoodST F F_res R T S :=
  ⟨h.2.1, h.1, by rw [Multiset.inter_comm]; exact h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- Every block `(s, A)` in a `PairComp` is completely distinct from all other blocks of the same
`PairComp`, and has cardinality `5`. -/
lemma compFamily_card (S T : Multiset ℕ) (PosU NegU : Finset (Multiset ℕ)) :
    (compFamily S T PosU NegU).card = 2 * (PosU.card + NegU.card) := by
  have hbind : ∀ (orient : Bool) (M : Multiset (Multiset ℕ)),
      (M.bind (fun U => nodeBlocks S T orient U)).card = 2 * M.card := by
    intro orient M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons U M ih =>
      simp only [Multiset.cons_bind, Multiset.card_add, ih, Multiset.card_cons]
      have h2 : (nodeBlocks S T orient U).card = 2 := by
        cases orient <;> simp [nodeBlocks]
      omega
  unfold compFamily
  rw [Multiset.card_add, hbind true, hbind false, Finset.card_val, Finset.card_val]
  omega

/-- Swap `S ↔ T` and `PosU ↔ NegU` in a `PairComp`: leaves `compFamily` identical! -/
def PairComp.swap {F F_res : SignedFamily} {R : Finset ℕ} (C : PairComp F F_res R) :
    PairComp F F_res R where
  S := C.T
  T := C.S
  PosU := C.NegU
  NegU := C.PosU
  hGood := goodST_symm C.hGood
  hPosValid := fun U hU => by
    have h := C.hNegValid U hU
    simpa [IsPairNode] using h
  hNegValid := fun U hU => by
    have h := C.hPosValid U hU
    simpa [IsPairNode] using h
  hPosStep := C.hNegStep
  hNegStep := C.hPosStep
  hSimple := fun U hU U' hU' x y hx hy hxU hxU' hyU hyU' =>
    C.hSimple U' hU' U hU x y hx hy hxU' hxU hyU' hyU
  hSub := by
    have heq : compFamily C.T C.S C.NegU C.PosU = compFamily C.S C.T C.PosU C.NegU := by
      unfold compFamily nodeBlocks
      simp only [↓reduceIte, Bool.false_eq_true]
      exact add_comm _ _
    rw [heq]; exact C.hSub
  hNodup := by
    have heq : compFamily C.T C.S C.NegU C.PosU = compFamily C.S C.T C.PosU C.NegU := by
      unfold compFamily nodeBlocks
      simp only [↓reduceIte, Bool.false_eq_true]
      exact add_comm _ _
    rw [heq]; exact C.hNodup
  hLowPrivate := fun U hU x hx hxL sb hsb => by
    have heq : compFamily C.T C.S C.NegU C.PosU = compFamily C.S C.T C.PosU C.NegU := by
      unfold compFamily nodeBlocks
      simp only [↓reduceIte, Bool.false_eq_true]
      exact add_comm _ _
    rw [heq] at hsb
    obtain ⟨U₀, hU₀, hxU₀, _⟩ := C.hNegStep U hU x hx hxL
    exact C.hLowPrivate U₀ hU₀ x hxU₀ hxL sb hsb
  hNonempty := C.hNonempty.symm

open Classical in
/-- Edge-low set and basic counting invariants for any `PairComp`:
`j := EdgeLows.card ≤ min(3a, 3b, a*b)`, and `H, K` (the non-low multisets on `PosU, NegU`)
satisfy `H.card = 3a - j`, `K.card = 3b - j`, and the exact Formula (7) boundary identity! -/
lemma pairComp_invariants {F F_res : SignedFamily} {R : Finset ℕ}
    (C : PairComp F F_res R)
    (hLowCnt1 : ∀ x, IsLow F F_res R x → ∀ sb ∈ F_res, sb.2.count x ≤ 1) :
    let EdgeLows := C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)
    let H := ∑ U ∈ C.PosU, U.filter (fun w => ¬ IsLow F F_res R w)
    let K := ∑ U' ∈ C.NegU, U'.filter (fun w => ¬ IsLow F F_res R w)
    EdgeLows = C.NegU.biUnion (fun U' => (U'.filter (IsLow F F_res R)).toFinset) ∧
    EdgeLows.card = ∑ U ∈ C.PosU, (U.filter (IsLow F F_res R)).card ∧
    EdgeLows.card = ∑ U' ∈ C.NegU, (U'.filter (IsLow F F_res R)).card ∧
    EdgeLows.card ≤ 3 * C.PosU.card ∧
    EdgeLows.card ≤ 3 * C.NegU.card ∧
    EdgeLows.card ≤ C.PosU.card * C.NegU.card ∧
    H.card + EdgeLows.card = 3 * C.PosU.card ∧
    K.card + EdgeLows.card = 3 * C.NegU.card ∧
    (∀ z : ℕ, (∑ U ∈ C.PosU, (U.count z : ℤ)) - (∑ U' ∈ C.NegU, (U'.count z : ℤ)) =
      (H.count z : ℤ) - (K.count z : ℤ)) := by
  dsimp only
  set EdgeLows := C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)
  set EdgeLowsN := C.NegU.biUnion (fun U' => (U'.filter (IsLow F F_res R)).toFinset)
  set H := ∑ U ∈ C.PosU, U.filter (fun w => ¬ IsLow F F_res R w)
  set K := ∑ U' ∈ C.NegU, U'.filter (fun w => ¬ IsLow F F_res R w)
  -- Every low `x` in `U ∈ PosU` has multiplicity `1` in `U`, and appears in a UNIQUE `U ∈ PosU`!
  have hU_nodup_low : ∀ U ∈ C.PosU, (U.filter (IsLow F F_res R)).Nodup := by
    intro U hU
    rw [Multiset.nodup_iff_count_le_one]
    intro x; rw [Multiset.count_filter]
    split_ifs with hx
    · have h1 := hLowCnt1 x hx (true, U + C.S) (C.hPosValid U hU).2.1
      dsimp only at h1; rw [Multiset.count_add] at h1; omega
    · exact Nat.zero_le 1
  have hU'_nodup_low : ∀ U' ∈ C.NegU, (U'.filter (IsLow F F_res R)).Nodup := by
    intro U' hU'
    rw [Multiset.nodup_iff_count_le_one]
    intro x; rw [Multiset.count_filter]
    split_ifs with hx
    · have h1 := hLowCnt1 x hx (true, U' + C.T) (C.hNegValid U' hU').2.1
      dsimp only at h1; rw [Multiset.count_add] at h1; omega
    · exact Nat.zero_le 1
  have hPos_disj : ∀ U₁ ∈ C.PosU, ∀ U₂ ∈ C.PosU, U₁ ≠ U₂ →
      Disjoint (U₁.filter (IsLow F F_res R)).toFinset (U₂.filter (IsLow F F_res R)).toFinset := by
    intro U₁ h1 U₂ h2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx1) with ⟨hxU1, hxL⟩
    rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx2) with ⟨hxU2, _⟩
    obtain ⟨U', hU', hxU', _⟩ := C.hPosStep U₁ h1 x hxU1 hxL
    obtain ⟨U₀, _, _, huniq⟩ := C.hNegStep U' hU' x hxU' hxL
    exact hne ((huniq U₁ h1 hxU1).trans (huniq U₂ h2 hxU2).symm)
  have hNeg_disj : ∀ U₁ ∈ C.NegU, ∀ U₂ ∈ C.NegU, U₁ ≠ U₂ →
      Disjoint (U₁.filter (IsLow F F_res R)).toFinset (U₂.filter (IsLow F F_res R)).toFinset := by
    intro U₁ h1 U₂ h2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx1) with ⟨hxU1, hxL⟩
    rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx2) with ⟨hxU2, _⟩
    obtain ⟨U, hU, hxU, _⟩ := C.hNegStep U₁ h1 x hxU1 hxL
    obtain ⟨U'₀, _, _, huniq⟩ := C.hPosStep U hU x hxU hxL
    exact hne ((huniq U₁ h1 hxU1).trans (huniq U₂ h2 hxU2).symm)
  have hEdgeEq : EdgeLows = EdgeLowsN := by
    ext x
    simp only [EdgeLows, EdgeLowsN, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter]
    constructor
    · rintro ⟨U, hU, hxU, hxL⟩
      obtain ⟨U', hU', hxU', _⟩ := C.hPosStep U hU x hxU hxL
      exact ⟨U', hU', hxU', hxL⟩
    · rintro ⟨U', hU', hxU', hxL⟩
      obtain ⟨U, hU, hxU, _⟩ := C.hNegStep U' hU' x hxU' hxL
      exact ⟨U, hU, hxU, hxL⟩
  have hCardPos : EdgeLows.card = ∑ U ∈ C.PosU, (U.filter (IsLow F F_res R)).card := by
    rw [Finset.card_biUnion (fun U₁ h1 U₂ h2 hne => hPos_disj U₁ h1 U₂ h2 hne)]
    exact Finset.sum_congr rfl fun U hU => Multiset.toFinset_card_of_nodup (hU_nodup_low U hU)
  have hCardNeg : EdgeLows.card = ∑ U' ∈ C.NegU, (U'.filter (IsLow F F_res R)).card := by
    rw [hEdgeEq, Finset.card_biUnion (fun U₁ h1 U₂ h2 hne => hNeg_disj U₁ h1 U₂ h2 hne)]
    exact Finset.sum_congr rfl fun U' hU' => Multiset.toFinset_card_of_nodup (hU'_nodup_low U' hU')
  have hle3a : EdgeLows.card ≤ 3 * C.PosU.card := by
    rw [hCardPos]
    calc ∑ U ∈ C.PosU, (U.filter (IsLow F F_res R)).card
        ≤ ∑ U ∈ C.PosU, U.card := Finset.sum_le_sum fun U _ => Multiset.card_le_card (Multiset.filter_le _ _)
      _ = ∑ _U ∈ C.PosU, 3 := Finset.sum_congr rfl fun U hU => (C.hPosValid U hU).1
      _ = 3 * C.PosU.card := by simp [mul_comm]
  have hle3b : EdgeLows.card ≤ 3 * C.NegU.card := by
    rw [hCardNeg]
    calc ∑ U' ∈ C.NegU, (U'.filter (IsLow F F_res R)).card
        ≤ ∑ U' ∈ C.NegU, U'.card := Finset.sum_le_sum fun U' _ => Multiset.card_le_card (Multiset.filter_le _ _)
      _ = ∑ _U' ∈ C.NegU, 3 := Finset.sum_congr rfl fun U' hU' => (C.hNegValid U' hU').1
      _ = 3 * C.NegU.card := by simp [mul_comm]
  have hle_ab : EdgeLows.card ≤ C.PosU.card * C.NegU.card := by
    -- Inject `EdgeLows` into `C.PosU ×ˢ C.NegU` via `(unique U ∈ PosU, unique U' ∈ NegU)`!
    let f : ℕ → Multiset ℕ × Multiset ℕ := fun x =>
      if h : ∃ U ∈ C.PosU, ∃ U' ∈ C.NegU, x ∈ U ∧ x ∈ U' then
        (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
      else (0, 0)
    have hmaps : ∀ x ∈ EdgeLows, f x ∈ C.PosU ×ˢ C.NegU ∧ x ∈ (f x).1 ∧ x ∈ (f x).2 ∧ IsLow F F_res R x := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨U, hU, hxU⟩
      rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hxU) with ⟨hxU', hxL⟩
      obtain ⟨U', hU', hxU'', _⟩ := C.hPosStep U hU x hxU' hxL
      have hex : ∃ A ∈ C.PosU, ∃ B ∈ C.NegU, x ∈ A ∧ x ∈ B := ⟨U, hU, U', hU', hxU', hxU''⟩
      simp only [f, hex, ↓reduceDIte]
      have h1 := Classical.choose_spec hex
      have h2 := Classical.choose_spec h1.2
      exact ⟨Finset.mem_product.mpr ⟨h1.1, h2.1⟩, h2.2.1, h2.2.2, hxL⟩
    have hinj : Set.InjOn f (EdgeLows : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := hmaps x hx
      have hy' := hmaps y hy
      rw [hxy] at hx'
      exact C.hSimple (f y).1 (Finset.mem_product.mp hy'.1).1 (f y).2 (Finset.mem_product.mp hy'.1).2
        x y hx'.2.2.2 hy'.2.2.2 hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1
    have hsub : EdgeLows.image f ⊆ C.PosU ×ˢ C.NegU := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hmaps x hx).1
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_product] at hc
  have hcard_sum : ∀ (A : Finset (Multiset ℕ)) (f : Multiset ℕ → Multiset ℕ),
      (∑ U ∈ A, f U).card = ∑ U ∈ A, (f U).card := by
    intro A f
    induction A using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.card_add, ih]
  have hHcard : H.card + EdgeLows.card = 3 * C.PosU.card := by
    rw [hCardPos, show H = ∑ U ∈ C.PosU, U.filter (fun w => ¬ IsLow F F_res R w) from rfl,
      hcard_sum, ← Finset.sum_add_distrib]
    calc ∑ U ∈ C.PosU, ((U.filter (fun w => ¬ IsLow F F_res R w)).card + (U.filter (IsLow F F_res R)).card)
        = ∑ U ∈ C.PosU, U.card := Finset.sum_congr rfl fun U _ => by
            have := Multiset.filter_add_not (IsLow F F_res R) U
            have hc := congrArg Multiset.card this
            rw [Multiset.card_add] at hc; omega
      _ = ∑ _U ∈ C.PosU, 3 := Finset.sum_congr rfl fun U hU => (C.hPosValid U hU).1
      _ = 3 * C.PosU.card := by simp [mul_comm]
  have hKcard : K.card + EdgeLows.card = 3 * C.NegU.card := by
    rw [hCardNeg, show K = ∑ U' ∈ C.NegU, U'.filter (fun w => ¬ IsLow F F_res R w) from rfl,
      hcard_sum, ← Finset.sum_add_distrib]
    calc ∑ U' ∈ C.NegU, ((U'.filter (fun w => ¬ IsLow F F_res R w)).card + (U'.filter (IsLow F F_res R)).card)
        = ∑ U' ∈ C.NegU, U'.card := Finset.sum_congr rfl fun U' _ => by
            have := Multiset.filter_add_not (IsLow F F_res R) U'
            have hc := congrArg Multiset.card this
            rw [Multiset.card_add] at hc; omega
      _ = ∑ _U' ∈ C.NegU, 3 := Finset.sum_congr rfl fun U' hU' => (C.hNegValid U' hU').1
      _ = 3 * C.NegU.card := by simp [mul_comm]
  have hdiff : ∀ z : ℕ, (∑ U ∈ C.PosU, (U.count z : ℤ)) - (∑ U' ∈ C.NegU, (U'.count z : ℤ)) =
      (H.count z : ℤ) - (K.count z : ℤ) := by
    intro z
    have hsum_cnt : ∀ (A : Finset (Multiset ℕ)),
        (∑ U ∈ A, U.filter (fun w => ¬ IsLow F F_res R w)).count z =
          ∑ U ∈ A, if ¬ IsLow F F_res R z then U.count z else 0 := by
      intro A
      induction A using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Multiset.count_add, ih, Multiset.count_filter]
    by_cases hzL : IsLow F F_res R z
    · -- Low `z`: `H.count z = 0 = K.count z`, and `z` occurs `1` time in `PosU` iff `1` time in `NegU`!
      have hHz : H.count z = 0 := by
        change (∑ U ∈ C.PosU, U.filter (fun w => ¬ IsLow F F_res R w)).count z = 0
        rw [hsum_cnt C.PosU]; simp [hzL]
      have hKz : K.count z = 0 := by
        change (∑ U' ∈ C.NegU, U'.filter (fun w => ¬ IsLow F F_res R w)).count z = 0
        rw [hsum_cnt C.NegU]; simp [hzL]
      rw [hHz, hKz, sub_self]
      by_cases hzE : z ∈ EdgeLows
      · rcases Finset.mem_biUnion.mp hzE with ⟨U₀, hU₀, hzU₀⟩
        have hzU₀' : z ∈ U₀ := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hzU₀)).1
        obtain ⟨U'₀, hU'₀, hzU'₀, huniqN⟩ := C.hPosStep U₀ hU₀ z hzU₀' hzL
        obtain ⟨U₁, hU₁, hzU₁, huniqP⟩ := C.hNegStep U'₀ hU'₀ z hzU'₀ hzL
        have hU01 : U₀ = U₁ := huniqP U₀ hU₀ hzU₀'
        subst hU01
        have hsumP : ∑ U ∈ C.PosU, (U.count z : ℤ) = 1 := by
          rw [Finset.sum_eq_single U₀]
          · have h1 := hLowCnt1 z hzL (true, U₀ + C.S) (C.hPosValid U₀ hU₀).2.1
            dsimp only at h1; rw [Multiset.count_add] at h1
            have hpos : 0 < U₀.count z := Multiset.count_pos.mpr hzU₀'
            have : U₀.count z = 1 := by omega
            simp [this]
          · intro U hU hne
            have hnot : z ∉ U := fun hzU => hne (huniqP U hU hzU)
            simp [Multiset.count_eq_zero.mpr hnot]
          · intro h; exact absurd hU₀ h
        have hsumN : ∑ U' ∈ C.NegU, (U'.count z : ℤ) = 1 := by
          rw [Finset.sum_eq_single U'₀]
          · have h1 := hLowCnt1 z hzL (true, U'₀ + C.T) (C.hNegValid U'₀ hU'₀).2.1
            dsimp only at h1; rw [Multiset.count_add] at h1
            have hpos : 0 < U'₀.count z := Multiset.count_pos.mpr hzU'₀
            have : U'₀.count z = 1 := by omega
            simp [this]
          · intro U' hU' hne
            have hnot : z ∉ U' := fun hzU' => hne (huniqN U' hU' hzU')
            simp [Multiset.count_eq_zero.mpr hnot]
          · intro h; exact absurd hU'₀ h
        rw [hsumP, hsumN, sub_self]
      · have hsumP : ∑ U ∈ C.PosU, (U.count z : ℤ) = 0 :=
          Finset.sum_eq_zero fun U hU => by
            have hnot : z ∉ U := fun hzU => hzE (Finset.mem_biUnion.mpr
              ⟨U, hU, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzU, hzL⟩)⟩)
            simp [Multiset.count_eq_zero.mpr hnot]
        have hsumN : ∑ U' ∈ C.NegU, (U'.count z : ℤ) = 0 :=
          Finset.sum_eq_zero fun U' hU' => by
            have hnot : z ∉ U' := fun hzU' => hzE (hEdgeEq.symm ▸ Finset.mem_biUnion.mpr
              ⟨U', hU', Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzU', hzL⟩)⟩)
            simp [Multiset.count_eq_zero.mpr hnot]
        rw [hsumP, hsumN, sub_self]
    · -- Non-low `z`: `H.count z = ∑_{U ∈ PosU} U.count z` and `K.count z = ∑_{U' ∈ NegU} U'.count z`!
      have hHz : (H.count z : ℤ) = ∑ U ∈ C.PosU, (U.count z : ℤ) := by
        have h1 : H.count z = ∑ U ∈ C.PosU, U.count z := by
          change (∑ U ∈ C.PosU, U.filter (fun w => ¬ IsLow F F_res R w)).count z = _
          rw [hsum_cnt C.PosU]; simp [hzL]
        rw [h1]; push_cast; rfl
      have hKz : (K.count z : ℤ) = ∑ U' ∈ C.NegU, (U'.count z : ℤ) := by
        have h1 : K.count z = ∑ U' ∈ C.NegU, U'.count z := by
          change (∑ U' ∈ C.NegU, U'.filter (fun w => ¬ IsLow F F_res R w)).count z = _
          rw [hsum_cnt C.NegU]; simp [hzL]
        rw [h1]; push_cast; rfl
      rw [hHz, hKz]
  exact ⟨hEdgeEq, hCardPos, hCardNeg, hle3a, hle3b, hle_ab, hHcard, hKcard, hdiff⟩

/-! ### Construction of a `PairComp` Starting from Any 3-Low Triple-Partner Block -/

open Classical in
/-- Given a 3-low block `(true, U₀ + S)` with partner `(false, U₀ + T)` in `F_res`
(where `U₀` has 3 distinct low vertices and `GoodST F F_res R S T`), the reachable component
under `pairNodeAdj` forms a valid `PairComp F F_res R` containing `(true, U₀)`! -/
lemma exists_pairComp_of_three_low
    {F F_res : SignedFamily} {T_tw : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T_tw + F_res)
    (hTap : ∀ t ∈ T_tw, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {S T U₀ : Multiset ℕ} (hGood : GoodST F F_res R S T)
    (hU₀valid : IsPairNode F_res S T (true, U₀))
    (hU₀3 : (U₀.filter (IsLow F F_res R)).card = 3) :
    ∃ C : PairComp F F_res R, C.S = S ∧ C.T = T ∧ U₀ ∈ C.PosU ∧
      (∀ p : Bool × Multiset ℕ,
        ((p.1 = true ∧ p.2 ∈ C.PosU) ∨ (p.1 = false ∧ p.2 ∈ C.NegU)) ↔
        Relation.ReflTransGen (pairNodeAdj F F_res R S T) (true, U₀) p) := by
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hResUnif : IsUniform 5 F_res := isUniform_of_le hF hResLe
  have hResNoId : ¬ HasIdenticalOpp F_res := fun ⟨B, h1, h2⟩ =>
    hNoId ⟨B, Multiset.mem_of_le hResLe h1, Multiset.mem_of_le hResLe h2⟩
  -- Finite universe of candidate triples `U`: `{sb.2 - S | sb ∈ F_res} ∪ {sb.2 - T | sb ∈ F_res}`
  let UnivU : Finset (Multiset ℕ) :=
    F_res.toFinset.image (fun sb => sb.2 - S) ∪ F_res.toFinset.image (fun sb => sb.2 - T)
  have hInUniv : ∀ p : Bool × Multiset ℕ, IsPairNode F_res S T p → p.2 ∈ UnivU := by
    intro ⟨o, U⟩ hvalid
    cases o
    · simp only [IsPairNode, Bool.false_eq_true, ↓reduceIte] at hvalid
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(true, U + T), Multiset.mem_toFinset.mpr hvalid.2.1,
        by ext z; simp⟩
    · simp only [IsPairNode, ↓reduceIte] at hvalid
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(true, U + S), Multiset.mem_toFinset.mpr hvalid.2.1,
        by ext z; simp⟩
  let Reach (p : Bool × Multiset ℕ) : Prop :=
    Relation.ReflTransGen (pairNodeAdj F F_res R S T) (true, U₀) p
  let PosU : Finset (Multiset ℕ) := UnivU.filter (fun U => Reach (true, U))
  let NegU : Finset (Multiset ℕ) := UnivU.filter (fun U => Reach (false, U))
  have hReach_valid : ∀ p, Reach p → IsPairNode F_res S T p := by
    intro p hp
    induction hp with
    | refl => exact hU₀valid
    | tail _ hstep _ => exact hstep.2.1
  have hPos_iff : ∀ U, U ∈ PosU ↔ Reach (true, U) := fun U => by
    simp only [PosU, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hInUniv (true, U) (hReach_valid _ h), h⟩⟩
  have hNeg_iff : ∀ U, U ∈ NegU ↔ Reach (false, U) := fun U => by
    simp only [NegU, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hInUniv (false, U) (hReach_valid _ h), h⟩⟩
  -- Symmetry of `pairNodeAdj`
  have hadj_symm : ∀ p₁ p₂, pairNodeAdj F F_res R S T p₁ p₂ → pairNodeAdj F F_res R S T p₂ p₁ := by
    rintro p₁ p₂ ⟨h1, h2, hne, x, hxL, hx1, hx2⟩
    exact ⟨h2, h1, hne.symm, x, hxL, hx2, hx1⟩
  -- Every reached node has multiplicity-1 blocks in `F_res`!
  -- Wait: prove that every reached node EITHER has `≥ 2` lows (multiplicity 1 by `q5_two_lows_unique_partner`)
  -- OR has `1` low `x` and is adjacent to a node with `≥ 2` lows!
  have hReach_low_ge1 : ∀ p, Reach p → 1 ≤ (p.2.filter (IsLow F F_res R)).card := by
    intro p hp
    induction hp with
    | refl => dsimp only; omega
    | tail _ hstep _ =>
      rcases hstep.2.2.2 with ⟨x, hxL, _, hx2⟩
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨x, Multiset.mem_filter.mpr ⟨hx2, hxL⟩⟩
  have hReach_ge2_or_nbr : ∀ p, Reach p →
      2 ≤ (p.2.filter (IsLow F F_res R)).card ∨
      ∃ q, Reach q ∧ pairNodeAdj F F_res R S T q p ∧ 2 ≤ (q.2.filter (IsLow F F_res R)).card := by
    intro p hp
    induction hp with
    | refl => left; dsimp only; omega
    | @tail q r hq hstep ih =>
      by_cases hr2 : 2 ≤ (r.2.filter (IsLow F F_res R)).card
      · exact Or.inl hr2
      · right
        rcases ih with hq2 | ⟨q₀, _, hstep0, hq₀2⟩
        · exact ⟨q, hq, hstep, hq2⟩
        · by_cases hq2' : 2 ≤ (q.2.filter (IsLow F F_res R)).card
          · exact ⟨q, hq, hstep, hq2'⟩
          · -- `q` has exactly `1` low, so the low `x` in `hstep0` equals the low `y` in `hstep`, hence `r = q₀`!
            rcases hstep0.2.2.2 with ⟨x, hxL, hx0, hxq⟩
            rcases hstep.2.2.2 with ⟨y, hyL, hyq, hyr⟩
            have hxy : x = y := by
              by_contra hne
              have hpair : ({x, y} : Multiset ℕ) ≤ q.2.filter (IsLow F F_res R) := by
                rw [Multiset.le_iff_count]; intro z
                simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
                by_cases hzx : z = x
                · subst hzx; simp [hne]; exact Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hxq, hxL⟩)
                · by_cases hzy : z = y
                  · subst hzy; simp [Ne.symm hne]; exact Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hyq, hyL⟩)
                  · simp [hzx, hzy]
              have hc := Multiset.card_le_card hpair
              simp at hc; omega
            subst hxy
            -- Both `q₀` and `r` are opposite-orientation partners of `q` at low `x`, so `r = q₀`!
            have hr_eq : r = q₀ := by
              -- Use `pair_graph_step` at `q` and low `x`: the other two blocks of `x` are uniquely `q₀` and `r`!
              rcases q with ⟨oq, Uq⟩
              rcases q₀ with ⟨o0, U0⟩
              rcases r with ⟨or_, Ur⟩
              have ho0 : o0 = !oq := by cases oq <;> cases o0 <;> simp_all [pairNodeAdj]
              have hor : or_ = !oq := by cases oq <;> cases or_ <;> simp_all [pairNodeAdj]
              subst ho0 hor
              have hq_val := hstep.1
              have h0_val := hstep0.1
              have hr_val := hstep.2.1
              -- Apply `pair_graph_step` with `s = true` at `(true, Uq + S_q), (false, Uq + T_q)`
              let Sq := if oq then S else T
              let Tq := if oq then T else S
              have hGq : GoodST F F_res R Sq Tq := by
                cases oq
                · exact goodST_symm hGood
                · exact hGood
              have h1q : (true, Uq + Sq) ∈ F_res := hq_val.2.1
              have h2q : (false, Uq + Tq) ∈ F_res := hq_val.2.2
              obtain ⟨U', _, _, h4le, hrem0⟩ := pair_graph_step hF hNoId hBdry hDecomp hTap hResNoTw
                hq_val.1 hGq.1 hGq.2.1 hGq.2.2.1 hGq.2.2.2.1 hGq.2.2.2.2 h1q h2q hxq hxL
              -- Both `(true, U0 + Tq)` and `(true, Ur + Tq)` are in `F_res` and contain `x` and differ from `(true, Uq + Sq)`!
              have h0_in : (true, U0 + Tq) ∈ F_res := by
                cases oq <;> simpa [Sq, Tq, IsPairNode] using h0_val.2.1
              have hr_in : (true, Ur + Tq) ∈ F_res := by
                cases oq <;> simpa [Sq, Tq, IsPairNode] using hr_val.2.1
              have h0_neg : (false, U0 + Sq) ∈ F_res := by
                cases oq <;> simpa [Sq, Tq, IsPairNode] using h0_val.2.2
              have hr_neg : (false, Ur + Sq) ∈ F_res := by
                cases oq <;> simpa [Sq, Tq, IsPairNode] using hr_val.2.2
              have hne_U : ∀ V : Multiset ℕ, (true, V + Tq) ∈ F_res → (false, V + Sq) ∈ F_res →
                  x ∈ V → V = U' := by
                intro V hVp hVn hxV
                have hmem4 : (true, V + Tq) ∈ ({(true, Uq + Sq), (true, U' + Tq), (false, Uq + Tq), (false, U' + Sq)} : SignedFamily) := by
                  by_contra hnot
                  have hsub : (true, V + Tq) ∈ F_res - {(true, Uq + Sq), (true, U' + Tq), (false, Uq + Tq), (false, U' + Sq)} := by
                    rw [Multiset.mem_sub]
                    have hc0 : ({(true, Uq + Sq), (true, U' + Tq), (false, Uq + Tq), (false, U' + Sq)} : SignedFamily).count (true, V + Tq) = 0 :=
                      Multiset.count_eq_zero.mpr hnot
                    have hcf : 0 < F_res.count (true, V + Tq) := Multiset.count_pos.mpr hVp
                    omega
                  have h0 := hrem0 (true, V + Tq) hsub
                  have hpos : 0 < (V + Tq).count x := Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inl hxV))
                  dsimp only at h0; omega
                simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
                  Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, or_false] at hmem4
                rcases hmem4 with hEq | hEq
                · -- `V + Tq = Uq + Sq`: then `Uq + Sq` and `V + Sq`? Wait: `V + Tq = Uq + Sq` means `(true, Uq + Sq) = (true, V + Tq)`.
                  -- Could `V + Sq = Uq + Tq` too? By `pair_graph_bipartite`, that forces `Sq = Tq`, impossible!
                  -- Otherwise `V + Sq` is the OTHER negative block `U' + Sq`? No, if `V + Tq = Uq + Sq`, then `V + Sq` is a negative block
                  -- containing `x`, so `V + Sq = Uq + Tq` or `V + Sq = U' + Sq`.
                  -- Wait: if `V + Sq = U' + Sq`, then `V = U'`!
                  -- And if `V + Sq = Uq + Tq`, then `pair_graph_bipartite` gives `Sq = Tq`, contradiction!
                  have hmem4n : (false, V + Sq) ∈ ({(true, Uq + Sq), (true, U' + Tq), (false, Uq + Tq), (false, U' + Sq)} : SignedFamily) := by
                    by_contra hnot
                    have hsub : (false, V + Sq) ∈ F_res - {(true, Uq + Sq), (true, U' + Tq), (false, Uq + Tq), (false, U' + Sq)} := by
                      rw [Multiset.mem_sub]
                      have hc0 : ({(true, Uq + Sq), (true, U' + Tq), (false, Uq + Tq), (false, U' + Sq)} : SignedFamily).count (false, V + Sq) = 0 :=
                        Multiset.count_eq_zero.mpr hnot
                      have hcf : 0 < F_res.count (false, V + Sq) := Multiset.count_pos.mpr hVn
                      omega
                    have h0 := hrem0 (false, V + Sq) hsub
                    have hpos : 0 < (V + Sq).count x := Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inl hxV))
                    dsimp only at h0; omega
                  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
                    Prod.mk.injEq, Bool.false_eq_true, false_and, true_and, false_or] at hmem4n
                  rcases hmem4n with hEq2 | hEq2
                  · exact absurd (pair_graph_bipartite hGq.2.2.1 hEq.symm hEq2.symm) (goodST_ne hGq)
                  · exact add_right_cancel hEq2
                · exact add_right_cancel hEq
              have hU0_eq := hne_U U0 h0_in h0_neg hx0
              have hUr_eq := hne_U Ur hr_in hr_neg hyr
              rw [hU0_eq, hUr_eq]
            -- Contradiction: `r = q₀` has `≥ 2` lows, contradicting `hr2`!
            exact absurd (hr_eq ▸ hq₀2) hr2
  -- Prove `hPosStep` and `hNegStep` using `pair_graph_step`!
  have hStep : ∀ (o : Bool) (U : Multiset ℕ), Reach (o, U) → ∀ x ∈ U, IsLow F F_res R x →
      ∃ U' : Multiset ℕ, Reach (!o, U') ∧ x ∈ U' ∧
        (∀ U'' : Multiset ℕ, Reach (!o, U'') → x ∈ U'' → U'' = U') ∧
        ({(true, U + (if o then S else T)), (true, U' + (if o then T else S)),
          (false, U + (if o then T else S)), (false, U' + (if o then S else T))} : SignedFamily) ≤ F_res ∧
        (∀ sb ∈ F_res - {(true, U + (if o then S else T)), (true, U' + (if o then T else S)),
          (false, U + (if o then T else S)), (false, U' + (if o then S else T))}, sb.2.count x = 0) := by
    intro o U hU x hxU hxL
    have hUval := hReach_valid (o, U) hU
    let So := if o then S else T
    let To := if o then T else S
    have hGo : GoodST F F_res R So To := by cases o <;> [exact goodST_symm hGood; exact hGood]
    obtain ⟨U', hU'card, hxU', h4le, hrem0⟩ := pair_graph_step hF hNoId hBdry hDecomp hTap hResNoTw
      hUval.1 hGo.1 hGo.2.1 hGo.2.2.1 hGo.2.2.2.1 hGo.2.2.2.2 hUval.2.1 hUval.2.2 hxU hxL
    have hU'val : IsPairNode F_res S T (!o, U') := by
      refine ⟨hU'card, ?_, ?_⟩
      · have hmem : (true, U' + To) ∈ F_res := Multiset.mem_of_le h4le (by simp)
        cases o <;> simpa [To] using hmem
      · have hmem : (false, U' + So) ∈ F_res := Multiset.mem_of_le h4le (by simp)
        cases o <;> simpa [So] using hmem
    have hne_o : o ≠ !o := by cases o <;> decide
    have hU'reach : Reach (!o, U') :=
      Relation.ReflTransGen.tail hU ⟨hUval, hU'val, hne_o, x, hxL, hxU, hxU'⟩
    have huniq : ∀ U'' : Multiset ℕ, Reach (!o, U'') → x ∈ U'' → U'' = U' := by
      intro U'' hU'' hxU''
      have hU''val := hReach_valid (!o, U'') hU''
      have hVp : (true, U'' + To) ∈ F_res := by cases o <;> simpa [To, IsPairNode] using hU''val.2.1
      have hVn : (false, U'' + So) ∈ F_res := by cases o <;> simpa [So, IsPairNode] using hU''val.2.2
      have hmem4 : (true, U'' + To) ∈ ({(true, U + So), (true, U' + To), (false, U + To), (false, U' + So)} : SignedFamily) := by
        by_contra hnot
        have hsub : (true, U'' + To) ∈ F_res - {(true, U + So), (true, U' + To), (false, U + To), (false, U' + So)} := by
          rw [Multiset.mem_sub]
          have hc0 : ({(true, U + So), (true, U' + To), (false, U + To), (false, U' + So)} : SignedFamily).count (true, U'' + To) = 0 :=
            Multiset.count_eq_zero.mpr hnot
          have hcf : 0 < F_res.count (true, U'' + To) := Multiset.count_pos.mpr hVp
          omega
        have h0 := hrem0 (true, U'' + To) hsub
        have hpos : 0 < (U'' + To).count x := Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inl hxU''))
        dsimp only at h0; omega
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, or_false] at hmem4
      rcases hmem4 with hEq | hEq
      · have hmem4n : (false, U'' + So) ∈ ({(true, U + So), (true, U' + To), (false, U + To), (false, U' + So)} : SignedFamily) := by
          by_contra hnot
          have hsub : (false, U'' + So) ∈ F_res - {(true, U + So), (true, U' + To), (false, U + To), (false, U' + So)} := by
            rw [Multiset.mem_sub]
            have hc0 : ({(true, U + So), (true, U' + To), (false, U + To), (false, U' + So)} : SignedFamily).count (false, U'' + So) = 0 :=
              Multiset.count_eq_zero.mpr hnot
            have hcf : 0 < F_res.count (false, U'' + So) := Multiset.count_pos.mpr hVn
            omega
          have h0 := hrem0 (false, U'' + So) hsub
          have hpos : 0 < (U'' + So).count x := Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inl hxU''))
          dsimp only at h0; omega
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
          Prod.mk.injEq, Bool.false_eq_true, false_and, true_and, false_or] at hmem4n
        rcases hmem4n with hEq2 | hEq2
        · exact absurd (pair_graph_bipartite hGo.2.2.1 hEq.symm hEq2.symm) (goodST_ne hGo)
        · exact add_right_cancel hEq2
      · exact add_right_cancel hEq
    exact ⟨U', hU'reach, hxU', huniq, h4le, hrem0⟩
  -- Prove simplicity (`hSimple`): no `U ∈ PosU, U' ∈ NegU` share two distinct lows `x ≠ y`!
  have hSimple : ∀ U ∈ PosU, ∀ U' ∈ NegU, ∀ x y,
      IsLow F F_res R x → IsLow F F_res R y → x ∈ U → x ∈ U' → y ∈ U → y ∈ U' → x = y := by
    intro U hU U' hU' x y hxL hyL hxU hxU' hyU hyU'
    by_contra hxy
    have h1 : (true, U + S) ∈ F_res := (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.1
    have h2 : (false, U' + S) ∈ F_res := (hReach_valid (false, U') ((hNeg_iff U').mp hU')).2.2
    have hle3 : ((U + S) ∩ (U' + S)).card ≤ 3 :=
      residual_inter_le (by decide) hResUnif hResNoId hResNoTw h1 h2
    have hxS : x ∉ S := fun h => hGood.2.2.2.1 x h hxL
    have hyS : y ∉ S := fun h => hGood.2.2.2.1 y h hyL
    have hge4 : S + {x, y} ≤ (U + S) ∩ (U' + S) := by
      rw [Multiset.le_iff_count]; intro z
      rw [Multiset.count_add, Multiset.count_inter, Multiset.count_add, Multiset.count_add]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      by_cases hzx : z = x
      · subst hzx; simp [hxy, Multiset.count_eq_zero.mpr hxS]
        have := Multiset.count_pos.mpr hxU; have := Multiset.count_pos.mpr hxU'; omega
      · by_cases hzy : z = y
        · subst hzy; simp [Ne.symm hxy, Multiset.count_eq_zero.mpr hyS]
          have := Multiset.count_pos.mpr hyU; have := Multiset.count_pos.mpr hyU'; omega
        · simp [hzx, hzy]
    have hc4 := Multiset.card_le_card hge4
    rw [Multiset.card_add, hGood.1] at hc4
    simp at hc4; omega
  -- Prove `compFamily S T PosU NegU` is `Nodup` and `≤ F_res`!
  -- First, for any `U ∈ PosU` and `U' ∈ NegU`, `U + S ≠ U' + T` (by `pair_graph_bipartite`? Wait:
  -- could `U + S = U' + T` without `U + T = U' + S`?!
  -- CHECK! Every `U ∈ PosU` has a low `x ∈ U`, and `(true, U + S)` has `U` as its `PosU` triple;
  -- if `U + S = U' + T`, then `U' + T` is a POSITIVE block of BOTH `(true, U)` AND `(false, U')`!
  -- Can a single positive block `(true, A)` belong to BOTH a positive node `(U, S, T)` AND a negative node `(U', T, S)`?
  -- CHECK! Look at `x` in `U` (and `A = U + S = U' + T`):
  -- Since `S` and `T` have NO lows, `A` has the EXACT SAME lows as `U` AND the EXACT SAME lows as `U'`!
  -- Case 1: `A` has `≥ 2` lows `x ≠ y`. Then by `q5_two_lows_unique_partner`, `A` has a UNIQUE opposite partner
  -- containing `x, y`! Both `U + T` and `U' + S` are opposite blocks in `F_res` containing `x, y`, so `U + T = U' + S`!
  -- Then `U + S = U' + T` AND `U + T = U' + S` forces `S = T` by `pair_graph_bipartite`, CONTRADICTION!
  -- Case 2: `A` has `1` low `x`. By `hReach_ge2_or_nbr`, `(true, U)` has a neighbor `(false, V)` via `x` with `≥ 2` lows!
  -- Its negative block is `(false, V + S)` (containing `≥ 2` lows), and `x`'s OTHER negative block is `(false, U + T)` (having `1` low)!
  -- Meanwhile `(false, U')` has `1` low `x`, so its negative block `(false, U' + S)` ALSO has `1` low `x`!
  -- Since `x` has ONLY TWO negative blocks in `F_res` — one with `≥ 2` lows and one with `1` low — they MUST coincide:
  -- `U + T = U' + S`! Again `pair_graph_bipartite` forces `S = T`, CONTRADICTION!
  -- WHOA!! WHAT A CLEAN PROOF OF BLOCK-DISJOINTNESS!!
  have hDisjPN_pos : ∀ U ∈ PosU, ∀ U' ∈ NegU, U + S ≠ U' + T := by
    intro U hU U' hU' heq
    have hLowSame : ∀ w, IsLow F F_res R w → (w ∈ U ↔ w ∈ U') := by
      intro w hwL
      have h1 := congrArg (fun M => w ∈ M) heq
      simp only [Multiset.mem_add] at h1
      have hwS : w ∉ S := fun h => hGood.2.2.2.1 w h hwL
      have hwT : w ∉ T := fun h => hGood.2.2.2.2 w h hwL
      tauto
    have hLowCardSame : (U.filter (IsLow F F_res R)).card = (U'.filter (IsLow F F_res R)).card := by
      congr 1; ext w
      rw [Multiset.count_filter, Multiset.count_filter]
      split_ifs with hwL
      · have h1 := congrArg (fun M => M.count w) heq
        rw [Multiset.count_add, Multiset.count_add,
          Multiset.count_eq_zero.mpr (fun h => hGood.2.2.2.1 w h hwL),
          Multiset.count_eq_zero.mpr (fun h => hGood.2.2.2.2 w h hwL), add_zero, add_zero] at h1
        exact h1
      · rfl
    have hUT_eq : U + T = U' + S := by
      by_cases hge2 : 2 ≤ (U.filter (IsLow F F_res R)).card
      · -- Extract two distinct lows `x ≠ y ∈ U`
        have hnod : (U.filter (IsLow F F_res R)).Nodup := by
          rw [Multiset.nodup_iff_count_le_one]; intro w; rw [Multiset.count_filter]
          split_ifs with hw
          · have h1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hw
              (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.1
            dsimp only at h1; rw [Multiset.count_add] at h1; omega
          · exact Nat.zero_le 1
        let FL := (U.filter (IsLow F F_res R)).toFinset
        have hFL2 : 2 ≤ FL.card := by rwa [Multiset.toFinset_card_of_nodup hnod]
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < FL.card)
        rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx) with ⟨hxU, hxL⟩
        rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy) with ⟨hyU, hyL⟩
        have hxU' : x ∈ U' := (hLowSame x hxL).mp hxU
        have hyU' : y ∈ U' := (hLowSame y hyL).mp hyU
        obtain ⟨_, B₀, _, _, _, _, huniq⟩ := q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw
          (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.1 hxy
          (Multiset.mem_add.mpr (Or.inl hxU)) (Multiset.mem_add.mpr (Or.inl hyU)) hxL hyL
        have h1 := huniq (U + T) (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.2
          (Multiset.mem_add.mpr (Or.inl hxU)) (Multiset.mem_add.mpr (Or.inl hyU))
        have h2 := huniq (U' + S) (hReach_valid (false, U') ((hNeg_iff U').mp hU')).2.2
          (Multiset.mem_add.mpr (Or.inl hxU')) (Multiset.mem_add.mpr (Or.inl hyU'))
        exact h1.trans h2.symm
      · -- `U` has exactly `1` low `x`, and its neighbor `(false, V)` via `x` has `≥ 2` lows!
        rcases hReach_ge2_or_nbr (true, U) ((hPos_iff U).mp hU) with h2 | ⟨⟨oV, V⟩, hVreach, hVadj, hV2⟩
        · exact absurd h2 hge2
        · have hoV : oV = false := by have h := hVadj.2.2.1; cases oV <;> simp at h ⊢
          subst hoV
          rcases hVadj.2.2.2 with ⟨x, hxL, hxV, hxU⟩
          have hxU' : x ∈ U' := (hLowSame x hxL).mp hxU
          obtain ⟨V₀, hV₀r, hxV₀, huniqN, _, hrem₀⟩ := hStep true U ((hPos_iff U).mp hU) x hxU hxL
          have hVV₀ : V = V₀ := huniqN V hVreach hxV
          subst hVV₀
          have hU'S_m : (false, U' + S) ∈ F_res := (hReach_valid (false, U') ((hNeg_iff U').mp hU')).2.2
          have hmem4 : (false, U' + S) ∈ ({(true, U + S), (true, V + T), (false, U + T), (false, V + S)} : SignedFamily) := by
            by_contra hnot
            have hsub : (false, U' + S) ∈ F_res - {(true, U + S), (true, V + T), (false, U + T), (false, V + S)} := by
              rw [Multiset.mem_sub]
              have hc0 : ({(true, U + S), (true, V + T), (false, U + T), (false, V + S)} : SignedFamily).count (false, U' + S) = 0 :=
                Multiset.count_eq_zero.mpr hnot
              have hcf : 0 < F_res.count (false, U' + S) := Multiset.count_pos.mpr hU'S_m
              omega
            have h0 := hrem₀ (false, U' + S) hsub
            have hpos : 0 < (U' + S).count x := Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inl hxU'))
            dsimp only at h0; omega
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
            Prod.mk.injEq, Bool.false_eq_true, false_and, true_and, false_or] at hmem4
          rcases hmem4 with hEq | hEq
          · exact hEq.symm
          · -- `U' + S = V + S` → `U' = V` → `(U'.filter isLow).card ≥ 2`, contradicting `hge2`!
            have hU'V : U' = V := add_right_cancel hEq
            rw [hU'V] at hLowCardSame
            dsimp only at hV2; omega
    exact absurd (pair_graph_bipartite hGood.2.2.1 heq hUT_eq) (goodST_ne hGood)
  have hDisjPN_neg : ∀ U ∈ PosU, ∀ U' ∈ NegU, U + T ≠ U' + S := by
    intro U hU U' hU' heq
    have hLowSame : ∀ w, IsLow F F_res R w → (w ∈ U ↔ w ∈ U') := by
      intro w hwL
      have h1 := congrArg (fun M => w ∈ M) heq
      simp only [Multiset.mem_add] at h1
      have hwS : w ∉ S := fun h => hGood.2.2.2.1 w h hwL
      have hwT : w ∉ T := fun h => hGood.2.2.2.2 w h hwL
      tauto
    have hLowCardSame : (U.filter (IsLow F F_res R)).card = (U'.filter (IsLow F F_res R)).card := by
      congr 1; ext w
      rw [Multiset.count_filter, Multiset.count_filter]
      split_ifs with hwL
      · have h1 := congrArg (fun M => M.count w) heq
        rw [Multiset.count_add, Multiset.count_add,
          Multiset.count_eq_zero.mpr (fun h => hGood.2.2.2.1 w h hwL),
          Multiset.count_eq_zero.mpr (fun h => hGood.2.2.2.2 w h hwL), add_zero, add_zero] at h1
        exact h1
      · rfl
    have hUS_eq : U + S = U' + T := by
      by_cases hge2 : 2 ≤ (U.filter (IsLow F F_res R)).card
      · have hnod : (U.filter (IsLow F F_res R)).Nodup := by
          rw [Multiset.nodup_iff_count_le_one]; intro w; rw [Multiset.count_filter]
          split_ifs with hw
          · have h1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hw
              (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.1
            dsimp only at h1; rw [Multiset.count_add] at h1; omega
          · exact Nat.zero_le 1
        let FL := (U.filter (IsLow F F_res R)).toFinset
        have hFL2 : 2 ≤ FL.card := by rwa [Multiset.toFinset_card_of_nodup hnod]
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < FL.card)
        rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx) with ⟨hxU, hxL⟩
        rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy) with ⟨hyU, hyL⟩
        have hxU' : x ∈ U' := (hLowSame x hxL).mp hxU
        have hyU' : y ∈ U' := (hLowSame y hyL).mp hyU
        obtain ⟨_, B₀, _, _, _, _, huniq⟩ := q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw
          (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.2 hxy
          (Multiset.mem_add.mpr (Or.inl hxU)) (Multiset.mem_add.mpr (Or.inl hyU)) hxL hyL
        have h1 := huniq (U + S) (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.1
          (Multiset.mem_add.mpr (Or.inl hxU)) (Multiset.mem_add.mpr (Or.inl hyU))
        have h2 := huniq (U' + T) (hReach_valid (false, U') ((hNeg_iff U').mp hU')).2.1
          (Multiset.mem_add.mpr (Or.inl hxU')) (Multiset.mem_add.mpr (Or.inl hyU'))
        exact h1.trans h2.symm
      · rcases hReach_ge2_or_nbr (true, U) ((hPos_iff U).mp hU) with h2 | ⟨⟨oV, V⟩, hVreach, hVadj, hV2⟩
        · exact absurd h2 hge2
        · have hoV : oV = false := by have h := hVadj.2.2.1; cases oV <;> simp at h ⊢
          subst hoV
          rcases hVadj.2.2.2 with ⟨x, hxL, hxV, hxU⟩
          have hxU' : x ∈ U' := (hLowSame x hxL).mp hxU
          obtain ⟨V₀, hV₀r, hxV₀, huniqN, _, hrem₀⟩ := hStep true U ((hPos_iff U).mp hU) x hxU hxL
          have hVV₀ : V = V₀ := huniqN V hVreach hxV
          subst hVV₀
          have hU'T_m : (true, U' + T) ∈ F_res := (hReach_valid (false, U') ((hNeg_iff U').mp hU')).2.1
          have hmem4 : (true, U' + T) ∈ ({(true, U + S), (true, V + T), (false, U + T), (false, V + S)} : SignedFamily) := by
            by_contra hnot
            have hsub : (true, U' + T) ∈ F_res - {(true, U + S), (true, V + T), (false, U + T), (false, V + S)} := by
              rw [Multiset.mem_sub]
              have hc0 : ({(true, U + S), (true, V + T), (false, U + T), (false, V + S)} : SignedFamily).count (true, U' + T) = 0 :=
                Multiset.count_eq_zero.mpr hnot
              have hcf : 0 < F_res.count (true, U' + T) := Multiset.count_pos.mpr hU'T_m
              omega
            have h0 := hrem₀ (true, U' + T) hsub
            have hpos : 0 < (U' + T).count x := Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inl hxU'))
            dsimp only at h0; omega
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
            Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, or_false] at hmem4
          rcases hmem4 with hEq | hEq
          · exact hEq.symm
          · have hU'V : U' = V := add_right_cancel hEq
            rw [hU'V] at hLowCardSame; dsimp only at hV2; omega
    exact absurd (pair_graph_bipartite hGood.2.2.1 hUS_eq heq) (goodST_ne hGood)
  -- Therefore `compFamily S T PosU NegU` is `Nodup` and every element belongs to `F_res`, so `≤ F_res`!
  have hNodup : (compFamily S T PosU NegU).Nodup := by
    have hbind_nodup : ∀ (orient : Bool) (A : Finset (Multiset ℕ)),
        (A.val.bind (fun U => nodeBlocks S T orient U)).Nodup := by
      intro orient A
      rw [Multiset.nodup_bind]
      refine ⟨fun U _ => ?_, ?_⟩
      · cases orient <;> simp [nodeBlocks]
      · have hpw : ∀ (M : Multiset (Multiset ℕ)), M.Nodup →
            M.Pairwise (fun U₁ U₂ => Disjoint (nodeBlocks S T orient U₁) (nodeBlocks S T orient U₂)) := by
          intro M hM
          induction M using Quotient.inductionOn with
          | _ l =>
            refine ⟨l, rfl, ?_⟩
            exact hM.imp fun hne => by
              rw [Multiset.disjoint_left]
              intro sb h1 h2
              cases orient <;>
                (simp only [nodeBlocks, ↓reduceIte, Bool.false_eq_true, Multiset.insert_eq_cons,
                  Multiset.mem_cons, Multiset.mem_singleton] at h1 h2;
                 rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
                   (first | (simp at h; exact hne h) | simp at h))
        exact hpw A.val A.nodup
    unfold compFamily
    rw [Multiset.nodup_add]
    refine ⟨hbind_nodup true PosU, hbind_nodup false NegU, ?_⟩
    rw [Multiset.disjoint_left]
    intro sb h1 h2
    rcases Multiset.mem_bind.mp h1 with ⟨U, hU, hsb1⟩
    rcases Multiset.mem_bind.mp h2 with ⟨U', hU', hsb2⟩
    simp only [nodeBlocks, ↓reduceIte, Bool.false_eq_true, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hsb1 hsb2
    rcases hsb1 with rfl | rfl <;> rcases hsb2 with h | h
    · exact hDisjPN_pos U hU U' hU' (Prod.mk.inj h).2
    · simp at h
    · simp at h
    · exact hDisjPN_neg U hU U' hU' (Prod.mk.inj h).2
  have hSub : compFamily S T PosU NegU ≤ F_res := by
    rw [Multiset.le_iff_count]
    intro sb
    by_cases hmem : sb ∈ compFamily S T PosU NegU
    · rw [Multiset.nodup_iff_count_eq_one.mp hNodup sb hmem]
      apply Multiset.count_pos.mpr
      unfold compFamily at hmem
      rcases Multiset.mem_add.mp hmem with h1 | h2
      · rcases Multiset.mem_bind.mp h1 with ⟨U, hU, hsb⟩
        simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at hsb
        rcases hsb with rfl | rfl
        · exact (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.1
        · exact (hReach_valid (true, U) ((hPos_iff U).mp hU)).2.2
      · rcases Multiset.mem_bind.mp h2 with ⟨U', hU', hsb⟩
        simp only [nodeBlocks, Bool.false_eq_true, ↓reduceIte, Multiset.insert_eq_cons,
          Multiset.mem_cons, Multiset.mem_singleton] at hsb
        rcases hsb with rfl | rfl
        · exact (hReach_valid (false, U') ((hNeg_iff U').mp hU')).2.1
        · exact (hReach_valid (false, U') ((hNeg_iff U').mp hU')).2.2
    · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
  -- Low-vertex privacy: for any low `x ∈ U ∈ PosU`, all 4 blocks of `x` lie in `compFamily S T PosU NegU`!
  have hLowPriv : ∀ U ∈ PosU, ∀ x ∈ U, IsLow F F_res R x →
      ∀ sb ∈ F_res - compFamily S T PosU NegU, sb.2.count x = 0 := by
    intro U hU x hxU hxL sb hsb
    obtain ⟨U', hU'r, _, _, h4le, hrem0⟩ := hStep true U ((hPos_iff U).mp hU) x hxU hxL
    have hU'm : U' ∈ NegU := (hNeg_iff U').mpr hU'r
    -- `{(true, U + S), (true, U' + T), (false, U + T), (false, U' + S)} ≤ compFamily S T PosU NegU`!
    have h4_in_comp : ({(true, U + S), (true, U' + T), (false, U + T), (false, U' + S)} : SignedFamily) ≤
        compFamily S T PosU NegU := by
      have h1 : nodeBlocks S T true U ≤ PosU.val.bind (fun V => nodeBlocks S T true V) := by
        have hmemU : U ∈ PosU.val := hU
        rw [← Multiset.cons_erase hmemU, Multiset.cons_bind]
        exact Multiset.le_add_right _ _
      have h2 : nodeBlocks S T false U' ≤ NegU.val.bind (fun V => nodeBlocks S T false V) := by
        have hmemU' : U' ∈ NegU.val := hU'm
        rw [← Multiset.cons_erase hmemU', Multiset.cons_bind]
        exact Multiset.le_add_right _ _
      have hadd := add_le_add h1 h2
      have hreord : ({(true, U + S), (true, U' + T), (false, U + T), (false, U' + S)} : SignedFamily) =
          nodeBlocks S T true U + nodeBlocks S T false U' := by
        simp only [nodeBlocks, ↓reduceIte, Bool.false_eq_true]
        ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
      rwa [hreord]
    exact hrem0 sb (Multiset.mem_of_le (multiset_sub_le_sub_left h4_in_comp) hsb)
  refine ⟨⟨S, T, PosU, NegU, hGood,
    fun U hU => hReach_valid (true, U) ((hPos_iff U).mp hU),
    fun U' hU' => hReach_valid (false, U') ((hNeg_iff U').mp hU'),
    fun U hU x hx hxL => ?_,
    fun U' hU' x hx hxL => ?_,
    hSimple, hSub, hNodup, hLowPriv, Or.inl ⟨U₀, (hPos_iff U₀).mpr Relation.ReflTransGen.refl⟩⟩,
    rfl, rfl, (hPos_iff U₀).mpr Relation.ReflTransGen.refl, ?_⟩
  · obtain ⟨U', hU'r, hxU', huniq, _, _⟩ := hStep true U ((hPos_iff U).mp hU) x hx hxL
    exact ⟨U', (hNeg_iff U').mpr hU'r, hxU', fun U'' hU'' hxU'' => huniq U'' ((hNeg_iff U'').mp hU'') hxU''⟩
  · obtain ⟨U, hUr, hxU, huniq, _, _⟩ := hStep false U' ((hNeg_iff U').mp hU') x hx hxL
    exact ⟨U, (hPos_iff U).mpr hUr, hxU, fun U'' hU'' hxU'' => huniq U'' ((hPos_iff U'').mp hU'') hxU''⟩
  · intro ⟨o, U⟩
    cases o <;> simp [hPos_iff, hNeg_iff, Reach]

/-! ### Section 6: Replacement Step When a Small Dense `PairComp` Exists -/

/-- Helper: if a fresh symbol `p` appears in `D' = {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}`
with multiplicity `1` in each of the 4 blocks, `A₁ ≠ B₁`, `A₁ ≠ B₂`, `A₂ ≠ B₁`, `A₂ ≠ B₂`,
and `p` does not appear in `Rem`, then any closed `G' ≤ D' + Rem` selects either ALL 4 blocks
of `D'` or NONE of them! -/
lemma all_or_none_four_blocks_at_fresh {p : ℕ} {A₁ A₂ B₁ B₂ : Multiset ℕ} {Rem G' : SignedFamily}
    (hA1c : A₁.count p = 1) (hA2c : A₂.count p = 1) (hB1c : B₁.count p = 1) (hB2c : B₂.count p = 1)
    (h11 : A₁ ≠ B₁) (h12 : A₁ ≠ B₂) (h21 : A₂ ≠ B₁) (h22 : A₂ ≠ B₂)
    (hRem0 : ∀ sb ∈ Rem, sb.2.count p = 0)
    (hU : IsUniform 5 (({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) + Rem))
    (hGle : G' ≤ ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) + Rem)
    (hGc : IsClosed G') :
    ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) ≤ G' ∨ G' ≤ Rem := by
  let D4 : SignedFamily := {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}
  -- Split `G' = G_D + G_R` with `G_D ≤ D4` and `G_R ≤ Rem`!
  -- Actually, every block of `D4` has `count p = 1` and every block of `Rem` has `count p = 0`!
  -- So `G_D := G'.filter (fun sb => sb.2.count p ≠ 0)` satisfies `G_D ≤ D4` and `G_R := G'.filter (fun sb => sb.2.count p = 0) ≤ Rem`!
  let GD := G'.filter (fun sb => sb.2.count p ≠ 0)
  let GR := G'.filter (fun sb => sb.2.count p = 0)
  have hGsplit : G' = GD + GR := by
    have := Multiset.filter_add_not (fun sb : SignedBlock => sb.2.count p ≠ 0) G'
    simpa [GD, GR] using this.symm
  have hGD_le : GD ≤ D4 := by
    rw [Multiset.le_iff_count]; intro sb
    have h1 := Multiset.le_iff_count.mp hGle sb
    rw [Multiset.count_add] at h1
    rw [Multiset.count_filter]
    split_ifs with hp
    · have hnotR : sb ∉ Rem := fun h => hp (hRem0 sb h)
      rw [Multiset.count_eq_zero.mpr hnotR, add_zero] at h1
      exact h1
    · exact Nat.zero_le _
  have hGR_le : GR ≤ Rem := by
    rw [Multiset.le_iff_count]; intro sb
    have h1 := Multiset.le_iff_count.mp hGle sb
    rw [Multiset.count_add] at h1
    rw [Multiset.count_filter]
    split_ifs with hp
    · have hnotD : sb ∉ D4 := fun h => by
        simp only [D4, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl <;> dsimp only at hp <;> omega
      rw [Multiset.count_eq_zero.mpr hnotD, zero_add] at h1
      exact h1
    · exact Nat.zero_le _
  -- Degree balance at `p` gives `posCount GD p = negCount GD p`!
  have hGR_p0 : ∀ sb ∈ GR, sb.2.count p = 0 := fun sb hsb => (Multiset.mem_filter.mp hsb).2
  have hpos_eq : posCount GD p = negCount GD p := by
    have hG_unif : IsUniform 5 G' := isUniform_of_le hU hGle
    have heq := nonroot_posCount_eq_negCount (R := ∅) (x := p) (by decide) hG_unif (fun x y _ => hGc x y) (by simp)
    have hGRp : posCount GR p = 0 := by
      unfold posCount; rw [Multiset.sum_eq_zero_iff]; intro k hk
      rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
      split_ifs <;> [exact hGR_p0 sb hsb; rfl]
    have hGRn : negCount GR p = 0 := by
      unfold negCount; rw [Multiset.sum_eq_zero_iff]; intro k hk
      rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
      split_ifs <;> [rfl; exact hGR_p0 sb hsb]
    rw [hGsplit, posCount_add, negCount_add, hGRp, hGRn, add_zero, add_zero] at heq
    exact heq
  -- Also `posCount GD p + negCount GD p = GD.card` (since every block in `GD ≤ D4` has `count p = 1`)!
  have hGD_cnt1 : ∀ sb ∈ GD, sb.2.count p = 1 := fun sb hsb => by
    have hm := Multiset.mem_of_le hGD_le hsb
    simp only [D4, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> assumption
  have hGD_card : GD.card = posCount GD p + negCount GD p := by
    have hgen : ∀ M : SignedFamily, (∀ sb ∈ M, sb.2.count p = 1) →
        M.card = posCount M p + negCount M p := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp [posCount, negCount]
      | cons sb M ih =>
        have h1 := hM sb (Multiset.mem_cons_self _ _)
        have hih := ih fun t ht => hM t (Multiset.mem_cons_of_mem ht)
        rcases sb with ⟨s, B⟩
        have h1 : B.count p = 1 := hM (s, B) (Multiset.mem_cons_self _ _)
        cases s <;> (simp only [posCount, negCount, Multiset.map_cons, Multiset.sum_cons,
          ↓reduceIte, Bool.false_eq_true, Multiset.card_cons] at hih ⊢; omega)
    exact hgen GD hGD_cnt1
  have hGD_le4 : GD.card ≤ 4 := by
    have := Multiset.card_le_card hGD_le
    simpa [D4] using this
  -- Therefore `posCount GD p ∈ {0, 1, 2}`!
  rcases (show posCount GD p = 0 ∨ posCount GD p = 1 ∨ posCount GD p = 2 by omega) with h0 | h1 | h2
  · -- `GD = 0`, so `G' = GR ≤ Rem`!
    right
    have hGD0 : GD = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hGsplit, hGD0, zero_add]; exact hGR_le
  · -- `GD.card = 2` (`1` positive block `A ∈ {A₁, A₂}` and `1` negative block `B ∈ {B₁, B₂}`):
    -- Boundary at `(p, y)` for all `y ≠ p` forces `A = B`, contradicting `h11, h12, h21, h22`!
    exfalso
    have hGD2 : GD.card = 2 := by omega
    obtain ⟨sb₁, hsb₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hGD2]; decide))
    have hrest1 : (GD.erase sb₁).card = 1 := by
      have := Multiset.card_erase_add_one hsb₁; omega
    obtain ⟨sb₂, hsb₂⟩ := Multiset.card_eq_one.mp hrest1
    have hGD_eq : GD = {sb₁, sb₂} := by
      rw [← Multiset.cons_erase hsb₁, hsb₂]; rfl
    have hpos1 : (if sb₁.1 then 1 else 0) + (if sb₂.1 then 1 else 0) = 1 := by
      have hc1 := hGD_cnt1 sb₁ hsb₁
      have hc2 := hGD_cnt1 sb₂ (by rw [hGD_eq]; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_true])
      rw [hGD_eq] at h1
      simp only [posCount, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, hc1, hc2] at h1
      exact h1
    have hexAB : ∃ A B : Multiset ℕ, GD = {(true, A), (false, B)} := by
      rcases sb₁ with ⟨s₁, X₁⟩; rcases sb₂ with ⟨s₂, X₂⟩
      cases s₁ <;> cases s₂ <;> simp at hpos1
      · exact ⟨X₂, X₁, by rw [hGD_eq]; exact Multiset.pair_comm _ _⟩
      · exact ⟨X₁, X₂, hGD_eq⟩
    rcases hexAB with ⟨A, B, hAB⟩
    have hAm : (true, A) ∈ D4 := Multiset.mem_of_le hGD_le (by rw [hAB]; simp)
    have hBm : (false, B) ∈ D4 := Multiset.mem_of_le hGD_le (by rw [hAB]; simp)
    have hAp : A.count p = 1 := hGD_cnt1 (true, A) (by rw [hAB]; simp)
    have hBp : B.count p = 1 := hGD_cnt1 (false, B) (by rw [hAB]; simp)
    have hAeqB : A = B := by
      ext y
      by_cases hyp : y = p
      · subst hyp; omega
      · have h0 := hGc p y
        have hGR0 : boundary GR p y = 0 := by
          unfold boundary; refine multiset_map_sum_eq_zero fun sb hsb => ?_
          simp [ordPairCount, Ne.symm hyp, hGR_p0 sb hsb]
        rw [hGsplit, boundary_add, hGR0, add_zero, hAB, boundary_pair] at h0
        simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
          ordPairCount, Ne.symm hyp, hAp, hBp, Nat.cast_one] at h0
        omega
    simp only [D4, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Prod.mk.injEq, true_and, Bool.true_eq_false, Bool.false_eq_true, false_and, or_false, false_or] at hAm hBm
    rcases hAm with rfl | rfl <;> rcases hBm with rfl | rfl
    · exact h11 hAeqB
    · exact h12 hAeqB
    · exact h21 hAeqB
    · exact h22 hAeqB
  · -- `GD.card = 4 = D4.card` with `GD ≤ D4`, so `GD = D4 ≤ G'`!
    left
    have hGD_eq_D4 : GD = D4 := Multiset.eq_of_le_of_card_le hGD_le (by simp [D4]; omega)
    rw [hGsplit, hGD_eq_D4]
    exact Multiset.le_add_right _ _

open Classical in
set_option maxHeartbeats 1200000 in
/-- Section 6 Replacement Step:
If `F` contains a `PairComp` `C` with `a + b ≤ 6` and `a + b < j` (so `(a, b, j)` is one of
`(3, 2, 6), (3, 3, 7), (3, 3, 8), (3, 3, 9)` after possibly swapping `C.swap`),
then `(C)` and `(O)` for `F` follow from the strong induction hypotheses `ihC, ihO`! -/
theorem q5_small_dense_replacement_step
    {F F_res : SignedFamily} {T_tw : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T_tw + F_res)
    (hTap : ∀ t ∈ T_tw, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    (C₀ : PairComp F F_res R)
    (hm6 : C₀.PosU.card + C₀.NegU.card ≤ 6)
    (hgt : C₀.PosU.card + C₀.NegU.card <
      (C₀.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)).card)
    (ihC : ∀ G : SignedFamily, G.card < F.card → IsUniform 5 G →
      IsMinimalClosed G → 2 < G.card → 4 * (usedVerts G).card ≤ 4 * G.card + 8)
    (ihO : ∀ (G : SignedFamily) (RG : Finset ℕ), G.card < F.card → IsUniform 5 G →
      G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
      4 * (usedVerts G \ RG).card + 4 ≤ 4 * G.card) :
    (IsMinimalClosed F → 2 < F.card → 4 * (usedVerts F).card ≤ 4 * F.card + 8) ∧
    (F ≠ 0 → HasNoClosedSub F → 4 * (usedVerts F \ R).card + 4 ≤ 4 * F.card) := by
  have hLowCnt1 : ∀ x, IsLow F F_res R x → ∀ sb ∈ F_res, sb.2.count x ≤ 1 :=
    fun x hx sb hsb => q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hx hsb
  -- Orient `C` so that `C.NegU.card ≤ C.PosU.card` (using `C₀.swap` if needed)
  let C : PairComp F F_res R := if C₀.NegU.card ≤ C₀.PosU.card then C₀ else C₀.swap
  have hba : C.NegU.card ≤ C.PosU.card := by
    dsimp only [C]; split_ifs with h
    · exact h
    · exact Nat.le_of_lt (Nat.lt_of_not_ge h)
  have hm6' : C.PosU.card + C.NegU.card ≤ 6 := by
    dsimp only [C]; split_ifs <;> [exact hm6; (dsimp [PairComp.swap]; omega)]
  have hgt' : C.PosU.card + C.NegU.card <
      (C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)).card := by
    dsimp only [C]; split_ifs
    · exact hgt
    · have hinv0 := pairComp_invariants C₀ hLowCnt1
      dsimp only [PairComp.swap]
      rw [← hinv0.1]; omega
  obtain ⟨hEdgeEq, hCardPos, hCardNeg, hle3a, hle3b, hle_ab, hHcard, hKcard, hdiff⟩ :=
    pairComp_invariants C hLowCnt1
  set S := C.S
  set T := C.T
  set EdgeLows := C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)
  set H := ∑ U ∈ C.PosU, U.filter (fun w => ¬ IsLow F F_res R w)
  set K := ∑ U' ∈ C.NegU, U'.filter (fun w => ¬ IsLow F F_res R w)
  set D := compFamily S T C.PosU C.NegU
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hDleF : D ≤ F := C.hSub.trans hResLe
  set Rem := F - D
  have hF_split : F = D + Rem := (add_tsub_cancel_of_le hDleF).symm
  have hDcard : D.card = 2 * (C.PosU.card + C.NegU.card) := compFamily_card S T C.PosU C.NegU
  have hDne : D ≠ 0 := Multiset.card_pos.mp (by
    rcases C.hNonempty with h | h <;> have := h.card_pos <;> omega)
  have hSneT : S ≠ T := goodST_ne C.hGood
  -- Every `x ∈ EdgeLows` is NOT in `R` and NOT in `usedVerts Rem`!
  have hEdge_not_R : ∀ x ∈ EdgeLows, x ∉ R := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨U, _, hxU⟩
    exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hxU)).2.1
  have hEdge_not_Rem : ∀ x ∈ EdgeLows, x ∉ usedVerts Rem := by
    intro x hx hxRem
    rcases Finset.mem_biUnion.mp hx with ⟨U, hU, hxU⟩
    rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hxU) with ⟨hxU', hxL⟩
    rcases mem_usedVerts_iff.mp hxRem with ⟨sb, hsbRem, hxsb⟩
    -- `Rem = twinFamily T_tw + (F_res - D)`!
    have hRem_eq : Rem = twinFamily T_tw + (F_res - D) := by
      apply add_left_cancel (a := D)
      rw [← hF_split, hDecomp]
      have := add_tsub_cancel_of_le C.hSub
      calc twinFamily T_tw + F_res = twinFamily T_tw + (D + (F_res - D)) := by rw [this]
        _ = D + (twinFamily T_tw + (F_res - D)) := add_left_comm _ _ _
    rw [hRem_eq, Multiset.mem_add] at hsbRem
    rcases hsbRem with hsbT | hsbRes
    · -- Low `x` cannot appear in `twinFamily T_tw` (all 4 of its blocks lie in `F_res`, `posCount F x = 2`)!
      have hposF : posCount F x = 2 := hxL.2.1
      have hnegF : negCount F x = 2 := by
        have := nonroot_posCount_eq_negCount (by decide) hF hBdry hxL.1; omega
      obtain ⟨A₁, A₂, B₁, B₂, h4le, hA1c, hA2c, hB1c, hB2c, _⟩ :=
        q5_low_structure hF hNoId hBdry hDecomp hTap hResNoTw hxL
      have hp_res : 2 ≤ posCount F_res x := by
        have h1 := multiset_sum_le_of_le (Multiset.map_le_map h4le (f := fun sb => if sb.1 then sb.2.count x else 0))
        have h2 : (({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily).map
            (fun sb => if sb.1 then sb.2.count x else 0)).sum = 2 := by
          simp [Multiset.insert_eq_cons, hA1c, hA2c]
        change _ ≤ posCount F_res x at h1; omega
      have hn_res : 2 ≤ negCount F_res x := by
        have h1 := multiset_sum_le_of_le (Multiset.map_le_map h4le (f := fun sb => if sb.1 then 0 else sb.2.count x))
        have h2 : (({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily).map
            (fun sb => if sb.1 then 0 else sb.2.count x)).sum = 2 := by
          simp [Multiset.insert_eq_cons, hB1c, hB2c]
        change _ ≤ negCount F_res x at h1; omega
      have hpT0 : posCount (twinFamily T_tw) x = 0 := by
        have := posCount_add (twinFamily T_tw) F_res x; rw [← hDecomp] at this; omega
      have hnT0 : negCount (twinFamily T_tw) x = 0 := by
        have := negCount_add (twinFamily T_tw) F_res x; rw [← hDecomp] at this; omega
      have hcx : 0 < sb.2.count x := Multiset.count_pos.mpr hxsb
      cases hs : sb.1
      · have hle := Multiset.le_sum_of_mem
          (Multiset.mem_map.mpr ⟨sb, hsbT, by simp [hs]⟩ :
            sb.2.count x ∈ (twinFamily T_tw).map (fun t => if t.1 then 0 else t.2.count x))
        change _ ≤ negCount (twinFamily T_tw) x at hle; omega
      · have hle := Multiset.le_sum_of_mem
          (Multiset.mem_map.mpr ⟨sb, hsbT, by simp [hs]⟩ :
            sb.2.count x ∈ (twinFamily T_tw).map (fun t => if t.1 then t.2.count x else 0))
        change _ ≤ posCount (twinFamily T_tw) x at hle; omega
    · have h0 := C.hLowPrivate U hU x hxU' hxL sb hsbRes
      have hpos : 0 < sb.2.count x := Multiset.count_pos.mpr hxsb
      omega
  have hEdge_in_D : EdgeLows ⊆ usedVerts D := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨U, hU, hxU⟩
    have hxU' : x ∈ U := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hxU)).1
    refine mem_usedVerts_iff.mpr ⟨(true, U + S), ?_, Multiset.mem_add.mpr (Or.inl hxU')⟩
    unfold D compFamily
    apply Multiset.mem_add.mpr; left
    exact Multiset.mem_bind.mpr ⟨U, hU, by simp [nodeBlocks]⟩
  -- Every vertex of `D` outside `EdgeLows` belongs to `S ∪ T ∪ H ∪ K`!
  have hD_other_sub : usedVerts D \ EdgeLows ⊆ S.toFinset ∪ T.toFinset ∪ H.toFinset ∪ K.toFinset := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzD, hzNotE⟩
    rcases mem_usedVerts_iff.mp hzD with ⟨sb, hsbD, hzsb⟩
    unfold D compFamily at hsbD
    rcases Multiset.mem_add.mp hsbD with h1 | h2
    · rcases Multiset.mem_bind.mp h1 with ⟨U, hU, hsbU⟩
      simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hsbU
      rcases hsbU with rfl | rfl
      · rcases Multiset.mem_add.mp hzsb with hzU | hzS
        · have hzNotL : ¬ IsLow F F_res R z := fun hzL =>
            hzNotE (Finset.mem_biUnion.mpr ⟨U, hU, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzU, hzL⟩)⟩)
          have hzH : z ∈ H := by
            have hle : U.filter (fun w => ¬ IsLow F F_res R w) ≤ H :=
              Finset.single_le_sum (f := fun V => V.filter (fun w => ¬ IsLow F F_res R w))
                (fun _ _ => Multiset.zero_le _) hU
            exact Multiset.mem_of_le hle (Multiset.mem_filter.mpr ⟨hzU, hzNotL⟩)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hzH))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hzS)))
      · rcases Multiset.mem_add.mp hzsb with hzU | hzT
        · have hzNotL : ¬ IsLow F F_res R z := fun hzL =>
            hzNotE (Finset.mem_biUnion.mpr ⟨U, hU, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzU, hzL⟩)⟩)
          have hzH : z ∈ H := by
            have hle : U.filter (fun w => ¬ IsLow F F_res R w) ≤ H :=
              Finset.single_le_sum (f := fun V => V.filter (fun w => ¬ IsLow F F_res R w))
                (fun _ _ => Multiset.zero_le _) hU
            exact Multiset.mem_of_le hle (Multiset.mem_filter.mpr ⟨hzU, hzNotL⟩)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hzH))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hzT)))
    · rcases Multiset.mem_bind.mp h2 with ⟨U', hU', hsbU'⟩
      simp only [nodeBlocks, Bool.false_eq_true, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hsbU'
      rcases hsbU' with rfl | rfl
      · rcases Multiset.mem_add.mp hzsb with hzU' | hzT
        · have hzNotL : ¬ IsLow F F_res R z := fun hzL =>
            hzNotE (hEdgeEq.symm ▸ Finset.mem_biUnion.mpr ⟨U', hU', Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzU', hzL⟩)⟩)
          have hzK : z ∈ K := by
            have hle : U'.filter (fun w => ¬ IsLow F F_res R w) ≤ K :=
              Finset.single_le_sum (f := fun V => V.filter (fun w => ¬ IsLow F F_res R w))
                (fun _ _ => Multiset.zero_le _) hU'
            exact Multiset.mem_of_le hle (Multiset.mem_filter.mpr ⟨hzU', hzNotL⟩)
          exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hzK)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hzT)))
      · rcases Multiset.mem_add.mp hzsb with hzU' | hzS
        · have hzNotL : ¬ IsLow F F_res R z := fun hzL =>
            hzNotE (hEdgeEq.symm ▸ Finset.mem_biUnion.mpr ⟨U', hU', Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzU', hzL⟩)⟩)
          have hzK : z ∈ K := by
            have hle : U'.filter (fun w => ¬ IsLow F F_res R w) ≤ K :=
              Finset.single_le_sum (f := fun V => V.filter (fun w => ¬ IsLow F F_res R w))
                (fun _ _ => Multiset.zero_le _) hU'
            exact Multiset.mem_of_le hle (Multiset.mem_filter.mpr ⟨hzU', hzNotL⟩)
          exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hzK)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hzS)))
  -- Apply `small_dense_bipartite_cases`!
  have hcases := small_dense_bipartite_cases hm6' hba hle3a hle3b hle_ab hgt'
  -- Let `M := (usedVerts F ∪ R).sup id` so `M + 1, M + 2, M + 3` are strictly fresh!
  let M : ℕ := (usedVerts F ∪ R).sup id
  have hfresh : ∀ k : ℕ, M < k → k ∉ usedVerts F ∧ k ∉ R := fun k hk => by
    constructor
    · intro hkF
      have hle : k ≤ M := Finset.le_sup (f := id) (Finset.mem_union_left R hkF)
      omega
    · intro hkR
      have hle : k ≤ M := Finset.le_sup (f := id) (Finset.mem_union_right (usedVerts F) hkR)
      omega
  rcases hcases with ⟨ha3, hb2, hj6⟩ | h33
  · -- CASE 1: `(a, b, j) = (3, 2, 6)`, `H.card = 3`, `K = 0`!
    have hH3 : H.card = 3 := by omega
    have hK0 : K = 0 := Multiset.card_eq_zero.mp (by omega)
    -- Extract the 3 elements `h₁, h₂, h₃` of `H`
    obtain ⟨h₁, hh₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hH3]; decide))
    have hH2c : (H.erase h₁).card = 2 := by have := Multiset.card_erase_add_one hh₁; omega
    obtain ⟨h₂, hh₂⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hH2c]; decide))
    have hH1c : ((H.erase h₁).erase h₂).card = 1 := by have := Multiset.card_erase_add_one hh₂; omega
    obtain ⟨h₃, hh₃⟩ := Multiset.card_eq_one.mp hH1c
    have hHeq : H = {h₁, h₂, h₃} := by
      rw [← Multiset.cons_erase hh₁, ← Multiset.cons_erase hh₂, hh₃]; rfl
    let p₁ := M + 1
    let p₂ := M + 2
    let p₃ := M + 3
    let U₁ : Multiset ℕ := {h₁, h₂, p₁}
    let U₂ : Multiset ℕ := {h₃, p₂, p₃}
    let U₃ : Multiset ℕ := {p₁, p₂, p₃}
    let D' : SignedFamily :=
      nodeBlocks S T true U₁ + nodeBlocks S T true U₂ + nodeBlocks S T false U₃
    let F' : SignedFamily := D' + Rem
    have hD'card : D'.card = 6 := by simp [D', nodeBlocks]
    have hF'lt : F'.card < F.card := by
      have h1 : F'.card = D'.card + Rem.card := Multiset.card_add D' Rem
      have h2 : F.card = D.card + Rem.card := by rw [hF_split, Multiset.card_add]
      omega
    have hF'unif : IsUniform 5 F' := by
      rw [isUniform_add]
      refine ⟨?_, isUniform_of_le hF (Multiset.sub_le_self F D)⟩
      intro sb hsb
      simp only [D', nodeBlocks, ↓reduceIte, Bool.false_eq_true, Multiset.mem_add,
        Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsb
      rcases hsb with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        (simp only [U₁, U₂, U₃, Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
          Multiset.card_singleton]; have : S.card = 2 := C.hGood.1; have : T.card = 2 := C.hGood.2.1; omega)
    have hD'bdry : ∀ x y, boundary D x y = boundary D' x y := by
      intro x y
      rw [compFamily_boundary_formula S T C.PosU C.NegU H K hdiff x y]
      have hD'b : boundary D' x y =
          boundary {(true, U₁ + S), (false, U₁ + T)} x y +
          boundary {(true, U₂ + S), (false, U₂ + T)} x y -
          boundary {(true, U₃ + S), (false, U₃ + T)} x y := by
        dsimp only [D', nodeBlocks]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [boundary_add, boundary_add, node_neg_boundary_formula U₃ S T]
        ring
      rw [hD'b, node_boundary_formula, node_boundary_formula, node_boundary_formula,
        ha3, hb2, hK0]
      simp only [Multiset.count_zero]
      have hcnt : ∀ z : ℕ, (U₁.count z : ℤ) + (U₂.count z : ℤ) - (U₃.count z : ℤ) = (H.count z : ℤ) := by
        intro z
        rw [hHeq]
        simp only [U₁, U₂, U₃, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        push_cast; ring
      rw [← hcnt x, ← hcnt y]
      push_cast; ring
    -- All-or-none closed subfamily check at fresh symbols `p₁` and `p₂`!
    have hAllOrNone : ∀ G' : SignedFamily, G' ≤ F' → IsClosed G' → D' ≤ G' ∨ G' ≤ Rem := by
      intro G' hG'F' hG'c
      have hRem_notp : ∀ k, M < k → ∀ sb ∈ Rem, sb.2.count k = 0 := fun k hk sb hsb =>
        Multiset.count_eq_zero.mpr fun hmem =>
          (hfresh k hk).1 (mem_usedVerts_iff.mpr ⟨sb, Multiset.mem_of_le (Multiset.sub_le_self F D) hsb, hmem⟩)
      have hnot_in_ST : ∀ k, M < k → k ∉ S ∧ k ∉ T := fun k hk => by
        obtain ⟨U₀, hU₀⟩ | ⟨U₀, hU₀⟩ := C.hNonempty
        · have h1 := (C.hPosValid U₀ hU₀).2.1
          have h2 := (C.hPosValid U₀ hU₀).2.2
          exact ⟨fun h => (hfresh k hk).1 (mem_usedVerts_iff.mpr ⟨(true, U₀ + S), Multiset.mem_of_le hResLe h1, Multiset.mem_add.mpr (Or.inr h)⟩),
                 fun h => (hfresh k hk).1 (mem_usedVerts_iff.mpr ⟨(false, U₀ + T), Multiset.mem_of_le hResLe h2, Multiset.mem_add.mpr (Or.inr h)⟩)⟩
        · have h1 := (C.hNegValid U₀ hU₀).2.2
          have h2 := (C.hNegValid U₀ hU₀).2.1
          exact ⟨fun h => (hfresh k hk).1 (mem_usedVerts_iff.mpr ⟨(false, U₀ + S), Multiset.mem_of_le hResLe h1, Multiset.mem_add.mpr (Or.inr h)⟩),
                 fun h => (hfresh k hk).1 (mem_usedVerts_iff.mpr ⟨(true, U₀ + T), Multiset.mem_of_le hResLe h2, Multiset.mem_add.mpr (Or.inr h)⟩)⟩
      have hh_le_M : h₁ ≤ M ∧ h₂ ≤ M ∧ h₃ ≤ M := by
        have hHsub : ∀ w ∈ H, w ∈ usedVerts F := fun w hw => by
          have hpos : 0 < (Multiset.countAddMonoidHom w) (∑ U ∈ C.PosU, U.filter (fun z => ¬ IsLow F F_res R z)) :=
            Multiset.count_pos.mpr hw
          rw [map_sum] at hpos
          obtain ⟨U, hU, hUw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          have hwU : w ∈ U := (Multiset.mem_filter.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hUw))).1
          exact mem_usedVerts_iff.mpr ⟨(true, U + S), Multiset.mem_of_le hResLe (C.hPosValid U hU).2.1,
            Multiset.mem_add.mpr (Or.inl hwU)⟩
        exact ⟨Finset.le_sup (f := id) (Finset.mem_union_left R (hHsub h₁ (by rw [hHeq]; simp))),
               Finset.le_sup (f := id) (Finset.mem_union_left R (hHsub h₂ (by rw [hHeq]; simp))),
               Finset.le_sup (f := id) (Finset.mem_union_left R (hHsub h₃ (by rw [hHeq]; simp)))⟩
      -- Apply `all_or_none_four_blocks_at_fresh` at `p₁` (controlling `U₁` & `U₃`) and at `p₂` (controlling `U₂` & `U₃`)!
      let D13 : SignedFamily := {(true, U₁ + S), (true, U₃ + T), (false, U₁ + T), (false, U₃ + S)}
      let D23 : SignedFamily := {(true, U₂ + S), (true, U₃ + T), (false, U₂ + T), (false, U₃ + S)}
      have hF'_eq1 : F' = D13 + (nodeBlocks S T true U₂ + Rem) := by
        unfold F' D' D13 nodeBlocks
        simp only [↓reduceIte, Bool.false_eq_true]
        ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons]; ring
      have hF'_eq2 : F' = D23 + (nodeBlocks S T true U₁ + Rem) := by
        unfold F' D' D23 nodeBlocks
        simp only [↓reduceIte, Bool.false_eq_true]
        ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons]; ring
      have hp1_U1 : (U₁ + S).count p₁ = 1 ∧ (U₁ + T).count p₁ = 1 := by
        have hST := hnot_in_ST p₁ (by omega)
        have h1 : p₁ ≠ h₁ := by omega
        have h2 : p₁ ≠ h₂ := by omega
        have hcU1 : U₁.count p₁ = 1 := by
          simp only [U₁, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            h1, h2, ↓reduceIte]
        exact ⟨by rw [Multiset.count_add, hcU1, Multiset.count_eq_zero.mpr hST.1],
               by rw [Multiset.count_add, hcU1, Multiset.count_eq_zero.mpr hST.2]⟩
      have hp1_U3 : (U₃ + T).count p₁ = 1 ∧ (U₃ + S).count p₁ = 1 := by
        have hST := hnot_in_ST p₁ (by omega)
        have h1 : p₁ ≠ p₂ := by omega
        have h2 : p₁ ≠ p₃ := by omega
        have hcU3 : U₃.count p₁ = 1 := by
          simp only [U₃, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            h1, h2, ↓reduceIte]
        exact ⟨by rw [Multiset.count_add, hcU3, Multiset.count_eq_zero.mpr hST.2],
               by rw [Multiset.count_add, hcU3, Multiset.count_eq_zero.mpr hST.1]⟩
      have hp1_U2_0 : ∀ sb ∈ nodeBlocks S T true U₂ + Rem, sb.2.count p₁ = 0 := by
        intro sb hsb
        rcases Multiset.mem_add.mp hsb with h | h
        · have hST := hnot_in_ST p₁ (by omega)
          have h1 : p₁ ≠ h₃ := by omega
          have h2 : p₁ ≠ p₂ := by omega
          have h3 : p₁ ≠ p₃ := by omega
          have hcU2 : U₂.count p₁ = 0 := by
            simp only [U₂, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
              h1, h2, h3, ↓reduceIte]
          simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact by dsimp only; rw [Multiset.count_add, hcU2, Multiset.count_eq_zero.mpr hST.1]
          · exact by dsimp only; rw [Multiset.count_add, hcU2, Multiset.count_eq_zero.mpr hST.2]
        · exact hRem_notp p₁ (by omega) sb h
      have hU1_ne_U3 : U₁ ≠ U₃ := fun h => by
        have h1 := congrArg (fun M => p₂ ∈ M) h
        have h2 : p₂ ∈ U₃ := by simp [U₃]
        have h3 : p₂ ∉ U₁ := by simp [U₁]; omega
        exact h3 (h1.mpr h2)
      have h13_ne : U₁ + S ≠ U₁ + T ∧ U₁ + S ≠ U₃ + S ∧ U₃ + T ≠ U₁ + T ∧ U₃ + T ≠ U₃ + S :=
        ⟨fun h => hSneT (add_left_cancel h), fun h => hU1_ne_U3 (add_right_cancel h),
         fun h => hU1_ne_U3 (add_right_cancel h).symm, fun h => hSneT (add_left_cancel h).symm⟩
      have hcase13 := all_or_none_four_blocks_at_fresh hp1_U1.1 hp1_U3.1 hp1_U1.2 hp1_U3.2
        h13_ne.1 h13_ne.2.1 h13_ne.2.2.1 h13_ne.2.2.2 hp1_U2_0 (hF'_eq1 ▸ hF'unif) (hF'_eq1 ▸ hG'F') hG'c
      -- Symmetrically at `p₂`!
      have hp2_U2 : (U₂ + S).count p₂ = 1 ∧ (U₂ + T).count p₂ = 1 := by
        have hST := hnot_in_ST p₂ (by omega)
        have h1 : p₂ ≠ h₃ := by omega
        have h2 : p₂ ≠ p₃ := by omega
        have hcU2 : U₂.count p₂ = 1 := by
          simp only [U₂, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            h1, h2, ↓reduceIte]
        exact ⟨by rw [Multiset.count_add, hcU2, Multiset.count_eq_zero.mpr hST.1],
               by rw [Multiset.count_add, hcU2, Multiset.count_eq_zero.mpr hST.2]⟩
      have hp2_U3 : (U₃ + T).count p₂ = 1 ∧ (U₃ + S).count p₂ = 1 := by
        have hST := hnot_in_ST p₂ (by omega)
        have h1 : p₂ ≠ p₁ := by omega
        have h2 : p₂ ≠ p₃ := by omega
        have hcU3 : U₃.count p₂ = 1 := by
          simp only [U₃, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            h1, h2, ↓reduceIte]
        exact ⟨by rw [Multiset.count_add, hcU3, Multiset.count_eq_zero.mpr hST.2],
               by rw [Multiset.count_add, hcU3, Multiset.count_eq_zero.mpr hST.1]⟩
      have hp2_U1_0 : ∀ sb ∈ nodeBlocks S T true U₁ + Rem, sb.2.count p₂ = 0 := by
        intro sb hsb
        rcases Multiset.mem_add.mp hsb with h | h
        · have hST := hnot_in_ST p₂ (by omega)
          have h1 : p₂ ≠ h₁ := by omega
          have h2 : p₂ ≠ h₂ := by omega
          have h3 : p₂ ≠ p₁ := by omega
          have hcU1 : U₁.count p₂ = 0 := by
            simp only [U₁, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
              h1, h2, h3, ↓reduceIte]
          simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact by dsimp only; rw [Multiset.count_add, hcU1, Multiset.count_eq_zero.mpr hST.1]
          · exact by dsimp only; rw [Multiset.count_add, hcU1, Multiset.count_eq_zero.mpr hST.2]
        · exact hRem_notp p₂ (by omega) sb h
      have hU2_ne_U3 : U₂ ≠ U₃ := fun h => by
        have h1 := congrArg (fun M => p₁ ∈ M) h
        have h2 : p₁ ∈ U₃ := by simp [U₃]
        have h3 : p₁ ∉ U₂ := by simp [U₂]; omega
        exact h3 (h1.mpr h2)
      have h23_ne : U₂ + S ≠ U₂ + T ∧ U₂ + S ≠ U₃ + S ∧ U₃ + T ≠ U₂ + T ∧ U₃ + T ≠ U₃ + S :=
        ⟨fun h => hSneT (add_left_cancel h), fun h => hU2_ne_U3 (add_right_cancel h),
         fun h => hU2_ne_U3 (add_right_cancel h).symm, fun h => hSneT (add_left_cancel h).symm⟩
      have hcase23 := all_or_none_four_blocks_at_fresh hp2_U2.1 hp2_U3.1 hp2_U2.2 hp2_U3.2
        h23_ne.1 h23_ne.2.1 h23_ne.2.2.1 h23_ne.2.2.2 hp2_U1_0 (hF'_eq2 ▸ hF'unif) (hF'_eq2 ▸ hG'F') hG'c
      -- Combine `hcase13` and `hcase23`!
      rcases hcase13 with hD13 | hNot13 <;> rcases hcase23 with hD23 | hNot23
      · left
        rw [Multiset.le_iff_count]; intro sb
        have h1 := Multiset.le_iff_count.mp hD13 sb
        have h2 := Multiset.le_iff_count.mp hD23 sb
        -- Check `D' ≤ max D13 D23`? Even better: `D' = D13 + nodeBlocks S T true U₂` and `nodeBlocks S T true U₂` is disjoint from `D13`!
        by_cases hmem2 : sb ∈ nodeBlocks S T true U₂
        · have hnot13 : sb ∉ D13 := by
            simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
              Multiset.mem_singleton] at hmem2
            intro hm13
            have h0 := hp1_U2_0 sb (Multiset.mem_add.mpr (Or.inl (by
              simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
                Multiset.mem_singleton]; exact hmem2)))
            simp only [D13, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm13
            rcases hm13 with rfl | rfl | rfl | rfl <;> dsimp only at h0 <;> omega
          have hD'_eq : D'.count sb = (nodeBlocks S T true U₂).count sb := by
            have hD'sp : D' = D13 + nodeBlocks S T true U₂ := by
              unfold D' D13 nodeBlocks; simp only [↓reduceIte, Bool.false_eq_true]
              ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
            rw [hD'sp, Multiset.count_add, Multiset.count_eq_zero.mpr hnot13, zero_add]
          have hle2 : (nodeBlocks S T true U₂).count sb ≤ D23.count sb := by
            have hD23sp : D23 = nodeBlocks S T true U₂ + nodeBlocks S T false U₃ := by
              unfold D23 nodeBlocks; simp only [↓reduceIte, Bool.false_eq_true]
              ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
            rw [hD23sp, Multiset.count_add]; omega
          rw [hD'_eq]; exact hle2.trans h2
        · have hD'_eq : D'.count sb = D13.count sb := by
            have hD'sp : D' = D13 + nodeBlocks S T true U₂ := by
              unfold D' D13 nodeBlocks; simp only [↓reduceIte, Bool.false_eq_true]
              ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
            rw [hD'sp, Multiset.count_add, Multiset.count_eq_zero.mpr hmem2, add_zero]
          rw [hD'_eq]; exact h1
      · -- Contradiction: `(true, U₃ + T) ∈ D13 ≤ G' ≤ nodeBlocks S T true U₁ + Rem`, impossible since `p₂ ∈ U₃ + T`!
        exfalso
        have hmem : (true, U₃ + T) ∈ nodeBlocks S T true U₁ + Rem :=
          Multiset.mem_of_le hNot23 (Multiset.mem_of_le hD13 (by simp))
        have h0 := hp2_U1_0 (true, U₃ + T) hmem
        dsimp only at h0; omega
      · -- Contradiction: `(true, U₃ + T) ∈ D23 ≤ G' ≤ nodeBlocks S T true U₂ + Rem`, impossible since `p₁ ∈ U₃ + T`!
        exfalso
        have hmem : (true, U₃ + T) ∈ nodeBlocks S T true U₂ + Rem :=
          Multiset.mem_of_le hNot13 (Multiset.mem_of_le hD23 (by simp))
        have h0 := hp1_U2_0 (true, U₃ + T) hmem
        dsimp only at h0; omega
      · -- `G' ≤ nodeBlocks U₂ + Rem` AND `G' ≤ nodeBlocks U₁ + Rem` → `G' ≤ Rem`!
        right
        rw [Multiset.le_iff_count]; intro sb
        by_cases hm1 : sb ∈ nodeBlocks S T true U₁
        · have h1 := Multiset.le_iff_count.mp hNot13 sb
          rw [Multiset.count_add] at h1
          have hnot2 : sb ∉ nodeBlocks S T true U₂ := fun hm2 => by
            have h0 := hp2_U1_0 sb (Multiset.mem_add.mpr (Or.inl hm1))
            simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.mem_cons,
              Multiset.mem_singleton] at hm2
            rcases hm2 with rfl | rfl <;> dsimp only at h0 <;> omega
          rwa [Multiset.count_eq_zero.mpr hnot2, zero_add] at h1
        · have h2 := Multiset.le_iff_count.mp hNot23 sb
          rw [Multiset.count_add, Multiset.count_eq_zero.mpr hm1, zero_add] at h2
          exact h2
    -- Vertex count: `usedVerts F' ⊆ (usedVerts F \ EdgeLows) ∪ {p₁, p₂, p₃}`, wait we need `|usedVerts F \ R| ≤ |usedVerts F' \ R| + 3`!
    -- Even better: EVERY vertex of `usedVerts F \ EdgeLows` lies in `usedVerts F'`, AND `{p₁, p₂, p₃} ⊆ usedVerts F' \ (usedVerts F ∪ R)`!
    have hU1S_in : (true, U₁ + S) ∈ D' :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (by simp [nodeBlocks]))))
    have hU1T_in : (false, U₁ + T) ∈ D' :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (by simp [nodeBlocks]))))
    have hU2S_in : (true, U₂ + S) ∈ D' :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simp [nodeBlocks]))))
    have hU3T_in : (true, U₃ + T) ∈ D' :=
      Multiset.mem_add.mpr (Or.inr (by simp [nodeBlocks]))
    have hV_old_in : ∀ z ∈ usedVerts F \ EdgeLows, z ∈ usedVerts F' := by
      intro z hzOld
      rcases Finset.mem_sdiff.mp hzOld with ⟨hzF, hzNotE⟩
      rw [hF_split, usedVerts_add, Finset.mem_union] at hzF
      rcases hzF with hzD | hzRem
      · have hzSTH := hD_other_sub (Finset.mem_sdiff.mpr ⟨hzD, hzNotE⟩)
        rw [hK0] at hzSTH
        simp only [Multiset.toFinset_zero, Finset.union_empty, Finset.mem_union,
          Multiset.mem_toFinset] at hzSTH
        apply usedVerts_mono (Multiset.le_add_right D' Rem)
        rcases hzSTH with (hzS | hzT) | hzH
        · exact mem_usedVerts_iff.mpr ⟨(true, U₁ + S), hU1S_in, Multiset.mem_add.mpr (Or.inr hzS)⟩
        · exact mem_usedVerts_iff.mpr ⟨(false, U₁ + T), hU1T_in, Multiset.mem_add.mpr (Or.inr hzT)⟩
        · rw [hHeq] at hzH
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hzH
          rcases hzH with rfl | rfl | rfl
          · exact mem_usedVerts_iff.mpr ⟨(true, U₁ + S), hU1S_in,
              Multiset.mem_add.mpr (Or.inl (by simp [U₁]))⟩
          · exact mem_usedVerts_iff.mpr ⟨(true, U₁ + S), hU1S_in,
              Multiset.mem_add.mpr (Or.inl (by simp [U₁]))⟩
          · exact mem_usedVerts_iff.mpr ⟨(true, U₂ + S), hU2S_in,
              Multiset.mem_add.mpr (Or.inl (by simp [U₂]))⟩
      · exact usedVerts_mono (Multiset.le_add_left Rem D') hzRem
    have hV_new_in : ∀ z ∈ ({p₁, p₂, p₃} : Finset ℕ), z ∈ usedVerts F' := by
      intro z hzNew
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzNew
      rcases hzNew with rfl | rfl | rfl <;>
        exact mem_usedVerts_iff.mpr ⟨(true, U₃ + T), Multiset.mem_add.mpr (Or.inl hU3T_in),
          Multiset.mem_add.mpr (Or.inl (by simp [U₃]))⟩
    have h3card : ({p₁, p₂, p₃} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [p₁, p₂, p₃]),
          Finset.card_pair (by omega)]
    have hV_sub : (usedVerts F \ R) \ EdgeLows ∪ {p₁, p₂, p₃} ⊆ usedVerts F' \ R := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzOld | hzNew
      · rcases Finset.mem_sdiff.mp hzOld with ⟨hzFR, hzNotE⟩
        rcases Finset.mem_sdiff.mp hzFR with ⟨hzF, hzR⟩
        exact Finset.mem_sdiff.mpr ⟨hV_old_in z (Finset.mem_sdiff.mpr ⟨hzF, hzNotE⟩), hzR⟩
      · refine Finset.mem_sdiff.mpr ⟨hV_new_in z hzNew, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzNew
        rcases hzNew with rfl | rfl | rfl <;> exact (hfresh _ (by omega)).2
    have hV_card_rel : (usedVerts F \ R).card ≤ (usedVerts F' \ R).card + 3 := by
      have hdisj : Disjoint ((usedVerts F \ R) \ EdgeLows) ({p₁, p₂, p₃} : Finset ℕ) := by
        rw [Finset.disjoint_right]
        intro z hz hmem
        have hzF : z ∈ usedVerts F := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact (hfresh _ (by omega)).1 hzF
      have hEdge_sub : EdgeLows ⊆ usedVerts F \ R := fun x hx =>
        Finset.mem_sdiff.mpr ⟨usedVerts_mono hDleF (hEdge_in_D hx), hEdge_not_R x hx⟩
      have hsplit := Finset.card_sdiff_add_card_eq_card hEdge_sub
      have hle := Finset.card_le_card hV_sub
      rw [Finset.card_union_of_disjoint hdisj, h3card] at hle
      omega
    have hPres := replacement_preserves_open_and_minimal hF_split rfl hDne hD'bdry hAllOrNone
    have hF'Bdry : BdrySupp F' R := fun x y hxy => by
      rw [show F' = D' + Rem from rfl, boundary_add, ← hD'bdry x y, ← boundary_add, ← hF_split]
      exact hBdry x y hxy
    have hD'ne : D' ≠ 0 := Multiset.card_pos.mp (by omega)
    constructor
    · intro hMin _
      have hF'min := hPres.2 hMin hD'ne
      have hF'gt2 : 2 < F'.card := by
        rw [show F'.card = D'.card + Rem.card from Multiset.card_add ..]; omega
      have hIH := ihC F' hF'lt hF'unif hF'min hF'gt2
      have hV_all : (usedVerts F \ EdgeLows) ∪ {p₁, p₂, p₃} ⊆ usedVerts F' := fun z hz => by
        rcases Finset.mem_union.mp hz with hzOld | hzNew
        · exact hV_old_in z hzOld
        · exact hV_new_in z hzNew
      have hdisjA : Disjoint (usedVerts F \ EdgeLows) ({p₁, p₂, p₃} : Finset ℕ) := by
        rw [Finset.disjoint_right]; intro z hz hmem
        have hzF := (Finset.mem_sdiff.mp hmem).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact (hfresh _ (by omega)).1 hzF
      have hleA := Finset.card_le_card hV_all
      rw [Finset.card_union_of_disjoint hdisjA, h3card] at hleA
      have hspA := Finset.card_sdiff_add_card_eq_card (hEdge_in_D.trans (usedVerts_mono hDleF))
      have hF'c : F'.card + 4 = F.card := by
        have h1 : F'.card = D'.card + Rem.card := Multiset.card_add D' Rem
        have h2 : F.card = D.card + Rem.card := by rw [hF_split, Multiset.card_add]
        omega
      omega
    · intro _ hNoCl
      have hF'noCl := hPres.1 hNoCl
      have hF'ne : F' ≠ 0 := fun h0 => hD'ne (add_eq_zero.mp h0).1
      have hIH := ihO F' R hF'lt hF'unif hF'ne hF'noCl hF'Bdry
      have hF'c : F'.card + 4 = F.card := by
        have h1 : F'.card = D'.card + Rem.card := Multiset.card_add D' Rem
        have h2 : F.card = D.card + Rem.card := by rw [hF_split, Multiset.card_add]
        omega
      omega
  · -- CASE 2: `a = b = 3` and `j ∈ {7, 8, 9}`!
    have ha3 : C.PosU.card = 3 := by rcases h33 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hb3 : C.NegU.card = 3 := by rcases h33 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
    have hj_ge7 : 7 ≤ EdgeLows.card := by rcases h33 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    have hj_le9 : EdgeLows.card ≤ 9 := by omega
    by_cases hHK : H = K
    · -- Subcase 2a: `H = K` → `D` is closed!
      have hDc : IsClosed D := by
        intro x y
        rw [compFamily_boundary_formula S T C.PosU C.NegU H K hdiff x y, ha3, hb3, hHK]
        ring
      constructor
      · intro hMin _
        have hDeqF : D = F := hMin.2.2 D hDleF hDne hDc
        rw [← hDeqF]
        have hVle13 : (usedVerts D).card ≤ 13 := by
          have hsub : usedVerts D ⊆ EdgeLows ∪ (S.toFinset ∪ T.toFinset ∪ H.toFinset) := by
            intro z hz
            by_cases hzE : z ∈ EdgeLows
            · exact Finset.mem_union_left _ hzE
            · have h1 := hD_other_sub (Finset.mem_sdiff.mpr ⟨hz, hzE⟩)
              rw [← hHK] at h1
              rcases Finset.mem_union.mp h1 with h1' | hH
              · exact Finset.mem_union_right _ h1'
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ hH)
          have hc := Finset.card_le_card hsub
          have hS2 : S.toFinset.card ≤ 2 := (Multiset.toFinset_card_le S).trans (le_of_eq C.hGood.1)
          have hT2 : T.toFinset.card ≤ 2 := (Multiset.toFinset_card_le T).trans (le_of_eq C.hGood.2.1)
          have hH_le : H.toFinset.card ≤ H.card := Multiset.toFinset_card_le H
          have h1 := Finset.card_union_le EdgeLows (S.toFinset ∪ T.toFinset ∪ H.toFinset)
          have h2 := Finset.card_union_le (S.toFinset ∪ T.toFinset) H.toFinset
          have h3 := Finset.card_union_le S.toFinset T.toFinset
          omega
        omega
      · intro _ hNoCl
        exact absurd hDc (hNoCl D hDleF hDne)
    · -- Subcase 2b: `H ≠ K`, so `h := H.card = K.card = 9 - j ∈ {1, 2}`!
      have hH_pos : 1 ≤ H.card := by
        by_contra h0
        have hH0 : H = 0 := Multiset.card_eq_zero.mp (by omega)
        have hK0 : K = 0 := Multiset.card_eq_zero.mp (by omega)
        exact hHK (hH0.trans hK0.symm)
      have hH_le2 : H.card ≤ 2 := by omega
      let P : Multiset ℕ := if H.card = 2 then {M + 1} else {M + 1, M + 2}
      have hPcard : P.card + H.card = 3 := by dsimp only [P]; split_ifs <;> simp <;> omega
      have hPcardK : P.card + K.card = 3 := by omega
      let D' : SignedFamily := nodeBlocks S T true (P + H) + nodeBlocks S T false (P + K)
      let F' : SignedFamily := D' + Rem
      have hD'card : D'.card = 4 := by simp [D', nodeBlocks]
      have hF'lt : F'.card < F.card := by
        have h1 : F'.card = D'.card + Rem.card := Multiset.card_add D' Rem
        have h2 : F.card = D.card + Rem.card := by rw [hF_split, Multiset.card_add]
        omega
      have hF'unif : IsUniform 5 F' := by
        rw [isUniform_add]
        refine ⟨?_, isUniform_of_le hF (Multiset.sub_le_self F D)⟩
        intro sb hsb
        simp only [D', nodeBlocks, ↓reduceIte, Bool.false_eq_true, Multiset.mem_add,
          Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsb
        rcases hsb with (rfl | rfl) | (rfl | rfl) <;>
          (simp only [Multiset.card_add]; have : S.card = 2 := C.hGood.1; have : T.card = 2 := C.hGood.2.1; omega)
      have hD'bdry : ∀ x y, boundary D x y = boundary D' x y := by
        intro x y
        rw [compFamily_boundary_formula S T C.PosU C.NegU H K hdiff x y]
        have hD'b : boundary D' x y =
            boundary {(true, P + H + S), (false, P + H + T)} x y -
            boundary {(true, P + K + S), (false, P + K + T)} x y := by
          dsimp only [D', nodeBlocks]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [boundary_add, node_neg_boundary_formula (P + K) S T]
          ring
        rw [hD'b, node_boundary_formula, node_boundary_formula, ha3, hb3]
        simp only [Multiset.count_add, Nat.cast_add]
        ring
      -- All-or-none at fresh symbol `p₀ := M + 1`!
      have hAllOrNone : ∀ G' : SignedFamily, G' ≤ F' → IsClosed G' → D' ≤ G' ∨ G' ≤ Rem := by
        intro G' hG'F' hG'c
        let p₀ := M + 1
        have hp0_notF : p₀ ∉ usedVerts F := (hfresh p₀ (by omega)).1
        have hp0_notM : ∀ w ∈ usedVerts F, w ≠ p₀ := fun w hw h => hp0_notF (h ▸ hw)
        have hRem_p0 : ∀ sb ∈ Rem, sb.2.count p₀ = 0 := fun sb hsb =>
          Multiset.count_eq_zero.mpr fun hmem =>
            hp0_notF (mem_usedVerts_iff.mpr ⟨sb, Multiset.mem_of_le (Multiset.sub_le_self F D) hsb, hmem⟩)
        have hp0_not_old : p₀ ∉ S ∧ p₀ ∉ T ∧ p₀ ∉ H ∧ p₀ ∉ K := by
          have hST : p₀ ∉ S ∧ p₀ ∉ T := by
            obtain ⟨U₀, hU₀⟩ | ⟨U₀, hU₀⟩ := C.hNonempty
            · exact ⟨fun h => hp0_notF (mem_usedVerts_iff.mpr ⟨(true, U₀ + S), Multiset.mem_of_le hResLe (C.hPosValid U₀ hU₀).2.1, Multiset.mem_add.mpr (Or.inr h)⟩),
                     fun h => hp0_notF (mem_usedVerts_iff.mpr ⟨(false, U₀ + T), Multiset.mem_of_le hResLe (C.hPosValid U₀ hU₀).2.2, Multiset.mem_add.mpr (Or.inr h)⟩)⟩
            · exact ⟨fun h => hp0_notF (mem_usedVerts_iff.mpr ⟨(false, U₀ + S), Multiset.mem_of_le hResLe (C.hNegValid U₀ hU₀).2.2, Multiset.mem_add.mpr (Or.inr h)⟩),
                     fun h => hp0_notF (mem_usedVerts_iff.mpr ⟨(true, U₀ + T), Multiset.mem_of_le hResLe (C.hNegValid U₀ hU₀).2.1, Multiset.mem_add.mpr (Or.inr h)⟩)⟩
          have hH0 : p₀ ∉ H := fun h => by
            have hpos : 0 < (Multiset.countAddMonoidHom p₀) (∑ U ∈ C.PosU, U.filter (fun z => ¬ IsLow F F_res R z)) :=
              Multiset.count_pos.mpr h
            rw [map_sum] at hpos
            obtain ⟨U, hU, hUw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
            have hwU : p₀ ∈ U := (Multiset.mem_filter.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hUw))).1
            exact hp0_notF (mem_usedVerts_iff.mpr ⟨(true, U + S), Multiset.mem_of_le hResLe (C.hPosValid U hU).2.1,
              Multiset.mem_add.mpr (Or.inl hwU)⟩)
          have hK0 : p₀ ∉ K := fun h => by
            have hpos : 0 < (Multiset.countAddMonoidHom p₀) (∑ U' ∈ C.NegU, U'.filter (fun z => ¬ IsLow F F_res R z)) :=
              Multiset.count_pos.mpr h
            rw [map_sum] at hpos
            obtain ⟨U', hU', hUw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
            have hwU' : p₀ ∈ U' := (Multiset.mem_filter.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hUw))).1
            exact hp0_notF (mem_usedVerts_iff.mpr ⟨(true, U' + T), Multiset.mem_of_le hResLe (C.hNegValid U' hU').2.1,
              Multiset.mem_add.mpr (Or.inl hwU')⟩)
          exact ⟨hST.1, hST.2, hH0, hK0⟩
        have hP_p0 : P.count p₀ = 1 := by
          dsimp only [P]; split_ifs
          · simp [p₀]
          · simp [p₀, Multiset.insert_eq_cons]
        have hc1 : (P + H + S).count p₀ = 1 := by
          simp [Multiset.count_add, hP_p0, Multiset.count_eq_zero.mpr hp0_not_old.2.2.1,
            Multiset.count_eq_zero.mpr hp0_not_old.1]
        have hc2 : (P + K + T).count p₀ = 1 := by
          simp [Multiset.count_add, hP_p0, Multiset.count_eq_zero.mpr hp0_not_old.2.2.2,
            Multiset.count_eq_zero.mpr hp0_not_old.2.1]
        have hc3 : (P + H + T).count p₀ = 1 := by
          simp [Multiset.count_add, hP_p0, Multiset.count_eq_zero.mpr hp0_not_old.2.2.1,
            Multiset.count_eq_zero.mpr hp0_not_old.2.1]
        have hc4 : (P + K + S).count p₀ = 1 := by
          simp [Multiset.count_add, hP_p0, Multiset.count_eq_zero.mpr hp0_not_old.2.2.2,
            Multiset.count_eq_zero.mpr hp0_not_old.1]
        have hD'_eq4 : D' = {(true, P + H + S), (true, P + K + T), (false, P + H + T), (false, P + K + S)} := by
          unfold D' nodeBlocks; simp only [↓reduceIte, Bool.false_eq_true]
          ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
        have hne11 : P + H + S ≠ P + H + T := fun h => hSneT (add_left_cancel h)
        have hne12 : P + H + S ≠ P + K + S := fun h => hHK (add_left_cancel (add_right_cancel h))
        have hne21 : P + K + T ≠ P + H + T := fun h => hHK (add_left_cancel (add_right_cancel h)).symm
        have hne22 : P + K + T ≠ P + K + S := fun h => hSneT (add_left_cancel h).symm
        have hres := all_or_none_four_blocks_at_fresh hc1 hc2 hc3 hc4 hne11 hne12 hne21 hne22
          hRem_p0 (hD'_eq4 ▸ hF'unif) (hD'_eq4 ▸ hG'F') hG'c
        rwa [← hD'_eq4] at hres
      -- Vertex count: `P.toFinset.card = 3 - H.card = j - 6`, and `|usedVerts F \ R| ≤ |usedVerts F' \ R| + 6`!
      have hP_toF_card : P.toFinset.card = EdgeLows.card - 6 := by
        dsimp only [P]; split_ifs with h2
        · simp; omega
        · rw [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
            Finset.card_insert_of_notMem (by simp)]
          simp; omega
      have hP_fresh : ∀ z ∈ P.toFinset, z ∉ usedVerts F ∧ z ∉ R := fun z hz => by
        dsimp only [P] at hz; split_ifs at hz
        · simp only [Multiset.toFinset_singleton, Finset.mem_singleton] at hz
          subst hz; exact hfresh _ (by omega)
        · simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
            Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact hfresh _ (by omega)
      have hV_sub_gen : ∀ (R₀ : Finset ℕ), (∀ z ∈ P.toFinset, z ∉ R₀) →
          (usedVerts F \ R₀) \ EdgeLows ∪ P.toFinset ⊆ usedVerts F' \ R₀ := by
        intro R₀ hPR₀ z hz
        rcases Finset.mem_union.mp hz with hzOld | hzNew
        · rcases Finset.mem_sdiff.mp hzOld with ⟨hzFR, hzNotE⟩
          rcases Finset.mem_sdiff.mp hzFR with ⟨hzF, hzR⟩
          refine Finset.mem_sdiff.mpr ⟨?_, hzR⟩
          rw [hF_split, usedVerts_add, Finset.mem_union] at hzF
          rcases hzF with hzD | hzRem
          · have hzSTHK := hD_other_sub (Finset.mem_sdiff.mpr ⟨hzD, hzNotE⟩)
            simp only [Finset.mem_union, Multiset.mem_toFinset] at hzSTHK
            rw [show F' = D' + Rem from rfl, usedVerts_add, Finset.mem_union]; left
            rcases hzSTHK with ((hzS | hzT) | hzH) | hzK
            · exact mem_usedVerts_iff.mpr ⟨(true, P + H + S),
                Multiset.mem_add.mpr (Or.inl (by simp [nodeBlocks])), Multiset.mem_add.mpr (Or.inr hzS)⟩
            · exact mem_usedVerts_iff.mpr ⟨(false, P + H + T),
                Multiset.mem_add.mpr (Or.inl (by simp [nodeBlocks])), Multiset.mem_add.mpr (Or.inr hzT)⟩
            · exact mem_usedVerts_iff.mpr ⟨(true, P + H + S),
                Multiset.mem_add.mpr (Or.inl (by simp [nodeBlocks])),
                Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hzH)))⟩
            · exact mem_usedVerts_iff.mpr ⟨(true, P + K + T),
                Multiset.mem_add.mpr (Or.inr (by simp [nodeBlocks])),
                Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hzK)))⟩
          · exact usedVerts_mono (Multiset.le_add_left Rem D') hzRem
        · refine Finset.mem_sdiff.mpr ⟨?_, hPR₀ z hzNew⟩
          exact mem_usedVerts_iff.mpr ⟨(true, P + H + S),
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (by simp [nodeBlocks])))),
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hzNew))))⟩
      have hPres := replacement_preserves_open_and_minimal hF_split rfl hDne hD'bdry hAllOrNone
      have hF'Bdry : BdrySupp F' R := fun x y hxy => by
        rw [show F' = D' + Rem from rfl, boundary_add, ← hD'bdry x y, ← boundary_add, ← hF_split]
        exact hBdry x y hxy
      have hD'ne : D' ≠ 0 := Multiset.card_pos.mp (by omega)
      have hF'c : F'.card + 8 = F.card := by
        have h1 : F'.card = D'.card + Rem.card := Multiset.card_add D' Rem
        have h2 : F.card = D.card + Rem.card := by rw [hF_split, Multiset.card_add]
        omega
      constructor
      · intro hMin _
        have hF'min := hPres.2 hMin hD'ne
        have hF'gt2 : 2 < F'.card := by
          rw [show F'.card = D'.card + Rem.card from Multiset.card_add ..]; omega
        have hIH := ihC F' hF'lt hF'unif hF'min hF'gt2
        have hsub := hV_sub_gen ∅ (by simp)
        simp only [Finset.sdiff_empty] at hsub
        have hdisj : Disjoint (usedVerts F \ EdgeLows) P.toFinset := by
          rw [Finset.disjoint_right]; intro z hz hmem
          exact (hP_fresh z hz).1 (Finset.mem_sdiff.mp hmem).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hP_toF_card] at hle
        have hsp := Finset.card_sdiff_add_card_eq_card (hEdge_in_D.trans (usedVerts_mono hDleF))
        omega
      · intro _ hNoCl
        have hF'noCl := hPres.1 hNoCl
        have hF'ne : F' ≠ 0 := fun h0 => hD'ne (add_eq_zero.mp h0).1
        have hIH := ihO F' R hF'lt hF'unif hF'ne hF'noCl hF'Bdry
        have hsub := hV_sub_gen R (fun z hz => (hP_fresh z hz).2)
        have hdisj : Disjoint ((usedVerts F \ R) \ EdgeLows) P.toFinset := by
          rw [Finset.disjoint_right]; intro z hz hmem
          exact (hP_fresh z hz).1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hP_toF_card] at hle
        have hEdge_sub : EdgeLows ⊆ usedVerts F \ R := fun x hx =>
          Finset.mem_sdiff.mpr ⟨usedVerts_mono hDleF (hEdge_in_D hx), hEdge_not_R x hx⟩
        have hsp := Finset.card_sdiff_add_card_eq_card hEdge_sub
        omega

/-! ### `60`-Scaled Integer Charging When No Small Dense Component Exists -/

/-- Per-occurrence integer charge (scaled by `60`) at `q = 5`:
`0` for roots, `30` for `t = 2`, `20` for `t = 3`, `15` for `t = 4`, `12` for `t ≥ 5`. -/
def occChargeQ5 (F : SignedFamily) (R : Finset ℕ) (x : ℕ) : ℕ :=
  if x ∈ R then 0
  else if posCount F x = 2 then 30
  else if posCount F x = 3 then 20
  else if posCount F x = 4 then 15
  else 12

lemma occChargeQ5_le_20_of_not_low {F F_res : SignedFamily} {R : Finset ℕ}
    {x : ℕ} (hx : ¬ IsLow F F_res R x) (hres : ∃ sb ∈ F_res, x ∈ sb.2) :
    occChargeQ5 F R x ≤ 20 := by
  unfold occChargeQ5
  split_ifs with h1 h2 h3 h4
  · omega
  · exfalso; exact hx ⟨h1, h2, hres⟩
  · omega
  · omega
  · omega

lemma occChargeQ5_le_15_of_ge4 {F : SignedFamily} {R : Finset ℕ} {x : ℕ}
    (h4 : 4 ≤ posCount F x) : occChargeQ5 F R x ≤ 15 := by
  unfold occChargeQ5
  split_ifs with h1 h2 h3 h4' <;> omega

lemma occChargeQ5_le_12_of_ge5 {F : SignedFamily} {R : Finset ℕ} {x : ℕ}
    (h5 : 5 ≤ posCount F x) : occChargeQ5 F R x ≤ 12 := by
  unfold occChargeQ5
  split_ifs with h1 h2 h3 h4 <;> omega

lemma occChargeQ5_nonroot_ge_120 {F : SignedFamily} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    {x : ℕ} (hxV : x ∈ usedVerts F) (hxR : x ∉ R) :
    120 ≤ occChargeQ5 F R x * (F.map (fun sb => sb.2.count x)).sum := by
  have hge2 : 2 ≤ posCount F x := nonroot_count_ge_two (by decide) hF hNoId hBdry hxV hxR
  have hpn : posCount F x = negCount F x := nonroot_posCount_eq_negCount (by decide) hF hBdry hxR
  have htot : (F.map (fun sb => sb.2.count x)).sum = posCount F x + negCount F x := by
    have hgen : ∀ M : SignedFamily, (M.map (fun sb => sb.2.count x)).sum = posCount M x + negCount M x := by
      intro M; induction M using Multiset.induction_on with
      | empty => simp [posCount, negCount]
      | cons sb M ih => rcases sb with ⟨s, B⟩; cases s <;> simp [posCount, negCount, ih] <;> omega
    exact hgen F
  rw [htot, ← hpn]
  unfold occChargeQ5
  simp only [hxR, ↓reduceIte]
  split_ifs with h2 h3 h4 <;> omega

open Classical in
/-- Charge bound on a single `PairComp` `C` whose parameters satisfy `j ≤ m` or `7 ≤ m`:
`(D.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum + 12 * (root occurrences in D) ≤ 120 * D.card`! -/
lemma pairComp_charge_bound
    {F F_res : SignedFamily} {T_tw : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T_tw + F_res)
    (hTap : ∀ t ∈ T_tw, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    (C : PairComp F F_res R)
    (hNotSmallDense : (C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)).card ≤
        C.PosU.card + C.NegU.card ∨ 7 ≤ C.PosU.card + C.NegU.card) :
    let D := compFamily C.S C.T C.PosU C.NegU
    (D.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
      12 * (D.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum ≤ 120 * D.card := by
  dsimp only
  set S := C.S
  set T := C.T
  set D := compFamily S T C.PosU C.NegU
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hLowCnt1 : ∀ x, IsLow F F_res R x → ∀ sb ∈ F_res, sb.2.count x ≤ 1 :=
    fun x hx sb hsb => q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hx hsb
  obtain ⟨_, hCardPos, hCardNeg, hle3a, hle3b, _, _, _, _⟩ := pairComp_invariants C hLowCnt1
  set j := (C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)).card
  set a := C.PosU.card
  set b := C.NegU.card
  set m := a + b
  -- Per-element helper: for any block `B` of `D`, `occChargeQ5 F R w + (if w ∈ R then 12 else 0)`
  -- is `≤ 30` if low, `≤ 20` if non-low (and `≤ 15` if `4 ≤ posCount F w`, and `12 ≤ 15` if `w ∈ R`!)
  let chPlus (w : ℕ) : ℕ := occChargeQ5 F R w + if w ∈ R then 12 else 0
  have hch_eq : (D.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
      12 * (D.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum =
      (D.map (fun sb => (sb.2.map chPlus).sum)).sum := by
    have h1 : ∀ B : Multiset ℕ, (B.map (occChargeQ5 F R)).sum + 12 * (B.filter (· ∈ R)).card =
        (B.map chPlus).sum := by
      intro B
      induction B using Multiset.induction_on with
      | empty => simp
      | cons w B ih =>
        by_cases hwR : w ∈ R
        · have hcw : chPlus w = occChargeQ5 F R w + 12 := by simp [chPlus, hwR]
          have hf : (w ::ₘ B).filter (fun x => x ∈ R) = w ::ₘ B.filter (fun x => x ∈ R) :=
            Multiset.filter_cons_of_pos B hwR
          rw [Multiset.map_cons, Multiset.sum_cons, hf,
            Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, hcw]
          omega
        · have hcw : chPlus w = occChargeQ5 F R w := by simp [chPlus, hwR]
          have hf : (w ::ₘ B).filter (fun x => x ∈ R) = B.filter (fun x => x ∈ R) :=
            Multiset.filter_cons_of_neg B hwR
          rw [Multiset.map_cons, Multiset.sum_cons, hf,
            Multiset.map_cons, Multiset.sum_cons, hcw]
          omega
    have h2 : ∀ M : SignedFamily, (M.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
        12 * (M.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum =
        (M.map (fun sb => (sb.2.map chPlus).sum)).sum := by
      intro M; induction M using Multiset.induction_on with
      | empty => simp
      | cons sb M ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have := h1 sb.2; omega
    exact h2 D
  rw [hch_eq, compFamily_card]
  -- Expand `(D.map (fun sb => (sb.2.map chPlus).sum)).sum` into `PosU`, `NegU`, and `m` copies of `S + T`!
  have hD_expand : (D.map (fun sb => (sb.2.map chPlus).sum)).sum =
      2 * (∑ U ∈ C.PosU, (U.map chPlus).sum) + 2 * (∑ U' ∈ C.NegU, (U'.map chPlus).sum) +
      m * ((S.map chPlus).sum + (T.map chPlus).sum) := by
    have hbind : ∀ (o : Bool) (A : Finset (Multiset ℕ)),
        ((A.val.bind (fun U => nodeBlocks S T o U)).map (fun sb => (sb.2.map chPlus).sum)).sum =
        2 * (∑ U ∈ A, (U.map chPlus).sum) + A.card * ((S.map chPlus).sum + (T.map chPlus).sum) := by
      intro o A
      induction A using Finset.induction_on with
      | empty => simp
      | insert U A hUA ih =>
        rw [Finset.insert_val_of_notMem hUA, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add,
          ih, Finset.sum_insert hUA, Finset.card_insert_of_notMem hUA]
        have hnode : ((nodeBlocks S T o U).map (fun sb => (sb.2.map chPlus).sum)).sum =
            2 * (U.map chPlus).sum + ((S.map chPlus).sum + (T.map chPlus).sum) := by
          cases o <;> simp [nodeBlocks, Multiset.insert_eq_cons, Multiset.map_add, Multiset.sum_add] <;> ring
        rw [hnode]; ring
    unfold D compFamily
    rw [Multiset.map_add, Multiset.sum_add, hbind true C.PosU, hbind false C.NegU]
    ring
  rw [hD_expand]
  -- Bound `(U.map chPlus).sum` for every `U ∈ PosU` or `NegU`: `≤ 60 + 10 * (U.filter isLow).card`!
  have hU_bound : ∀ (o : Bool) (U : Multiset ℕ), IsPairNode F_res S T (o, U) →
      (U.map chPlus).sum ≤ 60 + 10 * (U.filter (IsLow F F_res R)).card := by
    intro o U hUval
    have hle : ∀ W : Multiset ℕ, (∀ w ∈ W, ∃ sb ∈ F_res, w ∈ sb.2) →
        (W.map chPlus).sum ≤ 20 * W.card + 10 * (W.filter (IsLow F F_res R)).card := by
      intro W hW
      induction W using Multiset.induction_on with
      | empty => simp
      | cons w W ih =>
        have hih := ih fun z hz => hW z (Multiset.mem_cons_of_mem hz)
        have hw_res := hW w (Multiset.mem_cons_self _ _)
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        by_cases hwL : IsLow F F_res R w
        · rw [Multiset.filter_cons_of_pos W hwL, Multiset.card_cons]
          have hcw : chPlus w ≤ 30 := by
            simp only [chPlus, occChargeQ5, hwL.1, ↓reduceIte, hwL.2.1]; omega
          omega
        · rw [Multiset.filter_cons_of_neg W hwL]
          have hcw : chPlus w ≤ 20 := by
            by_cases hwR : w ∈ R
            · simp [chPlus, occChargeQ5, hwR]
            · have h20 := occChargeQ5_le_20_of_not_low hwL hw_res
              simp only [chPlus, hwR, ↓reduceIte, add_zero]; omega
          omega
    have h1 := hle U fun w hw => ⟨(true, U + (if o then S else T)), hUval.2.1, Multiset.mem_add.mpr (Or.inl hw)⟩
    rw [hUval.1] at h1; omega
  have hPos_sum : ∑ U ∈ C.PosU, (U.map chPlus).sum ≤ 60 * a + 10 * j := by
    rw [hCardPos, Finset.mul_sum]
    calc ∑ U ∈ C.PosU, (U.map chPlus).sum
        ≤ ∑ U ∈ C.PosU, (60 + 10 * (U.filter (IsLow F F_res R)).card) :=
          Finset.sum_le_sum fun U hU => hU_bound true U (C.hPosValid U hU)
      _ = 60 * a + ∑ U ∈ C.PosU, 10 * (U.filter (IsLow F F_res R)).card := by
          rw [Finset.sum_add_distrib]; simp [a, mul_comm]
  have hNeg_sum : ∑ U' ∈ C.NegU, (U'.map chPlus).sum ≤ 60 * b + 10 * j := by
    rw [hCardNeg, Finset.mul_sum]
    calc ∑ U' ∈ C.NegU, (U'.map chPlus).sum
        ≤ ∑ U' ∈ C.NegU, (60 + 10 * (U'.filter (IsLow F F_res R)).card) :=
          Finset.sum_le_sum fun U' hU' => hU_bound false U' (C.hNegValid U' hU')
      _ = 60 * b + ∑ U' ∈ C.NegU, 10 * (U'.filter (IsLow F F_res R)).card := by
          rw [Finset.sum_add_distrib]; simp [b, mul_comm]
  -- Now split on `j ≤ m` vs `7 ≤ m`!
  rcases hNotSmallDense with hjm | hm7
  · -- `j ≤ m`: every element of `S` and `T` is non-low, so `chPlus w ≤ 20`, giving `S.sum + T.sum ≤ 80`!
    have hST_80 : (S.map chPlus).sum + (T.map chPlus).sum ≤ 80 := by
      have hW : ∀ W : Multiset ℕ, (∀ w ∈ W, ¬ IsLow F F_res R w ∧ ∃ sb ∈ F_res, w ∈ sb.2) →
          (W.map chPlus).sum ≤ 20 * W.card := by
        intro W hW
        induction W using Multiset.induction_on with
        | empty => simp
        | cons w W ih =>
          have h1 := hW w (Multiset.mem_cons_self _ _)
          have hih := ih fun z hz => hW z (Multiset.mem_cons_of_mem hz)
          have hcw : chPlus w ≤ 20 := by
            by_cases hwR : w ∈ R
            · simp [chPlus, occChargeQ5, hwR]
            · have := occChargeQ5_le_20_of_not_low h1.1 h1.2
              simp only [chPlus, hwR, ↓reduceIte, add_zero]; omega
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
      have hST_res : (∀ w ∈ S, ∃ sb ∈ F_res, w ∈ sb.2) ∧ (∀ w ∈ T, ∃ sb ∈ F_res, w ∈ sb.2) := by
        rcases C.hNonempty with ⟨U, hU⟩ | ⟨U', hU'⟩
        · exact ⟨fun w hw => ⟨(true, U + S), (C.hPosValid U hU).2.1, Multiset.mem_add.mpr (Or.inr hw)⟩,
                 fun w hw => ⟨(false, U + T), (C.hPosValid U hU).2.2, Multiset.mem_add.mpr (Or.inr hw)⟩⟩
        · exact ⟨fun w hw => ⟨(false, U' + S), (C.hNegValid U' hU').2.2, Multiset.mem_add.mpr (Or.inr hw)⟩,
                 fun w hw => ⟨(true, U' + T), (C.hNegValid U' hU').2.1, Multiset.mem_add.mpr (Or.inr hw)⟩⟩
      have hS40 := hW S fun w hw => ⟨C.hGood.2.2.2.1 w hw, hST_res.1 w hw⟩
      have hT40 := hW T fun w hw => ⟨C.hGood.2.2.2.2 w hw, hST_res.2 w hw⟩
      rw [C.hGood.1] at hS40; rw [C.hGood.2.1] at hT40; omega
    have hmul : m * ((S.map chPlus).sum + (T.map chPlus).sum) ≤ m * 80 := Nat.mul_le_mul_left m hST_80
    omega
  · -- `7 ≤ m`: `max a b ≥ 4`, so every `w ∈ S ∪ T` has `chPlus w ≤ 15`, giving `S.sum + T.sum ≤ 60`!
    have hST_60 : (S.map chPlus).sum + (T.map chPlus).sum ≤ 60 := by
      -- For any `w ∈ S` (or `T`), if `w ∉ R`, count occurrences of `w` in `D ≤ F` on the larger side (`a ≥ 4` or `b ≥ 4`)!
      have hpos_ge : ∀ w ∈ S, w ∉ R → 4 ≤ posCount F w := by
        intro w hw hwR
        have hpn := nonroot_posCount_eq_negCount (by decide) hF hBdry hwR
        have hDleF : D ≤ F := C.hSub.trans hResLe
        by_cases ha4 : 4 ≤ a
        · -- `S` occurs in `a` positive blocks `U + S` of `D ≤ F`!
          have h1 : a ≤ posCount D w := by
            have hleP : C.PosU.val.bind (fun U => nodeBlocks S T true U) ≤ D := Multiset.le_add_right _ _
            have h2 := multiset_sum_le_of_le (Multiset.map_le_map hleP (f := fun sb => if sb.1 then sb.2.count w else 0))
            have h3 : ((C.PosU.val.bind (fun U => nodeBlocks S T true U)).map
                (fun sb => if sb.1 then sb.2.count w else 0)).sum ≥ a := by
              have hgen : ∀ A : Finset (Multiset ℕ), A.card ≤
                  ((A.val.bind (fun U => nodeBlocks S T true U)).map (fun sb => if sb.1 then sb.2.count w else 0)).sum := by
                intro A; induction A using Finset.induction_on with
                | empty => simp
                | insert U A hUA ih =>
                  rw [Finset.insert_val_of_notMem hUA, Multiset.cons_bind, Multiset.map_add,
                    Multiset.sum_add, Finset.card_insert_of_notMem hUA]
                  have hpos : 1 ≤ ((nodeBlocks S T true U).map (fun sb => if sb.1 then sb.2.count w else 0)).sum := by
                    simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.map_cons,
                      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Bool.false_eq_true,
                      add_zero]
                    exact Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inr hw))
                  omega
              exact hgen C.PosU
            change _ ≤ posCount D w at h2; omega
          have h2 : posCount D w ≤ posCount F w :=
            multiset_sum_le_of_le (Multiset.map_le_map hDleF (f := fun sb => if sb.1 then sb.2.count w else 0))
          omega
        · -- `b ≥ 4`: `S` occurs in `b` negative blocks `U' + S` of `D ≤ F`!
          have hb4 : 4 ≤ b := by omega
          have h1 : b ≤ negCount D w := by
            have hleN : C.NegU.val.bind (fun U' => nodeBlocks S T false U') ≤ D := Multiset.le_add_left _ _
            have h2 := multiset_sum_le_of_le (Multiset.map_le_map hleN (f := fun sb => if sb.1 then 0 else sb.2.count w))
            have h3 : ((C.NegU.val.bind (fun U' => nodeBlocks S T false U')).map
                (fun sb => if sb.1 then 0 else sb.2.count w)).sum ≥ b := by
              have hgen : ∀ A : Finset (Multiset ℕ), A.card ≤
                  ((A.val.bind (fun U' => nodeBlocks S T false U')).map (fun sb => if sb.1 then 0 else sb.2.count w)).sum := by
                intro A; induction A using Finset.induction_on with
                | empty => simp
                | insert U' A hUA ih =>
                  rw [Finset.insert_val_of_notMem hUA, Multiset.cons_bind, Multiset.map_add,
                    Multiset.sum_add, Finset.card_insert_of_notMem hUA]
                  have hpos : 1 ≤ ((nodeBlocks S T false U').map (fun sb => if sb.1 then 0 else sb.2.count w)).sum := by
                    simp only [nodeBlocks, Bool.false_eq_true, ↓reduceIte, Multiset.insert_eq_cons,
                      Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
                      zero_add]
                    exact Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inr hw))
                  omega
              exact hgen C.NegU
            change _ ≤ negCount D w at h2; omega
          have h2 : negCount D w ≤ negCount F w :=
            multiset_sum_le_of_le (Multiset.map_le_map hDleF (f := fun sb => if sb.1 then 0 else sb.2.count w))
          omega
      have hpos_geT : ∀ w ∈ T, w ∉ R → 4 ≤ posCount F w := by
        intro w hw hwR
        have hpn := nonroot_posCount_eq_negCount (by decide) hF hBdry hwR
        have hDleF : D ≤ F := C.hSub.trans hResLe
        by_cases ha4 : 4 ≤ a
        · have h1 : a ≤ negCount D w := by
            have hleP : C.PosU.val.bind (fun U => nodeBlocks S T true U) ≤ D := Multiset.le_add_right _ _
            have h2 := multiset_sum_le_of_le (Multiset.map_le_map hleP (f := fun sb => if sb.1 then 0 else sb.2.count w))
            have h3 : ((C.PosU.val.bind (fun U => nodeBlocks S T true U)).map
                (fun sb => if sb.1 then 0 else sb.2.count w)).sum ≥ a := by
              have hgen : ∀ A : Finset (Multiset ℕ), A.card ≤
                  ((A.val.bind (fun U => nodeBlocks S T true U)).map (fun sb => if sb.1 then 0 else sb.2.count w)).sum := by
                intro A; induction A using Finset.induction_on with
                | empty => simp
                | insert U A hUA ih =>
                  rw [Finset.insert_val_of_notMem hUA, Multiset.cons_bind, Multiset.map_add,
                    Multiset.sum_add, Finset.card_insert_of_notMem hUA]
                  have hpos : 1 ≤ ((nodeBlocks S T true U).map (fun sb => if sb.1 then 0 else sb.2.count w)).sum := by
                    simp only [nodeBlocks, ↓reduceIte, Multiset.insert_eq_cons, Multiset.map_cons,
                      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Bool.false_eq_true,
                      zero_add]
                    exact Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inr hw))
                  omega
              exact hgen C.PosU
            change _ ≤ negCount D w at h2; omega
          have h2 : negCount D w ≤ negCount F w :=
            multiset_sum_le_of_le (Multiset.map_le_map hDleF (f := fun sb => if sb.1 then 0 else sb.2.count w))
          omega
        · have hb4 : 4 ≤ b := by omega
          have h1 : b ≤ posCount D w := by
            have hleN : C.NegU.val.bind (fun U' => nodeBlocks S T false U') ≤ D := Multiset.le_add_left _ _
            have h2 := multiset_sum_le_of_le (Multiset.map_le_map hleN (f := fun sb => if sb.1 then sb.2.count w else 0))
            have h3 : ((C.NegU.val.bind (fun U' => nodeBlocks S T false U')).map
                (fun sb => if sb.1 then sb.2.count w else 0)).sum ≥ b := by
              have hgen : ∀ A : Finset (Multiset ℕ), A.card ≤
                  ((A.val.bind (fun U' => nodeBlocks S T false U')).map (fun sb => if sb.1 then sb.2.count w else 0)).sum := by
                intro A; induction A using Finset.induction_on with
                | empty => simp
                | insert U' A hUA ih =>
                  rw [Finset.insert_val_of_notMem hUA, Multiset.cons_bind, Multiset.map_add,
                    Multiset.sum_add, Finset.card_insert_of_notMem hUA]
                  have hpos : 1 ≤ ((nodeBlocks S T false U').map (fun sb => if sb.1 then sb.2.count w else 0)).sum := by
                    simp only [nodeBlocks, Bool.false_eq_true, ↓reduceIte, Multiset.insert_eq_cons,
                      Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
                      add_zero]
                    exact Multiset.count_pos.mpr (Multiset.mem_add.mpr (Or.inr hw))
                  omega
              exact hgen C.NegU
            change _ ≤ posCount D w at h2; omega
          have h2 : posCount D w ≤ posCount F w :=
            multiset_sum_le_of_le (Multiset.map_le_map hDleF (f := fun sb => if sb.1 then sb.2.count w else 0))
          omega
      have hW15 : ∀ W : Multiset ℕ, (∀ w ∈ W, w ∉ R → 4 ≤ posCount F w) → (W.map chPlus).sum ≤ 15 * W.card := by
        intro W hW
        induction W using Multiset.induction_on with
        | empty => simp
        | cons w W ih =>
          have h1 := hW w (Multiset.mem_cons_self _ _)
          have hih := ih fun z hz => hW z (Multiset.mem_cons_of_mem hz)
          have hcw : chPlus w ≤ 15 := by
            by_cases hwR : w ∈ R
            · simp [chPlus, occChargeQ5, hwR]
            · have := occChargeQ5_le_15_of_ge4 (R := R) (h1 hwR)
              simp only [chPlus, hwR, ↓reduceIte, add_zero]; omega
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
      have hS30 := hW15 S hpos_ge
      have hT30 := hW15 T hpos_geT
      rw [C.hGood.1] at hS30; rw [C.hGood.2.1] at hT30; omega
    have hmul : m * ((S.map chPlus).sum + (T.map chPlus).sum) ≤ m * 60 := Nat.mul_le_mul_left m hST_60
    omega

/-! ### Disjoint Extraction of All 3-Low Pair-Graph Components and Final Charging -/

open Classical in
/-- If two `PairComp`s `C₁` and `C₂` (each built by `exists_pairComp_of_three_low`) share ANY block `sb`,
then `compFamily C₁.S C₁.T C₁.PosU C₁.NegU = compFamily C₂.S C₂.T C₂.PosU C₂.NegU`! -/
lemma pairComp_blocks_disjoint_or_eq
    {F F_res : SignedFamily} {T_tw : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T_tw + F_res)
    (hTap : ∀ t ∈ T_tw, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {C₁ C₂ : PairComp F F_res R}
    {U₁ U₂ : Multiset ℕ}
    (hR1 : ∀ p : Bool × Multiset ℕ,
      ((p.1 = true ∧ p.2 ∈ C₁.PosU) ∨ (p.1 = false ∧ p.2 ∈ C₁.NegU)) ↔
      Relation.ReflTransGen (pairNodeAdj F F_res R C₁.S C₁.T) (true, U₁) p)
    (hR2 : ∀ p : Bool × Multiset ℕ,
      ((p.1 = true ∧ p.2 ∈ C₂.PosU) ∨ (p.1 = false ∧ p.2 ∈ C₂.NegU)) ↔
      Relation.ReflTransGen (pairNodeAdj F F_res R C₂.S C₂.T) (true, U₂) p)
    (hU1_3 : (U₁.filter (IsLow F F_res R)).card = 3)
    (_hU2_3 : (U₂.filter (IsLow F F_res R)).card = 3)
    {sb : SignedBlock}
    (hsb1 : sb ∈ compFamily C₁.S C₁.T C₁.PosU C₁.NegU)
    (hsb2 : sb ∈ compFamily C₂.S C₂.T C₂.PosU C₂.NegU) :
    compFamily C₁.S C₁.T C₁.PosU C₁.NegU = compFamily C₂.S C₂.T C₂.PosU C₂.NegU := by
  -- Every block `sb` in `compFamily C.S C.T C.PosU C.NegU` has a UNIQUE opposite partner in `F_res`
  -- determined purely by `sb` (via `≥ 2` lows or unique 1-low partner at its sole low `x`)!
  -- Therefore, at the shared block `sb`, BOTH `C₁` and `C₂` assign the EXACT SAME node `{sb, partner}`,
  -- hence the same unordered `{S, T}` (up to swapping `S ↔ T` and `orient ↦ !orient`),
  -- and hence the exact same reachable component!
  have hReach_ge2_or_nbr : ∀ (C : PairComp F F_res R) (U₀ : Multiset ℕ),
      (∀ p, ((p.1 = true ∧ p.2 ∈ C.PosU) ∨ (p.1 = false ∧ p.2 ∈ C.NegU)) ↔
        Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) p) →
      (U₀.filter (IsLow F F_res R)).card = 3 →
      ∀ p, Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) p →
        2 ≤ (p.2.filter (IsLow F F_res R)).card ∨
        ∃ q, Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) q ∧
          pairNodeAdj F F_res R C.S C.T q p ∧ 2 ≤ (q.2.filter (IsLow F F_res R)).card := by
    intro C U₀ hRC hU₀3 p hp
    induction hp with
    | refl => left; dsimp only; omega
    | @tail q r hq hstep ih =>
      by_cases hr2 : 2 ≤ (r.2.filter (IsLow F F_res R)).card
      · exact Or.inl hr2
      · right
        by_cases hq2 : 2 ≤ (q.2.filter (IsLow F F_res R)).card
        · exact ⟨q, hq, hstep, hq2⟩
        · rcases ih with hq2' | ⟨q₀, hq₀r, hstep0, hq₀2⟩
          · exact absurd hq2' hq2
          · -- `q` has only `1` low, so `r = q₀`, contradicting `hr2`!
            rcases hstep0.2.2.2 with ⟨x, hxL, hx0, hxq⟩
            rcases hstep.2.2.2 with ⟨y, hyL, hyq, hyr⟩
            have hxy : x = y := by
              by_contra hne
              have hpair : ({x, y} : Multiset ℕ) ≤ q.2.filter (IsLow F F_res R) := by
                rw [Multiset.le_iff_count]; intro z
                simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
                by_cases hzx : z = x
                · subst hzx; simp [hne]; exact Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hxq, hxL⟩)
                · by_cases hzy : z = y
                  · subst hzy; simp [Ne.symm hne]; exact Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hyq, hyL⟩)
                  · simp [hzx, hzy]
              have hc := Multiset.card_le_card hpair; simp at hc; omega
            subst hxy
            have hq_mem := (hRC q).mpr hq
            have h0_mem := (hRC q₀).mpr hq₀r
            have hr_mem := (hRC r).mpr (Relation.ReflTransGen.tail hq hstep)
            have hr_eq : r = q₀ := by
              rcases q with ⟨oq, Uq⟩; rcases q₀ with ⟨o0, U0⟩; rcases r with ⟨or_, Ur⟩
              have ho0 : o0 = !oq := by cases oq <;> cases o0 <;> simp_all [pairNodeAdj]
              have hor : or_ = !oq := by cases oq <;> cases or_ <;> simp_all [pairNodeAdj]
              subst ho0 hor
              cases oq
              · simp only [Bool.false_eq_true, false_and, true_and, false_or, Bool.not_false] at hq_mem h0_mem hr_mem
                obtain ⟨U', _, _, huniq⟩ := C.hNegStep Uq hq_mem x hxq hxL
                have h1 := huniq U0 (h0_mem.resolve_right (by simp)) hx0
                have h2 := huniq Ur (hr_mem.resolve_right (by simp)) hyr
                rw [h1, h2]
              · simp only [true_and, Bool.true_eq_false, false_and, or_false, Bool.not_true] at hq_mem h0_mem hr_mem
                obtain ⟨U', _, _, huniq⟩ := C.hPosStep Uq hq_mem x hxq hxL
                have h1 := huniq U0 (h0_mem.resolve_left (by simp)) hx0
                have h2 := huniq Ur (hr_mem.resolve_left (by simp)) hyr
                rw [h1, h2]
            exact absurd (hr_eq ▸ hq₀2) hr2
  -- Extract the node `(o₁, V₁)` of `C₁` and `(o₂, V₂)` of `C₂` containing `sb = (s, A)`!
  have hExtNode : ∀ (C : PairComp F F_res R) (U₀ : Multiset ℕ),
      (∀ p, ((p.1 = true ∧ p.2 ∈ C.PosU) ∨ (p.1 = false ∧ p.2 ∈ C.NegU)) ↔
        Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) p) →
      sb ∈ compFamily C.S C.T C.PosU C.NegU →
      ∃ (o : Bool) (V : Multiset ℕ),
        Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) (o, V) ∧
        sb ∈ nodeBlocks C.S C.T o V := by
    intro C U₀ hRC hmem
    unfold compFamily at hmem
    rcases Multiset.mem_add.mp hmem with h1 | h2
    · rcases Multiset.mem_bind.mp h1 with ⟨V, hV, hsbV⟩
      exact ⟨true, V, (hRC (true, V)).mp (Or.inl ⟨rfl, hV⟩), hsbV⟩
    · rcases Multiset.mem_bind.mp h2 with ⟨V, hV, hsbV⟩
      exact ⟨false, V, (hRC (false, V)).mp (Or.inr ⟨rfl, hV⟩), hsbV⟩
  obtain ⟨o₁, V₁, hV₁r, hsbV₁⟩ := hExtNode C₁ U₁ hR1 hsb1
  obtain ⟨o₂, V₂, hV₂r, hsbV₂⟩ := hExtNode C₂ U₂ hR2 hsb2
  -- Let `A := sb.2`, `s := sb.1`, and `B₁, B₂` be the opposite partners of `sb` in `C₁` and `C₂`!
  rcases sb with ⟨s, A⟩
  let S₁' := if o₁ then C₁.S else C₁.T
  let T₁' := if o₁ then C₁.T else C₁.S
  let S₂' := if o₂ then C₂.S else C₂.T
  let T₂' := if o₂ then C₂.T else C₂.S
  -- Normalize: define `X₁, Y₁` so `A = V₁ + X₁`, partner `B₁ = V₁ + Y₁`, and `X₂, Y₂` so `A = V₂ + X₂`, partner `B₂ = V₂ + Y₂`!
  let X₁ := if s then S₁' else T₁'
  let Y₁ := if s then T₁' else S₁'
  let X₂ := if s then S₂' else T₂'
  let Y₂ := if s then T₂' else S₂'
  have hA1 : A = V₁ + X₁ ∧ (!s, V₁ + Y₁) ∈ F_res ∧ GoodST F F_res R X₁ Y₁ := by
    have hV1v : IsPairNode F_res C₁.S C₁.T (o₁, V₁) := by
      rcases (hR1 (o₁, V₁)).mpr hV₁r with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
      · exact C₁.hPosValid V₁ hm
      · exact C₁.hNegValid V₁ hm
    cases o₁ <;> cases s <;>
      (simp only [nodeBlocks, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq,
        true_and, false_and, or_false, false_or] at hsbV₁;
       dsimp only [X₁, Y₁, S₁', T₁']; simp only [↓reduceIte, Bool.false_eq_true])
    · exact ⟨hsbV₁, hV1v.2.1, C₁.hGood⟩
    · exact ⟨hsbV₁, hV1v.2.2, goodST_symm C₁.hGood⟩
    · exact ⟨hsbV₁, hV1v.2.1, goodST_symm C₁.hGood⟩
    · exact ⟨hsbV₁, hV1v.2.2, C₁.hGood⟩
  have hA2 : A = V₂ + X₂ ∧ (!s, V₂ + Y₂) ∈ F_res ∧ GoodST F F_res R X₂ Y₂ := by
    have hV2v : IsPairNode F_res C₂.S C₂.T (o₂, V₂) := by
      rcases (hR2 (o₂, V₂)).mpr hV₂r with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
      · exact C₂.hPosValid V₂ hm
      · exact C₂.hNegValid V₂ hm
    cases o₂ <;> cases s <;>
      (simp only [nodeBlocks, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq,
        true_and, false_and, or_false, false_or] at hsbV₂;
       dsimp only [X₂, Y₂, S₂', T₂']; simp only [↓reduceIte, Bool.false_eq_true])
    · exact ⟨hsbV₂, hV2v.2.1, C₂.hGood⟩
    · exact ⟨hsbV₂, hV2v.2.2, goodST_symm C₂.hGood⟩
    · exact ⟨hsbV₂, hV2v.2.1, goodST_symm C₂.hGood⟩
    · exact ⟨hsbV₂, hV2v.2.2, C₂.hGood⟩
  have hAm : (s, A) ∈ F_res := Multiset.mem_of_le C₁.hSub hsb1
  -- Show `V₁ + Y₁ = V₂ + Y₂` (same opposite partner of `(s, A)` in `F_res`!)
  have hA_lows_V1 : A.filter (IsLow F F_res R) = V₁.filter (IsLow F F_res R) := by
    rw [hA1.1, Multiset.filter_add]
    have h0 : X₁.filter (IsLow F F_res R) = 0 := by
      rw [Multiset.filter_eq_nil]; exact fun w hw => hA1.2.2.2.2.2.1 w hw
    rw [h0, add_zero]
  have hA_lows_V2 : A.filter (IsLow F F_res R) = V₂.filter (IsLow F F_res R) := by
    rw [hA2.1, Multiset.filter_add]
    have h0 : X₂.filter (IsLow F F_res R) = 0 := by
      rw [Multiset.filter_eq_nil]; exact fun w hw => hA2.2.2.2.2.2.1 w hw
    rw [h0, add_zero]
  have hB_eq : V₁ + Y₁ = V₂ + Y₂ := by
    by_cases hge2 : 2 ≤ (A.filter (IsLow F F_res R)).card
    · have hnod : (A.filter (IsLow F F_res R)).Nodup := by
        rw [Multiset.nodup_iff_count_le_one]; intro w; rw [Multiset.count_filter]
        split_ifs with hw
        · exact q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hw hAm
        · exact Nat.zero_le 1
      let FL := (A.filter (IsLow F F_res R)).toFinset
      have hFL2 : 2 ≤ FL.card := by rwa [Multiset.toFinset_card_of_nodup hnod]
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < FL.card)
      rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx) with ⟨hxA, hxL⟩
      rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy) with ⟨hyA, hyL⟩
      have hxV1 : x ∈ V₁ := (Multiset.mem_filter.mp (hA_lows_V1 ▸ Multiset.mem_filter.mpr ⟨hxA, hxL⟩)).1
      have hyV1 : y ∈ V₁ := (Multiset.mem_filter.mp (hA_lows_V1 ▸ Multiset.mem_filter.mpr ⟨hyA, hyL⟩)).1
      have hxV2 : x ∈ V₂ := (Multiset.mem_filter.mp (hA_lows_V2 ▸ Multiset.mem_filter.mpr ⟨hxA, hxL⟩)).1
      have hyV2 : y ∈ V₂ := (Multiset.mem_filter.mp (hA_lows_V2 ▸ Multiset.mem_filter.mpr ⟨hyA, hyL⟩)).1
      obtain ⟨_, B₀, _, _, _, _, huniq⟩ := q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw
        hAm hxy hxA hyA hxL hyL
      have h1 := huniq (V₁ + Y₁) hA1.2.1 (Multiset.mem_add.mpr (Or.inl hxV1)) (Multiset.mem_add.mpr (Or.inl hyV1))
      have h2 := huniq (V₂ + Y₂) hA2.2.1 (Multiset.mem_add.mpr (Or.inl hxV2)) (Multiset.mem_add.mpr (Or.inl hyV2))
      exact h1.trans h2.symm
    · -- `A` has `1` low `x`! Both `V₁ + Y₁` and `V₂ + Y₂` are opposite blocks at `x` with `1` low,
      -- while the OTHER opposite block at `x` has `≥ 2` lows (from `C₁`'s neighbor `q₁`)!
      rcases hReach_ge2_or_nbr C₁ U₁ hR1 hU1_3 (o₁, V₁) hV₁r with h2 | ⟨q₁, hq₁r, hq₁adj, hq₁2⟩
      · rw [← hA_lows_V1] at h2; exact absurd h2 hge2
      · rcases hq₁adj.2.2.2 with ⟨x, hxL, hxq₁, hxV₁⟩
        have hxA : x ∈ A := hA1.1 ▸ Multiset.mem_add.mpr (Or.inl hxV₁)
        have hxV₂ : x ∈ V₂ := (Multiset.mem_filter.mp (hA_lows_V2 ▸ Multiset.mem_filter.mpr ⟨hxA, hxL⟩)).1
        obtain ⟨A₂, P₁, P₂, _, _, _, _, _, hrem_x, _, _, _, _⟩ :=
          q5_low_at_block hF hNoId hBdry hDecomp hTap hResNoTw hAm hxA hxL
        have hinP : ∀ B : Multiset ℕ, (!s, B) ∈ F_res → x ∈ B → B = P₁ ∨ B = P₂ := by
          intro B hBm hxB
          have hmem4 : (!s, B) ∈ ({(s, A), (s, A₂), (!s, P₁), (!s, P₂)} : SignedFamily) := by
            by_contra hnot
            have hsub : (!s, B) ∈ F_res - {(s, A), (s, A₂), (!s, P₁), (!s, P₂)} := by
              rw [Multiset.mem_sub]
              have hc0 : ({(s, A), (s, A₂), (!s, P₁), (!s, P₂)} : SignedFamily).count (!s, B) = 0 :=
                Multiset.count_eq_zero.mpr hnot
              have hcf : 0 < F_res.count (!s, B) := Multiset.count_pos.mpr hBm
              omega
            have h0 := hrem_x (!s, B) hsub
            have hpos : 0 < B.count x := Multiset.count_pos.mpr hxB
            dsimp only at h0; omega
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem4
          rcases hmem4 with h | h | h | h
          · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
          · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
          · left; exact congrArg Prod.snd h
          · right; exact congrArg Prod.snd h
        -- Let `Q_opp` be the `(!s)`-block of `q₁` (which has `≥ 2` lows and contains `x`)!
        let Q_opp := q₁.2 + X₁
        have hQ_opp_m : (!s, Q_opp) ∈ F_res := by
          have hq1v := hq₁adj.1
          have hoq : q₁.1 = !o₁ := by cases o₁ <;> cases h : q₁.1 <;> simp_all [pairNodeAdj]
          cases o₁ <;> cases s <;> simp_all [Q_opp, X₁, S₁', T₁', IsPairNode]
        have hQ_opp_2 : 2 ≤ (Q_opp.filter (IsLow F F_res R)).card := by
          have hle : q₁.2.filter (IsLow F F_res R) ≤ Q_opp.filter (IsLow F F_res R) := by
            dsimp only [Q_opp]; rw [Multiset.filter_add]; exact Multiset.le_add_right _ _
          have := Multiset.card_le_card hle; omega
        have hB1_le1 : ((V₁ + Y₁).filter (IsLow F F_res R)).card ≤ 1 := by
          rw [Multiset.filter_add]
          have h0 : Y₁.filter (IsLow F F_res R) = 0 := by
            rw [Multiset.filter_eq_nil]; exact fun w hw => hA1.2.2.2.2.2.2 w hw
          rw [h0, add_zero, ← hA_lows_V1]; omega
        have hB2_le1 : ((V₂ + Y₂).filter (IsLow F F_res R)).card ≤ 1 := by
          rw [Multiset.filter_add]
          have h0 : Y₂.filter (IsLow F F_res R) = 0 := by
            rw [Multiset.filter_eq_nil]; exact fun w hw => hA2.2.2.2.2.2.2 w hw
          rw [h0, add_zero, ← hA_lows_V2]; omega
        have h1 := hinP (V₁ + Y₁) hA1.2.1 (Multiset.mem_add.mpr (Or.inl hxV₁))
        have h2 := hinP (V₂ + Y₂) hA2.2.1 (Multiset.mem_add.mpr (Or.inl hxV₂))
        have hq := hinP Q_opp hQ_opp_m (Multiset.mem_add.mpr (Or.inl hxq₁))
        rcases hq with hEqQ | hEqQ
        · rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
          · exfalso; rw [h1', ← hEqQ] at hB1_le1; omega
          · exfalso; rw [h1', ← hEqQ] at hB1_le1; omega
          · exfalso; rw [h2', ← hEqQ] at hB2_le1; omega
          · exact h1'.trans h2'.symm
        · rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
          · exact h1'.trans h2'.symm
          · exfalso; rw [h2', ← hEqQ] at hB2_le1; omega
          · exfalso; rw [h1', ← hEqQ] at hB1_le1; omega
          · exfalso; rw [h1', ← hEqQ] at hB1_le1; omega
  -- From `V₁ + X₁ = V₂ + X₂` and `V₁ + Y₁ = V₂ + Y₂`, intersecting gives `V₁ = V₂`, `X₁ = X₂`, `Y₁ = Y₂`!
  have hV_eq : V₁ = V₂ := by
    have hL : (V₁ + X₁) ∩ (V₁ + Y₁) = V₁ := by
      ext z; simp only [Multiset.count_inter, Multiset.count_add]
      have hd := congrArg (fun M => M.count z) hA1.2.2.2.2.1
      simp only [Multiset.count_inter, Multiset.count_zero] at hd; omega
    have hR : (V₂ + X₂) ∩ (V₂ + Y₂) = V₂ := by
      ext z; simp only [Multiset.count_inter, Multiset.count_add]
      have hd := congrArg (fun M => M.count z) hA2.2.2.2.2.1
      simp only [Multiset.count_inter, Multiset.count_zero] at hd; omega
    rw [← hL, ← hA1.1, hA2.1, hB_eq, hR]
  have hX_eq : X₁ = X₂ := add_left_cancel (hV_eq ▸ hA1.1.symm.trans hA2.1)
  have hY_eq : Y₁ = Y₂ := add_left_cancel (hV_eq ▸ hB_eq)
  -- Therefore `(C₁.S, C₁.T) = (C₂.S, C₂.T)` (if `o₁ = o₂`) OR `(C₁.S, C₁.T) = (C₂.T, C₂.S)` (if `o₁ = !o₂`)!
  have hAdj_symm : ∀ (S' T' : Multiset ℕ) (p q : Bool × Multiset ℕ),
      pairNodeAdj F F_res R S' T' p q → pairNodeAdj F F_res R S' T' q p :=
    fun _ _ _ _ ⟨h1, h2, hne, x, hxL, hx1, hx2⟩ => ⟨h2, h1, hne.symm, x, hxL, hx2, hx1⟩
  have hReach_symm : ∀ (S' T' : Multiset ℕ) (p q : Bool × Multiset ℕ),
      Relation.ReflTransGen (pairNodeAdj F F_res R S' T') p q →
      Relation.ReflTransGen (pairNodeAdj F F_res R S' T') q p := by
    intro S' T' p q h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hAdj_symm S' T' _ _ hstep) ih
  have hST_cases : (C₁.S = C₂.S ∧ C₁.T = C₂.T ∧ o₁ = o₂) ∨ (C₁.S = C₂.T ∧ C₁.T = C₂.S ∧ o₁ = !o₂) := by
    dsimp only [X₁, Y₁, X₂, Y₂, S₁', T₁', S₂', T₂'] at hX_eq hY_eq
    cases o₁ <;> cases o₂ <;> cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at hX_eq hY_eq <;>
      simp [hX_eq, hY_eq]
  rcases hST_cases with ⟨hSS, hTT, hoo⟩ | ⟨hST, hTS, hoo⟩
  · -- Same `(S, T)` and same `(o₁, V₁) = (o₂, V₂)`: `C₁.PosU = C₂.PosU` and `C₁.NegU = C₂.NegU`!
    have hV12 : (o₁, V₁) = (o₂, V₂) := Prod.ext hoo hV_eq
    have hReach_eq : ∀ p, Relation.ReflTransGen (pairNodeAdj F F_res R C₁.S C₁.T) (true, U₁) p ↔
        Relation.ReflTransGen (pairNodeAdj F F_res R C₂.S C₂.T) (true, U₂) p := by
      intro p
      rw [hSS, hTT]
      constructor
      · intro hp
        exact Relation.ReflTransGen.trans hV₂r (Relation.ReflTransGen.trans (hReach_symm _ _ _ _ (hSS ▸ hTT ▸ hV12 ▸ hV₁r)) hp)
      · intro hp
        exact Relation.ReflTransGen.trans (hSS ▸ hTT ▸ hV₁r) (Relation.ReflTransGen.trans (hReach_symm _ _ _ _ (hV12 ▸ hV₂r)) hp)
    have hPos_eq : C₁.PosU = C₂.PosU := by
      ext U; have h := hReach_eq (true, U); rw [← hR1, ← hR2] at h; simpa using h
    have hNeg_eq : C₁.NegU = C₂.NegU := by
      ext U; have h := hReach_eq (false, U); rw [← hR1, ← hR2] at h; simpa using h
    rw [hSS, hTT, hPos_eq, hNeg_eq]
  · -- Swapped `(S, T)` and swapped orientation `o₁ = !o₂`: `C₁.PosU = C₂.NegU` and `C₁.NegU = C₂.PosU`!
    have hFlipAdj : ∀ p q : Bool × Multiset ℕ,
        pairNodeAdj F F_res R C₁.S C₁.T p q → pairNodeAdj F F_res R C₂.S C₂.T (!p.1, p.2) (!q.1, q.2) := by
      rintro ⟨op, Up⟩ ⟨oq, Uq⟩ ⟨hp, hq, hne, x, hxL, hxp, hxq⟩
      refine ⟨?_, ?_, by cases op <;> cases oq <;> simp at hne ⊢, x, hxL, hxp, hxq⟩
      · cases op <;> simpa [IsPairNode, hST, hTS] using hp
      · cases oq <;> simpa [IsPairNode, hST, hTS] using hq
    have hFlipReach : ∀ p q : Bool × Multiset ℕ,
        Relation.ReflTransGen (pairNodeAdj F F_res R C₁.S C₁.T) p q →
        Relation.ReflTransGen (pairNodeAdj F F_res R C₂.S C₂.T) (!p.1, p.2) (!q.1, q.2) := by
      intro p q h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hFlipAdj _ _ hstep)
    have hFlipAdj2 : ∀ p q : Bool × Multiset ℕ,
        pairNodeAdj F F_res R C₂.S C₂.T p q → pairNodeAdj F F_res R C₁.S C₁.T (!p.1, p.2) (!q.1, q.2) := by
      rintro ⟨op, Up⟩ ⟨oq, Uq⟩ ⟨hp, hq, hne, x, hxL, hxp, hxq⟩
      refine ⟨?_, ?_, by cases op <;> cases oq <;> simp at hne ⊢, x, hxL, hxp, hxq⟩
      · cases op <;> simpa [IsPairNode, hST, hTS] using hp
      · cases oq <;> simpa [IsPairNode, hST, hTS] using hq
    have hFlipReach2 : ∀ p q : Bool × Multiset ℕ,
        Relation.ReflTransGen (pairNodeAdj F F_res R C₂.S C₂.T) p q →
        Relation.ReflTransGen (pairNodeAdj F F_res R C₁.S C₁.T) (!p.1, p.2) (!q.1, q.2) := by
      intro p q h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hFlipAdj2 _ _ hstep)
    have hV12 : (!o₁, V₁) = (o₂, V₂) := Prod.ext (by rw [hoo]; cases o₂ <;> rfl) hV_eq
    have hReach_eq : ∀ p : Bool × Multiset ℕ,
        Relation.ReflTransGen (pairNodeAdj F F_res R C₁.S C₁.T) (true, U₁) p ↔
        Relation.ReflTransGen (pairNodeAdj F F_res R C₂.S C₂.T) (true, U₂) (!p.1, p.2) := by
      intro p
      constructor
      · intro hp
        have hf1 := hFlipReach _ _ hV₁r
        have hf2 := hFlipReach _ _ hp
        rw [hV12] at hf1
        exact Relation.ReflTransGen.trans hV₂r (Relation.ReflTransGen.trans (hReach_symm _ _ _ _ hf1) hf2)
      · intro hp
        have hf1 := hFlipReach2 _ _ hV₂r
        have hf2 := hFlipReach2 _ _ hp
        have hV21 : (!o₂, V₂) = (o₁, V₁) := Prod.ext hoo.symm hV_eq.symm
        have hp_inv : (!(!p.1), p.2) = p := by rcases p with ⟨op, Up⟩; cases op <;> rfl
        rw [hV21] at hf1; rw [hp_inv] at hf2
        exact Relation.ReflTransGen.trans hV₁r (Relation.ReflTransGen.trans (hReach_symm _ _ _ _ hf1) hf2)
    have hPos_eq : C₁.PosU = C₂.NegU := by
      ext U; have h := hReach_eq (true, U); rw [← hR1, ← hR2] at h; simpa using h
    have hNeg_eq : C₁.NegU = C₂.PosU := by
      ext U; have h := hReach_eq (false, U); rw [← hR1, ← hR2] at h; simpa using h
    rw [hST, hTS, hPos_eq, hNeg_eq]
    unfold compFamily nodeBlocks
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_comm _ _

open Classical in
/-- `60`-Scaled Global Charging Theorem at `q = 5`:
If NO `PairComp` in `F_res` is small-dense (`a + b ≤ 6` and `a + b < j`), then
`120 * |usedVerts F \ R| + 12 * (total root occurrences in F_res + root slots in T_tw) ≤ 120 * |F|`! -/
theorem q5_charging_no_small_dense
    {F F_res : SignedFamily} {T_tw : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T_tw + F_res)
    (hTcard : ∀ t ∈ T_tw, t.1.card = 4)
    (hTap : ∀ t ∈ T_tw, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    (hNoSmallDense : ∀ C : PairComp F F_res R,
      (C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)).card ≤
        C.PosU.card + C.NegU.card ∨ 7 ≤ C.PosU.card + C.NegU.card) :
    let u := (usedVerts F \ R).card
    let h := (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum
    let g := (T_tw.map (fun t => (t.1.filter (· ∈ R)).card)).sum
    120 * u + 12 * (h + g) ≤ 120 * F.card := by
  dsimp only
  let U := usedVerts F \ R
  let h := (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum
  let g := (T_tw.map (fun t => (t.1.filter (· ∈ R)).card)).sum
  -- 1. Lower bound from nonroots: `120 * |U| ≤ (F.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum`
  have hLow120 : 120 * U.card ≤ (F.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum := by
    have hswap : (F.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum =
        ∑ x ∈ U, occChargeQ5 F R x * (F.map (fun sb => sb.2.count x)).sum := by
      have hsingle : ∀ sb ∈ F, (sb.2.map (occChargeQ5 F R)).sum = ∑ x ∈ U, occChargeQ5 F R x * sb.2.count x := by
        intro sb hsb
        have hW : ∀ x ∈ sb.2, x ∉ R → x ∈ U := fun x hx hxR =>
          Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨sb, hsb, hx⟩, hxR⟩
        clear hsb; rcases sb with ⟨s, B⟩; dsimp only at hW ⊢
        induction B using Multiset.induction_on with
        | empty => simp
        | cons z B ih =>
          have hB' := ih fun x hx => hW x (Multiset.mem_cons_of_mem hx)
          rw [Multiset.map_cons, Multiset.sum_cons, hB']
          by_cases hzR : z ∈ R
          · have hzU : z ∉ U := fun hm => (Finset.mem_sdiff.mp hm).2 hzR
            simp only [occChargeQ5, hzR, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxz : x ≠ z := fun hEq => hzU (hEq ▸ hx)
            simp [hxz]
          · have hzU : z ∈ U := hW z (Multiset.mem_cons_self _ _) hzR
            have hterm : ∀ x ∈ U, occChargeQ5 F R x * (z ::ₘ B).count x =
                occChargeQ5 F R x * B.count x + if x = z then occChargeQ5 F R z else 0 := by
              intro x _; by_cases hxz : x = z
              · subst hxz; simp; ring
              · simp [hxz]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' U z]
            simp only [hzU, ↓reduceIte]; rw [add_comm]
      have hgen : ∀ M : SignedFamily,
          (∀ sb ∈ M, (sb.2.map (occChargeQ5 F R)).sum = ∑ x ∈ U, occChargeQ5 F R x * sb.2.count x) →
          (M.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum =
            ∑ x ∈ U, occChargeQ5 F R x * (M.map (fun sb => sb.2.count x)).sum := by
        intro M hM; induction M using Multiset.induction_on with
        | empty => simp
        | cons sb M ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, hM sb (Multiset.mem_cons_self _ _),
            ih (fun t ht => hM t (Multiset.mem_cons_of_mem ht)), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by simp [mul_add]
      exact hgen F hsingle
    rw [hswap]
    calc 120 * U.card = ∑ _x ∈ U, 120 := by simp [mul_comm]
      _ ≤ ∑ x ∈ U, occChargeQ5 F R x * (F.map (fun sb => sb.2.count x)).sum :=
          Finset.sum_le_sum fun x hx =>
            occChargeQ5_nonroot_ge_120 hF hNoId hBdry (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  -- 2. Twin budget: `(twinFamily T_tw).charge + 12 * g ≤ 120 * (twinFamily T_tw).card`
  have hTwin_bud : ((twinFamily T_tw).map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
      12 * g ≤ 120 * (twinFamily T_tw).card := by
    have hW : ∀ W : Multiset ℕ, (W.map (occChargeQ5 F R)).sum + 30 * (W.filter (· ∈ R)).card ≤ 30 * W.card := by
      intro W; induction W using Multiset.induction_on with
      | empty => simp
      | cons w W ih =>
        by_cases hwR : w ∈ R
        · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos W hwR,
            Multiset.card_cons, Multiset.card_cons]
          simp only [occChargeQ5, hwR, ↓reduceIte, zero_add]
          have hfeq : (W.filter (Membership.mem R)).card = (W.filter (· ∈ R)).card := rfl
          omega
        · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg W hwR, Multiset.card_cons]
          have h30 : occChargeQ5 F R w ≤ 30 := by unfold occChargeQ5; split_ifs <;> omega
          have hfeq : (W.filter (Membership.mem R)).card = (W.filter (· ∈ R)).card := rfl
          omega
    have hgen : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ),
        (∀ t ∈ M, t.1.card = 4 ∧ t.2.1 ∈ R ∧ t.2.2 ∈ R) →
        ((twinFamily M).map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
          12 * (M.map (fun t => (t.1.filter (· ∈ R)).card)).sum ≤ 120 * (twinFamily M).card := by
      intro M hM; induction M using Multiset.induction_on with
      | empty => simp [twinFamily]
      | cons t M ih =>
        have ht := hM t (Multiset.mem_cons_self _ _)
        have hih := ih fun u hu => hM u (Multiset.mem_cons_of_mem hu)
        have htf : twinFamily (t ::ₘ M) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily M := by simp [twinFamily]
        rw [htf, Multiset.map_add, Multiset.sum_add, Multiset.card_add, Multiset.map_cons, Multiset.sum_cons]
        have hpair_ch : ((twinPairBlocks t.1 t.2.1 t.2.2).map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum =
            2 * (t.1.map (occChargeQ5 F R)).sum := by
          simp only [twinPairBlocks, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_add, Multiset.sum_add]
          simp [occChargeQ5, ht.2.1, ht.2.2]; ring
        have hpair_c : (twinPairBlocks t.1 t.2.1 t.2.2).card = 2 := by simp [twinPairBlocks]
        have hWt := hW t.1
        rw [ht.1] at hWt
        omega
    exact hgen T_tw fun t ht => ⟨hTcard t ht, (hTap t ht).1, (hTap t ht).2.1⟩
  -- 3. Residual budget: peel off pairwise block-disjoint 3-low `PairComp`s from `F_res`!
  -- Prove by strong induction on `M.card` for any `M ≤ F_res` that is a union of residual blocks
  -- disjoint from every previously peeled `PairComp`!
  have hRes_bud : (F_res.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
      12 * h ≤ 120 * F_res.card := by
    have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
    -- Strong induction on `n` for any `M ≤ F_res` closed under `PairComp`s (i.e., if a 3-low `PairComp` `C`
    -- meets `M`, then `compFamily C ≤ M`)!
    suffices ∀ n (M : SignedFamily), M.card ≤ n → M ≤ F_res →
        (∀ (C : PairComp F F_res R) (U₀ : Multiset ℕ),
          (∀ p, ((p.1 = true ∧ p.2 ∈ C.PosU) ∨ (p.1 = false ∧ p.2 ∈ C.NegU)) ↔
            Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) p) →
          (U₀.filter (IsLow F F_res R)).card = 3 →
          (∃ sb, sb ∈ compFamily C.S C.T C.PosU C.NegU ∧ sb ∈ M) →
          compFamily C.S C.T C.PosU C.NegU ≤ M) →
        (M.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
          12 * (M.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum ≤ 120 * M.card from
      this F_res.card F_res le_rfl le_rfl (fun C _ _ _ _ => C.hSub)
    intro n
    induction n with
    | zero =>
      intro M hcard _ _
      have h0 : M = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      simp [h0]
    | succ n ih =>
      intro M hcard hMle hMclosed
      by_cases hex : ∃ (C : PairComp F F_res R) (U₀ : Multiset ℕ),
          (∀ p, ((p.1 = true ∧ p.2 ∈ C.PosU) ∨ (p.1 = false ∧ p.2 ∈ C.NegU)) ↔
            Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) p) ∧
          (U₀.filter (IsLow F F_res R)).card = 3 ∧
          (∃ sb, sb ∈ compFamily C.S C.T C.PosU C.NegU ∧ sb ∈ M)
      · -- Peel off `D := compFamily C` from `M`!
        rcases hex with ⟨C, U₀, hRC, hU₀3, hmeet⟩
        let D := compFamily C.S C.T C.PosU C.NegU
        have hDleM : D ≤ M := hMclosed C U₀ hRC hU₀3 hmeet
        have hDpos : 0 < D.card := by
          rcases hmeet with ⟨sb, hsbD, _⟩
          exact Multiset.card_pos_iff_exists_mem.mpr ⟨sb, hsbD⟩
        have hrem_card : (M - D).card ≤ n := by rw [Multiset.card_sub hDleM]; omega
        have hrem_closed : ∀ (C' : PairComp F F_res R) (U'₀ : Multiset ℕ),
            (∀ p, ((p.1 = true ∧ p.2 ∈ C'.PosU) ∨ (p.1 = false ∧ p.2 ∈ C'.NegU)) ↔
              Relation.ReflTransGen (pairNodeAdj F F_res R C'.S C'.T) (true, U'₀) p) →
            (U'₀.filter (IsLow F F_res R)).card = 3 →
            (∃ sb, sb ∈ compFamily C'.S C'.T C'.PosU C'.NegU ∧ sb ∈ M - D) →
            compFamily C'.S C'.T C'.PosU C'.NegU ≤ M - D := by
          intro C' U'₀ hRC' hU'₀3 ⟨sb₀, hsbC', hsbRem⟩
          let D' := compFamily C'.S C'.T C'.PosU C'.NegU
          have hD'leM : D' ≤ M := hMclosed C' U'₀ hRC' hU'₀3
            ⟨sb₀, hsbC', Multiset.mem_of_le (Multiset.sub_le_self M D) hsbRem⟩
          -- `D'` MUST be block-disjoint from `D`! (Otherwise `D' = D`, impossible since `sb₀ ∈ M - D` and `D` has multiplicity 1 in `F_res`!)
          have hdisj : Disjoint D' D := by
            rw [Multiset.disjoint_left]
            intro sb h1 h2
            have hEq := pairComp_blocks_disjoint_or_eq hF hNoId hBdry hDecomp hTap hResNoTw
              hRC hRC' hU₀3 hU'₀3 h2 h1
            -- Then `sb₀ ∈ D` AND `sb₀ ∈ M - D`, so `2 ≤ M.count sb₀ ≤ F_res.count sb₀`!
            -- Yet every block in `D` (which contains a low `x` in a node of `C`) has `F_res.count sb₀ = 1`!
            -- Wait: let's check `F_res.count sb₀ = 1` directly!
            -- Even easier: if `D = D'`, then `sb₀ ∈ D` and `sb₀ ∈ M - D` gives `F_res.count sb₀ ≥ 2`!
            -- Prove `F_res.count sb₀ = 1` for EVERY `sb₀ ∈ D`!
            have hsb0_in_D : sb₀ ∈ D := by
              change sb₀ ∈ compFamily C.S C.T C.PosU C.NegU
              rwa [hEq]
            have hcnt_ge2 : 2 ≤ F_res.count sb₀ := by
              have h1 := Multiset.le_iff_count.mp hMle sb₀
              have h2 : M.count sb₀ = D.count sb₀ + (M - D).count sb₀ := by
                rw [← Multiset.count_add, add_tsub_cancel_of_le hDleM]
              have h3 : 1 ≤ D.count sb₀ := Multiset.count_pos.mpr hsb0_in_D
              have h4 : 1 ≤ (M - D).count sb₀ := Multiset.count_pos.mpr hsbRem
              omega
            -- Every block in `D` belongs to a node `(o, V)` of `C`, which has a low `x ∈ V` with `F_res.count sb₀ = 1`!
            -- Because at a low `x`, the two blocks of sign `sb₀.1` in `F_res` are `V + X` and `V' + Y` (from `pair_graph_step`),
            -- and `V + X ≠ V' + Y` (since `C`'s `PosU`/`NegU` blocks are disjoint, or `V` has `≥ 2` lows → `q5_two_lows_unique_partner`,
            -- or `V` has `1` low and its same-sign partner `V' + Y` has `≥ 2` lows)!
            have hsb0_cnt1 : F_res.count sb₀ = 1 := by
              -- Extract node `(o, V)` containing `sb₀`
              have hExt : ∃ (o : Bool) (V : Multiset ℕ),
                  Relation.ReflTransGen (pairNodeAdj F F_res R C.S C.T) (true, U₀) (o, V) ∧
                  sb₀ ∈ nodeBlocks C.S C.T o V := by
                unfold D compFamily at hsb0_in_D
                rcases Multiset.mem_add.mp hsb0_in_D with hL | hR
                · rcases Multiset.mem_bind.mp hL with ⟨V, hV, hsbV⟩
                  exact ⟨true, V, (hRC (true, V)).mp (Or.inl ⟨rfl, hV⟩), hsbV⟩
                · rcases Multiset.mem_bind.mp hR with ⟨V, hV, hsbV⟩
                  exact ⟨false, V, (hRC (false, V)).mp (Or.inr ⟨rfl, hV⟩), hsbV⟩
              rcases hExt with ⟨o, V, hVr, hsbV⟩
              -- Find a low `x ∈ V`!
              have hVlow : ∃ x ∈ V, IsLow F F_res R x := by
                cases hVr with
                | refl =>
                  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (U₀.filter (IsLow F F_res R)).card)
                  exact ⟨x, (Multiset.mem_filter.mp hx).1, (Multiset.mem_filter.mp hx).2⟩
                | tail _ hstep =>
                  rcases hstep.2.2.2 with ⟨x, hxL, _, hxV⟩
                  exact ⟨x, hxV, hxL⟩
              rcases hVlow with ⟨x, hxV, hxL⟩
              -- Use `C.hPosStep`/`C.hNegStep` + `C.hLowPrivate` + `D.Nodup` (no! even simpler:
              -- `C.hSub` gives `D ≤ F_res`, and `C.hLowPrivate` gives `∀ sb ∈ F_res - D, sb.2.count x = 0`,
              -- so `F_res.count sb₀ = D.count sb₀`! And we only need `D.count sb₀ = 1`!)
              have hnot_rem : sb₀ ∉ F_res - D := by
                intro hmem_rem
                have hx_sb0 : x ∈ sb₀.2 := by
                  cases o <;>
                    (simp only [nodeBlocks, ↓reduceIte, Bool.false_eq_true, Multiset.insert_eq_cons,
                      Multiset.mem_cons, Multiset.mem_singleton] at hsbV;
                     rcases hsbV with rfl | rfl <;> exact Multiset.mem_add.mpr (Or.inl hxV))
                have h0 : sb₀.2.count x = 0 := by
                  cases o
                  · have hVm : V ∈ C.NegU := by rcases (hRC (false, V)).mpr hVr with ⟨h, _⟩ | ⟨_, hm⟩; simp at h; exact hm
                    obtain ⟨U_pos, hU_pos, hxU_pos, _⟩ := C.hNegStep V hVm x hxV hxL
                    exact C.hLowPrivate U_pos hU_pos x hxU_pos hxL sb₀ hmem_rem
                  · have hVm : V ∈ C.PosU := by rcases (hRC (true, V)).mpr hVr with ⟨_, hm⟩ | ⟨h, _⟩; exact hm; simp at h
                    exact C.hLowPrivate V hVm x hxV hxL sb₀ hmem_rem
                have hpos : 0 < sb₀.2.count x := Multiset.count_pos.mpr hx_sb0
                omega
              have hD1 : D.count sb₀ = 1 := Multiset.nodup_iff_count_eq_one.mp C.hNodup sb₀ hsb0_in_D
              have hrem0 : (F_res - D).count sb₀ = 0 := Multiset.count_eq_zero.mpr hnot_rem
              have hsp := congrArg (fun M => M.count sb₀) (add_tsub_cancel_of_le C.hSub)
              rw [Multiset.count_add, hD1, hrem0] at hsp
              omega
            omega
          rw [Multiset.le_iff_count]; intro sb
          have h1 := Multiset.le_iff_count.mp hD'leM sb
          rw [Multiset.count_sub]
          by_cases hm : sb ∈ D'
          · have hnotD : sb ∉ D := Multiset.disjoint_left.mp hdisj hm
            rw [Multiset.count_eq_zero.mpr hnotD, Nat.sub_zero]; exact h1
          · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _
        have hih := ih (M - D) hrem_card ((Multiset.sub_le_self M D).trans hMle) hrem_closed
        have hD_ch := pairComp_charge_bound hF hNoId hBdry hDecomp hTap hResNoTw C (hNoSmallDense C)
        change (D.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
            12 * (D.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum ≤ 120 * D.card at hD_ch
        have hMsp : M = D + (M - D) := (add_tsub_cancel_of_le hDleM).symm
        conv_lhs => rw [hMsp]
        conv_rhs => rw [hMsp]
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.card_add]
        omega
      · -- No 3-low `PairComp` meets `M`! So EVERY block `sb ∈ M` has EITHER `≤ 2` lows OR is `xyzcc`!
        push Not at hex
        have hblock : ∀ sb ∈ M, (sb.2.map (occChargeQ5 F R)).sum + 12 * (sb.2.filter (· ∈ R)).card ≤ 120 := by
          intro ⟨s, A⟩ hA_M
          have hA : (s, A) ∈ F_res := Multiset.mem_of_le hMle hA_M
          have hAcard : A.card = 5 := hF (s, A) (Multiset.mem_of_le hResLe hA)
          obtain ⟨hle3, hclass⟩ := q5_three_lows_classification hF hNoId hBdry hDecomp hTap hResNoTw hA
          let chPlus (w : ℕ) : ℕ := occChargeQ5 F R w + if w ∈ R then 12 else 0
          have hch_eq : (A.map (occChargeQ5 F R)).sum + 12 * (A.filter (· ∈ R)).card = (A.map chPlus).sum := by
            clear hAcard hle3 hclass hA hA_M
            induction A using Multiset.induction_on with
            | empty => simp
            | cons w A ih =>
              by_cases hwR : w ∈ R
              · have hcw : chPlus w = occChargeQ5 F R w + 12 := by simp [chPlus, hwR]
                have hf : (w ::ₘ A).filter (fun x => x ∈ R) = w ::ₘ A.filter (fun x => x ∈ R) :=
                  Multiset.filter_cons_of_pos A hwR
                rw [Multiset.map_cons, Multiset.sum_cons, hf,
                  Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, hcw]
                omega
              · have hcw : chPlus w = occChargeQ5 F R w := by simp [chPlus, hwR]
                have hf : (w ::ₘ A).filter (fun x => x ∈ R) = A.filter (fun x => x ∈ R) :=
                  Multiset.filter_cons_of_neg A hwR
                rw [Multiset.map_cons, Multiset.sum_cons, hf,
                  Multiset.map_cons, Multiset.sum_cons, hcw]
                omega
          rw [hch_eq]
          by_cases hle2 : (A.filter (IsLow F F_res R)).card ≤ 2
          · have hle : ∀ W : Multiset ℕ, (∀ w ∈ W, ∃ sb ∈ F_res, w ∈ sb.2) →
                (W.map chPlus).sum ≤ 20 * W.card + 10 * (W.filter (IsLow F F_res R)).card := by
              intro W hW; induction W using Multiset.induction_on with
              | empty => simp
              | cons w W ih =>
                have hih := ih fun z hz => hW z (Multiset.mem_cons_of_mem hz)
                have hw_res := hW w (Multiset.mem_cons_self _ _)
                rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
                by_cases hwL : IsLow F F_res R w
                · rw [Multiset.filter_cons_of_pos W hwL, Multiset.card_cons]
                  have hcw : chPlus w ≤ 30 := by simp only [chPlus, occChargeQ5, hwL.1, ↓reduceIte, hwL.2.1]; omega
                  omega
                · rw [Multiset.filter_cons_of_neg W hwL]
                  have hcw : chPlus w ≤ 20 := by
                    by_cases hwR : w ∈ R
                    · simp [chPlus, occChargeQ5, hwR]
                    · have := occChargeQ5_le_20_of_not_low hwL hw_res
                      simp only [chPlus, hwR, ↓reduceIte, add_zero]; omega
                  omega
            have h1 := hle A fun w hw => ⟨(s, A), hA, hw⟩
            omega
          · -- `(A.filter (IsLow ...)).card = 3`! Extract the 3 distinct lows `x, y, z ∈ A`!
            have heq3 : (A.filter (IsLow F F_res R)).card = 3 := by omega
            have hnod : (A.filter (IsLow F F_res R)).Nodup := by
              rw [Multiset.nodup_iff_count_le_one]; intro w; rw [Multiset.count_filter]
              split_ifs with hw
              · exact q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hw hA
              · exact Nat.zero_le 1
            let SL := (A.filter (IsLow F F_res R)).toFinset
            have hSL3 : SL.card = 3 := by rwa [Multiset.toFinset_card_of_nodup hnod]
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < SL.card)
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (SL.erase x).card)
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega : 0 < ((SL.erase x).erase y).card)
            rcases Finset.mem_erase.mp hz with ⟨hzy, hz'⟩
            rcases Finset.mem_erase.mp hz' with ⟨hzx, hzS⟩
            rcases Finset.mem_erase.mp hy with ⟨hyx, hyS⟩
            rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx) with ⟨hxA, hxL⟩
            rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hyS) with ⟨hyA, hyL⟩
            rcases Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hzS) with ⟨hzA, hzL⟩
            rcases hclass x y z hyx.symm hzx.symm hzy.symm hxA hyA hzA hxL hyL hzL with
              ⟨B, hBm, hAB, hnoA, hnoB⟩ | ⟨c, hAeq, _, _, hc_t5⟩
            · -- Triple-partner case: contradicts `hex` (no 3-low `PairComp` meets `M`)!
              exfalso
              let U₀ : Multiset ℕ := {x, y, z}
              let SA := A - U₀
              let SB := B - U₀
              have hU₀_le_A : U₀ ≤ A := by change ({x, y, z} : Multiset ℕ) ≤ A; rw [← hAB]; exact Multiset.inter_le_left
              have hU₀_le_B : U₀ ≤ B := by change ({x, y, z} : Multiset ℕ) ≤ B; rw [← hAB]; exact Multiset.inter_le_right
              have hSA_card : SA.card = 2 := by rw [Multiset.card_sub hU₀_le_A, hAcard]; simp [U₀]
              have hSB_card : SB.card = 2 := by
                rw [Multiset.card_sub hU₀_le_B, hF (!s, B) (Multiset.mem_of_le hResLe hBm)]; simp [U₀]
              have hDisjAB : SA ∩ SB = 0 := by
                ext w; simp only [SA, SB, Multiset.count_inter, Multiset.count_sub, Multiset.count_zero]
                have h1 : (A ∩ B).count w = U₀.count w := congrArg (fun M => M.count w) hAB
                rw [Multiset.count_inter] at h1; omega
              have hA_eq : A = U₀ + SA := (add_tsub_cancel_of_le hU₀_le_A).symm
              have hB_eq : B = U₀ + SB := (add_tsub_cancel_of_le hU₀_le_B).symm
              have hU₀3 : (U₀.filter (IsLow F F_res R)).card = 3 := by
                have hf : U₀.filter (IsLow F F_res R) = U₀ :=
                  Multiset.filter_eq_self.mpr fun w hw => by
                    simp only [U₀, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl <;> assumption
                rw [hf]; simp [U₀]
              cases s
              · -- `s = false`: `(true, U₀ + SB)` and `(false, U₀ + SA)` form a positive node!
                have hGood : GoodST F F_res R SB SA := ⟨hSB_card, hSA_card, by rwa [Multiset.inter_comm], hnoB, hnoA⟩
                have hValid : IsPairNode F_res SB SA (true, U₀) :=
                  ⟨by simp [U₀], hB_eq ▸ hBm, hA_eq ▸ hA⟩
                obtain ⟨C, hCS, hCT, hU₀m, hRC⟩ :=
                  exists_pairComp_of_three_low hF hNoId hBdry hDecomp hTap hResNoTw hGood hValid hU₀3
                apply hex C U₀ (hCS ▸ hCT ▸ hRC) hU₀3 (false, A) ?_ hA_M
                unfold compFamily; apply Multiset.mem_add.mpr; left
                exact Multiset.mem_bind.mpr ⟨U₀, hU₀m, by rw [hCT, hA_eq]; simp [nodeBlocks]⟩
              · -- `s = true`: `(true, U₀ + SA)` and `(false, U₀ + SB)` form a positive node!
                have hGood : GoodST F F_res R SA SB := ⟨hSA_card, hSB_card, hDisjAB, hnoA, hnoB⟩
                have hValid : IsPairNode F_res SA SB (true, U₀) :=
                  ⟨by simp [U₀], hA_eq ▸ hA, hB_eq ▸ hBm⟩
                obtain ⟨C, hCS, hCT, hU₀m, hRC⟩ :=
                  exists_pairComp_of_three_low hF hNoId hBdry hDecomp hTap hResNoTw hGood hValid hU₀3
                apply hex C U₀ (hCS ▸ hCT ▸ hRC) hU₀3 (true, A) ?_ hA_M
                unfold compFamily; apply Multiset.mem_add.mpr; left
                exact Multiset.mem_bind.mpr ⟨U₀, hU₀m, by rw [hCS, hA_eq]; simp [nodeBlocks]⟩
            · -- Repeated-symbol case `A = {x, y, z, c, c}`: `chPlus c ≤ 12`, total `≤ 90 + 24 = 114 ≤ 120`!
              rw [hAeq]
              simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                Multiset.sum_cons, Multiset.sum_singleton]
              have hx30 : chPlus x ≤ 30 := by simp only [chPlus, occChargeQ5, hxL.1, ↓reduceIte, hxL.2.1]; omega
              have hy30 : chPlus y ≤ 30 := by simp only [chPlus, occChargeQ5, hyL.1, ↓reduceIte, hyL.2.1]; omega
              have hz30 : chPlus z ≤ 30 := by simp only [chPlus, occChargeQ5, hzL.1, ↓reduceIte, hzL.2.1]; omega
              have hc12 : chPlus c ≤ 12 := by
                by_cases hcR : c ∈ R
                · simp [chPlus, occChargeQ5, hcR]
                · have := occChargeQ5_le_12_of_ge5 (R := R) (hc_t5 hcR)
                  simp only [chPlus, hcR, ↓reduceIte, add_zero]; omega
              omega
        -- Sum `hblock` over all `sb ∈ M`!
        have hsum_M : ∀ N : SignedFamily,
            (∀ sb ∈ N, (sb.2.map (occChargeQ5 F R)).sum + 12 * (sb.2.filter (· ∈ R)).card ≤ 120) →
            (N.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum +
              12 * (N.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum ≤ 120 * N.card := by
          intro N hN; induction N using Multiset.induction_on with
          | empty => simp
          | cons sb N ih =>
            have h1 := hN sb (Multiset.mem_cons_self _ _)
            have hih := ih fun t ht => hN t (Multiset.mem_cons_of_mem ht)
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
        exact hsum_M M hblock
  -- Combine `hLow120`, `hTwin_bud`, and `hRes_bud`!
  dsimp only [U] at hLow120
  have hF_add := congrArg (fun M : SignedFamily => (M.map (fun sb => (sb.2.map (occChargeQ5 F R)).sum)).sum) hDecomp
  simp only [Multiset.map_add, Multiset.sum_add] at hF_add
  have hF_card := congrArg Multiset.card hDecomp
  rw [Multiset.card_add] at hF_card
  omega

/-! ### Simultaneous Strong Induction & Headline Theorems at `q = 5` -/

open Classical in
/-- Simultaneous strong induction establishing both `(C)` and `(O)` for all multiset signed families at `q = 5`. -/
theorem multiset_simultaneous_q5 :
    ∀ (n : ℕ) (F : SignedFamily), F.card ≤ n → IsUniform 5 F →
      (IsMinimalClosed F → 2 < F.card → 4 * (usedVerts F).card ≤ 4 * F.card + 8) ∧
      (∀ R : Finset ℕ, F ≠ 0 → HasNoClosedSub F → BdrySupp F R →
        4 * (usedVerts F \ R).card + 4 ≤ 4 * F.card) := by
  intro n
  induction n with
  | zero =>
    intro F hcard _
    have h0 : F = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨fun hmin _ => absurd h0 hmin.1, fun _ hne => absurd h0 hne⟩
  | succ n ih =>
    intro F hcard hF
    have ihC : ∀ G : SignedFamily, G.card < F.card → IsUniform 5 G →
        IsMinimalClosed G → 2 < G.card → 4 * (usedVerts G).card ≤ 4 * G.card + 8 :=
      fun G hlt hGu => (ih G (by omega) hGu).1
    have ihO : ∀ (G : SignedFamily) (RG : Finset ℕ), G.card < F.card → IsUniform 5 G →
        G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
        4 * (usedVerts G \ RG).card + 4 ≤ 4 * G.card :=
      fun G RG hlt hGu => (ih G (by omega) hGu).2 RG
    have ihO_eta : ∀ (G : SignedFamily) (RG : Finset ℕ), G.card < F.card → IsUniform 5 G →
        G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
        4 * (usedVerts G \ RG).card + eta2 5 G.card ≤ (5 - 1) * G.card := by
      intro G RG hlt hGu hne hNoCl hBdry
      simpa [eta2] using ihO G RG hlt hGu hne hNoCl hBdry
    constructor
    · -- Proof of `(C)` at `q = 5`
      intro hFmin hFgt2
      by_cases htw : ∃ W a b, HasTwinWith F W a b
      · rcases htw with ⟨W, a, b, htwin⟩
        exact closed_twin_merge_step (by decide) hF hFmin hFgt2 htwin ihC ihO_eta
      · push Not at htw
        have hNoId := no_identical_opp_of_minimal hFmin hFgt2
        have hBdry : BdrySupp F ∅ := fun x y _ => hFmin.2.1 x y
        by_cases hsd : ∃ C : PairComp F F ∅,
            C.PosU.card + C.NegU.card ≤ 6 ∧
            C.PosU.card + C.NegU.card <
              (C.PosU.biUnion (fun U => (U.filter (IsLow F F ∅)).toFinset)).card
        · rcases hsd with ⟨C, hm6, hgt⟩
          exact (q5_small_dense_replacement_step (T_tw := 0) (F_res := F) (R := ∅)
            hF hNoId hBdry (by simp [twinFamily]) (by simp) htw C hm6 hgt ihC ihO).1 hFmin hFgt2
        · push Not at hsd
          have hNoSD : ∀ C : PairComp F F ∅,
              (C.PosU.biUnion (fun U => (U.filter (IsLow F F ∅)).toFinset)).card ≤
                C.PosU.card + C.NegU.card ∨ 7 ≤ C.PosU.card + C.NegU.card := by
            intro C; by_cases hm6 : C.PosU.card + C.NegU.card ≤ 6
            · exact Or.inl (hsd C hm6)
            · exact Or.inr (by omega)
          have hch := q5_charging_no_small_dense (T_tw := 0) (F_res := F) (R := ∅)
            hF hNoId hBdry (by simp [twinFamily]) (by simp) (by simp) htw hNoSD
          dsimp only at hch
          simp only [Finset.sdiff_empty] at hch
          omega
    · -- Proof of `(O)` at `q = 5`
      intro R hFne hNoCl hBdry
      by_cases htw : ∃ W a b, HasTwinWith F W a b ∧ (a ∉ R ∨ b ∉ R)
      · rcases htw with ⟨W, a, b, htwin, hap⟩
        simpa [eta2] using open_twin_merge_step (by decide) hF hFne hNoCl hBdry htwin hap ihO_eta
      · push Not at htw
        obtain ⟨T_tw, F_res, hDecomp, hTvalid, hResNoTw⟩ := exists_max_twin_decomp (by decide) F hF
        have hTcard : ∀ t ∈ T_tw, t.1.card = 4 := fun t ht => (hTvalid t ht).1
        have hTap : ∀ t ∈ T_tw, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2 := by
          intro t ht
          have hpair : twinPairBlocks t.1 t.2.1 t.2.2 ≤ F := by
            rw [hDecomp]; refine le_trans ?_ (Multiset.le_add_right _ _)
            rw [← Multiset.cons_erase ht]; simp [twinFamily]
          have htw_t : HasTwinWith F t.1 t.2.1 t.2.2 :=
            ⟨(hTvalid t ht).2, Multiset.mem_of_le hpair (by simp [twinPairBlocks]),
              Multiset.mem_of_le hpair (by simp [twinPairBlocks])⟩
          have hnot := htw t.1 t.2.1 t.2.2 htw_t
          exact ⟨hnot.1, hnot.2, (hTvalid t ht).2⟩
        have hNoId := no_identical_opp_of_noClosedSub hNoCl
        by_cases hsd : ∃ C : PairComp F F_res R,
            C.PosU.card + C.NegU.card ≤ 6 ∧
            C.PosU.card + C.NegU.card <
              (C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)).card
        · rcases hsd with ⟨C, hm6, hgt⟩
          exact (q5_small_dense_replacement_step hF hNoId hBdry hDecomp hTap hResNoTw
            C hm6 hgt ihC ihO).2 hFne hNoCl
        · push Not at hsd
          have hNoSD : ∀ C : PairComp F F_res R,
              (C.PosU.biUnion (fun U => (U.filter (IsLow F F_res R)).toFinset)).card ≤
                C.PosU.card + C.NegU.card ∨ 7 ≤ C.PosU.card + C.NegU.card := by
            intro C; by_cases hm6 : C.PosU.card + C.NegU.card ≤ 6
            · exact Or.inl (hsd C hm6)
            · exact Or.inr (by omega)
          have hch := q5_charging_no_small_dense hF hNoId hBdry hDecomp hTcard hTap hResNoTw hNoSD
          dsimp only at hch
          -- Show `1 ≤ h + g` (otherwise `boundary F u v = 0` for all `u, v ∈ R`, forcing `IsClosed F`!)
          have hhg_pos : 1 ≤ (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum +
              (T_tw.map (fun t => (t.1.filter (· ∈ R)).card)).sum := by
            by_contra h0
            have hh0 : (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum = 0 := by omega
            have hg0 : (T_tw.map (fun t => (t.1.filter (· ∈ R)).card)).sum = 0 := by omega
            apply hNoCl F le_rfl hFne
            intro u v
            by_cases huv : u ∈ R ∧ v ∈ R
            · rw [hDecomp, boundary_add]
              have hT0 : boundary (twinFamily T_tw) u v = 0 := by
                have hgen : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ),
                    (∀ t ∈ M, (t.1.filter (· ∈ R)).card = 0) → boundary (twinFamily M) u v = 0 := by
                  intro M hM; induction M using Multiset.induction_on with
                  | empty => simp [twinFamily, boundary_zero]
                  | cons t M ih =>
                    have ht0 := hM t (Multiset.mem_cons_self _ _)
                    have htf : twinFamily (t ::ₘ M) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily M := by simp [twinFamily]
                    rw [htf, boundary_add, ih (fun z hz => hM z (Multiset.mem_cons_of_mem hz)), add_zero, boundary_twinPairBlocks]
                    have hcu : t.1.count u = 0 := Multiset.count_eq_zero.mpr fun hum => by
                      have hpos : 0 < (t.1.filter (· ∈ R)).card :=
                        Multiset.card_pos_iff_exists_mem.mpr ⟨u, Multiset.mem_filter.mpr ⟨hum, huv.1⟩⟩
                      omega
                    have hcv : t.1.count v = 0 := Multiset.count_eq_zero.mpr fun hvm => by
                      have hpos : 0 < (t.1.filter (· ∈ R)).card :=
                        Multiset.card_pos_iff_exists_mem.mpr ⟨v, Multiset.mem_filter.mpr ⟨hvm, huv.2⟩⟩
                      omega
                    simp [hcu, hcv]
                exact hgen T_tw fun t ht => by
                  have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun z : Multiset ℕ × ℕ × ℕ => (z.1.filter (· ∈ R)).card) ht)
                  omega
              have hR0 : boundary F_res u v = 0 := by
                unfold boundary; refine multiset_map_sum_eq_zero fun sb hsb => ?_
                have hsb0 : (sb.2.filter (· ∈ R)).card = 0 := by
                  have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun z : SignedBlock => (z.2.filter (· ∈ R)).card) hsb)
                  omega
                have hcu : sb.2.count u = 0 := Multiset.count_eq_zero.mpr fun hum => by
                  have hpos : 0 < (sb.2.filter (· ∈ R)).card :=
                    Multiset.card_pos_iff_exists_mem.mpr ⟨u, Multiset.mem_filter.mpr ⟨hum, huv.1⟩⟩
                  omega
                simp [ordPairCount, hcu]
              rw [hT0, hR0, add_zero]
            · exact hBdry u v (not_and_or.mp huv)
          omega

/-- Headline Multiset Closed-Trade Bound at `q = 5`:
every minimal closed uniform `5`-multiset family `F` with `|F| > 2` satisfies
`|V(F)| ≤ |F| + 2` (equivalently `w(F) = 2 |F| ≥ 2 |V(F)| - 4`). -/
theorem multiset_closed_bound_q5 {F : SignedFamily}
    (hF : IsUniform 5 F) (hmin : IsMinimalClosed F) (hgt : 2 < F.card) :
    (usedVerts F).card ≤ F.card + 2 := by
  have h := (multiset_simultaneous_q5 F.card F le_rfl hF).1 hmin hgt
  omega

/-- Headline Multiset Open-Trade Bound at `q = 5`. -/
theorem multiset_open_bound_q5 {F : SignedFamily} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hne : F ≠ 0) (hNoCl : HasNoClosedSub F) (hBdry : BdrySupp F R) :
    (usedVerts F \ R).card + 1 ≤ F.card := by
  have h := (multiset_simultaneous_q5 F.card F le_rfl hF).2 R hne hNoCl hBdry
  omega

/-- Sharp Closed `K_5`-Trade Bound:
every edge-connected simple closed `K_5`-trade `(T₁, T₂)` on edge set `E` satisfies
`5 |V(E)| ≤ |E| + 10` (i.e., `e(G) ≥ 5(|V(G)| - 2)`, attained with equality by the `4 × 4` Grid Trade). -/
theorem closed_k5_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 5 E T₁) (hT₂ : IsKqDecomp 5 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    5 * (vertsOf E).card ≤ E.card + 10 := by
  classical
  let S := vertsOf E
  let eFin : {v : V // v ∈ S} ≃ Fin S.card := S.equivFin
  let embSub : {v : V // v ∈ S} → ℕ := fun x => (eFin x).1
  have hinjSub : Function.Injective embSub := fun x y h => eFin.injective (Fin.ext h)
  let toSub (A : Finset V) : Finset {v : V // v ∈ S} := A.subtype (· ∈ S)
  have htoSub_mem : ∀ (A : Finset V) (x : {v : V // v ∈ S}), x ∈ toSub A ↔ x.1 ∈ A :=
    fun A x => Finset.mem_subtype
  have htoSub_card : ∀ (A : Finset V), A ⊆ S → (toSub A).card = A.card := by
    intro A hA
    rw [Finset.card_subtype]
    have hfilt : A.filter (· ∈ S) = A := Finset.filter_true_of_mem fun x hx => hA hx
    rw [hfilt]
  have htoSub_injOn : ∀ (A B : Finset V), A ⊆ S → B ⊆ S → toSub A = toSub B → A = B := by
    intro A B hA hB heq
    ext v
    by_cases hvS : v ∈ S
    · have := congrArg (fun X => (⟨v, hvS⟩ : {x : V // x ∈ S}) ∈ X) heq
      simpa [toSub] using this
    · constructor
      · intro h; exact absurd (hA h) hvS
      · intro h; exact absurd (hB h) hvS
  have hE_sub : ∀ e ∈ E, e ⊆ S := fun e he x hx => mem_vertsOf_iff.mpr ⟨e, he, hx⟩
  have hT1_sub : ∀ Q ∈ T₁, Q ⊆ S := fun Q hQ x hx => mem_vertsOf_of_mem_clique hT₁ (by decide) hQ hx
  have hT2_sub : ∀ Q ∈ T₂, Q ⊆ S := fun Q hQ x hx => mem_vertsOf_of_mem_clique hT₂ (by decide) hQ hx
  let E' : Finset (Finset {v : V // v ∈ S}) := E.image toSub
  let T₁' : Finset (Finset {v : V // v ∈ S}) := T₁.image toSub
  let T₂' : Finset (Finset {v : V // v ∈ S}) := T₂.image toSub
  have hce_toSub : ∀ Q : Finset V, Q ⊆ S → cliqueEdges (toSub Q) = (cliqueEdges Q).image toSub := by
    intro Q hQ
    ext f
    simp only [mem_cliqueEdges_iff, Finset.mem_image]
    constructor
    · rintro ⟨hfsub, hfcard⟩
      refine ⟨f.image Subtype.val, ⟨?_, ?_⟩, ?_⟩
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hxf, rfl⟩
        exact (htoSub_mem Q x).mp (hfsub hxf)
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hfcard]
      · ext x
        simp only [htoSub_mem, Finset.mem_image]
        exact ⟨fun ⟨y, hyf, hyx⟩ => (Subtype.ext hyx) ▸ hyf, fun hxf => ⟨x, hxf, rfl⟩⟩
    · rintro ⟨e, ⟨hesub, hecard⟩, rfl⟩
      refine ⟨fun x hx => (htoSub_mem Q x).mpr (hesub ((htoSub_mem e x).mp hx)),
        htoSub_card e (hesub.trans hQ) ▸ hecard⟩
  have hDecomp' : ∀ (B : Finset (Finset V)), IsKqDecomp 5 E B → (∀ Q ∈ B, Q ⊆ S) →
      IsKqDecomp 5 E' (B.image toSub) := by
    intro B hB hBsub
    refine ⟨?_, ?_, ?_⟩
    · intro Q' hQ'
      rcases Finset.mem_image.mp hQ' with ⟨Q, hQB, rfl⟩
      rw [htoSub_card Q (hBsub Q hQB), hB.1 Q hQB]
    · ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, E']
      constructor
      · rintro ⟨_, ⟨Q, hQB, rfl⟩, hf⟩
        rw [hce_toSub Q (hBsub Q hQB), Finset.mem_image] at hf
        rcases hf with ⟨e, heQ, rfl⟩
        exact ⟨e, hB.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQB, heQ⟩, rfl⟩
      · rintro ⟨e, heE, rfl⟩
        rw [← hB.2.1, Finset.mem_biUnion] at heE
        rcases heE with ⟨Q, hQB, heQ⟩
        exact ⟨toSub Q, ⟨Q, hQB, rfl⟩, hce_toSub Q (hBsub Q hQB) ▸ Finset.mem_image_of_mem _ heQ⟩
    · intro Q₁' h₁ Q₂' h₂ hne'
      rcases Finset.mem_image.mp h₁ with ⟨Q₁, hQ₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨Q₂, hQ₂, rfl⟩
      have hneQ : Q₁ ≠ Q₂ := fun h => hne' (h ▸ rfl)
      rw [hce_toSub Q₁ (hBsub Q₁ hQ₁), hce_toSub Q₂ (hBsub Q₂ hQ₂), Finset.disjoint_left]
      intro f hf1 hf2
      rcases Finset.mem_image.mp hf1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hf2 with ⟨e₂, he₂, heq⟩
      have he12 : e₁ = e₂ := htoSub_injOn e₁ e₂ ((mem_cliqueEdges_iff.mp he₁).1.trans (hBsub Q₁ hQ₁))
        ((mem_cliqueEdges_iff.mp he₂).1.trans (hBsub Q₂ hQ₂)) heq.symm
      exact Finset.disjoint_left.mp (hB.2.2 Q₁ hQ₁ Q₂ hQ₂ hneQ) he₁ (he12 ▸ he₂)
  have hT₁' : IsKqDecomp 5 E' T₁' := hDecomp' T₁ hT₁ hT1_sub
  have hT₂' : IsKqDecomp 5 E' T₂' := hDecomp' T₂ hT₂ hT2_sub
  have hdisj' : Disjoint T₁' T₂' := by
    rw [Finset.disjoint_left]
    intro Q' h1 h2
    rcases Finset.mem_image.mp h1 with ⟨Q₁, hQ₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨Q₂, hQ₂, heq⟩
    have h12 : Q₁ = Q₂ := htoSub_injOn Q₁ Q₂ (hT1_sub Q₁ hQ₁) (hT2_sub Q₂ hQ₂) heq.symm
    exact Finset.disjoint_left.mp hdisjT hQ₁ (h12 ▸ hQ₂)
  have hne' : T₁'.Nonempty := hne.image toSub
  have hconn' : IsEdgeConnected T₁' T₂' := by
    intro Q₁' h₁ Q₂' h₂
    have hmem : ∀ Q' ∈ T₁' ∪ T₂', ∃ Q ∈ T₁ ∪ T₂, toSub Q = Q' := by
      intro Q' hQ'
      rcases Finset.mem_union.mp hQ' with h | h
      · rcases Finset.mem_image.mp h with ⟨Q, hQ, rfl⟩; exact ⟨Q, Finset.mem_union_left _ hQ, rfl⟩
      · rcases Finset.mem_image.mp h with ⟨Q, hQ, rfl⟩; exact ⟨Q, Finset.mem_union_right _ hQ, rfl⟩
    rcases hmem Q₁' h₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases hmem Q₂' h₂ with ⟨Q₂, hQ₂, rfl⟩
    have hpath := hconn Q₁ hQ₁ Q₂ hQ₂
    clear hQ₂ h₂
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail B C _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hstep with ⟨ha, hb, hnd⟩
      have ha' : toSub B ∈ T₁' ∪ T₂' := by
        rcases Finset.mem_union.mp ha with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      have hb' : toSub C ∈ T₁' ∪ T₂' := by
        rcases Finset.mem_union.mp hb with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      have hsub_of : ∀ Q ∈ T₁ ∪ T₂, Q ⊆ S := fun Q hQ =>
        (Finset.mem_union.mp hQ).elim (hT1_sub Q) (hT2_sub Q)
      refine ⟨ha', hb', ?_⟩
      rw [hce_toSub B (hsub_of B ha), hce_toSub C (hsub_of C hb)]
      rw [Finset.not_disjoint_iff] at hnd ⊢
      rcases hnd with ⟨e, he1, he2⟩
      exact ⟨toSub e, Finset.mem_image_of_mem _ he1, Finset.mem_image_of_mem _ he2⟩
  obtain ⟨hUnif, hMin, hFcard, hgt2, hVcard⟩ :=
    simpleTrade_to_minimalClosed (by decide) hT₁' hT₂' hdisj' hne' hconn' hinjSub
  have hbound := multiset_closed_bound_q5 hUnif hMin hgt2
  have hE'_card : E'.card = E.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => htoSub_injOn e₁ e₂ (hE_sub e₁ he₁) (hE_sub e₂ he₂) heq
  have hV'_card : (vertsOf E').card = S.card := by
    have hV'_eq : vertsOf E' = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true, mem_vertsOf_iff]
      rcases mem_vertsOf_iff.mp x.2 with ⟨e, heE, hxe⟩
      exact ⟨toSub e, Finset.mem_image_of_mem _ heE, (htoSub_mem e x).mpr hxe⟩
    rw [hV'_eq, Finset.card_univ, Fintype.card_coe]
  have hE'_T1' : E'.card = T₁'.card * 10 := by
    have h52 : Nat.choose 5 2 = 10 := by decide
    rw [← h52]
    exact card_edges_of_decomp hT₁'
  show 5 * S.card ≤ E.card + 10
  omega

/-- End-to-End Resolution of DKP Conjecture 11.3 Lower Bound `d_abs(K_5) ≥ 5` (with strict non-attainment):
for every nonempty connected `4`-regular `K_5`-free graph `L` on vertex set `V_L` and every
`K_5`-absorber `(E_A, B₁, B₂)` for `(E_L, V_L)`, there exists an active subgraph `E_H ⊆ E_A` with
nonempty `U = vertsOf E_H \ V_L` satisfying `20 |U| + 6 |V_L| ≤ 4 |E_H| + 20`. -/
theorem k5_absorber_sharp_barrier {V : Type*} [DecidableEq V]
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 5 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 5 E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = 4)
    (hLconn : IsGraphConnectedOn E_L V_L) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      20 * (vertsOf E_H \ V_L).card + 6 * V_L.card ≤ 4 * E_H.card + 20 := by
  have hbound : ∀ (D₁ D₂ E_G : Finset (Finset (Fin 2 × V))),
      IsClosedKqTrade 5 D₁ D₂ → IsKqDecomp 5 E_G D₁ → IsEdgeConnected D₁ D₂ →
      5 * (vertsOf E_G).card ≤ E_G.card + 10 := by
    intro D₁ D₂ E_G hTr hD₁ hconn
    rcases hTr with ⟨hne, hdisj, E', hD1', hD2'⟩
    have hEeq : E' = E_G := hD1'.2.1.symm.trans hD₁.2.1
    subst hEeq
    exact closed_k5_trade_sharp_bound hD₁ hD2' hdisj hne hconn
  simpa using doubling_reduction (q := 5) (C_q := 10) (by decide) hbound hAbs hLne hLfree hLreg hLconn

/-- Clean general-type `|V_L| ≥ 10` strict barrier for `q = 5`:
for ANY connected `4`-regular `K_5`-free leave `(E_L, V_L)` with `|V_L| ≥ 10` (such as `L(5, m)` for any `m ≥ 1`),
every `K_5`-absorber `(E_A, B₁, B₂)` contains an active subgraph `E_H ⊆ E_A` with nonempty
`U = vertsOf E_H \ V_L` satisfying `5 |U| + 10 ≤ |E_H|`, hence `|E_H| / |U| ≥ 5 + 10 / |U| > 5`. -/
theorem k5_absorber_strict_gt_five {V : Type*} [DecidableEq V]
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 5 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 5 E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = 4)
    (hLconn : IsGraphConnectedOn E_L V_L)
    (hVL10 : 10 ≤ V_L.card) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      5 * (vertsOf E_H \ V_L).card + 10 ≤ E_H.card ∧
      (5 : ℝ) + (10 : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤
        (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) := by
  obtain ⟨E_H, hsub, hUne, hineq⟩ := k5_absorber_sharp_barrier hAbs hLne hLfree hLreg hLconn
  have hnat : 5 * (vertsOf E_H \ V_L).card + 10 ≤ E_H.card := by omega
  have hu_pos : (0 : ℝ) < ((vertsOf E_H \ V_L).card : ℝ) := by
    exact_mod_cast hUne.card_pos
  have hrewrite : (5 : ℝ) + (10 : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) =
      (5 * ((vertsOf E_H \ V_L).card : ℝ) + 10) / ((vertsOf E_H \ V_L).card : ℝ) := by
    field_simp
  refine ⟨E_H, hsub, hUne, hnat, ?_⟩
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (le_of_lt hu_pos)

end DKPAbsorberBarrier.MultisetTrade

end
