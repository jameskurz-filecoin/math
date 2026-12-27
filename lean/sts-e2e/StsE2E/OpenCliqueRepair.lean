module

public import StsE2E.ColoredSwitchCombinatorics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Deterministic Open-Clique Reserve Repair Lemma (`StsE2E.OpenCliqueRepair`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Complete constructive Lean 4.37.0 formalization of Paper 18 v3 Section 7 (`lem:open-repair`):
- Elementary two-anchor link switch `elemSwitch` on a partial STS (wrapping `swapComponent` at
  `q = 0`) together with its exact 4-edge leave toggle, exact involution `elemSwitch_involutive`
  uniquely inverted by `(a, b, p)`, and single-triangle insertion `insertTri`.
- Pairing lemmas `majority_pairing_contains_internal_pair` and `asymmetric_pairing_escapes_bad`.
- Phase 1 (`phase1Repair`): eliminates all ordinary–ordinary leave edges while keeping unretired
  helpers in `T_cln` clean (`≤ 3m` switches, `≤ 2m` insertions, total positive deficit `≤ 14m`,
  remaining cross edges `≤ 2m`).
- Phase 2 (`phase2Repair`): balances deficits to `δ_x ≤ 10 s_rep` and eliminates all cross edges
  in pairs (`≤ m` pair switches, `≤ 2m` insertions, `≤ 22m` deficit transfers, total ops `≤ 30m`,
  total reserve deficit `≤ 22m`).
- Step 3 (`lemma_7_1_open_repair`): applies `DenseTriangleDecompProp` inside `R_res` to complete
  `P` into `P* ∈ STS(n)`, together with injective backward decoding `undoRepair` and the explicit
  fibre-cardinality upper bound `repair_fibre_card_le` (`≤ 2^(H^2/6) * (30m + 1) * n^(90m)`).
-/

@[expose] public section

namespace StsE2E

open Finset

/-! ### Part 1: Pairing Lemmas & Elementary Partial-STS Operations -/

/-- Majority subset of a fixed-point-free involution contains a mated pair. -/
theorem majority_pairing_contains_internal_pair {V : Type*} [DecidableEq V]
    (E P : Finset V) (mate : V → V)
    (hSub : P ⊆ E)
    (hMap : ∀ x ∈ E, mate x ∈ E)
    (hInvol : ∀ x ∈ E, mate (mate x) = x)
    (hNoFix : ∀ x ∈ E, mate x ≠ x)
    (hMaj : E.card < 2 * P.card) :
    ∃ p ∈ P, mate p ∈ P ∧ mate p ≠ p := by
  by_contra hnone
  push Not at hnone
  have himg_sub : P.image mate ⊆ E \ P := by
    intro y hy
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hy
    have hxE : x ∈ E := hSub hxP
    refine Finset.mem_sdiff.mpr ⟨hMap x hxE, fun hmem => hNoFix x hxE (hnone x hxP hmem)⟩
  have hinj : Set.InjOn mate (P : Set V) := by
    intro x hx y hy hxy
    have hxE := hSub hx; have hyE := hSub hy
    rw [← hInvol x hxE, ← hInvol y hyE, hxy]
  have hcard_img : (P.image mate).card = P.card := Finset.card_image_of_injOn hinj
  have hle : P.card ≤ (E \ P).card := by rw [← hcard_img]; exact Finset.card_le_card himg_sub
  have hsdiff : (E \ P).card + P.card = E.card := Finset.card_sdiff_add_card_eq_card hSub
  omega

/-- Asymmetric pairing escapes a smaller bad set `B`. -/
theorem asymmetric_pairing_escapes_bad {V : Type*} [DecidableEq V]
    (E P B : Finset V) (mate : V → V)
    (hPsub : P ⊆ E)
    (hMap : ∀ x ∈ E, mate x ∈ E)
    (hInvol : ∀ x ∈ E, mate (mate x) = x)
    (hCard : B.card < P.card) :
    ∃ p ∈ P, mate p ∈ E \ B := by
  by_contra hnone
  push Not at hnone
  have himg_sub : P.image mate ⊆ B := by
    intro y hy
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hy
    have hnot := hnone x hxP
    have hmemE := hMap x (hPsub hxP)
    by_contra hnotB
    exact hnot (Finset.mem_sdiff.mpr ⟨hmemE, hnotB⟩)
  have hinj : Set.InjOn mate (P : Set V) := by
    intro x hx y hy hxy
    rw [← hInvol x (hPsub hx), ← hInvol y (hPsub hy), hxy]
  have hle : P.card ≤ B.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  omega

/-- In any partial STS on odd `n`, every vertex has even leave degree. -/
lemma leaveGraph_degree_even_of_odd {n : ℕ} (hodd : Odd n)
    {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P) (v : Fin n) :
    Even ((leaveGraph n P).degree v) := by
  classical
  -- Count pairs `{v, w}` (`w ≠ v`): either in `leaveGraph` or in a unique block `B ∈ P` containing `v`.
  let U : Finset (Fin n) := (leaveGraph n P).neighborFinset v
  let Bv : Finset (Finset (Fin n)) := P.filter (fun B => v ∈ B)
  let C : Finset (Fin n) := Bv.biUnion (fun B => B.erase v)
  have hdisj : Disjoint U C := by
    rw [Finset.disjoint_left]
    intro w hwU hwC
    have hadj : (leaveGraph n P).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwU
    obtain ⟨B, hBv, hwB⟩ := Finset.mem_biUnion.mp hwC
    rcases Finset.mem_filter.mp hBv with ⟨hBP, hvB⟩
    exact hadj.2 B hBP ⟨hvB, (Finset.mem_erase.mp hwB).2⟩
  have hunion : U ∪ C = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, U, C, Bv,
      SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro (hadj | ⟨B, ⟨_, _⟩, hne, _⟩)
      · exact hadj.1.symm
      · exact hne
    · intro hwv
      by_cases hex : ∃ B ∈ P, v ∈ B ∧ w ∈ B
      · obtain ⟨B, hBP, hvB, hwB⟩ := hex
        exact Or.inr ⟨B, ⟨hBP, hvB⟩, hwv, hwB⟩
      · push Not at hex
        exact Or.inl ⟨hwv.symm, fun B hBP ⟨hvB, hwB⟩ => hex B hBP hvB hwB⟩
  have hC_card : C.card = 2 * Bv.card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ B ∈ Bv, (B.erase v).card = 2 := fun B hB => by
        rcases Finset.mem_filter.mp hB with ⟨hBP, hvB⟩
        rw [Finset.card_erase_of_mem hvB, hP.1 B hBP]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro B₁ h1 B₂ h2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_filter.mp h1 with ⟨hB1P, hv1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hB2P, hv2⟩
      rcases Finset.mem_erase.mp hw1 with ⟨hwv, hw1'⟩
      rcases Finset.mem_erase.mp hw2 with ⟨_, hw2'⟩
      exact hne (isPartialSTS_unique_block hP hwv.symm hB1P hv1 hw1' hB2P hv2 hw2')
  have htot : U.card + C.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rcases hodd with ⟨k, rfl⟩
  have hU_eq : U.card = 2 * (k - Bv.card) := by omega
  change Even U.card
  rw [hU_eq]
  exact ⟨k - Bv.card, by ring⟩

/-- Inserting a leave-triangle `{a, b, c}` into a partial STS produces a partial STS and toggles
    precisely the three edges `{a, b}`, `{a, c}`, `{b, c}` off `leaveGraph`. -/
lemma insertTri_isPartialSTS {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    {a b c : Fin n} (hab : (leaveGraph n P).Adj a b) (hac : (leaveGraph n P).Adj a c)
    (hbc : (leaveGraph n P).Adj b c) :
    let T : Finset (Fin n) := {a, b, c}
    T ∉ P ∧
    IsPartialSTS n (insert T P) ∧
    (∀ u v : Fin n, (leaveGraph n (insert T P)).Adj u v ↔
      (leaveGraph n P).Adj u v ∧ ¬(u ∈ T ∧ v ∈ T)) := by
  classical
  intro T
  have hne_ab : a ≠ b := hab.1
  have hne_ac : a ≠ c := hac.1
  have hne_bc : b ≠ c := hbc.1
  have hT_card : T.card = 3 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
  have hT_notMem : T ∉ P := fun hmem => hab.2 T hmem ⟨by simp [T], by simp [T]⟩
  have hT_sts : IsPartialSTS n (insert T P) := by
    refine ⟨?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBP
      · exact hT_card
      · exact hP.1 B hBP
    · intro u v huv
      unfold pairBlockCount
      by_cases huvT : u ∈ T ∧ v ∈ T
      · have hnoP : (P.filter (fun B => u ∈ B ∧ v ∈ B)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBP, huB, hvB⟩
          rcases huvT with ⟨huT, hvT⟩
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT hvT
          rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
          · exact huv rfl
          · exact hab.2 B hBP ⟨huB, hvB⟩
          · exact hac.2 B hBP ⟨huB, hvB⟩
          · exact hab.2 B hBP ⟨hvB, huB⟩
          · exact huv rfl
          · exact hbc.2 B hBP ⟨huB, hvB⟩
          · exact hac.2 B hBP ⟨hvB, huB⟩
          · exact hbc.2 B hBP ⟨hvB, huB⟩
          · exact huv rfl
        rw [Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true huvT), hnoP, Finset.card_insert_of_notMem (Finset.notMem_empty T), Finset.card_empty]
      · rw [Finset.filter_insert, ite_eq_right_of_eq_false _ _ (eq_false huvT)]
        exact hP.2 u v huv
  refine ⟨hT_notMem, hT_sts, fun u v => ?_⟩
  simp only [leaveGraph, Finset.mem_insert, forall_eq_or_imp]
  tauto

/-- Wrapper for an elementary two-anchor link switch on a partial STS `P` at anchors `(a, b)`
    along the alternating path starting at endpoint `p`. -/
noncomputable def elemSwitch {n : ℕ} (P : Finset (Finset (Fin n))) (a b p : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact if hP : IsPartialSTS n P then
    if hab : a ≠ b then
      let ω := (packingLevelEquivColoredZero n P.card) ⟨P, hP, rfl⟩
      if hp : p ∈ activeEndpoints ω a b then
        let γ := PartialInv.pathVerts (hatLink ω a b) (hatLink ω b a) (Sum.inl p)
        have hdeg : PartialInv.pairDeg (hatLink ω a b) (hatLink ω b a) (Sum.inl p) = 1 :=
          (pairDeg_eq_one_iff_active ω hab (Sum.inl p)).mpr ⟨p, hp, rfl⟩
        (swapComponent ω hab γ (pathVerts_isSwitchClosed ω hdeg)).P.1
      else P
    else P
  else P

/-- The active endpoint set `E_{a,b} = (U(a) △ U(b)) \ {a, b}` of a partial STS `P`. -/
def symDiffEnds {n : ℕ} (P : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w : Fin n =>
    w ≠ a ∧ w ≠ b ∧ ((leaveGraph n P).Adj a w ↔ ¬(leaveGraph n P).Adj b w))

/-- Characterization of `activeEndpoints` for `q = 0` in terms of `symDiffEnds`. -/
lemma activeEndpoints_eq_symDiffEnds {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    (a b : Fin n) :
    activeEndpoints ((packingLevelEquivColoredZero n P.card) ⟨P, hP, rfl⟩) a b = symDiffEnds P a b := by
  classical
  ext w
  simp only [activeEndpoints, symDiffEnds, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ∀ u v, leaveAdjMat ((packingLevelEquivColoredZero n P.card) ⟨P, hP, rfl⟩) u v =
      if (leaveGraph n P).Adj u v then (1 : ℝ) else 0 := fun u v => by
    simp only [leaveAdjMat, graphAdjMat, coloredLeaveGraph, packingLevelEquivColoredZero]
    by_cases hadj : (leaveGraph n P).Adj u v <;> simp [hadj]
  rw [h1 a w, h1 b w]
  constructor
  · rintro ⟨hwa, hwb, hne⟩
    refine ⟨hwa, hwb, ?_⟩
    by_cases ha : (leaveGraph n P).Adj a w <;> by_cases hb : (leaveGraph n P).Adj b w <;> simp_all
  · rintro ⟨hwa, hwb, hiff⟩
    refine ⟨hwa, hwb, ?_⟩
    by_cases ha : (leaveGraph n P).Adj a w <;> by_cases hb : (leaveGraph n P).Adj b w <;> simp_all

/-- Alternating-path mate map on `symDiffEnds P a b` for `a ≠ b`. -/
noncomputable def switchMate {n : ℕ} (P : Finset (Finset (Fin n))) (a b : Fin n) (w : Fin n) : Fin n := by
  classical
  exact if h : IsPartialSTS n P ∧ a ≠ b ∧ w ∈ symDiffEnds P a b then
    let ω := (packingLevelEquivColoredZero n P.card) ⟨P, h.1, rfl⟩
    match PartialInv.otherEnd (hatLink ω a b) (hatLink ω b a) (Sum.inl w) with
    | Sum.inl q => q
    | Sum.inr t => Fin.elim0 t
  else w

/-- `switchMate` is a fixed-point-free involution on `symDiffEnds P a b`. -/
lemma switchMate_spec {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    {a b : Fin n} (hab : a ≠ b) :
    (∀ w ∈ symDiffEnds P a b, switchMate P a b w ∈ symDiffEnds P a b) ∧
    (∀ w ∈ symDiffEnds P a b, switchMate P a b (switchMate P a b w) = w) ∧
    (∀ w ∈ symDiffEnds P a b, switchMate P a b w ≠ w) := by
  classical
  set ω := (packingLevelEquivColoredZero n P.card) ⟨P, hP, rfl⟩
  have hact := activeEndpoints_eq_symDiffEnds hP a b
  have hother : ∀ w ∈ symDiffEnds P a b,
      ∃ q ∈ symDiffEnds P a b,
        PartialInv.otherEnd (hatLink ω a b) (hatLink ω b a) (Sum.inl w) = Sum.inl q ∧
        q ≠ w ∧
        switchMate P a b w = q := by
    intro w hw
    have hw_act : w ∈ activeEndpoints ω a b := by rwa [hact]
    have hdeg := (pairDeg_eq_one_iff_active ω hab (Sum.inl w)).mpr ⟨w, hw_act, rfl⟩
    have hdeg' := PartialInv.pairDeg_otherEnd _ _ _ hdeg
    obtain ⟨q, hq_act, hq_eq⟩ := (pairDeg_eq_one_iff_active ω hab _).mp hdeg'
    have hq_mem : q ∈ symDiffEnds P a b := by rwa [← hact]
    have hne : q ≠ w := by
      intro heq
      have := PartialInv.otherEnd_ne_self _ _ _ hdeg
      rw [hq_eq, heq] at this; exact this rfl
    have hmate : switchMate P a b w = q := by
      unfold switchMate
      rw [dite_eq_left_of_eq_true (eq_true (⟨hP, hab, hw⟩ : IsPartialSTS n P ∧ a ≠ b ∧ w ∈ symDiffEnds P a b))]
      dsimp only
      change (match PartialInv.otherEnd (hatLink ω a b) (hatLink ω b a) (Sum.inl w) with
        | Sum.inl q => q | Sum.inr t => Fin.elim0 t) = q
      rw [hq_eq]
    exact ⟨q, hq_mem, hq_eq, hne, hmate⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨q, hq, _, _, hm⟩ := hother w hw; rwa [hm]
  · obtain ⟨q, hq, hq_eq, _, hm⟩ := hother w hw
    rw [hm]
    have hw_act : w ∈ activeEndpoints ω a b := by rwa [hact]
    have hdeg := (pairDeg_eq_one_iff_active ω hab (Sum.inl w)).mpr ⟨w, hw_act, rfl⟩
    have hinv := PartialInv.otherEnd_involutive (hatLink ω a b) (hatLink ω b a) (Sum.inl w) hdeg
    rw [hq_eq] at hinv
    obtain ⟨w', _, hw'_eq, _, hmq⟩ := hother q hq
    rw [hmq]
    exact Sum.inl.inj (hw'_eq.symm.trans hinv)
  · obtain ⟨q, _, _, hne, hm⟩ := hother w hw; rwa [hm]

/-- Complete specification of `elemSwitch`: preserves `IsPartialSTS` and `card`, toggles ONLY the
    four edges `{a, p}`, `{b, p}`, `{a, q}`, `{b, q}` (where `q = switchMate P a b p`), and is
    uniquely inverted by `elemSwitch P' a b p = P`! -/
theorem elemSwitch_spec {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    {a b p : Fin n} (hab : a ≠ b) (hp : p ∈ symDiffEnds P a b) :
    let P' := elemSwitch P a b p
    let q := switchMate P a b p
    IsPartialSTS n P' ∧
    P'.card = P.card ∧
    q ∈ symDiffEnds P a b ∧
    q ≠ p ∧
    p ∈ symDiffEnds P' a b ∧
    elemSwitch P' a b p = P ∧
    (∀ u v : Fin n, (leaveGraph n P').Adj u v ↔
      if (u = a ∧ (v = p ∨ v = q)) ∨ (v = a ∧ (u = p ∨ u = q)) ∨
         (u = b ∧ (v = p ∨ v = q)) ∨ (v = b ∧ (u = p ∨ u = q))
      then ¬(leaveGraph n P).Adj u v
      else (leaveGraph n P).Adj u v) := by
  classical
  intro P' q
  set ω := (packingLevelEquivColoredZero n P.card) ⟨P, hP, rfl⟩
  have hact := activeEndpoints_eq_symDiffEnds hP a b
  have hp_act : p ∈ activeEndpoints ω a b := by rwa [hact]
  have hdeg : PartialInv.pairDeg (hatLink ω a b) (hatLink ω b a) (Sum.inl p) = 1 :=
    (pairDeg_eq_one_iff_active ω hab (Sum.inl p)).mpr ⟨p, hp_act, rfl⟩
  set γ := PartialInv.pathVerts (hatLink ω a b) (hatLink ω b a) (Sum.inl p)
  have hγ_cl : IsSwitchClosed ω a b γ := pathVerts_isSwitchClosed ω hdeg
  set ω' := swapComponent ω hab γ hγ_cl
  have hP'_eq : P' = ω'.P.1 := by
    dsimp only [P']; unfold elemSwitch
    rw [dite_eq_left_of_eq_true (eq_true hP), dite_eq_left_of_eq_true (eq_true hab)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hp_act)]
  have hP'_sts : IsPartialSTS n P' := hP'_eq ▸ ω'.P.2.1
  have hP'_card : P'.card = P.card := hP'_eq ▸ ω'.P.2.2
  obtain ⟨hq_mem, _, hq_ne⟩ := switchMate_spec hP hab
  have hq_in : q ∈ symDiffEnds P a b := hq_mem p hp
  have hq_nep : q ≠ p := hq_ne p hp
  have hother_q : PartialInv.otherEnd (hatLink ω a b) (hatLink ω b a) (Sum.inl p) = Sum.inl q := by
    have hm : q = switchMate P a b p := rfl
    unfold switchMate at hm
    rw [dite_eq_left_of_eq_true (eq_true (⟨hP, hab, hp⟩ : IsPartialSTS n P ∧ a ≠ b ∧ p ∈ symDiffEnds P a b))] at hm
    dsimp only at hm
    cases h : PartialInv.otherEnd (hatLink ω a b) (hatLink ω b a) (Sum.inl p) with
    | inl r => rw [h] at hm; exact congrArg Sum.inl hm.symm
    | inr t => exact Fin.elim0 t
  -- Exact active endpoints of `γ`: precisely `{p, q}`!
  have hγ_ends : ∀ w : Fin n, w ≠ a → w ≠ b →
      ((Sum.inl w ∈ γ ∧ ((leaveGraph n P).Adj a w ↔ ¬(leaveGraph n P).Adj b w)) ↔
      (w = p ∨ w = q)) := by
    intro w hwa hwb
    constructor
    · rintro ⟨hwγ, hiff⟩
      have hw_mem : w ∈ symDiffEnds P a b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hwb, hiff⟩
      have hw_act : w ∈ activeEndpoints ω a b := by rwa [hact]
      have hw_deg := (pairDeg_eq_one_iff_active ω hab (Sum.inl w)).mpr ⟨w, hw_act, rfl⟩
      rcases PartialInv.pathVerts_eq_of_mem_deg_one _ _ hdeg hw_deg hwγ with h1 | h2
      · exact Or.inl (Sum.inl.inj h1)
      · rw [hother_q] at h2; exact Or.inr (Sum.inl.inj h2)
    · rintro (rfl | rfl)
      · exact ⟨PartialInv.self_mem_pathVerts _ _ _, (Finset.mem_filter.mp hp).2.2.2⟩
      · exact ⟨hother_q ▸ PartialInv.otherEnd_mem_pathVerts _ _ _, (Finset.mem_filter.mp hq_in).2.2.2⟩
  have hleave_eq : ∀ (x : ColoredPacking n P.card 0) (u v : Fin n),
      (coloredLeaveGraph x).Adj u v ↔ (leaveGraph n x.P.1).Adj u v := fun x u v => by
    simp only [coloredLeaveGraph]
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, fun t => Fin.elim0 t⟩
  have hadj_iff : ∀ u v : Fin n, (leaveGraph n P').Adj u v ↔
      if (u = a ∧ (v = p ∨ v = q)) ∨ (v = a ∧ (u = p ∨ u = q)) ∨
         (u = b ∧ (v = p ∨ v = q)) ∨ (v = b ∧ (u = p ∨ u = q))
      then ¬(leaveGraph n P).Adj u v
      else (leaveGraph n P).Adj u v := by
    intro u v
    have hsw_adj := swapComponent_leaveAdj_iff ω hab γ hγ_cl u v
    dsimp only at hsw_adj
    rw [hP'_eq, ← hleave_eq ω' u v, hsw_adj]
    simp only [hleave_eq ω]
    have hPa : (leaveGraph n ω.P.1).Adj = (leaveGraph n P).Adj := rfl
    simp only [hPa]
    have hp_ab := (Finset.mem_filter.mp hp).2
    have hq_ab := (Finset.mem_filter.mp hq_in).2
    by_cases hua : u = a
    · subst u
      by_cases hva : v = a
      · subst v; split_ifs <;> simp [hab, hp_ab.1.symm, hq_ab.1.symm] at *
      · by_cases hvb : v = b
        · subst v; split_ifs <;> simp [hab, hab.symm, hp_ab.1.symm, hq_ab.1.symm, hp_ab.2.1.symm, hq_ab.2.1.symm] at *
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨rfl, hva, hvb⟩ : a = a ∧ v ≠ a ∧ v ≠ b))]
          have h2 : ((a = a ∧ (v = p ∨ v = q)) ∨ (v = a ∧ (a = p ∨ a = q)) ∨
              (a = b ∧ (v = p ∨ v = q)) ∨ (v = b ∧ (a = p ∨ a = q))) ↔ (v = p ∨ v = q) := by
            simp [hva, hvb, hab]
          by_cases hv : v = p ∨ v = q
          · have hvγ := (hγ_ends v hva hvb).mpr hv
            rw [ite_eq_left_of_eq_true _ _ (eq_true hvγ.1), ite_eq_left_of_eq_true _ _ (eq_true (h2.mpr hv))]
            exact ⟨fun hb ha => (hvγ.2.mp ha) hb, fun hna => by by_contra hnb; exact hna (hvγ.2.mpr hnb)⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hv (h2.mp h)))]
            by_cases hvγ : Sum.inl v ∈ γ
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hvγ)]
              have hnot : ¬((leaveGraph n P).Adj a v ↔ ¬(leaveGraph n P).Adj b v) :=
                fun hiff => hv ((hγ_ends v hva hvb).mp ⟨hvγ, hiff⟩)
              exact ⟨fun hb => by by_contra hna; exact hnot ⟨fun h => (hna h).elim, fun hnb => (hnb hb).elim⟩,
                     fun ha => by by_contra hnb; exact hnot ⟨fun _ => hnb, fun _ => ha⟩⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hvγ)]
    · by_cases hva : v = a
      · subst v
        by_cases hub : u = b
        · subst u; split_ifs <;> simp [hab, hab.symm, hp_ab.1.symm, hq_ab.1.symm, hp_ab.2.1.symm, hq_ab.2.1.symm] at *
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : u = a ∧ a ≠ a ∧ a ≠ b => hua h.1)),
              ite_eq_left_of_eq_true _ _ (eq_true (⟨rfl, hua, hub⟩ : a = a ∧ u ≠ a ∧ u ≠ b))]
          have h3 : ((u = a ∧ (a = p ∨ a = q)) ∨ (a = a ∧ (u = p ∨ u = q)) ∨
              (u = b ∧ (a = p ∨ a = q)) ∨ (a = b ∧ (u = p ∨ u = q))) ↔ (u = p ∨ u = q) := by
            simp [hua, hub, hab]
          by_cases hu : u = p ∨ u = q
          · have huγ := (hγ_ends u hua hub).mpr hu
            rw [ite_eq_left_of_eq_true _ _ (eq_true huγ.1), ite_eq_left_of_eq_true _ _ (eq_true (h3.mpr hu))]
            exact ⟨fun hb ha => (huγ.2.mp ha.symm) hb, fun hna => by
              by_contra hnb; exact hna (huγ.2.mpr hnb).symm⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hu (h3.mp h)))]
            by_cases huγ : Sum.inl u ∈ γ
            · rw [ite_eq_left_of_eq_true _ _ (eq_true huγ)]
              have hnot : ¬((leaveGraph n P).Adj a u ↔ ¬(leaveGraph n P).Adj b u) :=
                fun hiff => hu ((hγ_ends u hua hub).mp ⟨huγ, hiff⟩)
              exact ⟨fun hb => by by_contra hna; exact hnot ⟨fun h => (hna h.symm).elim, fun hnb => (hnb hb).elim⟩,
                     fun ha => by by_contra hnb; exact hnot ⟨fun _ => hnb, fun _ => ha.symm⟩⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false huγ)]; exact SimpleGraph.adj_comm _ _ _
      · by_cases hub : u = b
        · subst u
          by_cases hvb : v = b
          · subst v; split_ifs <;> simp [hua, hp_ab.2.1.symm, hq_ab.2.1.symm] at *
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : b = a ∧ v ≠ a ∧ v ≠ b => hua h.1)),
                ite_eq_right_of_eq_false _ _ (eq_false (fun h : v = a ∧ b ≠ a ∧ b ≠ b => hva h.1)),
                ite_eq_left_of_eq_true _ _ (eq_true (⟨rfl, hva, hvb⟩ : b = b ∧ v ≠ a ∧ v ≠ b))]
            have h4 : ((b = a ∧ (v = p ∨ v = q)) ∨ (v = a ∧ (b = p ∨ b = q)) ∨
                (b = b ∧ (v = p ∨ v = q)) ∨ (v = b ∧ (b = p ∨ b = q))) ↔ (v = p ∨ v = q) := by
              simp [hua, hva, hvb]
            by_cases hv : v = p ∨ v = q
            · have hvγ := (hγ_ends v hva hvb).mpr hv
              rw [ite_eq_left_of_eq_true _ _ (eq_true hvγ.1), ite_eq_left_of_eq_true _ _ (eq_true (h4.mpr hv))]
              exact ⟨fun ha hb => (hvγ.2.mp ha) hb, fun hnb => hvγ.2.mpr hnb⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hv (h4.mp h)))]
              by_cases hvγ : Sum.inl v ∈ γ
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hvγ)]
                have hnot : ¬((leaveGraph n P).Adj a v ↔ ¬(leaveGraph n P).Adj b v) :=
                  fun hiff => hv ((hγ_ends v hva hvb).mp ⟨hvγ, hiff⟩)
                exact ⟨fun ha => by by_contra hnb; exact hnot ⟨fun _ => hnb, fun _ => ha⟩,
                       fun hb => by by_contra hna; exact hnot ⟨fun h => (hna h).elim, fun hnb => (hnb hb).elim⟩⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hvγ)]
        · by_cases hvb : v = b
          · subst v
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : u = a ∧ b ≠ a ∧ b ≠ b => hua h.1)),
                ite_eq_right_of_eq_false _ _ (eq_false (fun h : b = a ∧ u ≠ a ∧ u ≠ b => hva h.1)),
                ite_eq_right_of_eq_false _ _ (eq_false (fun h : u = b ∧ b ≠ a ∧ b ≠ b => hub h.1)),
                ite_eq_left_of_eq_true _ _ (eq_true (⟨rfl, hua, hub⟩ : b = b ∧ u ≠ a ∧ u ≠ b))]
            have h5 : ((u = a ∧ (b = p ∨ b = q)) ∨ (b = a ∧ (u = p ∨ u = q)) ∨
                (u = b ∧ (b = p ∨ b = q)) ∨ (b = b ∧ (u = p ∨ u = q))) ↔ (u = p ∨ u = q) := by
              simp [hua, hva, hub]
            by_cases hu : u = p ∨ u = q
            · have huγ := (hγ_ends u hua hub).mpr hu
              rw [ite_eq_left_of_eq_true _ _ (eq_true huγ.1), ite_eq_left_of_eq_true _ _ (eq_true (h5.mpr hu))]
              exact ⟨fun ha hb => (huγ.2.mp ha) hb.symm, fun hnb => huγ.2.mpr (fun h => hnb h.symm)⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hu (h5.mp h)))]
              by_cases huγ : Sum.inl u ∈ γ
              · rw [ite_eq_left_of_eq_true _ _ (eq_true huγ)]
                have hnot : ¬((leaveGraph n P).Adj a u ↔ ¬(leaveGraph n P).Adj b u) :=
                  fun hiff => hu ((hγ_ends u hua hub).mp ⟨huγ, hiff⟩)
                exact ⟨fun ha => by by_contra hnb; exact hnot ⟨fun _ h => hnb h.symm, fun _ => ha⟩,
                       fun hb => by by_contra hna; exact hnot ⟨fun h => (hna h).elim, fun hnb => (hnb hb.symm).elim⟩⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false huγ)]; exact SimpleGraph.adj_comm _ _ _
          · simp [hua, hva, hub, hvb]
  have hp_in' : p ∈ symDiffEnds P' a b := by
    have hp_ab := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_ab.1, hp_ab.2.1, ?_⟩
    rw [hadj_iff a p, hadj_iff b p]
    simp only [true_and, true_or, or_true, ↓reduceIte, not_not, hp_ab.2.2]
  -- Involution: `elemSwitch P' a b p = P`!
  have hinv : elemSwitch P' a b p = P := by
    have hact' := activeEndpoints_eq_symDiffEnds hP'_sts a b
    have hp_act' : p ∈ activeEndpoints ((packingLevelEquivColoredZero n P'.card) ⟨P', hP'_sts, rfl⟩) a b := by
      rwa [hact']
    unfold elemSwitch
    rw [dite_eq_left_of_eq_true (eq_true hP'_sts), dite_eq_left_of_eq_true (eq_true hab)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hp_act')]
    have hω_cast : ∀ (k₁ k₂ : ℕ) (heq : k₁ = k₂)
        (x₁ : ColoredPacking n k₁ 0) (x₂ : ColoredPacking n k₂ 0)
        (hval : x₁.P.1 = x₂.P.1)
        (hp1 : p ∈ activeEndpoints x₁ a b) (hp2 : p ∈ activeEndpoints x₂ a b),
        (swapComponent x₁ hab
          (PartialInv.pathVerts (hatLink x₁ a b) (hatLink x₁ b a) (Sum.inl p))
          (pathVerts_isSwitchClosed x₁ ((pairDeg_eq_one_iff_active x₁ hab (Sum.inl p)).mpr ⟨p, hp1, rfl⟩))).P.1 =
        (swapComponent x₂ hab
          (PartialInv.pathVerts (hatLink x₂ a b) (hatLink x₂ b a) (Sum.inl p))
          (pathVerts_isSwitchClosed x₂ ((pairDeg_eq_one_iff_active x₂ hab (Sum.inl p)).mpr ⟨p, hp2, rfl⟩))).P.1 := by
      intro k₁ k₂ heq; subst heq
      intro x₁ x₂ hval hp1 hp2
      have hx : x₁ = x₂ := ColoredPacking.eq_of_P_M hval (fun t => Fin.elim0 t)
      subst hx; rfl
    have hp_act_ω' : p ∈ activeEndpoints ω' a b := by
      have h1 := swapComponent_pairDeg_eq ω hab γ hγ_cl (Sum.inl p)
      rw [hdeg] at h1
      obtain ⟨w, hw, hweq⟩ := (pairDeg_eq_one_iff_active ω' hab (Sum.inl p)).mp h1
      have : w = p := Sum.inl.inj hweq.symm
      rwa [← this]
    rw [hω_cast P'.card P.card hP'_card _ ω' hP'_eq hp_act' hp_act_ω']
    have hγ_eq : PartialInv.pathVerts (hatLink ω' a b) (hatLink ω' b a) (Sum.inl p) = γ :=
      swapComponent_pathVerts_eq ω hab γ hγ_cl (Sum.inl p) hdeg
    have hinv_ω := swapComponent_involutive ω hab γ hγ_cl
    have hsc_eq : ∀ (C₁ C₂ : Finset (AugV n 0)) (h₁ : IsSwitchClosed ω' a b C₁)
        (h₂ : IsSwitchClosed ω' a b C₂), C₁ = C₂ →
        swapComponent ω' hab C₁ h₁ = swapComponent ω' hab C₂ h₂ := by
      intro C₁ C₂ h₁ h₂ hC; subst hC; rfl
    rw [hsc_eq _ γ _ (swapComponent_isSwitchClosed ω hab γ hγ_cl) hγ_eq, hinv_ω]
    rfl
  exact ⟨hP'_sts, hP'_card, hq_in, hq_nep, hp_in', hinv, hadj_iff⟩

/-! ### Part 2: Repair Operations, Backward Decoding & Quantitative State -/

/-- Elementary reversible operation recorded during Phases 1–2 of open-clique repair. -/
inductive RepairOp (n : ℕ) where
  | switch (a b p : Fin n)
  | insertTri (a b c : Fin n)
  deriving DecidableEq

/-- Apply a single repair operation in the forward direction. -/
noncomputable def applyOp {n : ℕ} (P : Finset (Finset (Fin n))) : RepairOp n → Finset (Finset (Fin n))
  | .switch a b p => elemSwitch P a b p
  | .insertTri a b c => insert ({a, b, c} : Finset (Fin n)) P

/-- Invert a single repair operation in the backward direction. -/
noncomputable def undoOp {n : ℕ} (P : Finset (Finset (Fin n))) : RepairOp n → Finset (Finset (Fin n))
  | .switch a b p => elemSwitch P a b p
  | .insertTri a b c => P.erase ({a, b, c} : Finset (Fin n))

/-- Apply a list of repair operations left-to-right. -/
noncomputable def applyOps {n : ℕ} (P : Finset (Finset (Fin n))) (ops : List (RepairOp n)) :
    Finset (Finset (Fin n)) :=
  ops.foldl applyOp P

/-- Undo a list of repair operations in reverse order. -/
noncomputable def undoOps {n : ℕ} (P : Finset (Finset (Fin n))) (ops : List (RepairOp n)) :
    Finset (Finset (Fin n)) :=
  ops.foldr (fun op acc => undoOp acc op) P

/-- Validity predicate for a repair operation applied to `P` (guaranteeing exact reversibility). -/
def ValidOp {n : ℕ} (P : Finset (Finset (Fin n))) : RepairOp n → Prop
  | .switch a b p => IsPartialSTS n P ∧ a ≠ b ∧ p ∈ symDiffEnds P a b
  | .insertTri a b c => IsPartialSTS n P ∧
      (leaveGraph n P).Adj a b ∧ (leaveGraph n P).Adj a c ∧ (leaveGraph n P).Adj b c

/-- Every valid operation preserves `IsPartialSTS` and is uniquely inverted by `undoOp`. -/
lemma validOp_undo {n : ℕ} {P : Finset (Finset (Fin n))} {op : RepairOp n} (hv : ValidOp P op) :
    IsPartialSTS n (applyOp P op) ∧ undoOp (applyOp P op) op = P := by
  cases op with
  | switch a b p =>
    rcases hv with ⟨hP, hab, hp⟩
    have hs := elemSwitch_spec hP hab hp
    exact ⟨hs.1, hs.2.2.2.2.2.1⟩
  | insertTri a b c =>
    rcases hv with ⟨hP, hab, hac, hbc⟩
    have hi := insertTri_isPartialSTS hP hab hac hbc
    exact ⟨hi.2.1, Finset.erase_insert hi.1⟩

/-- Validity of a sequence of repair operations. -/
def ValidOps {n : ℕ} : Finset (Finset (Fin n)) → List (RepairOp n) → Prop
  | P, [] => IsPartialSTS n P
  | P, op :: ops => ValidOp P op ∧ ValidOps (applyOp P op) ops

lemma validOps_append {n : ℕ} {P : Finset (Finset (Fin n))} {ops₁ ops₂ : List (RepairOp n)}
    (h1 : ValidOps P ops₁) (h2 : ValidOps (applyOps P ops₁) ops₂) :
    ValidOps P (ops₁ ++ ops₂) := by
  induction ops₁ generalizing P with
  | nil => exact h2
  | cons op rest ih =>
    exact ⟨h1.1, ih h1.2 h2⟩

lemma validOps_undo {n : ℕ} {P : Finset (Finset (Fin n))} {ops : List (RepairOp n)}
    (hv : ValidOps P ops) :
    IsPartialSTS n (applyOps P ops) ∧ undoOps (applyOps P ops) ops = P := by
  induction ops generalizing P with
  | nil => exact ⟨hv, rfl⟩
  | cons op rest ih =>
    rcases hv with ⟨hop, hrest⟩
    obtain ⟨_, hundo⟩ := validOp_undo hop
    obtain ⟨hsts, hundo_rest⟩ := ih hrest
    refine ⟨hsts, ?_⟩
    change undoOp (undoOps (applyOps (applyOp P op) rest) rest) op = P
    rw [hundo_rest, hundo]

/-! ### Part 3: Reserve Deficit & Cross-Edge Bookkeeping -/

/-- Leave neighborhood `U(x)` of `x` in `P`. -/
def leaveNb {n : ℕ} (P : Finset (Finset (Fin n))) (x : Fin n) : Finset (Fin n) := by
  classical
  exact (leaveGraph n P).neighborFinset x

/-- Internal reserve deficit `δ_x = (H - 1) - |U(x) ∩ R_res|` for `x ∈ R_res`. -/
def resDeficit {n : ℕ} (R_res : Finset (Fin n)) (P : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (R_res.card - 1) - (leaveNb P x ∩ R_res).card

/-- Cross degree `e_x = |U(x) ∩ O_ord|` for `x ∈ R_res`. -/
def crossDeg {n : ℕ} (R_res : Finset (Fin n)) (P : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (leaveNb P x \ R_res).card

/-- Number of ordered ordinary–ordinary leave pairs (`2 ×` unordered ordinary–ordinary edges). -/
def ordOrdPairs {n : ℕ} (R_res : Finset (Fin n)) (P : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((Finset.univ \ R_res).sum fun u => (leaveNb P u \ R_res).card)

/-- Number of cross leave edges (`∑_{x ∈ R_res} e_x`). -/
def crossEdgeCount {n : ℕ} (R_res : Finset (Fin n)) (P : Finset (Finset (Fin n))) : ℕ :=
  R_res.sum (crossDeg R_res P)

/-- Total reserve deficit `∑_{x ∈ R_res} δ_x`. -/
def totalResDeficit {n : ℕ} (R_res : Finset (Fin n)) (P : Finset (Finset (Fin n))) : ℕ :=
  R_res.sum (resDeficit R_res P)

/-- Sum of ordinary leave degrees `∑_{v ∈ O_ord} |U(v)|`. -/
def totalOrdDeg {n : ℕ} (R_res : Finset (Fin n)) (P : Finset (Finset (Fin n))) : ℕ :=
  (Finset.univ \ R_res).sum fun v => (leaveNb P v).card

/-- Excess deficit potential `Φ = ∑_{x ∈ R_res} (δ_x - cap)`. -/
def excessPot {n : ℕ} (R_res : Finset (Fin n)) (cap : ℕ) (P : Finset (Finset (Fin n))) : ℕ :=
  R_res.sum fun x => resDeficit R_res P x - cap

/-- Exact decomposition `totalOrdDeg = ordOrdPairs + crossEdgeCount`. -/
lemma totalOrdDeg_eq {n : ℕ} (R_res : Finset (Fin n)) (P : Finset (Finset (Fin n))) :
    totalOrdDeg R_res P = ordOrdPairs R_res P + crossEdgeCount R_res P := by
  classical
  unfold totalOrdDeg ordOrdPairs crossEdgeCount crossDeg
  have hsplit : ∀ v : Fin n, (leaveNb P v).card =
      (leaveNb P v \ R_res).card + (leaveNb P v ∩ R_res).card := fun v => by
    have hdisj : Disjoint (leaveNb P v \ R_res) (leaveNb P v ∩ R_res) :=
      Finset.disjoint_sdiff_inter _ _
    rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  -- Double count cross edges `(v ∈ O_ord, x ∈ R_res)` with `Adj v x`:
  have hL : ∀ v : Fin n, (leaveNb P v ∩ R_res).card =
      R_res.sum (fun x => if (leaveGraph n P).Adj v x then 1 else 0) := fun v => by
    rw [← Finset.card_filter]; congr 1; ext x
    simp [leaveNb, SimpleGraph.mem_neighborFinset, and_comm]
  have hR : ∀ x : Fin n, (leaveNb P x \ R_res).card =
      (Finset.univ \ R_res).sum (fun v => if (leaveGraph n P).Adj v x then 1 else 0) := fun x => by
    rw [← Finset.card_filter]; congr 1; ext v
    simp [leaveNb, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- Exact characterization of `resDeficit`: counts `y ∈ R_res \ {x}` NOT adjacent to `x` in `leaveGraph`. -/
lemma resDeficit_eq_card_missing {n : ℕ} (R_res : Finset (Fin n))
    (P : Finset (Finset (Fin n))) {x : Fin n} (hx : x ∈ R_res) :
    resDeficit R_res P x = ((R_res.erase x).filter (fun y => ¬(leaveGraph n P).Adj x y)).card := by
  classical
  unfold resDeficit
  have hsub : leaveNb P x ∩ R_res = (R_res.erase x).filter (fun y => (leaveGraph n P).Adj x y) := by
    ext y
    simp only [Finset.mem_inter, leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_erase]
    constructor
    · rintro ⟨hadj, hyR⟩; exact ⟨⟨hadj.1.symm, hyR⟩, hadj⟩
    · rintro ⟨⟨_, hyR⟩, hadj⟩; exact ⟨hadj, hyR⟩
  rw [hsub]
  have htot := Finset.card_filter_add_card_filter_not (s := R_res.erase x)
    (p := fun y => (leaveGraph n P).Adj x y)
  rw [Finset.card_erase_of_mem hx] at htot
  omega

/-- Auxiliary: toggling a single edge `{x, y}` (`x, y ∈ R_res` distinct) changes `resDeficit` at `x` by ±1. -/
lemma card_filter_update_le {α : Type*} [DecidableEq α] (S : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (T : Finset α)
    (hagree : ∀ y ∈ S, y ∉ T → (p y ↔ q y)) :
    (S.filter q).card ≤ (S.filter p).card + T.card ∧
    (S.filter p).card ≤ (S.filter q).card + T.card := by
  have h1 : S.filter q ⊆ S.filter p ∪ T := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyS, hqy⟩
    by_cases hyT : y ∈ T
    · exact Finset.mem_union_right _ hyT
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, (hagree y hyS hyT).mpr hqy⟩)
  have h2 : S.filter p ⊆ S.filter q ∪ T := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyS, hpy⟩
    by_cases hyT : y ∈ T
    · exact Finset.mem_union_right _ hyT
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, (hagree y hyS hyT).mp hpy⟩)
  exact ⟨(Finset.card_le_card h1).trans (Finset.card_union_le _ _),
         (Finset.card_le_card h2).trans (Finset.card_union_le _ _)⟩

/-- Cardinality of `S.filter q` when `q` differs from `p` only at a single element `w ∈ S`. -/
lemma card_filter_toggle_one {α : Type*} [DecidableEq α] (S : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] {w : α} (hw : w ∈ S)
    (hagree : ∀ y ∈ S, y ≠ w → (p y ↔ q y)) :
    (p w → ¬q w → (S.filter q).card + 1 = (S.filter p).card) ∧
    (¬p w → q w → (S.filter q).card = (S.filter p).card + 1) := by
  have hEq : (S.erase w).filter q = (S.erase w).filter p := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hne, hyS⟩, hq⟩ => ⟨⟨hne, hyS⟩, (hagree y hyS hne).mpr hq⟩,
           fun ⟨⟨hne, hyS⟩, hp⟩ => ⟨⟨hne, hyS⟩, (hagree y hyS hne).mp hp⟩⟩
  have hS : insert w (S.erase w) = S := Finset.insert_erase hw
  have hnw : w ∉ (S.erase w).filter p := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  constructor
  · intro hpw hnqw
    have hpS : S.filter p = insert w ((S.erase w).filter p) := by
      conv_lhs => rw [← hS]
      rw [Finset.filter_insert]; simp only [hpw, ↓reduceIte]
    have hqS : S.filter q = (S.erase w).filter p := by
      conv_lhs => rw [← hS]
      rw [Finset.filter_insert, hEq]; simp only [hnqw, ↓reduceIte]
    rw [hpS, hqS, Finset.card_insert_of_notMem hnw]
  · intro hnpw hqw
    have hpS : S.filter p = (S.erase w).filter p := by
      conv_lhs => rw [← hS]
      rw [Finset.filter_insert]; simp only [hnpw, ↓reduceIte]
    have hqS : S.filter q = insert w ((S.erase w).filter p) := by
      conv_lhs => rw [← hS]
      rw [Finset.filter_insert, hEq]; simp only [hqw, ↓reduceIte]
    rw [hpS, hqS, Finset.card_insert_of_notMem hnw]

/-- Exact cleaning step in Phase 1: given a cross edge `a v` (`a ∈ T_cln`, `v ∈ O_ord`) and a clean
    helper `t ∈ T_cln \ {a}` with `δ_t ≤ s_rep`, `δ_a ≤ 10 * s_rep + 1`, `|U(v)| ≤ d`, executes
    1 switch + 1 triangle insertion (2 operations) that eliminates the cross edge `a v` without
    creating any ordinary–ordinary edge or dirtying any vertex of `T_cln`, preserves all ordinary
    degrees, and increases `resDeficit` ONLY on `{t, a, p, q}` by at most `2, 1, 2, 1` respectively
    (total `+6`). -/
lemma phase1_clean_step {n : ℕ} (R_res T_cln : Finset (Fin n)) (H s_rep d : ℕ)
    (hH_card : R_res.card = H) (hT_sub : T_cln ⊆ R_res) (hT_card : 5 * T_cln.card ≤ H)
    (hH_ge : 1000 ≤ H) (hs : 100 * s_rep ≤ H) (hd : 100 * d ≤ H)
    {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    {a t v : Fin n} (haT : a ∈ T_cln) (htT : t ∈ T_cln) (hat : a ≠ t)
    (hvO : v ∉ R_res) (hav : (leaveGraph n P).Adj a v)
    (ht_clean : crossDeg R_res P t = 0)
    (hδt : resDeficit R_res P t ≤ s_rep)
    (hδa : resDeficit R_res P a ≤ 10 * s_rep + 1)
    (hdv : (leaveNb P v).card ≤ d) :
    ∃ (op1 op2 : RepairOp n) (p q : Fin n),
      ValidOps P [op1, op2] ∧
      p ∈ R_res \ T_cln ∧ q ∈ R_res \ T_cln ∧ p ≠ q ∧
      let P' := applyOps P [op1, op2]
      -- All ordinary degrees unchanged, all ord-ord edges unchanged:
      (∀ u : Fin n, u ∉ R_res → (leaveNb P' u).card = (leaveNb P u).card) ∧
      ordOrdPairs R_res P' = ordOrdPairs R_res P ∧
      -- Cross degrees on T_cln: `a` drops by 1, all other `x ∈ T_cln` unchanged!
      crossDeg R_res P' a + 1 = crossDeg R_res P a ∧
      (∀ x ∈ T_cln, x ≠ a → crossDeg R_res P' x = crossDeg R_res P x) ∧
      -- Reserve deficits: only `{t, a, p, q}` can increase (by at most `2, 1, 2, 1`), all others unchanged!
      (∀ x ∈ R_res, resDeficit R_res P' x ≤ resDeficit R_res P x +
        (if x = t then 2 else 0) + (if x = a then 1 else 0) +
        (if x = p then 2 else 0) + (if x = q then 1 else 0)) := by
  classical
  have haR : a ∈ R_res := hT_sub haT
  have htR : t ∈ R_res := hT_sub htT
  have hvt : v ≠ t := fun h => hvO (h ▸ htR)
  have hva : v ≠ a := fun h => hvO (h ▸ haR)
  -- Candidate set `Pset = ((R_res \ T_cln) ∩ U(t) ∩ U(a)) \ U(v)`:
  let E := symDiffEnds P v t
  let Pset := (((R_res \ T_cln) ∩ leaveNb P t) ∩ leaveNb P a) \ leaveNb P v
  have hPset_sub : Pset ⊆ E := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hw1, hwnv⟩
    rcases Finset.mem_inter.mp hw1 with ⟨hw2, _⟩
    rcases Finset.mem_inter.mp hw2 with ⟨hwRT, hwt⟩
    have hwR : w ∈ R_res := (Finset.mem_sdiff.mp hwRT).1
    have hwt_adj : (leaveGraph n P).Adj t w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwt
    have hwv_not : ¬(leaveGraph n P).Adj v w := fun h =>
      hwnv ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hvO (h ▸ hwR), hwt_adj.1.symm, ?_⟩
    simp [hwv_not, hwt_adj]
  -- Cardinality lower bound on `Pset`:
  have hPset_card : H ≤ Pset.card + T_cln.card + 11 * s_rep + d + 2 := by
    let M_t := (R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y)
    let M_a := (R_res.erase a).filter (fun y => ¬(leaveGraph n P).Adj a y)
    have hcover : R_res ⊆ Pset ∪ T_cln ∪ M_t ∪ M_a ∪ leaveNb P v := by
      intro w hwR
      by_cases hwT : w ∈ T_cln
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hwT)))
      · by_cases hwt : (leaveGraph n P).Adj t w
        · by_cases hwa : (leaveGraph n P).Adj a w
          · by_cases hwv : w ∈ leaveNb P v
            · exact Finset.mem_union_right _ hwv
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ ?_)))
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hwR, hwT⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwt⟩,
                (SimpleGraph.mem_neighborFinset _ _ _).mpr hwa⟩, hwv⟩
          · have hwa_ne : w ≠ a := fun h => hwT (h ▸ haT)
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwa_ne, hwR⟩, hwa⟩))
        · have hwt_ne : w ≠ t := fun h => hwT (h ▸ htT)
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwt_ne, hwR⟩, hwt⟩)))
    have hle1 := Finset.card_le_card hcover
    have hle2 := Finset.card_union_le (Pset ∪ T_cln ∪ M_t ∪ M_a) (leaveNb P v)
    have hle3 := Finset.card_union_le (Pset ∪ T_cln ∪ M_t) M_a
    have hle4 := Finset.card_union_le (Pset ∪ T_cln) M_t
    have hle5 := Finset.card_union_le Pset T_cln
    rw [hH_card] at hle1
    have hMt_eq := resDeficit_eq_card_missing R_res P htR
    have hMa_eq := resDeficit_eq_card_missing R_res P haR
    change resDeficit R_res P t = M_t.card at hMt_eq
    change resDeficit R_res P a = M_a.card at hMa_eq
    omega
  -- Cardinality upper bound on `E`: since `t` is clean, `U(t) ⊆ R_res`, so `|E| ≤ H + d`!
  have hE_card : E.card ≤ H + d := by
    have hE_sub : E ⊆ R_res ∪ leaveNb P v := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨_, _, hiff⟩
      by_cases hwv : (leaveGraph n P).Adj v w
      · exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hwv)
      · have hwt : (leaveGraph n P).Adj t w := by tauto
        have hwR : w ∈ R_res := by
          by_contra hnotR
          have hmem : w ∈ leaveNb P t \ R_res :=
            Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwt, hnotR⟩
          have : 0 < crossDeg R_res P t := Finset.card_pos.mpr ⟨w, hmem⟩
          omega
        exact Finset.mem_union_left _ hwR
    have hle := (Finset.card_le_card hE_sub).trans (Finset.card_union_le _ _)
    rw [hH_card] at hle
    omega
  -- Majority pairing gives `p, q ∈ Pset` with `q = switchMate P v t p` and `q ≠ p`!
  have hMaj : E.card < 2 * Pset.card := by omega
  obtain ⟨hMap, hInvol, hNoFix⟩ := switchMate_spec hP hvt
  obtain ⟨p, hp_mem, hq_mem, hqp⟩ :=
    majority_pairing_contains_internal_pair E Pset (switchMate P v t) hPset_sub hMap hInvol hNoFix hMaj
  set q := switchMate P v t p
  have hp_in_E : p ∈ E := hPset_sub hp_mem
  -- Unpack properties of `p, q ∈ Pset`:
  have hPset_props : ∀ w ∈ Pset, w ∈ R_res \ T_cln ∧
      (leaveGraph n P).Adj t w ∧ (leaveGraph n P).Adj a w ∧ ¬(leaveGraph n P).Adj v w := fun w hw => by
    rcases Finset.mem_sdiff.mp hw with ⟨hw1, hwnv⟩
    rcases Finset.mem_inter.mp hw1 with ⟨hw2, hwa⟩
    rcases Finset.mem_inter.mp hw2 with ⟨hwRT, hwt⟩
    exact ⟨hwRT, (SimpleGraph.mem_neighborFinset _ _ _).mp hwt,
      (SimpleGraph.mem_neighborFinset _ _ _).mp hwa,
      fun h => hwnv ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)⟩
  obtain ⟨hpRT, hpt_adj, hpa_adj, hnpv⟩ := hPset_props p hp_mem
  obtain ⟨hqRT, hqt_adj, hqa_adj, hnqv⟩ := hPset_props q hq_mem
  have hpR : p ∈ R_res := (Finset.mem_sdiff.mp hpRT).1
  have hqR : q ∈ R_res := (Finset.mem_sdiff.mp hqRT).1
  have hpnT : p ∉ T_cln := (Finset.mem_sdiff.mp hpRT).2
  have hqnT : q ∉ T_cln := (Finset.mem_sdiff.mp hqRT).2
  have hpa_ne : p ≠ a := fun h => hpnT (h ▸ haT)
  have hqa_ne : q ≠ a := fun h => hqnT (h ▸ haT)
  have hpt_ne : p ≠ t := fun h => hpnT (h ▸ htT)
  have hqt_ne : q ≠ t := fun h => hqnT (h ▸ htT)
  have hpv_ne : p ≠ v := fun h => hvO (h ▸ hpR)
  have hqv_ne : q ≠ v := fun h => hvO (h ▸ hqR)
  -- Execute op1 = switch v t p, op2 = insertTri v a p:
  let op1 : RepairOp n := .switch v t p
  let op2 : RepairOp n := .insertTri v a p
  set P1 := elemSwitch P v t p
  have hsw := elemSwitch_spec hP hvt hp_in_E
  have hP1_sts : IsPartialSTS n P1 := hsw.1
  have hP1_adj : ∀ x y : Fin n, (leaveGraph n P1).Adj x y ↔
      if (x = v ∧ (y = p ∨ y = q)) ∨ (y = v ∧ (x = p ∨ x = q)) ∨
         (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q))
      then ¬(leaveGraph n P).Adj x y else (leaveGraph n P).Adj x y := hsw.2.2.2.2.2.2
  -- Verify `{v, a, p}` is a leave-triangle in `P1`:
  have hva_P1 : (leaveGraph n P1).Adj v a := by
    rw [hP1_adj]; simp [hpa_ne.symm, hqa_ne.symm, hat, hav.symm, hvt, hva.symm]
  have hvp_P1 : (leaveGraph n P1).Adj v p := by
    rw [hP1_adj]; simp [hnpv]
  have hap_P1 : (leaveGraph n P1).Adj a p := by
    rw [hP1_adj]; simp [hva.symm, hat, hpt_ne, hpv_ne, hpa_adj]
  have hins := insertTri_isPartialSTS hP1_sts hva_P1 hvp_P1 hap_P1
  set P2 := insert ({v, a, p} : Finset (Fin n)) P1
  have hval : ValidOps P [op1, op2] := ⟨⟨hP, hvt, hp_in_E⟩, ⟨hP1_sts, hva_P1, hvp_P1, hap_P1⟩, hins.2.1⟩
  have hP2_adj : ∀ x y : Fin n, (leaveGraph n P2).Adj x y ↔
      if (x = v ∧ y = q) ∨ (x = q ∧ y = v) then True
      else if (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q)) ∨
              (x = v ∧ y = a) ∨ (x = a ∧ y = v) ∨
              (x = a ∧ y = p) ∨ (x = p ∧ y = a) then False
      else (leaveGraph n P).Adj x y := by
    intro x y
    have hsw_xy := hP1_adj x y
    have hins_xy := hins.2.2 x y
    rw [hins_xy, hsw_xy]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : (x = v ∧ y = q) ∨ (x = q ∧ y = v)
    · simp only [h1, ↓reduceIte, iff_true]
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
        exact ⟨by simp [hnqv], fun ⟨_, h⟩ => by rcases h with hq1 | hq2 | hq3 <;> [exact hqv_ne hq1; exact hqa_ne hq2; exact hqp hq3]⟩
      · rw [hx, hy]
        have hnqv' : ¬(leaveGraph n P).Adj q v := fun h => hnqv h.symm
        exact ⟨by simp [hnqv'], fun ⟨h, _⟩ => by rcases h with hq1 | hq2 | hq3 <;> [exact hqv_ne hq1; exact hqa_ne hq2; exact hqp hq3]⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q)) ∨
              (x = v ∧ y = a) ∨ (x = a ∧ y = v) ∨
              (x = a ∧ y = p) ∨ (x = p ∧ y = a)
      · simp only [h2, ↓reduceIte, iff_false]
        rcases h2 with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          (subst x; subst y)
        · simp [hpt_adj]
        · simp [hqt_adj]
        · simp [hpt_adj.symm]
        · simp [hqt_adj.symm]
        · simp
        · simp
        · simp
        · simp
      · simp only [h2, ↓reduceIte]
        by_cases hvp : (x = v ∧ y = p) ∨ (x = p ∧ y = v)
        · rcases hvp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (subst x; subst y)
          · simp [hnpv]
          · have hnpv' : ¬(leaveGraph n P).Adj p v := fun h => hnpv h.symm
            simp [hnpv']
        · have hcond1 : ¬((x = v ∧ (y = p ∨ y = q)) ∨ (y = v ∧ (x = p ∨ x = q)) ∨
              (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q))) := by
            rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
            · exact hvp (Or.inl ⟨rfl, rfl⟩)
            · exact h1 (Or.inl ⟨rfl, rfl⟩)
            · exact hvp (Or.inr ⟨rfl, rfl⟩)
            · exact h1 (Or.inr ⟨rfl, rfl⟩)
            · exact h2 (Or.inl ⟨rfl, Or.inl rfl⟩)
            · exact h2 (Or.inl ⟨rfl, Or.inr rfl⟩)
            · exact h2 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
            · exact h2 (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
          simp only [hcond1, ↓reduceIte]
          by_cases hxy : x = y
          · subst x; simp [SimpleGraph.irrefl]
          · have hcond2 : ¬((x = v ∨ x = a ∨ x = p) ∧ (y = v ∨ y = a ∨ y = p)) := by
              rintro ⟨hx, hy⟩
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact hxy rfl
              · exact h2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              · exact hvp (Or.inl ⟨rfl, rfl⟩)
              · exact h2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
              · exact hxy rfl
              · exact h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
              · exact hvp (Or.inr ⟨rfl, rfl⟩)
              · exact h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
              · exact hxy rfl
            simp [hcond2]
  have hP2_app : applyOps P [op1, op2] = P2 := rfl
  refine ⟨op1, op2, p, q, hval, hpRT, hqRT, hqp.symm, ?_, ?_, ?_, ?_, ?_⟩
  · -- Ordinary degrees unchanged!
    rw [hP2_app]; intro u huO
    by_cases huv : u = v
    · subst u
      -- `U_{P2}(v) = (U_P(v).erase a) ∪ {q}` with `a ∈ U_P(v)`, `q ∉ U_P(v)`!
      have hsub : leaveNb P2 v = insert q ((leaveNb P v).erase a) := by
        ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
        rw [hP2_adj v y]
        by_cases hyq : y = q
        · subst y; simp
        · by_cases hya : y = a
          · subst y; simp [hyq, hva.symm, hqv_ne.symm]
          · simp [hyq, hya, hvt, hva, hpv_ne.symm, hqv_ne.symm]
      have ha_in_v : a ∈ leaveNb P v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hav.symm
      have hq_nin : q ∉ (leaveNb P v).erase a := fun hmem =>
        hnqv ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hmem).2)
      rw [hsub, Finset.card_insert_of_notMem hq_nin, Finset.card_erase_of_mem ha_in_v]
      have hpos := Finset.card_pos.mpr ⟨a, ha_in_v⟩; omega
    · have heq : leaveNb P2 u = leaveNb P u := by
        ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset]; rw [hP2_adj u y]
        have huR : u ≠ t ∧ u ≠ a ∧ u ≠ p ∧ u ≠ q :=
          ⟨fun h => huO (h ▸ htR), fun h => huO (h ▸ haR), fun h => huO (h ▸ hpR), fun h => huO (h ▸ hqR)⟩
        by_cases hyv : y = v
        · subst y; simp [huv, huR]
        · simp [huv, hyv, huR]
      rw [heq]
  · -- Ord-ord pairs unchanged!
    rw [hP2_app]; unfold ordOrdPairs
    apply Finset.sum_congr rfl; intro u hu
    have huO : u ∉ R_res := (Finset.mem_sdiff.mp hu).2
    have heq : leaveNb P2 u \ R_res = leaveNb P u \ R_res := by
      ext y; simp only [Finset.mem_sdiff, leaveNb, SimpleGraph.mem_neighborFinset]
      constructor <;> rintro ⟨hadj, hyO⟩ <;> refine ⟨?_, hyO⟩
      · rw [hP2_adj u y] at hadj
        have huR : u ≠ t ∧ u ≠ a ∧ u ≠ p ∧ u ≠ q :=
          ⟨fun h => huO (h ▸ htR), fun h => huO (h ▸ haR), fun h => huO (h ▸ hpR), fun h => huO (h ▸ hqR)⟩
        have hyR : y ≠ t ∧ y ≠ a ∧ y ≠ p ∧ y ≠ q :=
          ⟨fun h => hyO (h ▸ htR), fun h => hyO (h ▸ haR), fun h => hyO (h ▸ hpR), fun h => hyO (h ▸ hqR)⟩
        simpa [huR, hyR] using hadj
      · rw [hP2_adj u y]
        have huR : u ≠ t ∧ u ≠ a ∧ u ≠ p ∧ u ≠ q :=
          ⟨fun h => huO (h ▸ htR), fun h => huO (h ▸ haR), fun h => huO (h ▸ hpR), fun h => huO (h ▸ hqR)⟩
        have hyR : y ≠ t ∧ y ≠ a ∧ y ≠ p ∧ y ≠ q :=
          ⟨fun h => hyO (h ▸ htR), fun h => hyO (h ▸ haR), fun h => hyO (h ▸ hpR), fun h => hyO (h ▸ hqR)⟩
        simpa [huR, hyR] using hadj
    rw [heq]
  · -- `crossDeg P2 a + 1 = crossDeg P a`:
    rw [hP2_app]; unfold crossDeg
    have heq : leaveNb P2 a \ R_res = (leaveNb P a \ R_res).erase v := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, leaveNb, SimpleGraph.mem_neighborFinset]
      rw [hP2_adj a y]
      by_cases hyv : y = v
      · subst y; simp [hva.symm, hqa_ne.symm]
      · simp [hyv, hva.symm, hqa_ne.symm, hat, hpa_ne.symm]
        intro hyO
        have hyp : y ≠ p := fun h => hyO (h ▸ hpR)
        simp [hyp]
    rw [heq, Finset.card_erase_of_mem, Nat.sub_add_cancel]
    · exact Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hav, hvO⟩⟩
    · exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hav, hvO⟩
  · -- Cross degrees on `T_cln \ {a}` unchanged!
    rw [hP2_app]; intro x hxT hxa
    unfold crossDeg
    have hxR : x ∈ R_res := hT_sub hxT
    have hxp : x ≠ p := fun h => hpnT (h ▸ hxT)
    have hxq : x ≠ q := fun h => hqnT (h ▸ hxT)
    have hxv : x ≠ v := fun h => hvO (h ▸ hxR)
    have heq : leaveNb P2 x \ R_res = leaveNb P x \ R_res := by
      ext y; simp only [Finset.mem_sdiff, leaveNb, SimpleGraph.mem_neighborFinset]
      constructor <;> rintro ⟨hadj, hyO⟩ <;> refine ⟨?_, hyO⟩
      · rw [hP2_adj x y] at hadj
        have hyR : y ≠ t ∧ y ≠ a ∧ y ≠ p ∧ y ≠ q :=
          ⟨fun h => hyO (h ▸ htR), fun h => hyO (h ▸ haR), fun h => hyO (h ▸ hpR), fun h => hyO (h ▸ hqR)⟩
        simpa [hxa, hxp, hxq, hxv, hyR] using hadj
      · rw [hP2_adj x y]
        have hyR : y ≠ t ∧ y ≠ a ∧ y ≠ p ∧ y ≠ q :=
          ⟨fun h => hyO (h ▸ htR), fun h => hyO (h ▸ haR), fun h => hyO (h ▸ hpR), fun h => hyO (h ▸ hqR)⟩
        simpa [hxa, hxp, hxq, hxv, hyR] using hadj
    rw [heq]
  · -- Reserve deficit bounds for every `x ∈ R_res`:
    rw [hP2_app]; intro x hxR
    rw [resDeficit_eq_card_missing R_res P2 hxR, resDeficit_eq_card_missing R_res P hxR]
    have hxv : x ≠ v := fun h => hvO (h ▸ hxR)
    -- Bound how many `y ∈ R_res.erase x` flip from `Adj x y` in `P` to `¬Adj x y` in `P2`:
    by_cases hxt : x = t
    · subst x
      have hcard := (card_filter_update_le (R_res.erase t) (fun y => ¬(leaveGraph n P).Adj t y)
        (fun y => ¬(leaveGraph n P2).Adj t y) ({p, q} : Finset (Fin n)) fun y hy hnot => by
          have hyp : y ≠ p := fun h => hnot (by simp [h])
          have hyq : y ≠ q := fun h => hnot (by simp [h])
          have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
          rw [hP2_adj t y]; simp [hxv, hyv, hyp, hyq, hat.symm, hpt_ne.symm, hqt_ne.symm]).1
      have h2 : ({p, q} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      simp only [↓reduceIte, hat.symm, hpt_ne.symm, hqt_ne.symm]; omega
    · by_cases hxa : x = a
      · subst x
        have hcard := (card_filter_update_le (R_res.erase a) (fun y => ¬(leaveGraph n P).Adj a y)
          (fun y => ¬(leaveGraph n P2).Adj a y) ({p} : Finset (Fin n)) fun y hy hnot => by
            have hyp : y ≠ p := fun h => hnot (by simp [h])
            have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
            rw [hP2_adj a y]; simp [hxv, hyv, hyp, hxt, hpa_ne.symm, hqa_ne.symm]).1
        simp only [hxt, ↓reduceIte, hpa_ne.symm, hqa_ne.symm, Finset.card_singleton] at hcard ⊢; omega
      · by_cases hxp : x = p
        · subst x
          have hcard := (card_filter_update_le (R_res.erase p) (fun y => ¬(leaveGraph n P).Adj p y)
            (fun y => ¬(leaveGraph n P2).Adj p y) ({t, a} : Finset (Fin n)) fun y hy hnot => by
              have hyt : y ≠ t := fun h => hnot (by simp [h])
              have hya : y ≠ a := fun h => hnot (by simp [h])
              have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
              rw [hP2_adj p y]; simp [hxv, hyv, hyt, hya, hxt, hxa, hqp.symm]).1
          have h2 : ({t, a} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          simp only [hxt, hxa, ↓reduceIte, hqp.symm]; omega
        · by_cases hxq : x = q
          · subst x
            have hcard := (card_filter_update_le (R_res.erase q) (fun y => ¬(leaveGraph n P).Adj q y)
              (fun y => ¬(leaveGraph n P2).Adj q y) ({t} : Finset (Fin n)) fun y hy hnot => by
                have hyt : y ≠ t := fun h => hnot (by simp [h])
                have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
                rw [hP2_adj q y]; simp [hxv, hyv, hyt, hxt, hxa, hxp]).1
            simp only [hxt, hxa, hxp, ↓reduceIte, Finset.card_singleton] at hcard ⊢; omega
          · have heq : (R_res.erase x).filter (fun y => ¬(leaveGraph n P2).Adj x y) =
                (R_res.erase x).filter (fun y => ¬(leaveGraph n P).Adj x y) := by
              ext y; simp only [Finset.mem_filter]
              by_cases hy : y ∈ R_res.erase x
              · have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
                rw [hP2_adj x y]; simp [hy, hxv, hyv, hxt, hxa, hxp, hxq]
              · simp [hy]
            rw [heq]; simp [hxt, hxa, hxp, hxq]

private lemma nat_bad10_le (b s M h_val : ℕ) (hs1 : 1 ≤ s) (hb1 : b * (s + 1) ≤ 14 * M)
    (hM1 : 25000 * M ≤ h_val * h_val) (hsM : M + h_val ≤ s * s) : b * 10 ≤ h_val := by
  by_contra hgt; push Not at hgt
  have h1_z : (b : ℤ) * ((s : ℤ) + 1) ≤ 14 * (M : ℤ) := by exact_mod_cast hb1
  have hm_z : 25000 * (M : ℤ) ≤ (h_val : ℤ) * (h_val : ℤ) := by exact_mod_cast hM1
  have hs_z : (M : ℤ) + (h_val : ℤ) ≤ (s : ℤ) * (s : ℤ) := by exact_mod_cast hsM
  have hgt_z : (h_val : ℤ) < (b : ℤ) * 10 := by exact_mod_cast hgt
  have hs_nn : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
  have hh_nn : (0 : ℤ) ≤ (h_val : ℤ) := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg _
  have hM_nn : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg _
  have hle : (b : ℤ) * (s : ℤ) ≤ 14 * (M : ℤ) := by nlinarith
  have hsq1 : ((b : ℤ) * (s : ℤ)) ^ 2 ≤ (14 * (M : ℤ)) ^ 2 := by
    nlinarith [mul_nonneg hb_nn (show (0 : ℤ) ≤ s by linarith)]
  have hsq2 : (h_val : ℤ) ^ 2 * (s : ℤ) ^ 2 < 100 * ((b : ℤ) * (s : ℤ)) ^ 2 := by
    have hlt : (h_val : ℤ) * (s : ℤ) < 10 * ((b : ℤ) * (s : ℤ)) := by nlinarith
    nlinarith [mul_nonneg hh_nn (show (0 : ℤ) ≤ s by linarith)]
  have hsq3 : 25000 * (14 * (M : ℤ)) ^ 2 ≤ 196 * (s : ℤ) ^ 2 * (h_val : ℤ) ^ 2 := by
    have ha : 25000 * (14 * (M : ℤ)) ^ 2 = 196 * (M : ℤ) * (25000 * (M : ℤ)) := by ring
    have hb : 196 * (M : ℤ) * (25000 * (M : ℤ)) ≤ 196 * (M : ℤ) * ((h_val : ℤ) * (h_val : ℤ)) :=
      mul_le_mul_of_nonneg_left hm_z (by linarith)
    have hc : 196 * (M : ℤ) * ((h_val : ℤ) * (h_val : ℤ)) ≤ 196 * ((s : ℤ) * (s : ℤ)) * ((h_val : ℤ) * (h_val : ℤ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hh_nn hh_nn)
    linarith
  nlinarith

private lemma nat_bad2_lt (b s M h_val : ℕ) (hH200 : 200000 ≤ h_val) (hs1 : 1 ≤ s)
    (hb1 : b * (s + 1) ≤ 24 * M) (hM1 : 25000 * M ≤ h_val * h_val) (hsM : M + h_val ≤ s * s) :
    b + 2 < h_val := by
  by_contra hge; push Not at hge
  have h1 : (h_val - 2) * (s + 1) ≤ 24 * M := le_trans (Nat.mul_le_mul_right _ (by omega)) hb1
  have h1_z : ((h_val : ℤ) - 2) * ((s : ℤ) + 1) ≤ 24 * (M : ℤ) := by
    have hz : ((h_val - 2 : ℕ) : ℤ) * ((s + 1 : ℕ) : ℤ) ≤ 24 * (M : ℤ) := by exact_mod_cast h1
    have hsub : ((h_val - 2 : ℕ) : ℤ) = (h_val : ℤ) - 2 := by omega
    rw [hsub] at hz; push_cast at hz; exact hz
  have hm_z : 25000 * (M : ℤ) ≤ (h_val : ℤ) * (h_val : ℤ) := by exact_mod_cast hM1
  have hs_z : (M : ℤ) + (h_val : ℤ) ≤ (s : ℤ) * (s : ℤ) := by exact_mod_cast hsM
  have hH_z : (200000 : ℤ) ≤ (h_val : ℤ) := by exact_mod_cast hH200
  have hs_nn : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
  have hle : ((h_val : ℤ) - 2) * (s : ℤ) ≤ 24 * (M : ℤ) := by nlinarith
  have hsq1 : (((h_val : ℤ) - 2) * (s : ℤ)) ^ 2 ≤ (24 * (M : ℤ)) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (h_val : ℤ) - 2 by linarith) (show (0 : ℤ) ≤ s by linarith)]
  have hsq2 : 25000 * (24 * (M : ℤ)) ^ 2 ≤ 576 * (s : ℤ) ^ 2 * (h_val : ℤ) ^ 2 := by
    have ha : 25000 * (24 * (M : ℤ)) ^ 2 = 576 * (M : ℤ) * (25000 * (M : ℤ)) := by ring
    have hb : 576 * (M : ℤ) * (25000 * (M : ℤ)) ≤ 576 * (M : ℤ) * ((h_val : ℤ) * (h_val : ℤ)) :=
      mul_le_mul_of_nonneg_left hm_z (by linarith)
    have hc : 576 * (M : ℤ) * ((h_val : ℤ) * (h_val : ℤ)) ≤ 576 * ((s : ℤ) * (s : ℤ)) * ((h_val : ℤ) * (h_val : ℤ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hHH : 4 * ((h_val : ℤ) - 2) ^ 2 > (h_val : ℤ) ^ 2 := by nlinarith
  have hs2 : (1 : ℤ) ≤ (s : ℤ) ^ 2 := by nlinarith
  have hsq3 : 25000 * (((h_val : ℤ) - 2) * (s : ℤ)) ^ 2 > 576 * (s : ℤ) ^ 2 * (h_val : ℤ) ^ 2 := by nlinarith
  linarith

/-- **Phase 1 Complete Induction (`phase1_repair`):**
    Eliminates ALL ordinary–ordinary leave edges from `P` using at most `5 * m` operations (`≤ 3m`
    switches and `≤ 2m` insertions), maintaining total positive reserve deficit `≤ 14 * m`,
    every ordinary degree `≤ d`, and total ordinary degree sum weakly decreasing (`≤ 2 * m` cross
    edges at the end of Phase 1). -/
lemma phase1_repair {n : ℕ} (R_res T_cln : Finset (Fin n)) (H m s_rep d : ℕ)
    (hH_card : R_res.card = H) (hT_sub : T_cln ⊆ R_res)
    (hT_lo : H / 5 ≤ T_cln.card) (hT_hi : 5 * T_cln.card ≤ H)
    (hH_ge : 200000 ≤ H) (hm : 25000 * m ≤ H * H)
    (hs_lo : m + H ≤ s_rep * s_rep) (hs_hi : 140 * s_rep ≤ H) (hd : 100 * d ≤ H)
    {P₀ : Finset (Finset (Fin n))} (hP₀ : IsPartialSTS n P₀)
    (hres₀ : totalResDeficit R_res P₀ = 0)
    (hord₀ : ordOrdPairs R_res P₀ ≤ 2 * m)
    (htot₀ : totalOrdDeg R_res P₀ ≤ 2 * m)
    (hd₀ : ∀ v : Fin n, v ∉ R_res → (leaveNb P₀ v).card ≤ d)
    (hclean₀ : ∀ x ∈ T_cln, crossDeg R_res P₀ x = 0) :
    ∃ ops : List (RepairOp n),
      ValidOps P₀ ops ∧
      ops.length ≤ 5 * m ∧
      let P₁ := applyOps P₀ ops
      ordOrdPairs R_res P₁ = 0 ∧
      crossEdgeCount R_res P₁ ≤ 2 * m ∧
      totalResDeficit R_res P₁ ≤ 14 * m ∧
      (∀ v : Fin n, v ∉ R_res → (leaveNb P₁ v).card ≤ d) := by
  classical
  -- Inductive loop invariant tracking `k` remaining ordinary-ordinary pairs (`k = ordOrdPairs / 2`? No,
  -- track `e := ordOrdPairs R_res P` directly, decrementing by `≥ 2` per primary switch, and `steps` used!).
  -- Also track `posDef : Fin n → ℕ` (cumulative positive deficit increments, with `δ_x ≤ posDef x` and
  -- `∑_{x ∈ R_res} posDef x ≤ 14 * steps`!).
  suffices hind : ∀ (rem : ℕ) (P : Finset (Finset (Fin n))) (steps : ℕ) (posDef : Fin n → ℕ),
      IsPartialSTS n P →
      ordOrdPairs R_res P ≤ 2 * rem →
      steps + rem ≤ m →
      totalOrdDeg R_res P ≤ 2 * m →
      (∀ v : Fin n, v ∉ R_res → (leaveNb P v).card ≤ d) →
      (∀ x ∈ R_res, resDeficit R_res P x ≤ posDef x) →
      R_res.sum posDef ≤ 14 * steps →
      (∀ x ∈ T_cln, posDef x ≤ 10 * s_rep → crossDeg R_res P x = 0) →
      ∃ ops : List (RepairOp n),
        ValidOps P ops ∧
        ops.length ≤ 5 * rem ∧
        ordOrdPairs R_res (applyOps P ops) = 0 ∧
        crossEdgeCount R_res (applyOps P ops) ≤ 2 * m ∧
        totalResDeficit R_res (applyOps P ops) ≤ 14 * (steps + rem) ∧
        (∀ v : Fin n, v ∉ R_res → (leaveNb (applyOps P ops) v).card ≤ d) by
    obtain ⟨ops, hval, hlen, hord, hcross, hdef, hdeg⟩ :=
      hind m P₀ 0 (fun _ => 0) hP₀ hord₀ (by omega) htot₀ hd₀
        (fun x hx => by
          have : resDeficit R_res P₀ x ≤ totalResDeficit R_res P₀ :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
          omega)
        (by simp)
        (fun x hx _ => hclean₀ x hx)
    exact ⟨ops, hval, hlen, hord, hcross, by simpa using hdef, hdeg⟩
  intro rem
  induction rem with
  | zero =>
    intro P steps posDef hP hord _ htot hdeg hle hsum _
    have hord0 : ordOrdPairs R_res P = 0 := by omega
    refine ⟨[], hP, by simp, hord0, ?_, ?_, hdeg⟩
    · change crossEdgeCount R_res P ≤ 2 * m; have := totalOrdDeg_eq R_res P; omega
    · calc totalResDeficit R_res P = R_res.sum (resDeficit R_res P) := rfl
        _ ≤ R_res.sum posDef := Finset.sum_le_sum hle
        _ ≤ 14 * steps := hsum
        _ = 14 * (steps + 0) := by ring
  | succ rem ih =>
    intro P steps posDef hP hord hsm htot hdeg hle hsum hclean
    by_cases hord0 : ordOrdPairs R_res P = 0
    · refine ⟨[], hP, by simp, hord0, ?_, ?_, hdeg⟩
      · change crossEdgeCount R_res P ≤ 2 * m; have := totalOrdDeg_eq R_res P; omega
      · calc totalResDeficit R_res P ≤ R_res.sum posDef := Finset.sum_le_sum hle
          _ ≤ 14 * steps := hsum
          _ ≤ 14 * (steps + (rem + 1)) := by omega
    · -- Pick an ordinary–ordinary leave edge `u v`:
      have hex_uv : ∃ u ∈ Finset.univ \ R_res, ∃ v ∈ leaveNb P u \ R_res, True := by
        by_contra hnone; push Not at hnone
        have h0 : ordOrdPairs R_res P = 0 := Finset.sum_eq_zero fun u hu => by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv; exact hnone u hu v hv
        exact hord0 h0
      obtain ⟨u, huO', v, hv', _⟩ := hex_uv
      have huO : u ∉ R_res := (Finset.mem_sdiff.mp huO').2
      have hvO : v ∉ R_res := (Finset.mem_sdiff.mp hv').2
      have huv : (leaveGraph n P).Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hv').1
      -- Helper availability in `T_cln`: at least 3 vertices with `posDef x ≤ s_rep`!
      have hpos_sum_bound : R_res.sum posDef ≤ 14 * m := by omega
      have helig_card : 3 ≤ (T_cln.filter (fun x => posDef x ≤ s_rep)).card := by
        let bad := T_cln.filter (fun x => s_rep < posDef x)
        have hbad_sum : bad.card * (s_rep + 1) ≤ R_res.sum posDef := by
          calc bad.card * (s_rep + 1)
              = bad.sum (fun _ => s_rep + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ bad.sum posDef := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
            _ ≤ R_res.sum posDef := Finset.sum_le_sum_of_subset
                ((Finset.filter_subset _ _).trans hT_sub)
        -- Show `bad.card * (s_rep + 1) ≤ 14 * m` implies `bad.card + 3 ≤ T_cln.card`!
        have hbad_lt : bad.card + 3 ≤ T_cln.card := by
          -- `14 * m ≤ 14 * s_rep^2`, wait: `(14 * m)^2 ≤ 196 * m * (H^2 / 25000) < (H / 10)^2 * (m + H) ≤ (H/10)^2 * s_rep^2`!
          have h1 : (bad.card : ℕ) * (s_rep + 1) ≤ 14 * m := le_trans hbad_sum hpos_sum_bound
          have hsq : (bad.card * (s_rep + 1)) * (bad.card * (s_rep + 1)) ≤ (14 * m) * (14 * m) :=
            Nat.mul_le_mul h1 h1
          have h2 : (14 * m) * (14 * m) * 25000 ≤ 196 * (m * H * H) := by
            have := Nat.mul_le_mul_left (196 * m) hm; nlinarith
          have h3 : 196 * m * H * H ≤ 196 * (s_rep * s_rep) * H * H := by nlinarith
          -- So `bad.card^2 * 25000 ≤ 196 * H^2`, hence `bad.card * 10 ≤ H` (since `196 < 250 = 25000 / 100`)!
          have hbad10 : bad.card * 10 ≤ H := by
            by_contra hgt; push Not at hgt
            have hs_pos : 1 ≤ s_rep := by nlinarith
            have h4 : H * H < (bad.card * 10) * (bad.card * 10) := Nat.mul_lt_mul'' hgt hgt
            have h5 : (bad.card * (s_rep + 1)) * (bad.card * (s_rep + 1)) ≥
                bad.card * bad.card * (s_rep * s_rep) := by nlinarith
            nlinarith
          omega
        have hpart := Finset.card_filter_add_card_filter_not (s := T_cln) (p := fun x => posDef x ≤ s_rep)
        have hbad_eq : T_cln.filter (fun x => ¬posDef x ≤ s_rep) = bad := by
          ext x; simp [bad]
        rw [hbad_eq] at hpart
        omega
      obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp (by omega : 0 < (T_cln.filter (fun x => posDef x ≤ s_rep)).card)
      rcases Finset.mem_filter.mp hz_mem with ⟨hzT, hz_pos⟩
      have hzR : z ∈ R_res := hT_sub hzT
      have huz : u ≠ z := fun h => huO (h ▸ hzR)
      have hz_clean : crossDeg R_res P z = 0 := hclean z hzT (by omega)
      have hzv_not : ¬(leaveGraph n P).Adj z v := fun h => by
        have hmem : v ∈ leaveNb P z \ R_res :=
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hvO⟩
        have : 0 < crossDeg R_res P z := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      have hv_in_E : v ∈ symDiffEnds P u z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.1.symm, fun h => hvO (h ▸ hzR), by simp [huv, hzv_not]⟩
      -- Primary switch `op0 = switch u z v`!
      let op0 : RepairOp n := .switch u z v
      set P1 := elemSwitch P u z v
      set w := switchMate P u z v
      have hsw := elemSwitch_spec hP huz hv_in_E
      have hP1_sts : IsPartialSTS n P1 := hsw.1
      have hw_in_E : w ∈ symDiffEnds P u z := hsw.2.2.1
      have hw_nev : w ≠ v := hsw.2.2.2.1
      have hP1_adj : ∀ x y : Fin n, (leaveGraph n P1).Adj x y ↔
          if (x = u ∧ (y = v ∨ y = w)) ∨ (y = u ∧ (x = v ∨ x = w)) ∨
             (x = z ∧ (y = v ∨ y = w)) ∨ (y = z ∧ (x = v ∨ x = w))
          then ¬(leaveGraph n P).Adj x y else (leaveGraph n P).Adj x y := hsw.2.2.2.2.2.2
      rcases (Finset.mem_filter.mp hw_in_E).2 with ⟨hwu, hwz, hw_iff⟩
      -- Helper lemma: primary switch decreases `ordOrdPairs` by `≥ 2`, preserves `totalOrdDeg ≤ 2m` and `deg ≤ d`!
      have hP1_deg : ∀ x : Fin n, x ∉ R_res → (leaveNb P1 x).card ≤ (leaveNb P x).card := by
        intro x hxO
        by_cases hxu : x = u
        · subst x
          -- `u` loses `v`, and either loses `w` (if `Adj u w`) or gains `w` (if `¬Adj u w`):
          by_cases huw : (leaveGraph n P).Adj u w
          · have hsub : leaveNb P1 u ⊆ leaveNb P u := by
              intro y hy; have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
              rw [hP1_adj u y] at h1
              by_cases hyv : y = v ∨ y = w
              · rcases hyv with rfl | rfl <;> simp [huv, huw] at h1
              · simp [hyv, huz, huv.1, hwu.symm] at h1; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h1
            exact Finset.card_le_card hsub
          · have hsub : leaveNb P1 u = insert w ((leaveNb P u).erase v) := by
              ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
              rw [hP1_adj u y]
              by_cases hyw : y = w
              · subst y; simp [huw]
              · by_cases hyv : y = v
                · subst y; simp [hw_nev.symm, huv]
                · simp [hyw, hyv, huz, huv.1, hwu.symm]
            have hv_in_u : v ∈ leaveNb P u := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
            have hw_nin : w ∉ (leaveNb P u).erase v := fun hmem =>
              huw ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hmem).2)
            rw [hsub, Finset.card_insert_of_notMem hw_nin, Finset.card_erase_of_mem hv_in_u]
            have hpos := Finset.card_pos.mpr ⟨v, hv_in_u⟩; omega
        · by_cases hxv : x = v
          · subst x
            have hsub : leaveNb P1 v = insert z ((leaveNb P v).erase u) := by
              ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
              rw [hP1_adj v y]
              by_cases hyz : y = z
              · subst y; have hnz' : ¬(leaveGraph n P).Adj v z := fun h => hzv_not h.symm; simp [hnz']
              · by_cases hyu : y = u
                · subst y; simp [huz, huv.symm]
                · have hvz : v ≠ z := fun h => hvO (h ▸ hzR)
                  simp [hyz, hyu, hxu, hvz]
            have hu_in_v : u ∈ leaveNb P v := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm
            have hz_nin : z ∉ (leaveNb P v).erase u := fun hmem =>
              hzv_not ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hmem).2).symm
            rw [hsub, Finset.card_insert_of_notMem hz_nin, Finset.card_erase_of_mem hu_in_v]
            have hpos := Finset.card_pos.mpr ⟨u, hu_in_v⟩; omega
          · by_cases hxw : x = w
            · subst x
              -- `w ∉ R_res`, and `z` is clean so `¬Adj z w`, hence `Adj u w`!
              have hzw_not : ¬(leaveGraph n P).Adj z w := fun h => by
                have hmem : w ∈ leaveNb P z \ R_res :=
                  Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hxO⟩
                have : 0 < crossDeg R_res P z := Finset.card_pos.mpr ⟨w, hmem⟩
                omega
              have huw : (leaveGraph n P).Adj u w := hw_iff.mpr hzw_not
              have hsub : leaveNb P1 w = insert z ((leaveNb P w).erase u) := by
                ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
                rw [hP1_adj w y]
                by_cases hyz : y = z
                · subst y; have hnwz : ¬(leaveGraph n P).Adj w z := fun h => hzw_not h.symm; simp [hnwz]
                · by_cases hyu : y = u
                  · subst y; simp [huz, huw.symm]
                  · simp [hyz, hyu, hwu, hwz]
              have hu_in_w : u ∈ leaveNb P w := (SimpleGraph.mem_neighborFinset _ _ _).mpr huw.symm
              have hz_nin : z ∉ (leaveNb P w).erase u := fun hmem =>
                hzw_not ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hmem).2).symm
              rw [hsub, Finset.card_insert_of_notMem hz_nin, Finset.card_erase_of_mem hu_in_w]
              have hpos := Finset.card_pos.mpr ⟨u, hu_in_w⟩; omega
            · have heq : leaveNb P1 x = leaveNb P x := by
                ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset]; rw [hP1_adj x y]
                have hxz : x ≠ z := fun h => hxO (h ▸ hzR)
                simp [hxu, hxv, hxw, hxz]
              rw [heq]
      have hP1_tot : totalOrdDeg R_res P1 ≤ totalOrdDeg R_res P :=
        Finset.sum_le_sum fun x hx => hP1_deg x (Finset.mem_sdiff.mp hx).2
      have hP1_ord : ordOrdPairs R_res P1 + 2 ≤ ordOrdPairs R_res P := by
        -- For every `x ∈ O_ord`, `leaveNb P1 x \ R_res ⊆ leaveNb P x \ R_res`, AND `v ∈ leaveNb P u \ R_res`
        -- while `v ∉ leaveNb P1 u \ R_res`, AND `u ∈ leaveNb P v \ R_res` while `u ∉ leaveNb P1 v \ R_res`!
        have hsub : ∀ x ∈ Finset.univ \ R_res, leaveNb P1 x \ R_res ⊆ leaveNb P x \ R_res := by
          intro x hx y hy
          have hxO : x ∉ R_res := (Finset.mem_sdiff.mp hx).2
          rcases Finset.mem_sdiff.mp hy with ⟨hy1, hyO⟩
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1
          rw [hP1_adj x y] at hadj
          have hxz : x ≠ z := fun h => hxO (h ▸ hzR)
          have hyz : y ≠ z := fun h => hyO (h ▸ hzR)
          refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, hyO⟩
          by_cases h1 : (x = u ∧ (y = v ∨ y = w)) ∨ (y = u ∧ (x = v ∨ x = w))
          · have h1' : (x = u ∧ (y = v ∨ y = w)) ∨ (y = u ∧ (x = v ∨ x = w)) ∨
                (x = z ∧ (y = v ∨ y = w)) ∨ (y = z ∧ (x = v ∨ x = w)) := by
              rcases h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
            simp only [h1', ↓reduceIte] at hadj
            rcases h1 with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ <;> (subst x; subst y)
            · exact (hadj huv).elim
            · have hzw_not : ¬(leaveGraph n P).Adj z w := fun h => by
                have : 0 < crossDeg R_res P z := Finset.card_pos.mpr
                  ⟨w, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hyO⟩⟩
                omega
              exact (hadj (hw_iff.mpr hzw_not)).elim
            · exact (hadj huv.symm).elim
            · have hzw_not : ¬(leaveGraph n P).Adj z w := fun h => by
                have : 0 < crossDeg R_res P z := Finset.card_pos.mpr
                  ⟨w, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hxO⟩⟩
                omega
              exact (hadj (hw_iff.mpr hzw_not).symm).elim
          · have h2 : ¬((x = u ∧ (y = v ∨ y = w)) ∨ (y = u ∧ (x = v ∨ x = w)) ∨
                (x = z ∧ (y = v ∨ y = w)) ∨ (y = z ∧ (x = v ∨ x = w))) := by
              rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩)
              · exact h1 (Or.inl h)
              · exact h1 (Or.inr h)
              · exact hxz h
              · exact hyz h
            simp only [h2, ↓reduceIte] at hadj; exact hadj
        have hu_drop : (leaveNb P1 u \ R_res).card + 1 ≤ (leaveNb P u \ R_res).card := by
          have hmem : v ∈ leaveNb P u \ R_res :=
            Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hvO⟩
          have hnot : v ∉ leaveNb P1 u \ R_res := fun h => by
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp h).1
            rw [hP1_adj u v] at hadj; simp [huv] at hadj
          have hsub' : leaveNb P1 u \ R_res ⊆ (leaveNb P u \ R_res).erase v := by
            intro y hy; exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hy), hsub u huO' hy⟩
          have hle := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hmem] at hle
          have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        have hv_drop : (leaveNb P1 v \ R_res).card + 1 ≤ (leaveNb P v \ R_res).card := by
          have hmem : u ∈ leaveNb P v \ R_res :=
            Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm, huO⟩
          have hnot : u ∉ leaveNb P1 v \ R_res := fun h => by
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp h).1
            rw [hP1_adj v u] at hadj; simp [huv.symm] at hadj
          have hvO'' : v ∈ Finset.univ \ R_res := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvO⟩
          have hsub' : leaveNb P1 v \ R_res ⊆ (leaveNb P v \ R_res).erase u := by
            intro y hy; exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hy), hsub v hvO'' hy⟩
          have hle := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hmem] at hle
          have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
          omega
        have hvO'' : v ∈ Finset.univ \ R_res := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvO⟩
        have hrest : ((Finset.univ \ R_res).erase u |>.erase v).sum (fun x => (leaveNb P1 x \ R_res).card) ≤
            ((Finset.univ \ R_res).erase u |>.erase v).sum (fun x => (leaveNb P x \ R_res).card) :=
          Finset.sum_le_sum fun x hx =>
            Finset.card_le_card (hsub x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        have hv_in_er : v ∈ (Finset.univ \ R_res).erase u := Finset.mem_erase.mpr ⟨huv.1.symm, hvO''⟩
        unfold ordOrdPairs
        rw [← Finset.add_sum_erase _ _ huO', ← Finset.add_sum_erase _ _ hv_in_er,
            ← Finset.add_sum_erase _ _ huO', ← Finset.add_sum_erase _ _ hv_in_er]
        omega
      -- Helper: for `x ∈ R_res`, `P1` only changes `resDeficit` when `w ∈ R_res` and `x ∈ {z, w}` (by `≤ 1`)!
      have hP1_res : ∀ x ∈ R_res,
          resDeficit R_res P1 x ≤ resDeficit R_res P x +
            if w ∈ R_res ∧ (x = z ∨ x = w) then 1 else 0 := by
        intro x hxR
        rw [resDeficit_eq_card_missing R_res P1 hxR, resDeficit_eq_card_missing R_res P hxR]
        have hxu : x ≠ u := fun h => huO (h ▸ hxR)
        have hxv : x ≠ v := fun h => hvO (h ▸ hxR)
        by_cases hwR : w ∈ R_res
        · by_cases hxz : x = z
          · subst x
            have h1 := (card_filter_update_le (R_res.erase z) (fun y => ¬(leaveGraph n P).Adj z y)
              (fun y => ¬(leaveGraph n P1).Adj z y) ({w} : Finset (Fin n)) fun y hy hnot => by
                have hyw : y ≠ w := fun h => hnot (by simp [h])
                have hyR : y ∈ R_res := (Finset.mem_erase.mp hy).2
                have hyu : y ≠ u := fun h => huO (h ▸ hyR)
                have hyv : y ≠ v := fun h => hvO (h ▸ hyR)
                rw [hP1_adj z y]; simp [hxu, hxv, hyu, hyv, hyw, hwz.symm]).1
            simp only [hwR, true_or, and_self, ↓reduceIte, Finset.card_singleton] at h1 ⊢; omega
          · by_cases hxw : x = w
            · subst x
              have h1 := (card_filter_update_le (R_res.erase w) (fun y => ¬(leaveGraph n P).Adj w y)
                (fun y => ¬(leaveGraph n P1).Adj w y) ({z} : Finset (Fin n)) fun y hy hnot => by
                  have hyz : y ≠ z := fun h => hnot (by simp [h])
                  have hyR : y ∈ R_res := (Finset.mem_erase.mp hy).2
                  have hyu : y ≠ u := fun h => huO (h ▸ hyR)
                  have hyv : y ≠ v := fun h => hvO (h ▸ hyR)
                  rw [hP1_adj w y]; simp [hxu, hxv, hyu, hyv, hyz, hxz]).1
              simp only [hwR, or_true, and_self, ↓reduceIte, Finset.card_singleton] at h1 ⊢; omega
            · have heq : (R_res.erase x).filter (fun y => ¬(leaveGraph n P1).Adj x y) =
                  (R_res.erase x).filter (fun y => ¬(leaveGraph n P).Adj x y) := by
                ext y; simp only [Finset.mem_filter]
                by_cases hy : y ∈ R_res.erase x
                · have hyR : y ∈ R_res := (Finset.mem_erase.mp hy).2
                  have hyu : y ≠ u := fun h => huO (h ▸ hyR)
                  have hyv : y ≠ v := fun h => hvO (h ▸ hyR)
                  rw [hP1_adj x y]; simp [hy, hxu, hxv, hyu, hyv, hxz, hxw]
                · simp [hy]
              rw [heq]; simp [hxz, hxw]
        · have heq : (R_res.erase x).filter (fun y => ¬(leaveGraph n P1).Adj x y) =
              (R_res.erase x).filter (fun y => ¬(leaveGraph n P).Adj x y) := by
            ext y; simp only [Finset.mem_filter]
            by_cases hy : y ∈ R_res.erase x
            · have hyR : y ∈ R_res := (Finset.mem_erase.mp hy).2
              have hyu : y ≠ u := fun h => huO (h ▸ hyR)
              have hyv : y ≠ v := fun h => hvO (h ▸ hyR)
              have hxw : x ≠ w := fun h => hwR (h ▸ hxR)
              have hyw : y ≠ w := fun h => hwR (h ▸ hyR)
              rw [hP1_adj x y]; simp [hy, hxu, hxv, hyu, hyv, hxw, hyw]
            · simp [hy]
          rw [heq]; simp [hwR]
      -- Cross-edge check after `op0`:
      -- `zv` is ALWAYS a new cross edge at `z` in `P1`!
      have hzv_P1 : (leaveGraph n P1).Adj z v := by
        rw [hP1_adj z v]; simp [hzv_not]
      -- Pick two distinct clean unretired helpers `t₁, t₂ ∈ T_cln \ {z}` with `posDef ≤ s_rep` (we have ≥ 3 eligible!):
      have helig_ez : 2 ≤ ((T_cln.filter (fun x => posDef x ≤ s_rep)).erase z).card := by
        rw [Finset.card_erase_of_mem hz_mem]; omega
      obtain ⟨t₁, ht1_er, t₂, ht2_er, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((T_cln.filter (fun x => posDef x ≤ s_rep)).erase z).card)
      have ht1z : t₁ ≠ z := (Finset.mem_erase.mp ht1_er).1
      have ht2z : t₂ ≠ z := (Finset.mem_erase.mp ht2_er).1
      rcases Finset.mem_filter.mp (Finset.mem_erase.mp ht1_er).2 with ⟨ht1T, ht1_pos⟩
      rcases Finset.mem_filter.mp (Finset.mem_erase.mp ht2_er).2 with ⟨ht2T, ht2_pos⟩
      -- Note: in `P1`, which vertices of `T_cln` can have new cross edges?
      -- ONLY `z` (gains `zv`, and if `w ∉ R_res` also gains `zw`) and possibly `w` (if `w ∈ T_cln` and `Adj z w`, gains `wu`)!
      -- Wait: if `t₁ = w`, swap `t₁` and `t₂`! We have 2 distinct choices `t₁, t₂ ∈ T_cln \ {z}`, so at least one of them is `≠ w`!
      let t_clean1 : Fin n := if t₁ = w then t₂ else t₁
      have htc1_T : t_clean1 ∈ T_cln := by dsimp only [t_clean1]; split_ifs <;> assumption
      have htc1_pos : posDef t_clean1 ≤ s_rep := by dsimp only [t_clean1]; split_ifs <;> assumption
      have htc1_z : t_clean1 ≠ z := by dsimp only [t_clean1]; split_ifs <;> assumption
      have htc1_w : t_clean1 ≠ w := by dsimp only [t_clean1]; split_ifs with h; exact fun h2 => ht12 (h.trans h2.symm); exact h
      -- Show `t_clean1` is STILL clean in `P1` and has `resDeficit ≤ s_rep`:
      have htc1_clean_P1 : crossDeg R_res P1 t_clean1 = 0 := by
        unfold crossDeg
        have heq : leaveNb P1 t_clean1 \ R_res = leaveNb P t_clean1 \ R_res := by
          ext y; simp only [Finset.mem_sdiff, leaveNb, SimpleGraph.mem_neighborFinset]
          constructor <;> rintro ⟨hadj, hyO⟩ <;> refine ⟨?_, hyO⟩
          · rw [hP1_adj t_clean1 y] at hadj
            have h1 : t_clean1 ≠ u := fun h => huO (h ▸ hT_sub htc1_T)
            have h2 : t_clean1 ≠ v := fun h => hvO (h ▸ hT_sub htc1_T)
            have hyz : y ≠ z := fun h => hyO (h ▸ hzR)
            simpa [h1, h2, htc1_z, htc1_w, hyz] using hadj
          · rw [hP1_adj t_clean1 y]
            have h1 : t_clean1 ≠ u := fun h => huO (h ▸ hT_sub htc1_T)
            have h2 : t_clean1 ≠ v := fun h => hvO (h ▸ hT_sub htc1_T)
            have hyz : y ≠ z := fun h => hyO (h ▸ hzR)
            simpa [h1, h2, htc1_z, htc1_w, hyz] using hadj
        rw [heq]; exact hclean t_clean1 htc1_T (by omega)
      have htc1_def_P1 : resDeficit R_res P1 t_clean1 ≤ s_rep := by
        have h1 := hP1_res t_clean1 (hT_sub htc1_T)
        simp only [htc1_z, htc1_w, or_self, and_false, ↓reduceIte, add_zero] at h1
        exact le_trans h1 (le_trans (hle t_clean1 (hT_sub htc1_T)) htc1_pos)
      have hz_def_P1 : resDeficit R_res P1 z ≤ 10 * s_rep + 1 := by
        have h1 := hP1_res z hzR
        have h2 := hle z hzR
        split_ifs at h1 <;> omega
      -- Clean `zv` in `P1` using `t_clean1`!
      obtain ⟨op1, op2, p1, q1, hval12, hp1RT, hq1RT, hpq1, hdeg12, hord12, hcz_drop, hco_eq, hdef12⟩ :=
        phase1_clean_step R_res T_cln H s_rep d hH_card hT_sub hT_hi (by omega) (by omega) hd
          hP1_sts hzT htc1_T htc1_z.symm hvO hzv_P1 htc1_clean_P1 htc1_def_P1 hz_def_P1
          (le_trans (hP1_deg v hvO) (hdeg v hvO))
      set P2 := applyOps P1 [op1, op2]
      have hP2_sts : IsPartialSTS n P2 := (validOps_undo hval12).1
      -- Updated `posDef1` after `op0, op1, op2` (total increase `≤ 2 + 6 = 8`):
      let posDef1 : Fin n → ℕ := fun x => posDef x +
        (if w ∈ R_res ∧ (x = z ∨ x = w) then 1 else 0) +
        (if x = t_clean1 then 2 else 0) + (if x = z then 1 else 0) +
        (if x = p1 then 2 else 0) + (if x = q1 then 1 else 0)
      have hpos1_le : ∀ x ∈ R_res, resDeficit R_res P2 x ≤ posDef1 x := fun x hx => by
        have h1 := hdef12 x hx
        have h2 := hP1_res x hx
        have h3 := hle x hx
        dsimp only [posDef1]; omega
      have hpos1_sum : R_res.sum posDef1 ≤ 14 * steps + 8 := by
        dsimp only [posDef1]
        simp_rw [Finset.sum_add_distrib]
        have s1 : R_res.sum (fun x => if w ∈ R_res ∧ (x = z ∨ x = w) then (1 : ℕ) else 0) ≤ 2 := by
          by_cases hwR : w ∈ R_res
          · simp only [hwR, true_and]
            calc R_res.sum (fun x => if x = z ∨ x = w then 1 else 0)
                ≤ R_res.sum (fun x => (if x = z then 1 else 0) + (if x = w then 1 else 0)) :=
                  Finset.sum_le_sum fun x _ => by split_ifs <;> omega
              _ = R_res.sum (fun x => if x = z then 1 else 0) + R_res.sum (fun x => if x = w then 1 else 0) :=
                  Finset.sum_add_distrib
              _ ≤ 1 + 1 := by
                  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [hzR, hwR]
          · simp [hwR]
        have s2 : R_res.sum (fun x => if x = t_clean1 then 2 else 0) ≤ 2 := by
          rw [Finset.sum_ite_eq']; simp [hT_sub htc1_T]
        have s3 : R_res.sum (fun x => if x = z then 1 else 0) ≤ 1 := by
          rw [Finset.sum_ite_eq']; simp [hzR]
        have s4 : R_res.sum (fun x => if x = p1 then 2 else 0) ≤ 2 := by
          rw [Finset.sum_ite_eq']; simp [(Finset.mem_sdiff.mp hp1RT).1]
        have s5 : R_res.sum (fun x => if x = q1 then 1 else 0) ≤ 1 := by
          rw [Finset.sum_ite_eq']; simp [(Finset.mem_sdiff.mp hq1RT).1]
        have hsum' : ∑ x ∈ R_res, posDef x ≤ 14 * steps := hsum
        have s1' : ∑ x ∈ R_res, (if w ∈ R_res ∧ (x = z ∨ x = w) then (1 : ℕ) else 0) ≤ 2 := s1
        have s2' : ∑ x ∈ R_res, (if x = t_clean1 then (2 : ℕ) else 0) ≤ 2 := s2
        have s3' : ∑ x ∈ R_res, (if x = z then (1 : ℕ) else 0) ≤ 1 := s3
        have s4' : ∑ x ∈ R_res, (if x = p1 then (2 : ℕ) else 0) ≤ 2 := s4
        have s5' : ∑ x ∈ R_res, (if x = q1 then (1 : ℕ) else 0) ≤ 1 := s5
        omega
      -- Helper: cross degrees on `T_cln` in `P1`:
      have hP1_cross_z : crossDeg R_res P1 z = if w ∉ R_res then 2 else 1 := by
        unfold crossDeg
        have hnz : ∀ y', y' ∉ R_res → ¬(leaveGraph n P).Adj z y' := fun y' hy' h => by
          have : 0 < crossDeg R_res P z := Finset.card_pos.mpr
            ⟨y', Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hy'⟩⟩
          omega
        have hzv_ne : z ≠ v := fun h => hvO (h ▸ hzR)
        by_cases hwR : w ∈ R_res
        · simp only [hwR, not_true_eq_false, ↓reduceIte]
          have heq : leaveNb P1 z \ R_res = {v} := by
            ext y; simp only [Finset.mem_sdiff, leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hadj, hyO⟩
              rw [hP1_adj z y] at hadj
              have hyw : y ≠ w := fun h => hyO (h ▸ hwR)
              by_cases hyv : y = v
              · exact hyv
              · have hnot : ¬((z = u ∧ (y = v ∨ y = w)) ∨ (y = u ∧ (z = v ∨ z = w)) ∨
                    (z = z ∧ (y = v ∨ y = w)) ∨ (y = z ∧ (z = v ∨ z = w))) := by
                  rintro (⟨h, _⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩)
                  · exact huz h.symm
                  · exact hzv_ne h
                  · exact hwz h.symm
                  · exact hyv h
                  · exact hyw h
                  · exact hzv_ne h
                  · exact hwz h.symm
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hadj
                exact (hnz y hyO hadj).elim
            · rintro rfl; exact ⟨hzv_P1, hvO⟩
          rw [heq, Finset.card_singleton]
        · simp only [hwR, not_false_eq_true, ↓reduceIte]
          have heq : leaveNb P1 z \ R_res = {v, w} := by
            ext y; simp only [Finset.mem_sdiff, leaveNb, SimpleGraph.mem_neighborFinset,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hadj, hyO⟩
              rw [hP1_adj z y] at hadj
              by_cases hy : y = v ∨ y = w
              · exact hy
              · have hnot : ¬((z = u ∧ (y = v ∨ y = w)) ∨ (y = u ∧ (z = v ∨ z = w)) ∨
                    (z = z ∧ (y = v ∨ y = w)) ∨ (y = z ∧ (z = v ∨ z = w))) := by
                  rintro (⟨h, _⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩)
                  · exact huz h.symm
                  · exact hzv_ne h
                  · exact hwz h.symm
                  · exact hy h
                  · exact hzv_ne h
                  · exact hwz h.symm
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hadj
                exact (hnz y hyO hadj).elim
            · rintro (rfl | rfl)
              · exact ⟨hzv_P1, hvO⟩
              · refine ⟨?_, hwR⟩; rw [hP1_adj z w]; simp [hnz w hwR]
          rw [heq, Finset.card_pair hw_nev.symm]
      have hP1_cross_other : ∀ x ∈ T_cln, x ≠ z → x ≠ w →
          crossDeg R_res P1 x = crossDeg R_res P x := by
        intro x hxT hxz hxw
        unfold crossDeg
        have hxR : x ∈ R_res := hT_sub hxT
        have heq : leaveNb P1 x \ R_res = leaveNb P x \ R_res := by
          ext y; simp only [Finset.mem_sdiff, leaveNb, SimpleGraph.mem_neighborFinset]
          have hxu : x ≠ u := fun h => huO (h ▸ hxR)
          have hxv : x ≠ v := fun h => hvO (h ▸ hxR)
          constructor <;> rintro ⟨hadj, hyO⟩ <;> refine ⟨?_, hyO⟩
          · rw [hP1_adj x y] at hadj
            have hyz : y ≠ z := fun h => hyO (h ▸ hzR)
            simpa [hxu, hxv, hxz, hxw, hyz] using hadj
          · rw [hP1_adj x y]
            have hyz : y ≠ z := fun h => hyO (h ▸ hzR)
            simpa [hxu, hxv, hxz, hxw, hyz] using hadj
        rw [heq]
      -- Now check whether a SECOND cleaning is needed!
      -- Either `w ∉ R_res` (so `z` still has cross edge `z w` in `P2`), OR `w ∈ T_cln ∧ posDef1 w ≤ 10 * s_rep ∧ (leaveGraph n P2).Adj w u`!
      by_cases hneed2 : ∃ a₂ ∈ T_cln, posDef1 a₂ ≤ 10 * s_rep ∧ 0 < crossDeg R_res P2 a₂
      · -- There is at most ONE such vertex `a₂` (either `z` when `w ∉ R_res`, or `w` when `w ∈ T_cln` and `Adj z w`),
        -- and its cross degree is 1! Clean it using a fresh clean helper `t₂'`!
        obtain ⟨a₂, ha2T, ha2_pos, ha2_cross⟩ := hneed2
        have ha2_eq : a₂ = z ∨ a₂ = w := by
          by_contra hneither; push Not at hneither
          have h1 : crossDeg R_res P2 a₂ = crossDeg R_res P1 a₂ := hco_eq a₂ ha2T hneither.1
          have h2 : crossDeg R_res P1 a₂ = crossDeg R_res P a₂ :=
            hP1_cross_other a₂ ha2T hneither.1 hneither.2
          have h3 : posDef a₂ ≤ 10 * s_rep := by dsimp only [posDef1] at ha2_pos; omega
          have h4 := hclean a₂ ha2T h3
          omega
        -- Pick an uncovered cross neighbor `v₂ ∉ R_res` of `a₂` in `P2`:
        obtain ⟨v₂, hv2_mem⟩ := Finset.card_pos.mp ha2_cross
        have hv2O : v₂ ∉ R_res := (Finset.mem_sdiff.mp hv2_mem).2
        have ha2v2 : (leaveGraph n P2).Adj a₂ v₂ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hv2_mem).1
        -- Pick a fresh helper `t₂' ∈ T_cln \ {a₂, z, w}` with `posDef1 t₂' ≤ s_rep`!
        -- Wait: how many vertices of `T_cln` have `posDef1 x ≤ s_rep`? Still `≥ 4`!
        have helig2 : 4 ≤ (T_cln.filter (fun x => posDef1 x ≤ s_rep)).card := by
          let bad2 := T_cln.filter (fun x => s_rep < posDef1 x)
          have hbad2_sum : bad2.card * (s_rep + 1) ≤ R_res.sum posDef1 := by
            calc bad2.card * (s_rep + 1)
                = bad2.sum (fun _ => s_rep + 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ bad2.sum posDef1 := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
              _ ≤ R_res.sum posDef1 := Finset.sum_le_sum_of_subset
                  ((Finset.filter_subset _ _).trans hT_sub)
          have hsum2_m : R_res.sum posDef1 ≤ 14 * m := by omega
          have h1 : bad2.card * (s_rep + 1) ≤ 14 * m := le_trans hbad2_sum hsum2_m
          have hbad10 : bad2.card * 10 ≤ H := by
            have hs_pos : 1 ≤ s_rep := by
              by_contra h0; have hs0 : s_rep = 0 := by omega
              rw [hs0] at hs_lo; omega
            exact nat_bad10_le bad2.card s_rep m H hs_pos h1 hm hs_lo
          have hpart := Finset.card_filter_add_card_filter_not (s := T_cln) (p := fun x => posDef1 x ≤ s_rep)
          have hbad_eq : T_cln.filter (fun x => ¬posDef1 x ≤ s_rep) = bad2 := by ext x; simp [bad2]
          rw [hbad_eq] at hpart
          omega
        have hex_t2 : ∃ t₂' ∈ T_cln.filter (fun x => posDef1 x ≤ s_rep), t₂' ≠ z ∧ t₂' ≠ w ∧ t₂' ≠ a₂ := by
          let S_ok := (T_cln.filter (fun x => posDef1 x ≤ s_rep)) \ ({z, w, a₂} : Finset (Fin n))
          have hcard3 : ({z, w, a₂} : Finset (Fin n)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          have hpos : 0 < S_ok.card := by
            have hle_s := Finset.le_card_sdiff ({z, w, a₂} : Finset (Fin n))
              (T_cln.filter (fun x => posDef1 x ≤ s_rep))
            change _ ≤ S_ok.card at hle_s
            omega
          obtain ⟨t₂', ht₂'⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_sdiff.mp ht₂' with ⟨h1, h2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
          exact ⟨t₂', h1, h2.1, h2.2.1, h2.2.2⟩
        obtain ⟨t₂', ht2'_mem, ht2'z, ht2'w, ht2'a2⟩ := hex_t2
        rcases Finset.mem_filter.mp ht2'_mem with ⟨ht2'T, ht2'_pos⟩
        have ht2'_clean_P2 : crossDeg R_res P2 t₂' = 0 := by
          rw [hco_eq t₂' ht2'T ht2'z, hP1_cross_other t₂' ht2'T ht2'z ht2'w]
          apply hclean t₂' ht2'T; dsimp only [posDef1] at ht2'_pos; omega
        have ht2'_def_P2 : resDeficit R_res P2 t₂' ≤ s_rep :=
          le_trans (hpos1_le t₂' (hT_sub ht2'T)) ht2'_pos
        have ha2_def_P2 : resDeficit R_res P2 a₂ ≤ 10 * s_rep + 1 := by
          have := hpos1_le a₂ (hT_sub ha2T); omega
        obtain ⟨op3, op4, p2, q2, hval34, hp2RT, hq2RT, hpq2, hdeg34, hord34, ha2_drop, hco34, hdef34⟩ :=
          phase1_clean_step R_res T_cln H s_rep d hH_card hT_sub hT_hi (by omega) (by omega) hd
            hP2_sts ha2T ht2'T ht2'a2.symm hv2O ha2v2 ht2'_clean_P2 ht2'_def_P2 ha2_def_P2
            (by rw [hdeg12 v₂ hv2O]; exact le_trans (hP1_deg v₂ hv2O) (hdeg v₂ hv2O))
        set P3 := applyOps P2 [op3, op4]
        let posDef2 : Fin n → ℕ := fun x => posDef1 x +
          (if x = t₂' then 2 else 0) + (if x = a₂ then 1 else 0) +
          (if x = p2 then 2 else 0) + (if x = q2 then 1 else 0)
        have hpos2_le : ∀ x ∈ R_res, resDeficit R_res P3 x ≤ posDef2 x := fun x hx => by
          have h1 := hdef34 x hx; have h2 := hpos1_le x hx; dsimp only [posDef2]; omega
        have hpos2_sum : R_res.sum posDef2 ≤ 14 * (steps + 1) := by
          dsimp only [posDef2]; simp_rw [Finset.sum_add_distrib]
          have s2 : R_res.sum (fun x => if x = t₂' then 2 else 0) ≤ 2 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> omega
          have s3 : R_res.sum (fun x => if x = a₂ then 1 else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> omega
          have s4 : R_res.sum (fun x => if x = p2 then 2 else 0) ≤ 2 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> omega
          have s5 : R_res.sum (fun x => if x = q2 then 1 else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> omega
          have h1' : ∑ x ∈ R_res, posDef1 x ≤ 14 * steps + 8 := hpos1_sum
          have s2' : ∑ x ∈ R_res, (if x = t₂' then (2 : ℕ) else 0) ≤ 2 := s2
          have s3' : ∑ x ∈ R_res, (if x = a₂ then (1 : ℕ) else 0) ≤ 1 := s3
          have s4' : ∑ x ∈ R_res, (if x = p2 then (2 : ℕ) else 0) ≤ 2 := s4
          have s5' : ∑ x ∈ R_res, (if x = q2 then (1 : ℕ) else 0) ≤ 1 := s5
          omega
        -- Verify every unretired vertex `x ∈ T_cln` (`posDef2 x ≤ 10 * s_rep`) is clean in `P3`!
        have hclean_P3 : ∀ x ∈ T_cln, posDef2 x ≤ 10 * s_rep → crossDeg R_res P3 x = 0 := by
          intro x hxT hx_pos
          have hx_pos1 : posDef1 x ≤ 10 * s_rep := by dsimp only [posDef2] at hx_pos; omega
          have hx_pos0 : posDef x ≤ 10 * s_rep := by dsimp only [posDef1] at hx_pos1; omega
          by_cases hxa2 : x = a₂
          · subst x
            -- `crossDeg P2 a₂ = 1`, so `crossDeg P3 a₂ = 0`!
            rcases ha2_eq with rfl | rfl
            · -- `a₂ = z`: `crossDeg P1 z ≤ 2`, `crossDeg P2 z + 1 = crossDeg P1 z` ⇒ `crossDeg P2 z ≤ 1`!
              split_ifs at hP1_cross_z <;> omega
            · -- `a₂ = w ∈ T_cln`: `w ≠ z` (since `w ∈ symDiffEnds P u z`), `crossDeg P w = 0`,
              -- and `P1` adds at most 1 cross edge (`wu`) at `w`!
              have hcw0 : crossDeg R_res P w = 0 := hclean w hxT hx_pos0
              have hcw1 : crossDeg R_res P1 w ≤ 1 := by
                unfold crossDeg
                have hsub : leaveNb P1 w \ R_res ⊆ {u} := by
                  intro y hy; rcases Finset.mem_sdiff.mp hy with ⟨hy1, hyO⟩
                  have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1
                  rw [hP1_adj w y] at hadj
                  by_cases hyu : y = u
                  · exact Finset.mem_singleton.mpr hyu
                  · have hyz : y ≠ z := fun h => hyO (h ▸ hzR)
                    simp [hwu, hwz, hyu, hyz] at hadj
                    have : 0 < crossDeg R_res P w := Finset.card_pos.mpr
                      ⟨y, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hyO⟩⟩
                    omega
                exact (Finset.card_le_card hsub).trans (by simp)
              have hcw2 : crossDeg R_res P2 w = crossDeg R_res P1 w := hco_eq w hxT hwz
              omega
          · rw [hco34 x hxT hxa2]
            by_cases hxz : x = z
            · subst x
              -- Then `a₂ = w` (`w ∈ T_cln ⊆ R_res`), so `w ∈ R_res`, hence `crossDeg P1 z = 1`, `crossDeg P2 z = 0`!
              have hwR : w ∈ R_res := by
                rcases ha2_eq with h | rfl
                · exact (hxa2 h.symm).elim
                · exact hT_sub ha2T
              simp only [hwR, not_true_eq_false, ↓reduceIte] at hP1_cross_z
              omega
            · rw [hco_eq x hxT hxz]
              by_cases hxw : x = w
              · subst x
                -- Then `a₂ = z`, and we must show `crossDeg P1 w = 0`!
                -- Since `w ∈ T_cln ⊆ R_res`, `w ∉ R_res` is FALSE, so `crossDeg P1 z = 1`, `crossDeg P2 z = 0`
                -- contradicting `0 < crossDeg P2 a₂`!
                rcases ha2_eq with rfl | h
                · have hwR : w ∈ R_res := hT_sub hxT
                  simp only [hwR, not_true_eq_false, ↓reduceIte] at hP1_cross_z
                  omega
                · exact (hxa2 h.symm).elim
              · rw [hP1_cross_other x hxT hxz hxw]; exact hclean x hxT hx_pos0
        -- Apply IH to `P3`!
        have hP3_tot : totalOrdDeg R_res P3 ≤ 2 * m := by
          have h1 : totalOrdDeg R_res P3 = totalOrdDeg R_res P2 :=
            Finset.sum_congr rfl fun x hx => hdeg34 x (Finset.mem_sdiff.mp hx).2
          have h2 : totalOrdDeg R_res P2 = totalOrdDeg R_res P1 :=
            Finset.sum_congr rfl fun x hx => hdeg12 x (Finset.mem_sdiff.mp hx).2
          omega
        obtain ⟨ops_rest, hval_rest, hlen_rest, hord_rest, hcross_rest, hdef_rest, hdeg_rest⟩ :=
          ih P3 (steps + 1) posDef2 (validOps_undo hval34).1
            (by rw [hord34, hord12]; omega) (by omega) hP3_tot
            (fun v hvO => by rw [hdeg34 v hvO, hdeg12 v hvO]; exact le_trans (hP1_deg v hvO) (hdeg v hvO))
            hpos2_le hpos2_sum hclean_P3
        have hval_5 : ValidOps P [op0, op1, op2, op3, op4] := by
          have h012 : ValidOps P ([op0] ++ [op1, op2]) :=
            validOps_append ⟨⟨hP, huz, hv_in_E⟩, hP1_sts⟩ hval12
          exact validOps_append h012 hval34
        have happ_5 : applyOps P [op0, op1, op2, op3, op4] = P3 := rfl
        refine ⟨[op0, op1, op2, op3, op4] ++ ops_rest,
          validOps_append hval_5 (by rwa [happ_5]),
          by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          ?_, ?_, ?_, ?_⟩
        · change ordOrdPairs R_res (applyOps P3 ops_rest) = 0; exact hord_rest
        · change crossEdgeCount R_res (applyOps P3 ops_rest) ≤ 2 * m; exact hcross_rest
        · change totalResDeficit R_res (applyOps P3 ops_rest) ≤ 14 * (steps + (rem + 1))
          exact hdef_rest.trans (by omega)
        · exact hdeg_rest
      · -- No second cleaning needed! Every unretired vertex of `T_cln` is already clean in `P2`!
        push Not at hneed2
        have hclean_P2 : ∀ x ∈ T_cln, posDef1 x ≤ 10 * s_rep → crossDeg R_res P2 x = 0 :=
          fun x hxT hx_pos => Nat.eq_zero_of_le_zero (hneed2 x hxT hx_pos)
        have hP2_tot : totalOrdDeg R_res P2 ≤ 2 * m := by
          have h2 : totalOrdDeg R_res P2 = totalOrdDeg R_res P1 :=
            Finset.sum_congr rfl fun x hx => hdeg12 x (Finset.mem_sdiff.mp hx).2
          omega
        obtain ⟨ops_rest, hval_rest, hlen_rest, hord_rest, hcross_rest, hdef_rest, hdeg_rest⟩ :=
          ih P2 (steps + 1) posDef1 hP2_sts
            (by rw [hord12]; omega) (by omega) hP2_tot
            (fun v hvO => by rw [hdeg12 v hvO]; exact le_trans (hP1_deg v hvO) (hdeg v hvO))
            hpos1_le (by omega) hclean_P2
        have hval_3 : ValidOps P [op0, op1, op2] :=
          validOps_append (ops₁ := [op0]) (ops₂ := [op1, op2]) ⟨⟨hP, huz, hv_in_E⟩, hP1_sts⟩ hval12
        have happ_3 : applyOps P [op0, op1, op2] = P2 := rfl
        refine ⟨[op0, op1, op2] ++ ops_rest,
          validOps_append hval_3 (by rwa [happ_3]),
          by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          ?_, ?_, ?_, ?_⟩
        · change ordOrdPairs R_res (applyOps P2 ops_rest) = 0; exact hord_rest
        · change crossEdgeCount R_res (applyOps P2 ops_rest) ≤ 2 * m; exact hcross_rest
        · change totalResDeficit R_res (applyOps P2 ops_rest) ≤ 14 * (steps + (rem + 1))
          exact hdef_rest.trans (by omega)
        · exact hdeg_rest

/-! ### Part 4: Phase 2 — Deficit Balancing & Cross-Edge Pair Elimination -/

/-- Single deficit-balancing switch in Phase 2: given `r ∈ R_res` with `δ_r > 10 * s_rep` and
    `t ∈ R_res` with `δ_t + e_t ≤ s_rep`, switches 1 alternating path at `(r, t)` to reduce
    `excessPot R_res (10 * s_rep)` strictly by `≥ 1`, while keeping `totalResDeficit`,
    `ordOrdPairs`, `crossEdgeCount`, and every ordinary degree COMPLETELY UNCHANGED! -/
lemma phase2_deficit_step {n : ℕ} (R_res : Finset (Fin n)) (s_rep : ℕ) (hs_pos : 1 ≤ s_rep)
    {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    (hord0 : ordOrdPairs R_res P = 0)
    {r t : Fin n} (hrR : r ∈ R_res) (htR : t ∈ R_res)
    (hδr : 10 * s_rep < resDeficit R_res P r)
    (hδt : resDeficit R_res P t + crossDeg R_res P t ≤ s_rep) :
    ∃ op : RepairOp n,
      ValidOp P op ∧
      let P' := applyOp P op
      ordOrdPairs R_res P' = 0 ∧
      crossEdgeCount R_res P' = crossEdgeCount R_res P ∧
      totalResDeficit R_res P' = totalResDeficit R_res P ∧
      excessPot R_res (10 * s_rep) P' + 1 ≤ excessPot R_res (10 * s_rep) P ∧
      (∀ v : Fin n, v ∉ R_res → (leaveNb P' v).card = (leaveNb P v).card) := by
  classical
  have hrt : r ≠ t := fun h => by subst h; omega
  let E := symDiffEnds P r t
  let Pset := (leaveNb P t ∩ R_res) \ (leaveNb P r ∪ {r})
  let Bset := ((leaveNb P r ∩ R_res) \ (leaveNb P t ∪ {t})) ∪ (leaveNb P t \ R_res)
  have hPset_sub : Pset ⊆ E := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hw1, hw2⟩
    rcases Finset.mem_inter.mp hw1 with ⟨hwt, _⟩
    have hwt_adj : (leaveGraph n P).Adj t w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwt
    have hwr_not : ¬(leaveGraph n P).Adj r w := fun h =>
      hw2 (Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
    have hwr_ne : w ≠ r := fun h => hw2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr_ne, hwt_adj.1.symm, by simp [hwr_not, hwt_adj]⟩
  -- Lower bound `|Pset| ≥ δ_r - δ_t > 9 * s_rep`:
  have hPset_card : 9 * s_rep < Pset.card := by
    let Mr := (R_res.erase r).filter (fun y => ¬(leaveGraph n P).Adj r y)
    let Mt := (R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y)
    have hsub : Mr \ ({t} : Finset (Fin n)) ⊆ Pset ∪ Mt := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwMr, hwt_ne⟩
      rcases Finset.mem_filter.mp hwMr with ⟨hw_er, hnrw⟩
      rcases Finset.mem_erase.mp hw_er with ⟨hwr_ne, hwR⟩
      have hwt_ne' : w ≠ t := fun h => hwt_ne (Finset.mem_singleton.mpr h)
      by_cases htw : (leaveGraph n P).Adj t w
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr htw, hwR⟩, ?_⟩)
        simp only [Finset.mem_union, leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, not_or]
        exact ⟨hnrw, hwr_ne⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwt_ne', hwR⟩, htw⟩)
    -- Wait: what if `t ∈ Mr` (i.e. `¬Adj r t`)? Then `r ∈ Mt` too! So `Mt` actually loses `r`!
    -- Even simpler: `|Mr \ {t}| ≥ |Mr| - 1 ≥ 10*s_rep`, and `|Mt| ≤ s_rep` ⇒ `|Pset| ≥ 9*s_rep`?
    -- Wait: if `|Mr| = 10*s_rep + 1`, `|Mr \ {t}| ≥ 10*s_rep`, and if `t ∈ Mr` then `r ∈ Mt` AND `r ∉ Pset ∪ (Mt \ {r})`!
    have hsub' : Mr \ ({t} : Finset (Fin n)) ⊆ Pset ∪ (Mt \ ({r} : Finset (Fin n))) := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwMr, hwt_ne⟩
      rcases Finset.mem_filter.mp hwMr with ⟨hw_er, hnrw⟩
      rcases Finset.mem_erase.mp hw_er with ⟨hwr_ne, hwR⟩
      have hwt_ne' : w ≠ t := fun h => hwt_ne (Finset.mem_singleton.mpr h)
      by_cases htw : (leaveGraph n P).Adj t w
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr htw, hwR⟩, ?_⟩)
        simp only [Finset.mem_union, leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, not_or]
        exact ⟨hnrw, hwr_ne⟩
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwt_ne', hwR⟩, htw⟩,
           fun h => hwr_ne (Finset.mem_singleton.mp h)⟩)
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    have hrt_symm : (t ∈ Mr) ↔ (r ∈ Mt) := by
      simp [Mr, Mt, hrt, hrt.symm, hrR, htR, SimpleGraph.adj_comm]
    have hMr_eq := resDeficit_eq_card_missing R_res P hrR
    have hMt_eq := resDeficit_eq_card_missing R_res P htR
    by_cases htMr : t ∈ Mr
    · have hrMt : r ∈ Mt := hrt_symm.mp htMr
      have h1 : (Mr \ ({t} : Finset (Fin n))).card = Mr.card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem htMr]
      have h2 : (Mt \ ({r} : Finset (Fin n))).card = Mt.card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hrMt]
      have hpos1 : 1 ≤ Mr.card := Finset.card_pos.mpr ⟨t, htMr⟩
      have hpos2 : 1 ≤ Mt.card := Finset.card_pos.mpr ⟨r, hrMt⟩
      rw [h1, h2] at hle
      change resDeficit R_res P r = Mr.card at hMr_eq
      change resDeficit R_res P t = Mt.card at hMt_eq
      omega
    · have hrMt : r ∉ Mt := fun h => htMr (hrt_symm.mpr h)
      have h1 : (Mr \ ({t} : Finset (Fin n))).card = Mr.card := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem htMr]
      have h2 : (Mt \ ({r} : Finset (Fin n))).card = Mt.card := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hrMt]
      rw [h1, h2] at hle
      change resDeficit R_res P r = Mr.card at hMr_eq
      change resDeficit R_res P t = Mt.card at hMt_eq
      omega
  -- Upper bound `|Bset| ≤ δ_t + e_t ≤ s_rep`:
  have hBset_card : Bset.card ≤ s_rep := by
    have h1 : ((leaveNb P r ∩ R_res) \ (leaveNb P t ∪ {t})).card ≤ resDeficit R_res P t := by
      rw [resDeficit_eq_card_missing R_res P htR]
      apply Finset.card_le_card; intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hw1, hw2⟩
      have hwR : w ∈ R_res := (Finset.mem_inter.mp hw1).2
      have hwt_ne : w ≠ t := fun h => hw2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hntw : ¬(leaveGraph n P).Adj t w := fun h =>
        hw2 (Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwt_ne, hwR⟩, hntw⟩
    exact (Finset.card_union_le _ _).trans (by change _ + crossDeg R_res P t ≤ s_rep; omega)
  -- Escape bad set `Bset` via `asymmetric_pairing_escapes_bad`!
  obtain ⟨hMap, hInvol, _⟩ := switchMate_spec hP hrt
  obtain ⟨p, hp_mem, hq_eb⟩ :=
    asymmetric_pairing_escapes_bad E Pset Bset (switchMate P r t) hPset_sub hMap hInvol (by omega)
  set q := switchMate P r t p
  have hp_in_E : p ∈ E := hPset_sub hp_mem
  rcases Finset.mem_sdiff.mp hq_eb with ⟨hq_in_E, hq_notB⟩
  -- Execute `op = switch r t p`!
  let op : RepairOp n := .switch r t p
  set P' := elemSwitch P r t p
  have hsw := elemSwitch_spec hP hrt hp_in_E
  have hqp : q ≠ p := hsw.2.2.2.1
  have hP'_adj : ∀ x y : Fin n, (leaveGraph n P').Adj x y ↔
      if (x = r ∧ (y = p ∨ y = q)) ∨ (y = r ∧ (x = p ∨ x = q)) ∨
         (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q))
      then ¬(leaveGraph n P).Adj x y else (leaveGraph n P).Adj x y := hsw.2.2.2.2.2.2
  -- Extract properties of `p ∈ Pset`: `p ∈ R_res`, `Adj t p`, `¬Adj r p`, `p ≠ r`, `p ≠ t`:
  have hpR : p ∈ R_res := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp_mem).1).2
  have htp : (leaveGraph n P).Adj t p := (SimpleGraph.mem_neighborFinset _ _ _).mp
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp_mem).1).1
  have hnrp : ¬(leaveGraph n P).Adj r p := fun h =>
    (Finset.mem_sdiff.mp hp_mem).2 (Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
  have hpr : p ≠ r := fun h => (Finset.mem_sdiff.mp hp_mem).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hpt : p ≠ t := htp.1.symm
  -- Properties of `q ∈ E \ Bset`: EITHER (`q ∈ Pset`) OR (`q ∉ R_res ∧ Adj r q ∧ ¬Adj t q`)!
  rcases (Finset.mem_filter.mp hq_in_E).2 with ⟨hqr, hqt, hq_iff⟩
  have hq_cases : (q ∈ R_res ∧ (leaveGraph n P).Adj t q ∧ ¬(leaveGraph n P).Adj r q) ∨
      (q ∉ R_res ∧ (leaveGraph n P).Adj r q ∧ ¬(leaveGraph n P).Adj t q) := by
    by_cases hqR : q ∈ R_res
    · left
      have hnrq : ¬(leaveGraph n P).Adj r q := fun hrq => by
        have hntq : ¬(leaveGraph n P).Adj t q := hq_iff.mp hrq
        apply hq_notB
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hrq, hqR⟩, ?_⟩)
        simp only [Finset.mem_union, leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, not_or]
        exact ⟨hntq, hqt⟩
      have htq : (leaveGraph n P).Adj t q := by
        by_contra hntq; exact hnrq (hq_iff.mpr hntq)
      exact ⟨hqR, htq, hnrq⟩
    · right
      have hntq : ¬(leaveGraph n P).Adj t q := fun htq =>
        hq_notB (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr htq, hqR⟩))
      exact ⟨hqR, hq_iff.mpr hntq, hntq⟩
  -- Compute exact `resDeficit` change on EVERY `x ∈ R_res`!
  -- Off `{r, t}`, `resDeficit` is UNCHANGED (for `p`, `{r, p}` enters leave and `{t, p}` exits leave, net 0!
  -- Same for `q` when `q ∈ R_res`!).
  -- At `r`, `resDeficit` drops by `Δ ∈ {1, 2}` (by 2 if `q ∈ R_res`, by 1 if `q ∉ R_res`),
  -- and at `t`, `resDeficit` increases by the EXACT same `Δ`!
  let Δ : ℕ := if q ∈ R_res then 2 else 1
  have hdef_r : resDeficit R_res P' r + Δ = resDeficit R_res P r := by
    rw [resDeficit_eq_card_missing R_res P' hrR, resDeficit_eq_card_missing R_res P hrR]
    rcases hq_cases with ⟨hqR, _, hnrq⟩ | ⟨hqO, _, _⟩
    · simp only [Δ, hqR, ↓reduceIte]
      -- Missing set at `r` loses BOTH `p` and `q`:
      have heq : (R_res.erase r).filter (fun y => ¬(leaveGraph n P').Adj r y) =
          (((R_res.erase r).filter (fun y => ¬(leaveGraph n P).Adj r y)).erase p).erase q := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        rw [hP'_adj r y]
        by_cases hyq : y = q
        · subst y; simp [hnrq]
        · by_cases hyp : y = p
          · subst y; simp [hnrp]
          · simp [hyq, hyp, hrt, hpr.symm, hqr.symm]
      have hp_m : p ∈ (R_res.erase r).filter (fun y => ¬(leaveGraph n P).Adj r y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpr, hpR⟩, hnrp⟩
      have hq_m : q ∈ ((R_res.erase r).filter (fun y => ¬(leaveGraph n P).Adj r y)).erase p :=
        Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqr, hqR⟩, hnrq⟩⟩
      rw [heq, Finset.card_erase_of_mem hq_m, Finset.card_erase_of_mem hp_m]
      have hpos1 := Finset.card_pos.mpr ⟨q, hq_m⟩
      rw [Finset.card_erase_of_mem hp_m] at hpos1
      have hpos2 := Finset.card_pos.mpr ⟨p, hp_m⟩
      omega
    · simp only [Δ, hqO, ↓reduceIte]
      -- Missing set at `r` loses ONLY `p` (`q ∉ R_res`):
      have heq : (R_res.erase r).filter (fun y => ¬(leaveGraph n P').Adj r y) =
          ((R_res.erase r).filter (fun y => ¬(leaveGraph n P).Adj r y)).erase p := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        rw [hP'_adj r y]
        by_cases hyp : y = p
        · subst y; simp [hnrp]
        · constructor
          · rintro ⟨⟨hyr, hyR⟩, hnot⟩
            have hyq : y ≠ q := fun h => hqO (h ▸ hyR)
            have hnot' : ¬(leaveGraph n P).Adj r y := by simpa [hyp, hyq, hrt, hpr.symm, hqr.symm] using hnot
            exact ⟨hyp, ⟨hyr, hyR⟩, hnot'⟩
          · rintro ⟨_, ⟨hyr, hyR⟩, hnot⟩
            have hyq : y ≠ q := fun h => hqO (h ▸ hyR)
            refine ⟨⟨hyr, hyR⟩, ?_⟩
            simpa [hyp, hyq, hrt, hpr.symm, hqr.symm] using hnot
      have hp_m : p ∈ (R_res.erase r).filter (fun y => ¬(leaveGraph n P).Adj r y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpr, hpR⟩, hnrp⟩
      rw [heq, Finset.card_erase_of_mem hp_m]
      have hpos := Finset.card_pos.mpr ⟨p, hp_m⟩
      omega
  have hdef_t : resDeficit R_res P' t = resDeficit R_res P t + Δ := by
    rw [resDeficit_eq_card_missing R_res P' htR, resDeficit_eq_card_missing R_res P htR]
    rcases hq_cases with ⟨hqR, htq, _⟩ | ⟨hqO, _, _⟩
    · simp only [Δ, hqR, ↓reduceIte]
      have heq : (R_res.erase t).filter (fun y => ¬(leaveGraph n P').Adj t y) =
          insert q (insert p ((R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y))) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        rw [hP'_adj t y]
        by_cases hyq : y = q
        · subst y; simp [hqt, hqR, htq]
        · by_cases hyp : y = p
          · subst y; simp [hpt, hpR, htp]
          · simp [hyq, hyp, hrt.symm, hpt.symm, hqt.symm]
      have hp_nm : p ∉ (R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y) := fun h =>
        (Finset.mem_filter.mp h).2 htp
      have hq_nm : q ∉ insert p ((R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y)) := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hqp, fun h => (Finset.mem_filter.mp h).2 htq⟩
      rw [heq, Finset.card_insert_of_notMem hq_nm, Finset.card_insert_of_notMem hp_nm]
    · simp only [Δ, hqO, ↓reduceIte]
      have heq : (R_res.erase t).filter (fun y => ¬(leaveGraph n P').Adj t y) =
          insert p ((R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        rw [hP'_adj t y]
        by_cases hyp : y = p
        · subst y; simp [hpt, hpR, htp]
        · constructor
          · rintro ⟨⟨hyt, hyR⟩, hnot⟩
            have hyq : y ≠ q := fun h => hqO (h ▸ hyR)
            have hnot' : ¬(leaveGraph n P).Adj t y := by simpa [hyp, hyq, hrt.symm, hpt.symm, hqt.symm] using hnot
            exact Or.inr ⟨⟨hyt, hyR⟩, hnot'⟩
          · rintro (h | ⟨⟨hyt, hyR⟩, hnot⟩)
            · exact (hyp h).elim
            · have hyq : y ≠ q := fun h => hqO (h ▸ hyR)
              refine ⟨⟨hyt, hyR⟩, ?_⟩
              simpa [hyp, hyq, hrt.symm, hpt.symm, hqt.symm] using hnot
      have hp_nm : p ∉ (R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y) := fun h =>
        (Finset.mem_filter.mp h).2 htp
      rw [heq, Finset.card_insert_of_notMem hp_nm]
  have hdef_other : ∀ x ∈ R_res, x ≠ r → x ≠ t → resDeficit R_res P' x = resDeficit R_res P x := by
    intro x hxR hxr hxt
    rw [resDeficit_eq_card_missing R_res P' hxR, resDeficit_eq_card_missing R_res P hxR]
    by_cases hxp : x = p
    · subst x
      -- At `p`, `r` leaves the missing set and `t` enters the missing set!
      have heq : (R_res.erase p).filter (fun y => ¬(leaveGraph n P').Adj p y) =
          insert t (((R_res.erase p).filter (fun y => ¬(leaveGraph n P).Adj p y)).erase r) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        rw [hP'_adj p y]
        by_cases hyt : y = t
        · subst y; simp [hpt.symm, htR, htp.symm]
        · by_cases hyr : y = r
          · subst y; have hnpr : ¬(leaveGraph n P).Adj p r := fun h => hnrp h.symm; simp [hnpr, hrt]
          · simp [hyt, hyr, hpr, hpt]
      have hr_in : r ∈ (R_res.erase p).filter (fun y => ¬(leaveGraph n P).Adj p y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpr.symm, hrR⟩, fun h => hnrp h.symm⟩
      have ht_nin : t ∉ ((R_res.erase p).filter (fun y => ¬(leaveGraph n P).Adj p y)).erase r := fun h =>
        (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 htp.symm
      rw [heq, Finset.card_insert_of_notMem ht_nin, Finset.card_erase_of_mem hr_in,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hr_in⟩)]
    · by_cases hxq : x = q
      · subst x
        rcases hq_cases with ⟨hqR, htq, hnrq⟩ | ⟨hqO, _, _⟩
        · have heq : (R_res.erase q).filter (fun y => ¬(leaveGraph n P').Adj q y) =
              insert t (((R_res.erase q).filter (fun y => ¬(leaveGraph n P).Adj q y)).erase r) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            rw [hP'_adj q y]
            by_cases hyt : y = t
            · subst y; simp [hqt.symm, htR, htq.symm]
            · by_cases hyr : y = r
              · subst y; have hnqr : ¬(leaveGraph n P).Adj q r := fun h => hnrq h.symm; simp [hnqr, hrt]
              · simp [hyt, hyr, hqr, hqt]
          have hr_in : r ∈ (R_res.erase q).filter (fun y => ¬(leaveGraph n P).Adj q y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqr.symm, hrR⟩, fun h => hnrq h.symm⟩
          have ht_nin : t ∉ ((R_res.erase q).filter (fun y => ¬(leaveGraph n P).Adj q y)).erase r := fun h =>
            (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 htq.symm
          rw [heq, Finset.card_insert_of_notMem ht_nin, Finset.card_erase_of_mem hr_in,
            Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hr_in⟩)]
        · exact (hqO hxR).elim
      · have heq : (R_res.erase x).filter (fun y => ¬(leaveGraph n P').Adj x y) =
            (R_res.erase x).filter (fun y => ¬(leaveGraph n P).Adj x y) := by
          ext y; simp only [Finset.mem_filter]
          rw [hP'_adj x y]
          have hnot : ¬((x = r ∧ (y = p ∨ y = q)) ∨ (y = r ∧ (x = p ∨ x = q)) ∨
              (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q))) := by
            rintro (⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨_, h | h⟩) <;> contradiction
          simp only [hnot, ↓reduceIte]
        rw [heq]
  -- Ordinary degrees are UNCHANGED (every `v ∉ R_res` is off `{r, t}` and `swapComponent_degree_off_anchors` applies!):
  have hord_deg : ∀ v : Fin n, v ∉ R_res → (leaveNb P' v).card = (leaveNb P v).card := by
    intro v hvO
    by_cases hvq : v = q
    · subst v
      rcases hq_cases with ⟨hqR, _, _⟩ | ⟨_, hrq, hntq⟩
      · exact (hvO hqR).elim
      · have heq : leaveNb P' q = insert t ((leaveNb P q).erase r) := by
          ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
          rw [hP'_adj q y]
          by_cases hyt : y = t
          · subst y; have hnqt : ¬(leaveGraph n P).Adj q t := fun h => hntq h.symm; simp [hnqt]
          · by_cases hyr : y = r
            · subst y; simp [hrt, hrq.symm]
            · simp [hyt, hyr, hqr, hqt]
        have hr_in : r ∈ leaveNb P q := (SimpleGraph.mem_neighborFinset _ _ _).mpr hrq.symm
        have ht_nin : t ∉ (leaveNb P q).erase r := fun h =>
          hntq ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp h).2).symm
        rw [heq, Finset.card_insert_of_notMem ht_nin, Finset.card_erase_of_mem hr_in,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hr_in⟩)]
    · have heq : leaveNb P' v = leaveNb P v := by
        ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset]; rw [hP'_adj v y]
        have h1 : v ≠ r := fun h => hvO (h ▸ hrR)
        have h2 : v ≠ t := fun h => hvO (h ▸ htR)
        have h3 : v ≠ p := fun h => hvO (h ▸ hpR)
        simp [h1, h2, h3, hvq]
      rw [heq]
  -- Ord-ord pairs remain 0 (no edges inside `O_ord` change!):
  have hord0' : ordOrdPairs R_res P' = 0 := by
    rw [← hord0]; unfold ordOrdPairs
    apply Finset.sum_congr rfl; intro u hu
    have huO : u ∉ R_res := (Finset.mem_sdiff.mp hu).2
    have heq : leaveNb P' u \ R_res = leaveNb P u \ R_res := by
      ext y; simp only [Finset.mem_sdiff, leaveNb, SimpleGraph.mem_neighborFinset]
      have h1 : u ≠ r := fun h => huO (h ▸ hrR)
      have h2 : u ≠ t := fun h => huO (h ▸ htR)
      constructor <;> rintro ⟨hadj, hyO⟩ <;> refine ⟨?_, hyO⟩
      · rw [hP'_adj u y] at hadj
        have h3 : y ≠ r := fun h => hyO (h ▸ hrR)
        have h4 : y ≠ t := fun h => hyO (h ▸ htR)
        simpa [h1, h2, h3, h4] using hadj
      · rw [hP'_adj u y]
        have h3 : y ≠ r := fun h => hyO (h ▸ hrR)
        have h4 : y ≠ t := fun h => hyO (h ▸ htR)
        simpa [h1, h2, h3, h4] using hadj
    rw [heq]
  have hcross' : crossEdgeCount R_res P' = crossEdgeCount R_res P := by
    have h1 := totalOrdDeg_eq R_res P'
    have h2 := totalOrdDeg_eq R_res P
    have h3 : totalOrdDeg R_res P' = totalOrdDeg R_res P :=
      Finset.sum_congr rfl fun v hv => hord_deg v (Finset.mem_sdiff.mp hv).2
    omega
  -- Split sums on `R_res` into `r`, `t`, and `(R_res.erase r).erase t`:
  have ht_in_er : t ∈ R_res.erase r := Finset.mem_erase.mpr ⟨hrt.symm, htR⟩
  have htot_def' : totalResDeficit R_res P' = totalResDeficit R_res P := by
    unfold totalResDeficit
    rw [← Finset.add_sum_erase _ _ hrR, ← Finset.add_sum_erase _ _ ht_in_er,
        ← Finset.add_sum_erase _ _ hrR, ← Finset.add_sum_erase _ _ ht_in_er]
    have hrest : ((R_res.erase r).erase t).sum (resDeficit R_res P') =
        ((R_res.erase r).erase t).sum (resDeficit R_res P) :=
      Finset.sum_congr rfl fun x hx =>
        hdef_other x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    rw [hrest]; linarith [hdef_r, hdef_t]
  have hexcess' : excessPot R_res (10 * s_rep) P' + 1 ≤ excessPot R_res (10 * s_rep) P := by
    unfold excessPot
    rw [← Finset.add_sum_erase _ _ hrR, ← Finset.add_sum_erase _ _ ht_in_er,
        ← Finset.add_sum_erase _ _ hrR, ← Finset.add_sum_erase _ _ ht_in_er]
    have hrest : ((R_res.erase r).erase t).sum (fun x => resDeficit R_res P' x - 10 * s_rep) =
        ((R_res.erase r).erase t).sum (fun x => resDeficit R_res P x - 10 * s_rep) :=
      Finset.sum_congr rfl fun x hx => by
        rw [hdef_other x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)]
    rw [hrest]
    have hΔ_le : Δ ≤ 2 := by dsimp only [Δ]; split_ifs <;> omega
    have hΔ_ge : 1 ≤ Δ := by dsimp only [Δ]; split_ifs <;> omega
    omega
  exact ⟨op, ⟨hP, hrt, hp_in_E⟩, hord0', hcross', htot_def', hexcess', hord_deg⟩

/-- Iterated deficit balancing in Phase 2: reduces `excessPot R_res (10 * s_rep)` to `0` in at most
    `excessPot R_res (10 * s_rep) P` steps! -/
lemma phase2_balance_all {n : ℕ} (R_res : Finset (Fin n)) (H m s_rep : ℕ)
    (hH_card : R_res.card = H) (hH_ge : 200000 ≤ H) (hm : 25000 * m ≤ H * H)
    (hs_lo : m + H ≤ s_rep * s_rep) (hs_pos : 1 ≤ s_rep)
    {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    (hord0 : ordOrdPairs R_res P = 0)
    (hcross : crossEdgeCount R_res P ≤ 2 * m)
    (hdef : totalResDeficit R_res P ≤ 22 * m) :
    ∃ ops : List (RepairOp n),
      ValidOps P ops ∧
      ops.length ≤ excessPot R_res (10 * s_rep) P ∧
      let P' := applyOps P ops
      ordOrdPairs R_res P' = 0 ∧
      crossEdgeCount R_res P' = crossEdgeCount R_res P ∧
      totalResDeficit R_res P' = totalResDeficit R_res P ∧
      excessPot R_res (10 * s_rep) P' = 0 ∧
      (∀ v : Fin n, v ∉ R_res → (leaveNb P' v).card = (leaveNb P v).card) := by
  classical
  suffices hind : ∀ (k : ℕ) (P : Finset (Finset (Fin n))),
      IsPartialSTS n P →
      ordOrdPairs R_res P = 0 →
      crossEdgeCount R_res P ≤ 2 * m →
      totalResDeficit R_res P ≤ 22 * m →
      excessPot R_res (10 * s_rep) P ≤ k →
      ∃ ops : List (RepairOp n),
        ValidOps P ops ∧
        ops.length ≤ k ∧
        ordOrdPairs R_res (applyOps P ops) = 0 ∧
        crossEdgeCount R_res (applyOps P ops) = crossEdgeCount R_res P ∧
        totalResDeficit R_res (applyOps P ops) = totalResDeficit R_res P ∧
        excessPot R_res (10 * s_rep) (applyOps P ops) = 0 ∧
        (∀ v : Fin n, v ∉ R_res → (leaveNb (applyOps P ops) v).card = (leaveNb P v).card) by
    exact hind (excessPot R_res (10 * s_rep) P) P hP hord0 hcross hdef le_rfl
  intro k
  induction k with
  | zero =>
    intro P hP hord0 _ _ hk
    exact ⟨[], hP, by simp, hord0, rfl, rfl, Nat.eq_zero_of_le_zero hk, fun _ _ => rfl⟩
  | succ k ih =>
    intro P hP hord0 hcross hdef hk
    by_cases h0 : excessPot R_res (10 * s_rep) P = 0
    · exact ⟨[], hP, by simp, hord0, rfl, rfl, h0, fun _ _ => rfl⟩
    · have hex_r : ∃ r ∈ R_res, 10 * s_rep < resDeficit R_res P r := by
        by_contra hnone; push Not at hnone
        have : excessPot R_res (10 * s_rep) P = 0 := Finset.sum_eq_zero fun x hx => by
          have := hnone x hx; omega
        exact h0 this
      obtain ⟨r, hrR, hδr⟩ := hex_r
      -- Existence of helper `t ∈ R_res` with `δ_t + e_t ≤ s_rep`:
      have hex_t : ∃ t ∈ R_res, resDeficit R_res P t + crossDeg R_res P t ≤ s_rep := by
        let bad := R_res.filter (fun x => s_rep < resDeficit R_res P x + crossDeg R_res P x)
        have hbad_sum : bad.card * (s_rep + 1) ≤ 24 * m := by
          calc bad.card * (s_rep + 1)
              = bad.sum (fun _ => s_rep + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ bad.sum (fun x => resDeficit R_res P x + crossDeg R_res P x) :=
                Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
            _ ≤ R_res.sum (fun x => resDeficit R_res P x + crossDeg R_res P x) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = totalResDeficit R_res P + crossEdgeCount R_res P := Finset.sum_add_distrib
            _ ≤ 24 * m := by omega
        have hbad_lt : bad.card < H := by
          by_contra hge; push Not at hge
          have h1 : H * (s_rep + 1) ≤ 24 * m := le_trans (Nat.mul_le_mul_right _ hge) hbad_sum
          have h2 : H * H * (s_rep * s_rep) ≤ (24 * m) * (24 * m) := by nlinarith
          have h3 : (24 * m) * (24 * m) * 25000 ≤ 576 * m * H * H := by
            have := Nat.mul_le_mul_left (576 * m) hm; nlinarith
          have h4 : 576 * m * H * H ≤ 576 * (s_rep * s_rep) * H * H := by nlinarith
          nlinarith
        have hpart := Finset.card_filter_add_card_filter_not (s := R_res)
          (p := fun x => resDeficit R_res P x + crossDeg R_res P x ≤ s_rep)
        have hbad_eq : R_res.filter (fun x => ¬resDeficit R_res P x + crossDeg R_res P x ≤ s_rep) = bad := by
          ext x; simp [bad]
        rw [hbad_eq, hH_card] at hpart
        obtain ⟨t, ht⟩ := Finset.card_pos.mp
          (by omega : 0 < (R_res.filter (fun x => resDeficit R_res P x + crossDeg R_res P x ≤ s_rep)).card)
        exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
      obtain ⟨t, htR, hδt⟩ := hex_t
      obtain ⟨op, hvop, hord', hcross', hdef', hex', hdeg'⟩ :=
        phase2_deficit_step R_res s_rep hs_pos hP hord0 hrR htR hδr hδt
      obtain ⟨ops_rest, hv_rest, hlen_rest, hord_r, hcross_r, hdef_r, hex_r', hdeg_r⟩ :=
        ih (applyOp P op) (validOp_undo hvop).1 hord' (by omega) (by omega) (by omega)
      refine ⟨op :: ops_rest, ⟨hvop, hv_rest⟩, by simp; omega, hord_r, hcross_r.trans hcross',
        hdef_r.trans hdef', hex_r', fun v hvO => (hdeg_r v hvO).trans (hdeg' v hvO)⟩

/-- Single cross-edge pair elimination step in Phase 2: given `v ∈ O_ord` with two distinct reserve
    neighbors `a, b ∈ U(v) ∩ R_res` and helper `t ∈ R_res \ {a, b}` with `δ_t + e_t ≤ s_rep`,
    when `excessPot = 0` (`∀ x ∈ R_res, δ_x ≤ 10 * s_rep`), executes 1 switch + 2 insertions
    (3 operations) eliminating `{v, a}` and `{v, b}`, reducing `crossEdgeCount` by 2, keeping
    `ordOrdPairs = 0`, weakly decreasing all ordinary degrees, and increasing `totalResDeficit`
    and `excessPot` by at most `8`. -/
lemma phase2_pair_step {n : ℕ} (R_res : Finset (Fin n)) (H s_rep d : ℕ)
    (hH_card : R_res.card = H) (hH_ge : 200000 ≤ H) (hs_hi : 140 * s_rep ≤ H) (hd : 100 * d ≤ H)
    {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P)
    (hord0 : ordOrdPairs R_res P = 0)
    (hbal : ∀ x ∈ R_res, resDeficit R_res P x ≤ 10 * s_rep)
    {v a b t : Fin n} (hvO : v ∉ R_res)
    (haR : a ∈ R_res) (hbR : b ∈ R_res) (htR : t ∈ R_res)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (hva : (leaveGraph n P).Adj v a) (hvb : (leaveGraph n P).Adj v b)
    (hdv : (leaveNb P v).card ≤ d)
    (hδt : resDeficit R_res P t + crossDeg R_res P t ≤ s_rep) :
    ∃ (op1 op2 op3 : RepairOp n),
      ValidOps P [op1, op2, op3] ∧
      let P' := applyOps P [op1, op2, op3]
      ordOrdPairs R_res P' = 0 ∧
      crossEdgeCount R_res P' + 2 = crossEdgeCount R_res P ∧
      totalResDeficit R_res P' ≤ totalResDeficit R_res P + 8 ∧
      excessPot R_res (10 * s_rep) P' ≤ 8 ∧
      (∀ u : Fin n, u ∉ R_res → (leaveNb P' u).card ≤ (leaveNb P u).card) := by
  classical
  have hvt : v ≠ t := fun h => hvO (h ▸ htR)
  let E := symDiffEnds P v t
  let Pset := (((R_res ∩ leaveNb P t) ∩ leaveNb P a) ∩ leaveNb P b) \ leaveNb P v
  have hPset_sub : Pset ⊆ E := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hw1, hwnv⟩
    rcases Finset.mem_inter.mp hw1 with ⟨hw2, _⟩
    rcases Finset.mem_inter.mp hw2 with ⟨hw3, _⟩
    rcases Finset.mem_inter.mp hw3 with ⟨hwR, hwt⟩
    have hwt_adj : (leaveGraph n P).Adj t w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwt
    have hwv_not : ¬(leaveGraph n P).Adj v w := fun h =>
      hwnv ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hvO (h ▸ hwR), hwt_adj.1.symm,
      by simp [hwv_not, hwt_adj]⟩
  have hPset_card : H ≤ Pset.card + 21 * s_rep + d + 3 := by
    let Mt := (R_res.erase t).filter (fun y => ¬(leaveGraph n P).Adj t y)
    let Ma := (R_res.erase a).filter (fun y => ¬(leaveGraph n P).Adj a y)
    let Mb := (R_res.erase b).filter (fun y => ¬(leaveGraph n P).Adj b y)
    have hcover : R_res ⊆ Pset ∪ ({t, a, b} : Finset (Fin n)) ∪ Mt ∪ Ma ∪ Mb ∪ leaveNb P v := by
      intro w hwR
      by_cases hwtab : w = t ∨ w = a ∨ w = b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hwtab])))))
      · push Not at hwtab
        by_cases hwt : (leaveGraph n P).Adj t w
        · by_cases hwa : (leaveGraph n P).Adj a w
          · by_cases hwb : (leaveGraph n P).Adj b w
            · by_cases hwv : w ∈ leaveNb P v
              · exact Finset.mem_union_right _ hwv
              · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
                  ⟨Finset.mem_inter.mpr ⟨hwR, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwt⟩,
                   (SimpleGraph.mem_neighborFinset _ _ _).mpr hwa⟩,
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hwb⟩, hwv⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwtab.2.2, hwR⟩, hwb⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwtab.2.1, hwR⟩, hwa⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwtab.1, hwR⟩, hwt⟩))))
    have hle1 := Finset.card_le_card hcover
    have hle2 := Finset.card_union_le (Pset ∪ ({t, a, b} : Finset (Fin n)) ∪ Mt ∪ Ma ∪ Mb) (leaveNb P v)
    have hle3 := Finset.card_union_le (Pset ∪ ({t, a, b} : Finset (Fin n)) ∪ Mt ∪ Ma) Mb
    have hle4 := Finset.card_union_le (Pset ∪ ({t, a, b} : Finset (Fin n)) ∪ Mt) Ma
    have hle5 := Finset.card_union_le (Pset ∪ ({t, a, b} : Finset (Fin n))) Mt
    have hle6 := Finset.card_union_le Pset ({t, a, b} : Finset (Fin n))
    have h3 : ({t, a, b} : Finset (Fin n)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    rw [hH_card] at hle1
    have hMt_eq := resDeficit_eq_card_missing R_res P htR
    have hMa_eq := resDeficit_eq_card_missing R_res P haR
    have hMb_eq := resDeficit_eq_card_missing R_res P hbR
    change resDeficit R_res P t = Mt.card at hMt_eq
    change resDeficit R_res P a = Ma.card at hMa_eq
    change resDeficit R_res P b = Mb.card at hMb_eq
    have hba := hbal a haR; have hbb := hbal b hbR
    omega
  have hE_card : E.card ≤ H + s_rep + d := by
    have hE_sub : E ⊆ R_res ∪ (leaveNb P t \ R_res) ∪ leaveNb P v := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨_, _, hiff⟩
      by_cases hwv : (leaveGraph n P).Adj v w
      · exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hwv)
      · have hwt : (leaveGraph n P).Adj t w := by tauto
        by_cases hwR : w ∈ R_res
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwR)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwt, hwR⟩))
    have hle1 := Finset.card_le_card hE_sub
    have hle2 := Finset.card_union_le (R_res ∪ (leaveNb P t \ R_res)) (leaveNb P v)
    have hle3 := Finset.card_union_le R_res (leaveNb P t \ R_res)
    rw [hH_card] at hle3
    change (R_res ∪ (leaveNb P t \ R_res)).card ≤ H + crossDeg R_res P t at hle3
    omega
  have hMaj : E.card < 2 * Pset.card := by omega
  obtain ⟨hMap, hInvol, hNoFix⟩ := switchMate_spec hP hvt
  obtain ⟨p, hp_mem, hq_mem, hqp⟩ :=
    majority_pairing_contains_internal_pair E Pset (switchMate P v t) hPset_sub hMap hInvol hNoFix hMaj
  set q := switchMate P v t p
  have hp_in_E : p ∈ E := hPset_sub hp_mem
  have hPset_props : ∀ w ∈ Pset, w ∈ R_res ∧
      (leaveGraph n P).Adj t w ∧ (leaveGraph n P).Adj a w ∧ (leaveGraph n P).Adj b w ∧
      ¬(leaveGraph n P).Adj v w := fun w hw => by
    rcases Finset.mem_sdiff.mp hw with ⟨hw1, hwnv⟩
    rcases Finset.mem_inter.mp hw1 with ⟨hw2, hwb⟩
    rcases Finset.mem_inter.mp hw2 with ⟨hw3, hwa⟩
    rcases Finset.mem_inter.mp hw3 with ⟨hwR, hwt⟩
    exact ⟨hwR, (SimpleGraph.mem_neighborFinset _ _ _).mp hwt,
      (SimpleGraph.mem_neighborFinset _ _ _).mp hwa,
      (SimpleGraph.mem_neighborFinset _ _ _).mp hwb,
      fun h => hwnv ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)⟩
  obtain ⟨hpR, htp, hap, hbp, hnpv⟩ := hPset_props p hp_mem
  obtain ⟨hqR, htq, haq, hbq, hnqv⟩ := hPset_props q hq_mem
  -- Pairwise distinctness of `{v, a, b, t, p, q}`:
  have hva_ne : v ≠ a := fun h => hvO (h ▸ haR)
  have hvb_ne : v ≠ b := fun h => hvO (h ▸ hbR)
  have hvp_ne : v ≠ p := fun h => hvO (h ▸ hpR)
  have hvq_ne : v ≠ q := fun h => hvO (h ▸ hqR)
  have hpt_ne : p ≠ t := htp.1.symm
  have hqt_ne : q ≠ t := htq.1.symm
  have hpa_ne : p ≠ a := hap.1.symm
  have hqa_ne : q ≠ a := haq.1.symm
  have hpb_ne : p ≠ b := hbp.1.symm
  have hqb_ne : q ≠ b := hbq.1.symm
  -- Execute `op1 = switch v t p`, `op2 = insertTri v a p`, `op3 = insertTri v b q`!
  let op1 : RepairOp n := .switch v t p
  let op2 : RepairOp n := .insertTri v a p
  let op3 : RepairOp n := .insertTri v b q
  set P1 := elemSwitch P v t p
  have hsw := elemSwitch_spec hP hvt hp_in_E
  have hP1_sts : IsPartialSTS n P1 := hsw.1
  have hP1_adj : ∀ x y : Fin n, (leaveGraph n P1).Adj x y ↔
      if (x = v ∧ (y = p ∨ y = q)) ∨ (y = v ∧ (x = p ∨ x = q)) ∨
         (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q))
      then ¬(leaveGraph n P).Adj x y else (leaveGraph n P).Adj x y := hsw.2.2.2.2.2.2
  have hva_P1 : (leaveGraph n P1).Adj v a := by
    rw [hP1_adj]; simp [hpa_ne.symm, hqa_ne.symm, hat, hvt, hva, hva_ne.symm]
  have hvp_P1 : (leaveGraph n P1).Adj v p := by rw [hP1_adj]; simp [hnpv]
  have hap_P1 : (leaveGraph n P1).Adj a p := by
    rw [hP1_adj]; simp [hva_ne.symm, hat, hpt_ne, hvp_ne.symm, hap]
  have hins2 := insertTri_isPartialSTS hP1_sts hva_P1 hvp_P1 hap_P1
  set P2 := insert ({v, a, p} : Finset (Fin n)) P1
  have hvb_P2 : (leaveGraph n P2).Adj v b := by
    rw [hins2.2.2, hP1_adj]; simp [hab.symm, hpb_ne.symm, hqb_ne.symm, hbt, hvt, hvb, hvb_ne.symm]
  have hvq_P2 : (leaveGraph n P2).Adj v q := by
    rw [hins2.2.2, hP1_adj]; simp [hqa_ne, hqp, hnqv, hvq_ne.symm]
  have hbq_P2 : (leaveGraph n P2).Adj b q := by
    rw [hins2.2.2, hP1_adj]; simp [hvb_ne.symm, hbt, hvq_ne.symm, hqt_ne, hqa_ne, hqp, hbq]
  have hins3 := insertTri_isPartialSTS hins2.2.1 hvb_P2 hvq_P2 hbq_P2
  set P3 := insert ({v, b, q} : Finset (Fin n)) P2
  have hval : ValidOps P [op1, op2, op3] :=
    ⟨⟨hP, hvt, hp_in_E⟩, ⟨hP1_sts, hva_P1, hvp_P1, hap_P1⟩, ⟨hins2.2.1, hvb_P2, hvq_P2, hbq_P2⟩, hins3.2.1⟩
  have hP3_adj : ∀ x y : Fin n, (leaveGraph n P3).Adj x y ↔
      (leaveGraph n P).Adj x y ∧
      ¬((x = v ∧ y = a) ∨ (x = a ∧ y = v) ∨
        (x = v ∧ y = b) ∨ (x = b ∧ y = v) ∨
        (x = t ∧ y = p) ∨ (x = p ∧ y = t) ∨
        (x = t ∧ y = q) ∨ (x = q ∧ y = t) ∨
        (x = a ∧ y = p) ∨ (x = p ∧ y = a) ∨
        (x = b ∧ y = q) ∨ (x = q ∧ y = b)) := by
    intro x y
    have hsw_xy := hP1_adj x y
    have hi2_xy := hins2.2.2 x y
    have hi3_xy := hins3.2.2 x y
    rw [hi3_xy, hi2_xy, hsw_xy]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h6 : (x = v ∧ y = a) ∨ (x = a ∧ y = v) ∨
        (x = v ∧ y = b) ∨ (x = b ∧ y = v) ∨
        (x = t ∧ y = p) ∨ (x = p ∧ y = t) ∨
        (x = t ∧ y = q) ∨ (x = q ∧ y = t) ∨
        (x = a ∧ y = p) ∨ (x = p ∧ y = a) ∨
        (x = b ∧ y = q) ∨ (x = q ∧ y = b)
    · simp only [h6, not_true_eq_false, and_false, iff_false]
      rcases h6 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
          ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        (subst x; subst y; simp [htp, htp.symm, htq, htq.symm])
    · simp only [h6, not_false_eq_true, and_true]
      by_cases hvp : (x = v ∧ y = p) ∨ (x = p ∧ y = v)
      · rcases hvp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (subst x; subst y)
        · simp [hnpv]
        · have hnpv' : ¬(leaveGraph n P).Adj p v := fun h => hnpv h.symm
          simp [hnpv']
      · by_cases hvq : (x = v ∧ y = q) ∨ (x = q ∧ y = v)
        · rcases hvq with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (subst x; subst y)
          · simp [hnqv]
          · have hnqv' : ¬(leaveGraph n P).Adj q v := fun h => hnqv h.symm
            simp [hnqv']
        · have hsw_f : ¬((x = v ∧ (y = p ∨ y = q)) ∨ (y = v ∧ (x = p ∨ x = q)) ∨
              (x = t ∧ (y = p ∨ y = q)) ∨ (y = t ∧ (x = p ∨ x = q))) := by
            rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
            · exact hvp (Or.inl ⟨rfl, rfl⟩)
            · exact hvq (Or.inl ⟨rfl, rfl⟩)
            · exact hvp (Or.inr ⟨rfl, rfl⟩)
            · exact hvq (Or.inr ⟨rfl, rfl⟩)
            · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
            · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
            · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
            · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
          simp only [hsw_f, ↓reduceIte]
          by_cases hxy : x = y
          · subst x; simp [SimpleGraph.irrefl]
          · have ht2 : ¬((x = v ∨ x = a ∨ x = p) ∧ (y = v ∨ y = a ∨ y = p)) := by
              rintro ⟨hx, hy⟩
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact hxy rfl
              · exact h6 (Or.inl ⟨rfl, rfl⟩)
              · exact hvp (Or.inl ⟨rfl, rfl⟩)
              · exact h6 (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact hxy rfl
              · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
              · exact hvp (Or.inr ⟨rfl, rfl⟩)
              · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
              · exact hxy rfl
            have ht3 : ¬((x = v ∨ x = b ∨ x = q) ∧ (y = v ∨ y = b ∨ y = q)) := by
              rintro ⟨hx, hy⟩
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact hxy rfl
              · exact h6 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              · exact hvq (Or.inl ⟨rfl, rfl⟩)
              · exact h6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
              · exact hxy rfl
              · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))
              · exact hvq (Or.inr ⟨rfl, rfl⟩)
              · exact h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))))
              · exact hxy rfl
            simp [ht2, ht3]
  -- Deduce all five postconditions cleanly from `hP3_adj`!
  have hord0' : ordOrdPairs R_res P3 = 0 := by
    have hle : ordOrdPairs R_res P3 ≤ ordOrdPairs R_res P :=
      Finset.sum_le_sum fun u _ => Finset.card_le_card fun y hy => by
        rcases Finset.mem_sdiff.mp hy with ⟨hy1, hyO⟩
        exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((hP3_adj u y).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy1)).1, hyO⟩
    omega
  have hdeg_le : ∀ u : Fin n, u ∉ R_res → (leaveNb P3 u).card ≤ (leaveNb P u).card := fun u _ =>
    Finset.card_le_card fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((hP3_adj u y).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).1
  have hdeg_v : (leaveNb P3 v).card + 2 = (leaveNb P v).card := by
    have heq : leaveNb P3 v = ((leaveNb P v).erase a).erase b := by
      ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      rw [hP3_adj v y]
      have h1 : v ≠ a ∧ v ≠ b ∧ v ≠ t ∧ v ≠ p ∧ v ≠ q := ⟨hva_ne, hvb_ne, hvt, hvp_ne, hvq_ne⟩
      by_cases hyb : y = b
      · subst y; simp [h1]
      · by_cases hya : y = a
        · subst y; simp [h1]
        · simp [hyb, hya, h1]
    have ha_in : a ∈ leaveNb P v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hva
    have hb_in : b ∈ (leaveNb P v).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvb⟩
    rw [heq, Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in]
    have hpos1 := Finset.card_pos.mpr ⟨b, hb_in⟩
    rw [Finset.card_erase_of_mem ha_in] at hpos1
    have hpos2 := Finset.card_pos.mpr ⟨a, ha_in⟩
    omega
  have hdeg_other_ord : ∀ u : Fin n, u ∉ R_res → u ≠ v → (leaveNb P3 u).card = (leaveNb P u).card := by
    intro u huO huv
    have heq : leaveNb P3 u = leaveNb P u := by
      ext y; simp only [leaveNb, SimpleGraph.mem_neighborFinset]; rw [hP3_adj u y]
      have huR : u ≠ a ∧ u ≠ b ∧ u ≠ t ∧ u ≠ p ∧ u ≠ q :=
        ⟨fun h => huO (h ▸ haR), fun h => huO (h ▸ hbR), fun h => huO (h ▸ htR),
         fun h => huO (h ▸ hpR), fun h => huO (h ▸ hqR)⟩
      simp [huv, huR]
    rw [heq]
  have hcross_drop : crossEdgeCount R_res P3 + 2 = crossEdgeCount R_res P := by
    have h1 := totalOrdDeg_eq R_res P3
    have h2 := totalOrdDeg_eq R_res P
    have hv_in : v ∈ Finset.univ \ R_res := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvO⟩
    have htot_drop : totalOrdDeg R_res P3 + 2 = totalOrdDeg R_res P := by
      unfold totalOrdDeg
      rw [← Finset.add_sum_erase _ _ hv_in, ← Finset.add_sum_erase _ _ hv_in]
      have hrest : ((Finset.univ \ R_res).erase v).sum (fun u => (leaveNb P3 u).card) =
          ((Finset.univ \ R_res).erase v).sum (fun u => (leaveNb P u).card) :=
        Finset.sum_congr rfl fun u hu =>
          hdeg_other_ord u (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).2 (Finset.ne_of_mem_erase hu)
      rw [hrest]; omega
    omega
  -- Per-vertex reserve deficit change on `R_res`:
  have hdef_inc : ∀ x ∈ R_res, resDeficit R_res P3 x ≤ resDeficit R_res P x +
      (if x = t then 2 else 0) + (if x = p then 2 else 0) + (if x = q then 2 else 0) +
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
    intro x hxR
    rw [resDeficit_eq_card_missing R_res P3 hxR, resDeficit_eq_card_missing R_res P hxR]
    have hxv : x ≠ v := fun h => hvO (h ▸ hxR)
    by_cases hxt : x = t
    · subst x
      have h1 := (card_filter_update_le (R_res.erase t) (fun y => ¬(leaveGraph n P).Adj t y)
        (fun y => ¬(leaveGraph n P3).Adj t y) ({p, q} : Finset (Fin n)) fun y hy hnot => by
          have hyp : y ≠ p := fun h => hnot (by simp [h])
          have hyq : y ≠ q := fun h => hnot (by simp [h])
          have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
          rw [hP3_adj t y]; simp [hxv, hyv, hyp, hyq, hat.symm, hbt.symm, hpt_ne.symm, hqt_ne.symm]).1
      have h2 : ({p, q} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      simp only [↓reduceIte, hat.symm, hbt.symm, hpt_ne.symm, hqt_ne.symm]; omega
    · by_cases hxp : x = p
      · subst x
        have h1 := (card_filter_update_le (R_res.erase p) (fun y => ¬(leaveGraph n P).Adj p y)
          (fun y => ¬(leaveGraph n P3).Adj p y) ({t, a} : Finset (Fin n)) fun y hy hnot => by
            have hyt : y ≠ t := fun h => hnot (by simp [h])
            have hya : y ≠ a := fun h => hnot (by simp [h])
            have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
            rw [hP3_adj p y]; simp [hxv, hyv, hyt, hya, hxt, hpa_ne, hpb_ne, hqp.symm]).1
        have h2 : ({t, a} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        simp only [hxt, ↓reduceIte, hpa_ne, hpb_ne, hqp.symm]; omega
      · by_cases hxq : x = q
        · subst x
          have h1 := (card_filter_update_le (R_res.erase q) (fun y => ¬(leaveGraph n P).Adj q y)
            (fun y => ¬(leaveGraph n P3).Adj q y) ({t, b} : Finset (Fin n)) fun y hy hnot => by
              have hyt : y ≠ t := fun h => hnot (by simp [h])
              have hyb : y ≠ b := fun h => hnot (by simp [h])
              have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
              rw [hP3_adj q y]; simp [hxv, hyv, hyt, hyb, hxt, hxp, hqa_ne, hqb_ne]).1
          have h2 : ({t, b} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          simp only [hxt, hxp, ↓reduceIte, hqa_ne, hqb_ne]; omega
        · by_cases hxa : x = a
          · subst x
            have h1 := (card_filter_update_le (R_res.erase a) (fun y => ¬(leaveGraph n P).Adj a y)
              (fun y => ¬(leaveGraph n P3).Adj a y) ({p} : Finset (Fin n)) fun y hy hnot => by
                have hyp : y ≠ p := fun h => hnot (by simp [h])
                have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
                rw [hP3_adj a y]; simp [hxv, hyv, hyp, hxt, hxp, hxq, hab]).1
            simp only [hxt, hxp, hxq, ↓reduceIte, hab, Finset.card_singleton] at h1 ⊢; omega
          · by_cases hxb : x = b
            · subst x
              have h1 := (card_filter_update_le (R_res.erase b) (fun y => ¬(leaveGraph n P).Adj b y)
                (fun y => ¬(leaveGraph n P3).Adj b y) ({q} : Finset (Fin n)) fun y hy hnot => by
                  have hyq : y ≠ q := fun h => hnot (by simp [h])
                  have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
                  rw [hP3_adj b y]; simp [hxv, hyv, hyq, hxt, hxp, hxq, hxa]).1
              simp only [hxt, hxp, hxq, hxa, ↓reduceIte, Finset.card_singleton] at h1 ⊢; omega
            · have heq : (R_res.erase x).filter (fun y => ¬(leaveGraph n P3).Adj x y) =
                  (R_res.erase x).filter (fun y => ¬(leaveGraph n P).Adj x y) := by
                ext y; simp only [Finset.mem_filter]
                by_cases hy : y ∈ R_res.erase x
                · have hyv : y ≠ v := fun h => hvO (h ▸ (Finset.mem_erase.mp hy).2)
                  rw [hP3_adj x y]; simp [hy, hxv, hyv, hxt, hxp, hxq, hxa, hxb]
                · simp [hy]
              rw [heq]; simp [hxt, hxp, hxq, hxa, hxb]
  have hsum_inc : R_res.sum (fun x =>
      (if x = t then 2 else 0) + (if x = p then 2 else 0) + (if x = q then 2 else 0) +
      (if x = a then 1 else 0) + (if x = b then 1 else 0)) ≤ 8 := by
    simp_rw [Finset.sum_add_distrib]
    have s1 : R_res.sum (fun x => if x = t then 2 else 0) ≤ 2 := by rw [Finset.sum_ite_eq']; simp [htR]
    have s2 : R_res.sum (fun x => if x = p then 2 else 0) ≤ 2 := by rw [Finset.sum_ite_eq']; simp [hpR]
    have s3 : R_res.sum (fun x => if x = q then 2 else 0) ≤ 2 := by rw [Finset.sum_ite_eq']; simp [hqR]
    have s4 : R_res.sum (fun x => if x = a then 1 else 0) ≤ 1 := by rw [Finset.sum_ite_eq']; simp [haR]
    have s5 : R_res.sum (fun x => if x = b then 1 else 0) ≤ 1 := by rw [Finset.sum_ite_eq']; simp [hbR]
    omega
  have htot_def' : totalResDeficit R_res P3 ≤ totalResDeficit R_res P + 8 := by
    calc totalResDeficit R_res P3
        ≤ R_res.sum (fun x => resDeficit R_res P x +
            ((if x = t then 2 else 0) + (if x = p then 2 else 0) + (if x = q then 2 else 0) +
             (if x = a then 1 else 0) + (if x = b then 1 else 0))) :=
          Finset.sum_le_sum fun x hx => by have := hdef_inc x hx; omega
      _ = totalResDeficit R_res P + R_res.sum _ := Finset.sum_add_distrib
      _ ≤ totalResDeficit R_res P + 8 := Nat.add_le_add_left hsum_inc _
  have hexcess' : excessPot R_res (10 * s_rep) P3 ≤ 8 := by
    calc excessPot R_res (10 * s_rep) P3
        ≤ R_res.sum (fun x =>
            (if x = t then 2 else 0) + (if x = p then 2 else 0) + (if x = q then 2 else 0) +
            (if x = a then 1 else 0) + (if x = b then 1 else 0)) :=
          Finset.sum_le_sum fun x hx => by
            have h1 := hdef_inc x hx; have h2 := hbal x hx; omega
      _ ≤ 8 := hsum_inc
  exact ⟨op1, op2, op3, hval, hord0', hcross_drop, htot_def', hexcess', hdeg_le⟩

/-- **Phase 2 Complete Induction (`phase2_repair`):**
    Eliminates ALL cross edges and balances ALL reserve deficits to `≤ 10 * s_rep` in at most
    `25 * m` operations (`≤ 14m` initial deficit steps + `≤ m` pair steps each costing `≤ 3 + 8 = 11` ops!). -/
lemma phase2_repair {n : ℕ} (hodd : Odd n) (R_res : Finset (Fin n)) (H m s_rep d : ℕ)
    (hH_card : R_res.card = H) (hH_ge : 200000 ≤ H) (hm : 25000 * m ≤ H * H)
    (hs_lo : m + H ≤ s_rep * s_rep) (hs_hi : 140 * s_rep ≤ H) (hs_pos : 1 ≤ s_rep)
    (hd : 100 * d ≤ H)
    {P₁ : Finset (Finset (Fin n))} (hP₁ : IsPartialSTS n P₁)
    (hord₁ : ordOrdPairs R_res P₁ = 0)
    (hcross₁ : crossEdgeCount R_res P₁ ≤ 2 * m)
    (hdef₁ : totalResDeficit R_res P₁ ≤ 14 * m)
    (hd₁ : ∀ v : Fin n, v ∉ R_res → (leaveNb P₁ v).card ≤ d) :
    ∃ ops : List (RepairOp n),
      ValidOps P₁ ops ∧
      ops.length ≤ 25 * m ∧
      let P₂ := applyOps P₁ ops
      ordOrdPairs R_res P₂ = 0 ∧
      crossEdgeCount R_res P₂ = 0 ∧
      totalResDeficit R_res P₂ ≤ 22 * m ∧
      (∀ x ∈ R_res, resDeficit R_res P₂ x ≤ 10 * s_rep) := by
  classical
  -- Step 2a: initial balancing (at most `excessPot P₁ ≤ totalResDeficit P₁ ≤ 14 * m` ops)!
  have hex_le : excessPot R_res (10 * s_rep) P₁ ≤ 14 * m :=
    (Finset.sum_le_sum fun x _ => Nat.sub_le _ _).trans hdef₁
  obtain ⟨ops0, hval0, hlen0, hord0, hcross0, hdef0, hex0, hdeg0⟩ :=
    phase2_balance_all R_res H m s_rep hH_card hH_ge hm hs_lo hs_pos hP₁ hord₁ hcross₁ (by omega)
  set P_bal := applyOps P₁ ops0
  -- Step 2b: eliminate `k` pairs of cross edges (each costs `3` pair-step ops + `≤ 8` deficit ops = `≤ 11` ops)!
  suffices hind : ∀ (k : ℕ) (P : Finset (Finset (Fin n))),
      IsPartialSTS n P →
      ordOrdPairs R_res P = 0 →
      crossEdgeCount R_res P ≤ 2 * k →
      k ≤ m →
      totalResDeficit R_res P + 8 * k ≤ 22 * m →
      excessPot R_res (10 * s_rep) P = 0 →
      (∀ v : Fin n, v ∉ R_res → (leaveNb P v).card ≤ d) →
      ∃ ops : List (RepairOp n),
        ValidOps P ops ∧
        ops.length ≤ 11 * k ∧
        ordOrdPairs R_res (applyOps P ops) = 0 ∧
        crossEdgeCount R_res (applyOps P ops) = 0 ∧
        totalResDeficit R_res (applyOps P ops) ≤ 22 * m ∧
        (∀ x ∈ R_res, resDeficit R_res (applyOps P ops) x ≤ 10 * s_rep) by
    obtain ⟨ops_p, hval_p, hlen_p, hord_p, hcross_p, hdef_p, hbal_p⟩ :=
      hind m P_bal (validOps_undo hval0).1 hord0 (by omega) le_rfl (by omega) hex0
        (fun v hvO => by rw [hdeg0 v hvO]; exact hd₁ v hvO)
    have happ_0p : applyOps P₁ (ops0 ++ ops_p) = applyOps P_bal ops_p := by simp [applyOps, P_bal]
    refine ⟨ops0 ++ ops_p, validOps_append hval0 hval_p,
      by simp only [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
    · rwa [happ_0p]
    · rwa [happ_0p]
    · rwa [happ_0p]
    · intro x hx; rw [happ_0p]; exact hbal_p x hx
  intro k
  induction k with
  | zero =>
    intro P hP hord0 hcross _ hdef hex _
    refine ⟨[], hP, by simp, by simpa [applyOps] using hord0,
      by simp only [applyOps, List.foldl_nil]; omega, by simp only [applyOps, List.foldl_nil]; omega, fun x hx => ?_⟩
    simp only [applyOps, List.foldl_nil]
    have : resDeficit R_res P x - 10 * s_rep ≤ excessPot R_res (10 * s_rep) P :=
      Finset.single_le_sum (f := fun y => resDeficit R_res P y - 10 * s_rep) (fun _ _ => Nat.zero_le _) hx
    omega
  | succ k ih =>
    intro P hP hord0 hcross hkm hdef hex hdeg
    have hbal : ∀ x ∈ R_res, resDeficit R_res P x ≤ 10 * s_rep := fun x hx => by
      have : resDeficit R_res P x - 10 * s_rep ≤ excessPot R_res (10 * s_rep) P :=
        Finset.single_le_sum (f := fun y => resDeficit R_res P y - 10 * s_rep) (fun _ _ => Nat.zero_le _) hx
      omega
    by_cases hc0 : crossEdgeCount R_res P = 0
    · exact ⟨[], hP, by simp, by simpa [applyOps] using hord0, by simpa [applyOps] using hc0,
        by simp only [applyOps, List.foldl_nil]; omega, by simpa [applyOps] using hbal⟩
    · -- Find `v ∈ O_ord` with positive (hence `≥ 2`, since even!) leave degree:
      have htot_pos : 0 < totalOrdDeg R_res P := by
        have := totalOrdDeg_eq R_res P; omega
      have hex_v : ∃ v ∈ Finset.univ \ R_res, 0 < (leaveNb P v).card := by
        by_contra hnone; push Not at hnone
        have : totalOrdDeg R_res P = 0 := Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hnone v hv)
        omega
      obtain ⟨v, hv_in, hv_pos⟩ := hex_v
      have hvO : v ∉ R_res := (Finset.mem_sdiff.mp hv_in).2
      have hv_even : Even (leaveNb P v).card := leaveGraph_degree_even_of_odd hodd hP v
      have hv_ge2 : 1 < (leaveNb P v).card := by rcases hv_even with ⟨r, hr⟩; omega
      obtain ⟨a, ha_nb, b, hb_nb, hab⟩ := Finset.one_lt_card.mp hv_ge2
      have hva : (leaveGraph n P).Adj v a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha_nb
      have hvb : (leaveGraph n P).Adj v b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb_nb
      -- Both `a, b ∈ R_res` because `ordOrdPairs R_res P = 0`!
      have hnb_sub : leaveNb P v ⊆ R_res := by
        intro w hw
        by_contra hwO
        have hmem : w ∈ leaveNb P v \ R_res := Finset.mem_sdiff.mpr ⟨hw, hwO⟩
        have h1 : 0 < (leaveNb P v \ R_res).card := Finset.card_pos.mpr ⟨w, hmem⟩
        have h2 : (leaveNb P v \ R_res).card ≤ ordOrdPairs R_res P :=
          Finset.single_le_sum (f := fun u => (leaveNb P u \ R_res).card) (fun _ _ => Nat.zero_le _) hv_in
        omega
      have haR : a ∈ R_res := hnb_sub ha_nb
      have hbR : b ∈ R_res := hnb_sub hb_nb
      -- Pick helper `t ∈ R_res \ {a, b}` with `δ_t + e_t ≤ s_rep`:
      have hex_t : ∃ t ∈ R_res, t ≠ a ∧ t ≠ b ∧ resDeficit R_res P t + crossDeg R_res P t ≤ s_rep := by
        let bad := R_res.filter (fun x => s_rep < resDeficit R_res P x + crossDeg R_res P x)
        have hbad_sum : bad.card * (s_rep + 1) ≤ 24 * m := by
          calc bad.card * (s_rep + 1)
              = bad.sum (fun _ => s_rep + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ bad.sum (fun x => resDeficit R_res P x + crossDeg R_res P x) :=
                Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
            _ ≤ R_res.sum (fun x => resDeficit R_res P x + crossDeg R_res P x) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = totalResDeficit R_res P + crossEdgeCount R_res P := Finset.sum_add_distrib
            _ ≤ 24 * m := by omega
        have hbad_lt : bad.card + 2 < H :=
          nat_bad2_lt bad.card s_rep m H hH_ge hs_pos hbad_sum hm hs_lo
        have hpart := Finset.card_filter_add_card_filter_not (s := R_res)
          (p := fun x => resDeficit R_res P x + crossDeg R_res P x ≤ s_rep)
        have hbad_eq : R_res.filter (fun x => ¬resDeficit R_res P x + crossDeg R_res P x ≤ s_rep) = bad := by
          ext x; simp [bad]
        rw [hbad_eq, hH_card] at hpart
        let S_ok := (R_res.filter (fun x => resDeficit R_res P x + crossDeg R_res P x ≤ s_rep)) \ ({a, b} : Finset (Fin n))
        have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        have hpos : 0 < S_ok.card := by
          have hle_s := Finset.le_card_sdiff ({a, b} : Finset (Fin n))
            (R_res.filter (fun x => resDeficit R_res P x + crossDeg R_res P x ≤ s_rep))
          change _ ≤ S_ok.card at hle_s
          omega
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_sdiff.mp ht with ⟨h1, h2'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2'
        exact ⟨t, (Finset.mem_filter.mp h1).1, h2'.1, h2'.2, (Finset.mem_filter.mp h1).2⟩
      obtain ⟨t, htR, hta, htb, hδt⟩ := hex_t
      obtain ⟨op1, op2, op3, hval3, hord3, hcross3, hdef3, hex3, hdeg3⟩ :=
        phase2_pair_step R_res H s_rep d hH_card hH_ge hs_hi hd hP hord0 hbal
          hvO haR hbR htR hab hta.symm htb.symm hva hvb (hdeg v hvO) hδt
      set P_mid := applyOps P [op1, op2, op3]
      have hP_mid_sts : IsPartialSTS n P_mid := (validOps_undo hval3).1
      change ordOrdPairs R_res P_mid = 0 at hord3
      change crossEdgeCount R_res P_mid + 2 = crossEdgeCount R_res P at hcross3
      change totalResDeficit R_res P_mid ≤ totalResDeficit R_res P + 8 at hdef3
      change excessPot R_res (10 * s_rep) P_mid ≤ 8 at hex3
      obtain ⟨ops_b, hval_b, hlen_b, hord_b, hcross_b, hdef_b, hex_b, hdeg_b⟩ :=
        phase2_balance_all R_res H m s_rep hH_card hH_ge hm hs_lo hs_pos
          hP_mid_sts hord3 (by omega) (by omega)
      set P_next := applyOps P_mid ops_b
      have hP_next_sts : IsPartialSTS n P_next := (validOps_undo hval_b).1
      change ordOrdPairs R_res P_next = 0 at hord_b
      change crossEdgeCount R_res P_next = crossEdgeCount R_res P_mid at hcross_b
      change totalResDeficit R_res P_next = totalResDeficit R_res P_mid at hdef_b
      change excessPot R_res (10 * s_rep) P_next = 0 at hex_b
      obtain ⟨ops_rest, hval_rest, hlen_rest, hord_r, hcross_r, hdef_r, hbal_r⟩ :=
        ih P_next hP_next_sts hord_b (by omega) (by omega) (by omega) hex_b
          (fun u huO => by rw [hdeg_b u huO]; exact le_trans (hdeg3 u huO) (hdeg u huO))
      have hval_step : ValidOps P ([op1, op2, op3] ++ ops_b) := validOps_append hval3 hval_b
      have happ_step : applyOps P ([op1, op2, op3] ++ ops_b) = P_next := by
        simp [applyOps, P_next, P_mid]
      have happ_all : applyOps P (([op1, op2, op3] ++ ops_b) ++ ops_rest) = applyOps P_next ops_rest := by
        simp [applyOps, P_next, P_mid]
      refine ⟨([op1, op2, op3] ++ ops_b) ++ ops_rest,
        validOps_append hval_step (by rwa [happ_step]),
        by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        ?_, ?_, ?_, ?_⟩
      · rwa [happ_all]
      · rwa [happ_all]
      · rwa [happ_all]
      · intro x hx; rw [happ_all]; exact hbal_r x hx

/-! ### Part 5: Step 3 Dense Completion (`DenseTriangleDecompProp`) & Main Lemma 7.1 -/

/-- Exact edge divisibility by `3` for the remaining leave graph of any partial STS on admissible `n`. -/
lemma leaveGraph_edgeFinset_card_div3 {n : ℕ} (hn : IsAdmissible n)
    {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P) :
    3 ∣ (leaveGraph n P).edgeFinset.card := by
  classical
  -- Count `2 * edgeFinset.card = ∑_v deg(v) = n * (n - 1) - 6 * P.card`, so `edgeFinset.card = n(n-1)/2 - 3*P.card`!
  have hsum_deg : ∑ v : Fin n, (leaveGraph n P).degree v + 6 * P.card = n * (n - 1) := by
    -- Sum of `deg(v) + 2 * (# blocks through v) = n - 1` over all `v : Fin n`!
    have hper_v : ∀ v : Fin n, (leaveGraph n P).degree v + 2 * (P.filter (fun B => v ∈ B)).card = n - 1 := by
      intro v
      let U := (leaveGraph n P).neighborFinset v
      let Bv := P.filter (fun B => v ∈ B)
      let C := Bv.biUnion (fun B => B.erase v)
      have hdisj : Disjoint U C := by
        rw [Finset.disjoint_left]; intro w hwU hwC
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwU
        obtain ⟨B, hBv, hwB⟩ := Finset.mem_biUnion.mp hwC
        rcases Finset.mem_filter.mp hBv with ⟨hBP, hvB⟩
        exact hadj.2 B hBP ⟨hvB, (Finset.mem_erase.mp hwB).2⟩
      have hunion : U ∪ C = Finset.univ.erase v := by
        ext w; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, U, C, Bv,
          SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro (hadj | ⟨B, ⟨_, _⟩, hne, _⟩); exact hadj.1.symm; exact hne
        · intro hwv
          by_cases hex : ∃ B ∈ P, v ∈ B ∧ w ∈ B
          · obtain ⟨B, hBP, hvB, hwB⟩ := hex; exact Or.inr ⟨B, ⟨hBP, hvB⟩, hwv, hwB⟩
          · push Not at hex; exact Or.inl ⟨hwv.symm, fun B hBP ⟨hvB, hwB⟩ => hex B hBP hvB hwB⟩
      have hC_card : C.card = 2 * Bv.card := by
        rw [Finset.card_biUnion]
        · have hterm : ∀ B ∈ Bv, (B.erase v).card = 2 := fun B hB => by
            rcases Finset.mem_filter.mp hB with ⟨hBP, hvB⟩
            rw [Finset.card_erase_of_mem hvB, hP.1 B hBP]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro B₁ h1 B₂ h2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw1 hw2
          rcases Finset.mem_filter.mp h1 with ⟨hB1P, hv1⟩
          rcases Finset.mem_filter.mp h2 with ⟨hB2P, hv2⟩
          rcases Finset.mem_erase.mp hw1 with ⟨hwv, hw1'⟩
          rcases Finset.mem_erase.mp hw2 with ⟨_, hw2'⟩
          exact hne (isPartialSTS_unique_block hP hwv.symm hB1P hv1 hw1' hB2P hv2 hw2')
      have htot : U.card + C.card = n - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      change U.card + 2 * Bv.card = n - 1; omega
    have hsum1 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun v _ => hper_v v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum1
    have hdouble : ∑ v : Fin n, (P.filter (fun B => v ∈ B)).card = 3 * P.card := by
      have h1 : ∀ v : Fin n, (P.filter (fun B => v ∈ B)).card = P.sum (fun B => if v ∈ B then 1 else 0) :=
        fun v => by rw [Finset.card_filter]
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ B ∈ P, ∑ v : Fin n, (if v ∈ B then (1 : ℕ) else 0) = 3 := fun B hB => by
        rw [← Finset.card_filter]; convert hP.1 B hB; ext v; simp
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hdouble] at hsum1; omega
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (leaveGraph n P)
  have h6 : 6 ∣ n * (n - 1) := by
    rcases hn with h1 | h3
    · obtain ⟨k, hk⟩ : ∃ k, n = 6 * k + 1 := ⟨n / 6, by omega⟩
      refine ⟨k * (6 * k + 1), ?_⟩
      have hsub : n - 1 = 6 * k := by omega
      rw [hsub, hk]; ring
    · obtain ⟨k, hk⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
      refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
      have hsub : n - 1 = 6 * k + 2 := by omega
      rw [hsub, hk]; ring
  obtain ⟨q, hq⟩ := h6
  omega

/-- Auxiliary: the number of triangles in a complete STS `P*` wholly contained in `R_res` is at most
    `H * (H - 1) / 6 ≤ H^2 / 6`. -/
lemma reserve_tri_card_le {n H : ℕ} (R_res : Finset (Fin n)) (hH : R_res.card = H)
    {Pstar : Finset (Finset (Fin n))} (hP : IsPartialSTS n Pstar) :
    (Pstar.filter (fun B => B ⊆ R_res)).card ≤ H * H / 6 := by
  classical
  let PR := Pstar.filter (fun B => B ⊆ R_res)
  -- Each block in `PR` covers 3 distinct unordered pairs (6 ordered distinct pairs) in `R_res × R_res`!
  let pairs : Finset (Fin n × Fin n) := PR.biUnion (fun B => (B ×ˢ B).filter (fun p => p.1 ≠ p.2))
  have hpairs_sub : pairs ⊆ R_res ×ˢ R_res := by
    intro p hp
    obtain ⟨B, hB, hpB⟩ := Finset.mem_biUnion.mp hp
    have hBsub := (Finset.mem_filter.mp hB).2
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hpB).1 with ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨hBsub h1, hBsub h2⟩
  have hpairs_card : pairs.card = 6 * PR.card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ B ∈ PR, ((B ×ˢ B).filter (fun p => p.1 ≠ p.2)).card = 6 := fun B hB => by
        have hB3 : B.card = 3 := hP.1 B (Finset.mem_filter.mp hB).1
        have hdiag : ((B ×ˢ B).filter (fun p => p.1 = p.2)).card = 3 := by
          have : (B ×ˢ B).filter (fun p => p.1 = p.2) = B.image (fun x => (x, x)) := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
            · rintro ⟨x, hx, heq⟩; cases heq; exact ⟨⟨hx, hx⟩, rfl⟩
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hB3]
        have htot := Finset.card_filter_add_card_filter_not (s := B ×ˢ B) (p := fun p : Fin n × Fin n => p.1 = p.2)
        rw [Finset.card_product, hB3, hdiag] at htot
        have heq : (B ×ˢ B).filter (fun p : Fin n × Fin n => ¬p.1 = p.2) =
            (B ×ˢ B).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := rfl
        rw [heq] at htot; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro B₁ h1 B₂ h2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨u, v⟩ hp1 hp2
      rcases Finset.mem_filter.mp hp1 with ⟨huv1, hneuv⟩
      rcases Finset.mem_filter.mp hp2 with ⟨huv2, _⟩
      exact hne (isPartialSTS_unique_block hP hneuv
        (Finset.mem_filter.mp h1).1 (Finset.mem_product.mp huv1).1 (Finset.mem_product.mp huv1).2
        (Finset.mem_filter.mp h2).1 (Finset.mem_product.mp huv2).1 (Finset.mem_product.mp huv2).2)
  have hle : pairs.card ≤ (R_res ×ˢ R_res).card := Finset.card_le_card hpairs_sub
  rw [hpairs_card, Finset.card_product, hH] at hle
  change PR.card ≤ H * H / 6; omega

/-- **Section 7, Lemma 7.1 (`lem:open-repair` — Complete Constructive Open-Clique Reserve Repair):**
    Assuming `DenseTriangleDecompProp`, there exists an absolute threshold `H₀ ≥ 200000` such that
    for every admissible `n`, every partition `R_res ⊆ Fin n` of size `H ≥ H₀` with clean subset
    `T_cln ⊆ R_res` of size `H / 5`, and every partial STS `P` satisfying:
    (i) `K_{R_res} ⊆ leaveGraph n P` (`totalResDeficit = 0`);
    (ii) `totalOrdDeg ≤ 2 * m` with `25000 * m ≤ H^2` and `max_{v ∉ R_res} deg(v) ≤ H / 100`;
    (iii) `∀ x ∈ T_cln, crossDeg x = 0`;
    there exist:
    - a list `ops : List (RepairOp n)` of length `≤ 30 * m`,
    - a subset `T_step3 ⊆ P*` of triangles wholly inside `R_res`,
    - a complete Steiner triple system `P*` (`IsSTS n P*`),
    such that `P* = applyOps P ops ∪ T_step3` (disjoint) and `undoOps (P* \ T_step3) ops = P`! -/
theorem lemma_7_1_open_repair (hBKLO : DenseTriangleDecompProp) :
    ∃ H₀ : ℕ, 200000 ≤ H₀ ∧
      ∀ {n H m : ℕ}, IsAdmissible n → H₀ ≤ H →
        ∀ (R_res T_cln : Finset (Fin n)), R_res.card = H →
        T_cln ⊆ R_res → T_cln.card = H / 5 →
        25000 * m ≤ H * H →
        ∀ {P : Finset (Finset (Fin n))}, IsPartialSTS n P →
        totalResDeficit R_res P = 0 →
        totalOrdDeg R_res P ≤ 2 * m →
        (∀ v : Fin n, v ∉ R_res → 100 * (leaveNb P v).card ≤ H) →
        (∀ x ∈ T_cln, crossDeg R_res P x = 0) →
        ∃ (Pstar : Finset (Finset (Fin n))) (T_step3 : Finset (Finset (Fin n)))
          (ops : List (RepairOp n)),
          IsSTS n Pstar ∧
          T_step3 ⊆ Pstar.filter (fun B => B ⊆ R_res) ∧
          ops.length ≤ 30 * m ∧
          undoOps (Pstar \ T_step3) ops = P := by
  classical
  obtain ⟨H_bklo, h_bklo⟩ := hBKLO
  refine ⟨max H_bklo 200000, le_max_right _ _, ?_⟩
  intro n H m hn hH_ge R_res T_cln hH_card hT_sub hT_card hm P hP hres₀ htot₀ hd₀ hclean₀
  have hH_bklo : H_bklo ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH_200k : 200000 ≤ H := le_trans (le_max_right _ _) hH_ge
  have hodd : Odd n := by
    rcases hn with h1 | h3
    · exact ⟨n / 2, by omega⟩
    · exact ⟨n / 2, by omega⟩
  -- Choose `s_rep := Nat.sqrt (m + H) + 1`, `d := H / 100`:
  set s_rep : ℕ := Nat.sqrt (m + H) + 1
  set d : ℕ := H / 100
  have hs_pos : 1 ≤ s_rep := by omega
  have hs_lo : m + H ≤ s_rep * s_rep := by
    have hlt := Nat.lt_succ_sqrt (m + H)
    have : m + H < s_rep * s_rep := hlt
    omega
  have hs_148 : 148 * s_rep ≤ H := by
    have hsq_lt : m + H < (H / 148) ^ 2 := by
      have hm_z : 25000 * (m : ℤ) ≤ (H : ℤ) * (H : ℤ) := by exact_mod_cast hm
      have hH_z : (200000 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH_200k
      have hdiv_z : (H : ℤ) ≤ 148 * ((H / 148 : ℕ) : ℤ) + 147 := by exact_mod_cast (by omega : H ≤ 148 * (H / 148) + 147)
      have hq_nn : (0 : ℤ) ≤ ((H / 148 : ℕ) : ℤ) := Nat.cast_nonneg _
      have hgoal : (m : ℤ) + (H : ℤ) < ((H / 148 : ℕ) : ℤ) ^ 2 := by
        have h1 : 200000 * ((m : ℤ) + (H : ℤ)) ≤ 9 * (H : ℤ) ^ 2 := by nlinarith
        have h2 : 148 * ((H / 148 : ℕ) : ℤ) ≥ (H : ℤ) - 147 := by linarith
        have h3 : (148 : ℤ) ^ 2 * ((H / 148 : ℕ) : ℤ) ^ 2 ≥ ((H : ℤ) - 147) ^ 2 := by nlinarith
        nlinarith
      exact_mod_cast hgoal
    have hsqrt_lt : Nat.sqrt (m + H) < H / 148 := Nat.sqrt_lt'.mpr hsq_lt
    omega
  have hs_hi : 140 * s_rep ≤ H := by omega
  have hd_hi : 100 * d ≤ H := by omega
  have hd₀' : ∀ v : Fin n, v ∉ R_res → (leaveNb P v).card ≤ d := fun v hv => by
    have := hd₀ v hv; omega
  have hord₀ : ordOrdPairs R_res P ≤ 2 * m := by
    have := totalOrdDeg_eq R_res P; omega
  -- Run Phase 1!
  obtain ⟨ops1, hval1, hlen1, hord1, hcross1, hdef1, hdeg1⟩ :=
    phase1_repair R_res T_cln H m s_rep d hH_card hT_sub (by omega) (by omega) hH_200k hm
      hs_lo hs_hi hd_hi hP hres₀ hord₀ htot₀ hd₀' hclean₀
  set P₁ := applyOps P ops1
  -- Run Phase 2!
  obtain ⟨ops2, hval2, hlen2, hord2, hcross2, hdef2, hbal2⟩ :=
    phase2_repair hodd R_res H m s_rep d hH_card hH_200k hm hs_lo hs_hi hs_pos hd_hi
      (validOps_undo hval1).1 hord1 hcross1 hdef1 hdeg1
  set P₂ := applyOps P₁ ops2
  have hval12 : ValidOps P (ops1 ++ ops2) := validOps_append hval1 hval2
  have hP₂_eq : applyOps P (ops1 ++ ops2) = P₂ := by simp [applyOps, P₂, P₁]
  have hP₂_sts : IsPartialSTS n P₂ := hP₂_eq ▸ (validOps_undo hval12).1
  have hundo12 : undoOps P₂ (ops1 ++ ops2) = P := hP₂_eq ▸ (validOps_undo hval12).2
  -- After Phase 2, EVERY leave edge of `P₂` lies wholly inside `R_res`!
  have hleave_in_R : ∀ u v : Fin n, (leaveGraph n P₂).Adj u v → u ∈ R_res ∧ v ∈ R_res := by
    intro u v huv
    have htot2 : totalOrdDeg R_res P₂ = 0 := by have := totalOrdDeg_eq R_res P₂; omega
    have hzero_ord : ∀ w : Fin n, w ∉ R_res → (leaveNb P₂ w).card = 0 := fun w hwO => by
      have hmem : w ∈ Finset.univ \ R_res := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwO⟩
      have hle := Finset.single_le_sum (f := fun x => (leaveNb P₂ x).card) (fun _ _ => Nat.zero_le _) hmem
      change (leaveNb P₂ w).card ≤ totalOrdDeg R_res P₂ at hle
      omega
    constructor
    · by_contra huO
      have : 0 < (leaveNb P₂ u).card := Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩
      have := hzero_ord u huO; omega
    · by_contra hvO
      have : 0 < (leaveNb P₂ v).card := Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm⟩
      have := hzero_ord v hvO; omega
  -- Transport `leaveGraph n P₂` restricted to `R_res` onto `Fin H` via `e : Fin H ≃ {x // x ∈ R_res}`!
  let e : Fin H ≃ { x : Fin n // x ∈ R_res } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hH_card])).symm
  let G_res : SimpleGraph (Fin H) :=
    { Adj := fun i j => (leaveGraph n P₂).Adj (e i).1 (e j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => SimpleGraph.irrefl _ h⟩ }
  have hdeg_G : ∀ i : Fin H, G_res.degree i = (leaveGraph n P₂).degree (e i).1 := by
    intro i
    unfold SimpleGraph.degree
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      have hadj : G_res.Adj i j := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
    · intro y hy
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      have hyR : y ∈ R_res := (hleave_in_R _ _ hadj).2
      refine ⟨e.symm ⟨y, hyR⟩, ?_, by simp⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa [G_res] using hadj)
  have hG_div : IsK3Divisible G_res := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hdeg_G i]; exact leaveGraph_degree_even_of_odd hodd hP₂_sts (e i).1
    · -- `G_res.edgeFinset.card = (leaveGraph n P₂).edgeFinset.card` via sum of degrees!
      have hsum_G : ∑ i : Fin H, G_res.degree i = ∑ v : Fin n, (leaveGraph n P₂).degree v := by
        simp_rw [hdeg_G]
        have hsum_R : ∑ i : Fin H, (leaveGraph n P₂).degree (e i).1 =
            ∑ v ∈ R_res, (leaveGraph n P₂).degree v := by
          refine Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2)
            (fun _ _ _ _ h => e.injective (Subtype.ext h))
            (fun v hv => ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
        rw [hsum_R]
        refine Finset.sum_subset (Finset.subset_univ R_res) ?_
        intro v _ hvO
        have htot2 : totalOrdDeg R_res P₂ = 0 := by have := totalOrdDeg_eq R_res P₂; omega
        have hmem : v ∈ Finset.univ \ R_res := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvO⟩
        have hle := Finset.single_le_sum (f := fun x => (leaveNb P₂ x).card) (fun _ _ => Nat.zero_le _) hmem
        change (leaveNb P₂ v).card ≤ totalOrdDeg R_res P₂ at hle
        change (leaveNb P₂ v).card = 0; omega
      have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges G_res
      have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (leaveGraph n P₂)
      have hcard_eq : G_res.edgeFinset.card = (leaveGraph n P₂).edgeFinset.card := by omega
      rw [hcard_eq]
      exact leaveGraph_edgeFinset_card_div3 hn hP₂_sts
  have hG_mindeg : ∀ i : Fin H, (93 : ℝ) / 100 * (H : ℝ) ≤ (G_res.degree i : ℝ) := by
    intro i
    rw [hdeg_G i]
    have hbal_i : resDeficit R_res P₂ (e i).1 ≤ 10 * s_rep := hbal2 (e i).1 (e i).2
    have hnb_eq : leaveNb P₂ (e i).1 ∩ R_res = leaveNb P₂ (e i).1 := by
      rw [Finset.inter_eq_left]; intro y hy
      exact (hleave_in_R _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).2
    have hdeg_lb : H - 1 - 10 * s_rep ≤ (leaveGraph n P₂).degree (e i).1 := by
      unfold resDeficit at hbal_i
      rw [hH_card, hnb_eq] at hbal_i
      change H - 1 - 10 * s_rep ≤ (leaveNb P₂ (e i).1).card
      omega
    have hnat_lb : 93 * H ≤ 100 * (leaveGraph n P₂).degree (e i).1 := by omega
    have hreal : (93 : ℝ) * (H : ℝ) ≤ 100 * ((leaveGraph n P₂).degree (e i).1 : ℝ) := by exact_mod_cast hnat_lb
    linarith
  -- Step 3: Apply `DenseTriangleDecompProp` to `G_res`!
  obtain ⟨T_H, hTH_sts, hTH_cov⟩ := h_bklo H hH_bklo G_res hG_div hG_mindeg
  -- Lift `T_H` back to `Fin n` via `e`!
  let lift : Finset (Fin H) → Finset (Fin n) := fun B => B.image (fun i => (e i).1)
  let T_step3 : Finset (Finset (Fin n)) := T_H.image lift
  have hlift_inj : Function.Injective (fun i : Fin H => (e i).1) := fun i j h => e.injective (Subtype.ext h)
  have hT3_sub_R : ∀ B ∈ T_step3, B ⊆ R_res := by
    intro B hB
    obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hB
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (e i).2
  have hT3_card3 : ∀ B ∈ T_step3, B.card = 3 := by
    intro B hB
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.card_image_of_injective _ hlift_inj]; exact hTH_sts.1 B₀ hB₀
  have hT3_pair : ∀ u v : Fin n, u ≠ v →
      pairBlockCount T_step3 u v = if (leaveGraph n P₂).Adj u v then 1 else 0 := by
    intro u v huv
    unfold pairBlockCount
    by_cases hadj : (leaveGraph n P₂).Adj u v
    · simp only [hadj, ↓reduceIte]
      obtain ⟨huR, hvR⟩ := hleave_in_R u v hadj
      set iu := e.symm ⟨u, huR⟩
      set iv := e.symm ⟨v, hvR⟩
      have hiuv : iu ≠ iv := fun h => huv (by
        have := congrArg (fun k => (e k).1) h; simpa [iu, iv] using this)
      have hGadj : G_res.Adj iu iv := by simpa [G_res, iu, iv] using hadj
      have hcnt1 : pairBlockCount T_H iu iv = 1 := (hTH_cov iu iv hiuv).mp hGadj
      have heq_filt : T_step3.filter (fun B => u ∈ B ∧ v ∈ B) =
          (T_H.filter (fun B₀ => iu ∈ B₀ ∧ iv ∈ B₀)).image lift := by
        ext B; simp only [Finset.mem_filter, Finset.mem_image, T_step3]
        constructor
        · rintro ⟨⟨B₀, hB₀, rfl⟩, huB, hvB⟩
          obtain ⟨i1, hi1, h1⟩ := Finset.mem_image.mp huB
          obtain ⟨i2, hi2, h2⟩ := Finset.mem_image.mp hvB
          have hi1_eq : i1 = iu := hlift_inj (by simpa [iu] using h1)
          have hi2_eq : i2 = iv := hlift_inj (by simpa [iv] using h2)
          exact ⟨B₀, ⟨hB₀, hi1_eq ▸ hi1, hi2_eq ▸ hi2⟩, rfl⟩
        · rintro ⟨B₀, ⟨hB₀, hiu, hiv⟩, rfl⟩
          exact ⟨⟨B₀, hB₀, rfl⟩,
            Finset.mem_image.mpr ⟨iu, hiu, by simp [iu]⟩,
            Finset.mem_image.mpr ⟨iv, hiv, by simp [iv]⟩⟩
      rw [heq_filt, Finset.card_image_of_injective _ (fun A B h => by
        ext i; have := Finset.ext_iff.mp h (e i).1
        simp only [lift, Finset.mem_image] at this
        exact ⟨fun hi => by obtain ⟨j, hj, heq⟩ := this.mp ⟨i, hi, rfl⟩; rwa [← hlift_inj heq],
               fun hi => by obtain ⟨j, hj, heq⟩ := this.mpr ⟨i, hi, rfl⟩; rwa [← hlift_inj heq]⟩)]
      exact hcnt1
    · simp only [hadj, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBT3, huB, hvB⟩
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBT3
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp huB
      obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hvB
      have hi12 : i1 ≠ i2 := fun h => huv (by rw [h])
      have hle1 : pairBlockCount T_H i1 i2 ≤ 1 := hTH_sts.2 i1 i2 hi12
      have hpos : 1 ≤ pairBlockCount T_H i1 i2 :=
        Finset.card_pos.mpr ⟨B₀, Finset.mem_filter.mpr ⟨hB₀, hi1, hi2⟩⟩
      have h1 : pairBlockCount T_H i1 i2 = 1 := by omega
      exact hadj ((hTH_cov i1 i2 hi12).mpr h1)
  have hdisj_P2_T3 : Disjoint P₂ T_step3 := by
    rw [Finset.disjoint_left]
    intro B hBP2 hBT3
    have hB3 := hT3_card3 B hBT3
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hpos : 1 ≤ pairBlockCount T_step3 u v :=
      Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBT3, hu, hv⟩⟩
    rw [hT3_pair u v huv] at hpos
    split_ifs at hpos with hadj
    · exact hadj.2 B hBP2 ⟨hu, hv⟩
    · omega
  let Pstar : Finset (Finset (Fin n)) := P₂ ∪ T_step3
  have hPstar_sts : IsSTS n Pstar := by
    have hpair_add : ∀ u v : Fin n, u ≠ v → pairBlockCount Pstar u v = 1 := by
      intro u v huv
      unfold pairBlockCount
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj_P2_T3)]
      change pairBlockCount P₂ u v + pairBlockCount T_step3 u v = 1
      rw [hT3_pair u v huv]
      by_cases hadj : (leaveGraph n P₂).Adj u v
      · simp only [hadj, ↓reduceIte]
        have h0 : pairBlockCount P₂ u v = 0 := by
          rw [pairBlockCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro B hB; rcases Finset.mem_filter.mp hB with ⟨hBP2, hu, hv⟩
          exact hadj.2 B hBP2 ⟨hu, hv⟩
        omega
      · simp only [hadj, ↓reduceIte]
        have hpos : 1 ≤ pairBlockCount P₂ u v := by
          have hex : ∃ B ∈ P₂, u ∈ B ∧ v ∈ B := by
            by_contra hnone; push Not at hnone
            exact hadj ⟨huv, fun B hB ⟨hu, hv⟩ => hnone B hB hu hv⟩
          obtain ⟨B, hB, hu, hv⟩ := hex
          exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hu, hv⟩⟩
        have hle1 := hP₂_sts.2 u v huv
        omega
    refine ⟨⟨?_, fun u v huv => le_of_eq (hpair_add u v huv)⟩, hpair_add⟩
    intro B hB
    rcases Finset.mem_union.mp hB with h1 | h2
    · exact hP₂_sts.1 B h1
    · exact hT3_card3 B h2
  have hT3_sub_filt : T_step3 ⊆ Pstar.filter (fun B => B ⊆ R_res) := fun B hB =>
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hB, hT3_sub_R B hB⟩
  have hdiff_eq : Pstar \ T_step3 = P₂ := Finset.union_sdiff_cancel_right hdisj_P2_T3
  refine ⟨Pstar, T_step3, ops1 ++ ops2, hPstar_sts, hT3_sub_filt,
    by simp only [List.length_append]; omega, ?_⟩
  rw [hdiff_eq]
  exact hundo12

/-- **Explicit Fibre-Cardinality Bound for Open-Clique Repair (`repair_fibre_card_le`):**
    For any fixed `Pstar ∈ STS(n)`, fixed reserve `R_res` of size `H`, and operation budget `L = 30 * m`,
    the set of partial STSs `P` reconstructible as `undoOps (Pstar \ T_step3) ops` with
    `T_step3 ⊆ Pstar.filter (· ⊆ R_res)` and `ops.length ≤ L` has cardinality at most
    `2 ^ (H * H / 6) * (L + 1) * (2 * n ^ 3) ^ L`! -/
theorem repair_fibre_card_le {n H L : ℕ} (hn : 1 ≤ n) (R_res : Finset (Fin n)) (hH : R_res.card = H)
    (Pstar : Finset (Finset (Fin n))) (hPstar : IsSTS n Pstar) :
    let PR := Pstar.filter (fun B => B ⊆ R_res)
    let fib : Finset (Finset (Finset (Fin n))) :=
      by classical exact Finset.univ.filter (fun P => ∃ (T : Finset (Finset (Fin n))) (ops : List (RepairOp n)),
        T ⊆ PR ∧ ops.length ≤ L ∧ undoOps (Pstar \ T) ops = P)
    fib.card ≤ 2 ^ (H * H / 6) * (L + 1) * (2 * n ^ 3) ^ L := by
  classical
  intro PR fib
  let opEquiv : RepairOp n ≃ Bool × (Fin n × Fin n × Fin n) :=
    { toFun := fun op => match op with
        | .switch a b p => (false, (a, b, p))
        | .insertTri a b c => (true, (a, b, c))
      invFun := fun p => if p.1 then .insertTri p.2.1 p.2.2.1 p.2.2.2 else .switch p.2.1 p.2.2.1 p.2.2.2
      left_inv := fun op => by cases op <;> rfl
      right_inv := fun ⟨b, a, x, y⟩ => by cases b <;> rfl }
  let instOp : Fintype (RepairOp n) := Fintype.ofEquiv _ opEquiv.symm
  have hOp_card : Fintype.card (RepairOp n) = 2 * n ^ 3 := by
    rw [Fintype.card_congr opEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    ring
  let Code := PR.powerset × Σ k : Fin (L + 1), (Fin k.1 → RepairOp n)
  let decode : Code → Finset (Finset (Fin n)) :=
    fun ⟨T, ⟨k, f⟩⟩ => undoOps (Pstar \ T.1) (List.ofFn f)
  have hsub : fib ⊆ Finset.univ.image decode := by
    intro P hP
    obtain ⟨T, ops, hTsub, hlen, hundo⟩ := (Finset.mem_filter.mp hP).2
    refine Finset.mem_image.mpr ⟨⟨⟨T, Finset.mem_powerset.mpr hTsub⟩,
      ⟨⟨ops.length, by omega⟩, fun i => ops.get i⟩⟩, Finset.mem_univ _, ?_⟩
    dsimp only [decode]
    rw [List.ofFn_get, hundo]
  have hcode_card : Fintype.card Code ≤ 2 ^ (H * H / 6) * (L + 1) * (2 * n ^ 3) ^ L := by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, Fintype.card_sigma]
    have hPR_le : PR.card ≤ H * H / 6 := reserve_tri_card_le R_res hH hPstar.1
    have h2_le : 2 ^ PR.card ≤ 2 ^ (H * H / 6) := Nat.pow_le_pow_right (by norm_num) hPR_le
    have hsum_le : ∑ k : Fin (L + 1), Fintype.card (Fin k.1 → RepairOp n) ≤
        (L + 1) * (2 * n ^ 3) ^ L := by
      calc ∑ k : Fin (L + 1), Fintype.card (Fin k.1 → RepairOp n)
          = ∑ k : Fin (L + 1), (2 * n ^ 3) ^ k.1 := by
            apply Finset.sum_congr rfl; intro k _
            rw [Fintype.card_fun, Fintype.card_fin, hOp_card]
        _ ≤ ∑ _k : Fin (L + 1), (2 * n ^ 3) ^ L := by
            apply Finset.sum_le_sum; intro k _
            exact Nat.pow_le_pow_right (by positivity) (by omega)
        _ = (L + 1) * (2 * n ^ 3) ^ L := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc 2 ^ PR.card * ∑ k : Fin (L + 1), Fintype.card (Fin k.1 → RepairOp n)
        ≤ 2 ^ (H * H / 6) * ((L + 1) * (2 * n ^ 3) ^ L) := Nat.mul_le_mul h2_le hsum_le
      _ = 2 ^ (H * H / 6) * (L + 1) * (2 * n ^ 3) ^ L := by ring
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simpa using hcode_card))

end StsE2E
