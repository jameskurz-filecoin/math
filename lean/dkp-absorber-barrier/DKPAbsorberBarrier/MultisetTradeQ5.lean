module

public import DKPAbsorberBarrier.MultisetTradeBase
public import Mathlib.Tactic

/-!
# Sharp Closed-Trade Bound and Exact `d_abs(K_5) ≥ 5` Absorber Barrier via Multiset Induction

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Completes the simultaneous multiset induction `(C)` and `(O)` at `q = 5`:
1. Low-vertex partition structure at `q = 5`: every low nonroot `x` has all four blocks
   `A₁, A₂, B₁, B₂` in the residual family `F_res`, every opposite pair shares a triple, and
   `((Aᵢ - {x}) ∩ (B₁ - {x})) + ((Aᵢ - {x}) ∩ (B₂ - {x})) = Aᵢ - {x}`;
2. Three-low classification (§5.1): every residual block has at most `3` low vertices, and
   every `3`-low block either has a common opposite partner sharing all three lows (with disjoint
   low-free complements `S, T`), or has the repeated-symbol form `xyzcc` with `t(c) ≥ 5` (if `c ∉ R`);
3. Pair-graph components via equivalence relation / orbit closure (§5.2): well-definedness,
   bipartiteness (`U + S = U' + T, U + T = U' + S → U = U' → S = T`), simplicity, disjointness
   from `xyzcc` and across components, and `60`-scaled integer charging (`j ≤ m` or `m ≥ 7`);
4. Local replacements (§6) for the four small dense components `(a, b, j) ∈ {(3, 2, 6), (3, 3, 7),
   (3, 3, 8), (3, 3, 9)}` using fresh natural-number symbols above `sup (usedVerts F ∪ R)`;
5. Full simultaneous induction `multiset_simultaneous_q5`, lifting to `closed_k5_trade_sharp_bound`
   (`5 |V(E)| ≤ |E| + 10`) and `k5_absorber_strict_gt_five` (`e(H) ≥ 5 |U| + 10 > 5 |U|`,
   proving `d_abs(K_5) ≥ 5` with strict non-attainment end-to-end in Lean 4.37.0).
-/

@[expose] public section

namespace DKPAbsorberBarrier.MultisetTrade

open Finset

/-! ### Section 5.0: Low Nonroots and Exact Triple-Partition Structure at `q = 5` -/

/-- Helper: monotonicity of `Multiset.sum` on `ℕ`. -/
lemma multiset_sum_le_of_le {M N : Multiset ℕ} (h : M ≤ N) : M.sum ≤ N.sum := by
  rw [← add_tsub_cancel_of_le h, Multiset.sum_add]
  exact Nat.le_add_right _ _

/-- A vertex `x` is **low** relative to `(F, F_res, R)` if `x ∉ R`, `posCount F x = 2`,
and `x` appears in at least one residual block of `F_res`. -/
def IsLow (F F_res : SignedFamily) (R : Finset ℕ) (x : ℕ) : Prop :=
  x ∉ R ∧ posCount F x = 2 ∧ ∃ sb ∈ F_res, x ∈ sb.2

/-- Helper: deleting a multiplicity-1 element `x` from both `A` and `B` reduces `(A ∩ B).card` by `1`. -/
lemma card_inter_sub_singleton {A B : Multiset ℕ} {x : ℕ}
    (hAx : A.count x = 1) (hBx : B.count x = 1) :
    ((A - {x}) ∩ (B - {x})).card + 1 = (A ∩ B).card := by
  have heq : ((A - {x}) ∩ (B - {x})) + {x} = A ∩ B := by
    ext y
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub, Multiset.count_singleton]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]; omega
    · simp [hyx]
  rw [← heq, Multiset.card_add, Multiset.card_singleton]

/-- At `q = 5`, every low vertex `x` has all four of its blocks in `F_res`, every opposite pair
intersects in cardinality `3`, and deleting `x` gives exact partitions
`((Aᵢ - {x}) ∩ (B₁ - {x})) + ((Aᵢ - {x}) ∩ (B₂ - {x})) = Aᵢ - {x}` (and symmetrically for `Bⱼ`). -/
lemma q5_low_structure
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {x : ℕ} (hxLow : IsLow F F_res R x) :
    ∃ A₁ A₂ B₁ B₂ : Multiset ℕ,
      ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) ≤ F_res ∧
      A₁.count x = 1 ∧ A₂.count x = 1 ∧ B₁.count x = 1 ∧ B₂.count x = 1 ∧
      (∀ sb ∈ F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}, sb.2.count x = 0) ∧
      (A₁ - {x}) + (A₂ - {x}) = (B₁ - {x}) + (B₂ - {x}) ∧
      (A₁ ∩ B₁).card = 3 ∧ (A₁ ∩ B₂).card = 3 ∧ (A₂ ∩ B₁).card = 3 ∧ (A₂ ∩ B₂).card = 3 ∧
      ((A₁ - {x}) ∩ (B₁ - {x})) + ((A₁ - {x}) ∩ (B₂ - {x})) = A₁ - {x} ∧
      ((A₂ - {x}) ∩ (B₁ - {x})) + ((A₂ - {x}) ∩ (B₂ - {x})) = A₂ - {x} ∧
      ((B₁ - {x}) ∩ (A₁ - {x})) + ((B₁ - {x}) ∩ (A₂ - {x})) = B₁ - {x} ∧
      ((B₂ - {x}) ∩ (A₁ - {x})) + ((B₂ - {x}) ∩ (A₂ - {x})) = B₂ - {x} := by
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hResUnif : IsUniform 5 F_res := isUniform_of_le hF hResLe
  have hResNoId : ¬ HasIdenticalOpp F_res := fun ⟨B, h1, h2⟩ =>
    hNoId ⟨B, Multiset.mem_of_le hResLe h1, Multiset.mem_of_le hResLe h2⟩
  rcases mult_two_all_in_twins_or_all_in_res (by decide) hF hNoId hBdry hDecomp hTap hResNoTw
      hxLow.1 hxLow.2.1 with hnone | ⟨A₁, A₂, B₁, B₂, h4le, hA1c, hA2c, hB1c, hB2c, hnbr⟩
  · rcases hxLow.2.2 with ⟨sb, hsb, hxsb⟩
    exact absurd hxsb (hnone sb hsb)
  · have hA1m : (true, A₁) ∈ F_res := Multiset.mem_of_le h4le (by simp)
    have hA2m : (true, A₂) ∈ F_res := Multiset.mem_of_le h4le (by simp)
    have hB1m : (false, B₁) ∈ F_res := Multiset.mem_of_le h4le (by simp)
    have hB2m : (false, B₂) ∈ F_res := Multiset.mem_of_le h4le (by simp)
    have hle11 : (A₁ ∩ B₁).card ≤ 3 := residual_inter_le (by decide) hResUnif hResNoId hResNoTw hA1m hB1m
    have hle12 : (A₁ ∩ B₂).card ≤ 3 := residual_inter_le (by decide) hResUnif hResNoId hResNoTw hA1m hB2m
    have hle21 : (A₂ ∩ B₁).card ≤ 3 := residual_inter_le (by decide) hResUnif hResNoId hResNoTw hA2m hB1m
    have hle22 : (A₂ ∩ B₂).card ≤ 3 := residual_inter_le (by decide) hResUnif hResNoId hResNoTw hA2m hB2m
    -- Generic partition helper when `U + V = P + Q`, `|U| = 4`, and `|U ∩ P|, |U ∩ Q| ≤ 2`
    have hpart : ∀ U V P Q : Multiset ℕ, U.card = 4 → U + V = P + Q →
        (U ∩ P).card ≤ 2 → (U ∩ Q).card ≤ 2 →
        (U ∩ P).card = 2 ∧ (U ∩ Q).card = 2 ∧ (U ∩ P) + (U ∩ Q) = U := by
      intro U V P Q hUc hsum h1 h2
      obtain ⟨hsub, hge⟩ := low_inter_sum_ge hsum
      have h1e : (U ∩ P).card = 2 := by omega
      have h2e : (U ∩ Q).card = 2 := by omega
      have hsub_card : (U - P).card = 2 := by
        have hsp : (U ∩ P) + (U - P) = U := by
          ext y; simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
        have := congrArg Multiset.card hsp
        rw [Multiset.card_add] at this; omega
      have hsub_eq : U - P = U ∩ Q := Multiset.eq_of_le_of_card_le hsub (by omega)
      have hsp : (U ∩ P) + (U ∩ Q) = U := by
        rw [← hsub_eq]
        ext y; simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
      exact ⟨h1e, h2e, hsp⟩
    have hcard_sub : ∀ C : Multiset ℕ, C.card = 5 → C.count x = 1 → (C - {x}).card = 4 := by
      intro C hC hCx
      have hle : ({x} : Multiset ℕ) ≤ C := Multiset.singleton_le.mpr (Multiset.count_pos.mp (by omega))
      rw [Multiset.card_sub hle, hC, Multiset.card_singleton]
    have hd11 := card_inter_sub_singleton hA1c hB1c
    have hd12 := card_inter_sub_singleton hA1c hB2c
    have hd21 := card_inter_sub_singleton hA2c hB1c
    have hd22 := card_inter_sub_singleton hA2c hB2c
    have hpA1 := hpart (A₁ - {x}) (A₂ - {x}) (B₁ - {x}) (B₂ - {x})
      (hcard_sub A₁ (hResUnif _ hA1m) hA1c) hnbr (by omega) (by omega)
    have hpA2 := hpart (A₂ - {x}) (A₁ - {x}) (B₁ - {x}) (B₂ - {x})
      (hcard_sub A₂ (hResUnif _ hA2m) hA2c) (by rwa [add_comm (A₂ - {x})]) (by omega) (by omega)
    have hpB1 := hpart (B₁ - {x}) (B₂ - {x}) (A₁ - {x}) (A₂ - {x})
      (hcard_sub B₁ (hResUnif _ hB1m) hB1c) hnbr.symm
      (by rw [Multiset.inter_comm]; omega) (by rw [Multiset.inter_comm]; omega)
    have hpB2 := hpart (B₂ - {x}) (B₁ - {x}) (A₁ - {x}) (A₂ - {x})
      (hcard_sub B₂ (hResUnif _ hB2m) hB2c) (by rw [add_comm, hnbr])
      (by rw [Multiset.inter_comm]; omega) (by rw [Multiset.inter_comm]; omega)
    -- Remaining blocks of `F_res` have `count x = 0`
    have hrem0 : ∀ sb ∈ F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}, sb.2.count x = 0 := by
      have hp_res_le : posCount F_res x ≤ 2 := by
        have h := posCount_add (twinFamily T) F_res x
        rw [← hDecomp, hxLow.2.1] at h; omega
      have hn_res_le : negCount F_res x ≤ 2 := by
        have h := negCount_add (twinFamily T) F_res x
        have heq := nonroot_posCount_eq_negCount (by decide) hF hBdry hxLow.1
        have hp2 : posCount F x = 2 := hxLow.2.1
        rw [← hDecomp] at h; omega
      have hp4 : posCount {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} x = 2 := by
        simp [posCount, Multiset.insert_eq_cons, hA1c, hA2c]
      have hn4 : negCount {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} x = 2 := by
        simp [negCount, Multiset.insert_eq_cons, hB1c, hB2c]
      have hp_rem : posCount (F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}) x = 0 := by
        have h := posCount_add {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}
          (F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}) x
        rw [add_tsub_cancel_of_le h4le, hp4] at h; omega
      have hn_rem : negCount (F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}) x = 0 := by
        have h := negCount_add {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}
          (F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}) x
        rw [add_tsub_cancel_of_le h4le, hn4] at h; omega
      intro sb hsb
      cases hs : sb.1
      · have hle := Multiset.le_sum_of_mem
          (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
            sb.2.count x ∈ (F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}).map
              (fun t => if t.1 then 0 else t.2.count x))
        change _ ≤ negCount _ x at hle; omega
      · have hle := Multiset.le_sum_of_mem
          (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
            sb.2.count x ∈ (F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}).map
              (fun t => if t.1 then t.2.count x else 0))
        change _ ≤ posCount _ x at hle; omega
    exact ⟨A₁, A₂, B₁, B₂, h4le, hA1c, hA2c, hB1c, hB2c, hrem0, hnbr,
      by omega, by omega, by omega, by omega, hpA1.2.2, hpA2.2.2, hpB1.2.2, hpB2.2.2⟩

/-- Helper: every low vertex `x` occurs with multiplicity at most `1` in every residual block `sb ∈ F_res`. -/
lemma q5_low_count_le_one
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {x : ℕ} (hxLow : IsLow F F_res R x) {sb : SignedBlock} (hsb : sb ∈ F_res) :
    sb.2.count x ≤ 1 := by
  obtain ⟨A₁, A₂, B₁, B₂, _, hA1c, hA2c, hB1c, hB2c, hrem0, _⟩ :=
    q5_low_structure hF hNoId hBdry hDecomp hTap hResNoTw hxLow
  by_cases hmem : sb ∈ ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily)
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · have hmem_sub : sb ∈ F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} := by
      rw [Multiset.mem_sub]
      have hc0 : ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily).count sb = 0 :=
        Multiset.count_eq_zero.mpr hmem
      have hcf : 0 < F_res.count sb := Multiset.count_pos.mpr hsb
      omega
    rw [hrem0 sb hmem_sub]; exact Nat.zero_le 1

/-- Sign-symmetric version of `q5_low_structure`: for any `(s, A) ∈ F_res` containing low `x`,
there exist the other same-sign block `A₂` and the two opposite blocks `B₁, B₂` at `x` with
`((A - {x}) ∩ (B₁ - {x})) + ((A - {x}) ∩ (B₂ - {x})) = A - {x}` and `(A ∩ B₁).card = (A ∩ B₂).card = 3`,
and every remaining block of `F_res` avoids `x`. -/
lemma q5_low_at_block
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {s : Bool} {A : Multiset ℕ} (hA : (s, A) ∈ F_res) {x : ℕ} (hxA : x ∈ A)
    (hxLow : IsLow F F_res R x) :
    ∃ A₂ B₁ B₂ : Multiset ℕ,
      ({(s, A), (s, A₂), (!s, B₁), (!s, B₂)} : SignedFamily) ≤ F_res ∧
      A.count x = 1 ∧ A₂.count x = 1 ∧ B₁.count x = 1 ∧ B₂.count x = 1 ∧
      (∀ sb ∈ F_res - {(s, A), (s, A₂), (!s, B₁), (!s, B₂)}, sb.2.count x = 0) ∧
      (A - {x}) + (A₂ - {x}) = (B₁ - {x}) + (B₂ - {x}) ∧
      (A ∩ B₁).card = 3 ∧ (A ∩ B₂).card = 3 ∧
      ((A - {x}) ∩ (B₁ - {x})) + ((A - {x}) ∩ (B₂ - {x})) = A - {x} := by
  obtain ⟨A₁, A₂, B₁, B₂, h4le, hA1c, hA2c, hB1c, hB2c, hrem0, hnbr,
    hc11, hc12, hc21, hc22, hpA1, hpA2, hpB1, hpB2⟩ :=
    q5_low_structure hF hNoId hBdry hDecomp hTap hResNoTw hxLow
  have hmem4 : (s, A) ∈ ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) := by
    by_contra hnot
    have hmem_sub : (s, A) ∈ F_res - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} := by
      rw [Multiset.mem_sub]
      have hc0 : ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily).count (s, A) = 0 :=
        Multiset.count_eq_zero.mpr hnot
      have hcf : 0 < F_res.count (s, A) := Multiset.count_pos.mpr hA
      omega
    have h0 := hrem0 (s, A) hmem_sub
    have hpos : 0 < A.count x := Multiset.count_pos.mpr hxA
    dsimp only at h0; omega
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem4
  rcases hmem4 with h | h | h | h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨A₂, B₁, B₂, h4le, hA1c, hA2c, hB1c, hB2c, hrem0, hnbr, hc11, hc12, hpA1⟩
  · rcases Prod.mk.inj h with ⟨rfl, hEq⟩
    subst hEq
    have hperm : ({(true, A), (true, A₁), (false, B₁), (false, B₂)} : SignedFamily) =
        {(true, A₁), (true, A), (false, B₁), (false, B₂)} := by
      ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    refine ⟨A₁, B₁, B₂, ?_, hA2c, hA1c, hB1c, hB2c, ?_, by rwa [add_comm (A - {x})], hc21, hc22, hpA2⟩
    · change ({(true, A), (true, A₁), (false, B₁), (false, B₂)} : SignedFamily) ≤ F_res
      rw [hperm]; exact h4le
    · change ∀ sb ∈ F_res - {(true, A), (true, A₁), (false, B₁), (false, B₂)}, sb.2.count x = 0
      rw [hperm]; exact hrem0
  · rcases Prod.mk.inj h with ⟨rfl, hEq⟩
    subst hEq
    have hperm : ({(false, A), (false, B₂), (true, A₁), (true, A₂)} : SignedFamily) =
        {(true, A₁), (true, A₂), (false, A), (false, B₂)} := by
      ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    refine ⟨B₂, A₁, A₂, ?_, hB1c, hB2c, hA1c, hA2c, ?_, hnbr.symm,
      by rwa [Multiset.inter_comm], by rwa [Multiset.inter_comm], hpB1⟩
    · change ({(false, A), (false, B₂), (true, A₁), (true, A₂)} : SignedFamily) ≤ F_res
      rw [hperm]; exact h4le
    · change ∀ sb ∈ F_res - {(false, A), (false, B₂), (true, A₁), (true, A₂)}, sb.2.count x = 0
      rw [hperm]; exact hrem0
  · rcases Prod.mk.inj h with ⟨rfl, hEq⟩
    subst hEq
    have hperm : ({(false, A), (false, B₁), (true, A₁), (true, A₂)} : SignedFamily) =
        {(true, A₁), (true, A₂), (false, B₁), (false, A)} := by
      ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    refine ⟨B₁, A₁, A₂, ?_, hB2c, hB1c, hA1c, hA2c, ?_, by rw [add_comm, hnbr],
      by rwa [Multiset.inter_comm], by rwa [Multiset.inter_comm], hpB2⟩
    · change ({(false, A), (false, B₁), (true, A₁), (true, A₂)} : SignedFamily) ≤ F_res
      rw [hperm]; exact h4le
    · change ∀ sb ∈ F_res - {(false, A), (false, B₁), (true, A₁), (true, A₂)}, sb.2.count x = 0
      rw [hperm]; exact hrem0

/-- If `(s, A) ∈ F_res` contains two distinct low vertices `x ≠ y`, then among the two opposite blocks
`(!s, B₁), (!s, B₂)` at `x`, `y` belongs to **exactly one** of them (and hence `B₁ ≠ B₂`,
and `(!s, B)` is the unique opposite block in `F_res` containing both `x` and `y`, and `A` has
multiplicity `1` in `F_res`). -/
lemma q5_two_lows_unique_partner
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {s : Bool} {A : Multiset ℕ} (hA : (s, A) ∈ F_res)
    {x y : ℕ} (hxy : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hxLow : IsLow F F_res R x) (hyLow : IsLow F F_res R y) :
    F_res.count (s, A) = 1 ∧
    ∃ B : Multiset ℕ,
      (!s, B) ∈ F_res ∧ x ∈ B ∧ y ∈ B ∧ F_res.count (!s, B) = 1 ∧
      ∀ C : Multiset ℕ, (!s, C) ∈ F_res → x ∈ C → y ∈ C → C = B := by
  obtain ⟨A₂, B₁, B₂, h4le, hAx, hA2x, hB1x, hB2x, hrem0, hnbr, _, _, hpA⟩ :=
    q5_low_at_block hF hNoId hBdry hDecomp hTap hResNoTw hA hxA hxLow
  have hAy : A.count y = 1 := by
    have hle : A.count y ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hyLow hA
    have hpos : 0 < A.count y := Multiset.count_pos.mpr hyA
    omega
  -- From `hpA`, `min 1 (B₁.count y) + min 1 (B₂.count y) = 1`!
  have hcnt_y := congrArg (fun M => M.count y) hpA
  simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub,
    Multiset.count_singleton, ite_eq_right_iff.mpr (fun h : y = x => absurd h.symm hxy),
    Nat.sub_zero, hAy] at hcnt_y
  have hB1m : (!s, B₁) ∈ F_res := Multiset.mem_of_le h4le (by simp)
  have hB2m : (!s, B₂) ∈ F_res := Multiset.mem_of_le h4le (by simp)
  have hB1y_le : B₁.count y ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hyLow hB1m
  have hB2y_le : B₂.count y ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hyLow hB2m
  -- Hence `B₁.count y + B₂.count y = 1`!
  have hBsum : B₁.count y + B₂.count y = 1 := by omega
  -- Also `A ≠ A₂` (if `A = A₂`, then from `hnbr`, `A.count y + A.count y = B₁.count y + B₂.count y = 1`, impossible!)
  have hA_ne_A2 : A ≠ A₂ := by
    intro heq; subst heq
    have hny := congrArg (fun M => M.count y) hnbr
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_singleton,
      ite_eq_right_iff.mpr (fun h : y = x => absurd h.symm hxy), Nat.sub_zero] at hny
    omega
  have hA_cnt1 : F_res.count (s, A) = 1 := by
    have hsplit : F_res = {(s, A), (s, A₂), (!s, B₁), (!s, B₂)} +
        (F_res - {(s, A), (s, A₂), (!s, B₁), (!s, B₂)}) := (add_tsub_cancel_of_le h4le).symm
    have hrem_not : (s, A) ∉ F_res - {(s, A), (s, A₂), (!s, B₁), (!s, B₂)} := fun hm => by
      have h0 := hrem0 (s, A) hm; dsimp only at h0; omega
    have h1 := congrArg (fun M => M.count (s, A)) hsplit
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hrem_not, add_zero] at h1
    have hne_op : ∀ C : Multiset ℕ, (s, A) ≠ (!s, C) := fun C h => by
      have := congrArg Prod.fst h; cases s <;> simp at this
    have hne_A2 : (s, A) ≠ (s, A₂) := fun h => hA_ne_A2 (congrArg Prod.snd h)
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h hne_A2),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_op B₁)),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_op B₂))] at h1
    omega
  have hB1_ne_B2 : B₁ ≠ B₂ := by intro heq; subst heq; omega
  -- Pick `B` as whichever of `B₁, B₂` contains `y`
  have hB_cnt1 : ∀ C : Multiset ℕ, (C = B₁ ∨ C = B₂) → F_res.count (!s, C) = 1 := by
    intro C hC
    have hsplit : F_res = {(s, A), (s, A₂), (!s, B₁), (!s, B₂)} +
        (F_res - {(s, A), (s, A₂), (!s, B₁), (!s, B₂)}) := (add_tsub_cancel_of_le h4le).symm
    have hCx : C.count x = 1 := hC.elim (· ▸ hB1x) (· ▸ hB2x)
    have hrem_not : (!s, C) ∉ F_res - {(s, A), (s, A₂), (!s, B₁), (!s, B₂)} := fun hm => by
      have h0 := hrem0 (!s, C) hm; dsimp only at h0; omega
    have h1 := congrArg (fun M => M.count (!s, C)) hsplit
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hrem_not, add_zero] at h1
    have hne_s : ∀ D : Multiset ℕ, (!s, C) ≠ (s, D) := fun D h => by
      have := congrArg Prod.fst h; cases s <;> simp at this
    rcases hC with hC1 | hC2
    · subst hC1
      have hne2 : (!s, C) ≠ (!s, B₂) := fun h => hB1_ne_B2 (congrArg Prod.snd h)
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
        ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h (hne_s A)),
        ite_eq_right_iff.mpr (fun h => absurd h (hne_s A₂)),
        ite_eq_right_iff.mpr (fun h => absurd h hne2)] at h1
      omega
    · subst hC2
      have hne1 : (!s, C) ≠ (!s, B₁) := fun h => hB1_ne_B2 (congrArg Prod.snd h).symm
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
        ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h (hne_s A)),
        ite_eq_right_iff.mpr (fun h => absurd h (hne_s A₂)),
        ite_eq_right_iff.mpr (fun h => absurd h hne1)] at h1
      omega
  have hmem_B12 : ∀ C : Multiset ℕ, (!s, C) ∈ F_res → x ∈ C → C = B₁ ∨ C = B₂ := by
    intro C hC hxC
    have hmem4 : (!s, C) ∈ ({(s, A), (s, A₂), (!s, B₁), (!s, B₂)} : SignedFamily) := by
      by_contra hnot
      have hsub : (!s, C) ∈ F_res - {(s, A), (s, A₂), (!s, B₁), (!s, B₂)} := by
        rw [Multiset.mem_sub]
        have hc0 : ({(s, A), (s, A₂), (!s, B₁), (!s, B₂)} : SignedFamily).count (!s, C) = 0 :=
          Multiset.count_eq_zero.mpr hnot
        have hcf : 0 < F_res.count (!s, C) := Multiset.count_pos.mpr hC
        omega
      have h0 := hrem0 (!s, C) hsub
      have hpos : 0 < C.count x := Multiset.count_pos.mpr hxC
      dsimp only at h0; omega
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem4
    rcases hmem4 with h | h | h | h
    · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
    · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
    · left; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
  rcases (show B₁.count y = 1 ∧ B₂.count y = 0 ∨ B₁.count y = 0 ∧ B₂.count y = 1 by omega) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨hA_cnt1, B₁, hB1m, Multiset.count_pos.mp (by omega), Multiset.count_pos.mp (by omega),
      hB_cnt1 B₁ (Or.inl rfl), fun C hC hxC hyC => ?_⟩
    rcases hmem_B12 C hC hxC with hEq | hEq
    · exact hEq
    · have : 0 < B₂.count y := Multiset.count_pos.mpr (hEq ▸ hyC); omega
  · refine ⟨hA_cnt1, B₂, hB2m, Multiset.count_pos.mp (by omega), Multiset.count_pos.mp (by omega),
      hB_cnt1 B₂ (Or.inr rfl), fun C hC hxC hyC => ?_⟩
    rcases hmem_B12 C hC hxC with hEq | hEq
    · have : 0 < B₁.count y := Multiset.count_pos.mpr (hEq ▸ hyC); omega
    · exact hEq

/-! ### Section 5.1: Classification of Residual Blocks with Three Low Vertices -/

open Classical in
/-- Section 5.1: Every residual block `(s, A) ∈ F_res` at `q = 5` contains at most `3` low vertices.
Moreover, if `A` contains `3` distinct low vertices `x, y, z`, then EITHER:
(1) **Triple-partner pattern:** there exists an opposite block `(!s, B) ∈ F_res` with `A ∩ B = {x, y, z}`,
    and the disjoint 2-multisets `S := A - {x, y, z}`, `T := B - {x, y, z}` contain NO low vertices; OR
(2) **Repeated-symbol pattern:** `A = {x, y, z, c, c}` for some vertex `c` which is NOT low,
    no opposite residual block contains all three of `x, y, z`, and if `c ∉ R` then `posCount F c ≥ 5`. -/
lemma q5_three_lows_classification
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {s : Bool} {A : Multiset ℕ} (hA : (s, A) ∈ F_res) :
    (A.filter (IsLow F F_res R)).card ≤ 3 ∧
    ∀ x y z : ℕ, x ≠ y → x ≠ z → y ≠ z →
      x ∈ A → y ∈ A → z ∈ A →
      IsLow F F_res R x → IsLow F F_res R y → IsLow F F_res R z →
      (∃ B : Multiset ℕ, (!s, B) ∈ F_res ∧ A ∩ B = {x, y, z} ∧
        (∀ w ∈ A - {x, y, z}, ¬ IsLow F F_res R w) ∧
        (∀ w ∈ B - {x, y, z}, ¬ IsLow F F_res R w)) ∨
      (∃ c : ℕ, A = {x, y, z, c, c} ∧ ¬ IsLow F F_res R c ∧
        (∀ B : Multiset ℕ, (!s, B) ∈ F_res → ¬ (x ∈ B ∧ y ∈ B ∧ z ∈ B)) ∧
        (c ∉ R → 5 ≤ posCount F c)) := by
  classical
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hResUnif : IsUniform 5 F_res := isUniform_of_le hF hResLe
  have hResNoId : ¬ HasIdenticalOpp F_res := fun ⟨B, h1, h2⟩ =>
    hNoId ⟨B, Multiset.mem_of_le hResLe h1, Multiset.mem_of_le hResLe h2⟩
  have hAcard : A.card = 5 := hResUnif (s, A) hA
  -- First prove the classification for any triple of distinct lows `x, y, z ∈ A`
  have hclass : ∀ x y z : ℕ, x ≠ y → x ≠ z → y ≠ z →
      x ∈ A → y ∈ A → z ∈ A →
      IsLow F F_res R x → IsLow F F_res R y → IsLow F F_res R z →
      (∃ B : Multiset ℕ, (!s, B) ∈ F_res ∧ A ∩ B = {x, y, z} ∧
        (∀ w ∈ A - {x, y, z}, ¬ IsLow F F_res R w) ∧
        (∀ w ∈ B - {x, y, z}, ¬ IsLow F F_res R w)) ∨
      (∃ c : ℕ, A = {x, y, z, c, c} ∧ ¬ IsLow F F_res R c ∧
        (∀ B : Multiset ℕ, (!s, B) ∈ F_res → ¬ (x ∈ B ∧ y ∈ B ∧ z ∈ B)) ∧
        (c ∉ R → 5 ≤ posCount F c)) := by
    intro x y z hxy hxz hyz hxA hyA hzA hxL hyL hzL
    obtain ⟨_, Bxy, hBxy_m, hxBxy, hyBxy, _, hBxy_u⟩ :=
      q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw hA hxy hxA hyA hxL hyL
    obtain ⟨_, Bxz, hBxz_m, hxBxz, hzBxz, _, hBxz_u⟩ :=
      q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw hA hxz hxA hzA hxL hzL
    obtain ⟨_, Byz, hByz_m, hyByz, hzByz, _, hByz_u⟩ :=
      q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw hA hyz hyA hzA hyL hzL
    have hAx1 : A.count x = 1 := by
      have : A.count x ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hxL hA
      have := Multiset.count_pos.mpr hxA; omega
    have hAy1 : A.count y = 1 := by
      have : A.count y ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hyL hA
      have := Multiset.count_pos.mpr hyA; omega
    have hAz1 : A.count z = 1 := by
      have : A.count z ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hzL hA
      have := Multiset.count_pos.mpr hzA; omega
    -- Subcase 1: Some opposite block `B` contains all three `x, y, z`!
    by_cases hcommon : Bxy = Bxz ∨ Bxy = Byz ∨ Bxz = Byz
    · left
      have hexB : ∃ B : Multiset ℕ, (!s, B) ∈ F_res ∧ x ∈ B ∧ y ∈ B ∧ z ∈ B := by
        rcases hcommon with h | h | h
        · exact ⟨Bxy, hBxy_m, hxBxy, hyBxy, h ▸ hzBxz⟩
        · exact ⟨Bxy, hBxy_m, hxBxy, hyBxy, h ▸ hzByz⟩
        · exact ⟨Bxz, hBxz_m, hxBxz, h ▸ hyByz, hzBxz⟩
      rcases hexB with ⟨B, hBm, hxB, hyB, hzB⟩
      have hAB_le3 : (A ∩ B).card ≤ 3 := by
        cases s
        · rw [Multiset.inter_comm]; exact residual_inter_le (by decide) hResUnif hResNoId hResNoTw hBm hA
        · exact residual_inter_le (by decide) hResUnif hResNoId hResNoTw hA hBm
      have hxyz_le : ({x, y, z} : Multiset ℕ) ≤ A ∩ B := by
        rw [Multiset.le_iff_count]
        intro w
        rw [Multiset.count_inter]
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        by_cases hwx : w = x
        · subst hwx; simp [hxy, hxz]; exact ⟨Multiset.count_pos.mpr hxA, Multiset.count_pos.mpr hxB⟩
        · by_cases hwy : w = y
          · subst hwy; simp [Ne.symm hxy, hyz]; exact ⟨Multiset.count_pos.mpr hyA, Multiset.count_pos.mpr hyB⟩
          · by_cases hwz : w = z
            · subst hwz; simp [Ne.symm hxz, Ne.symm hyz]; exact ⟨Multiset.count_pos.mpr hzA, Multiset.count_pos.mpr hzB⟩
            · simp [hwx, hwy, hwz]
      have hAB_eq : A ∩ B = {x, y, z} :=
        (Multiset.eq_of_le_of_card_le hxyz_le (by simpa using hAB_le3)).symm
      -- Show no 4th low `w ∈ A - {x, y, z}` can exist: `w` would lie in the SECOND opposite block at EACH of `x, y, z`,
      -- giving 3 distinct opposite blocks containing `w`, impossible since a low has only 2 opposite blocks!
      have hno4 : ∀ (s₀ : Bool) (X Y : Multiset ℕ), (s₀, X) ∈ F_res → (!s₀, Y) ∈ F_res →
          X ∩ Y = {x, y, z} → ∀ w ∈ X - {x, y, z}, ¬ IsLow F F_res R w := by
        intro s₀ X Y hXm hYm hXY w hw hwL
        have hwX : w ∈ X := Multiset.mem_of_le (Multiset.sub_le_self X _) hw
        have hwx : w ≠ x := by
          intro h; subst h
          have h1 := congrArg (fun M => M.count w) hXY
          have hXw : X.count w ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hwL hXm
          have hpos : 0 < (X - {w, y, z}).count w := Multiset.count_pos.mpr hw
          rw [Multiset.count_sub] at hpos
          have hc3 : 1 ≤ ({w, y, z} : Multiset ℕ).count w := Multiset.count_pos.mpr (by simp)
          omega
        have hwy : w ≠ y := by
          intro h; subst h
          have hXw : X.count w ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hwL hXm
          have hpos : 0 < (X - {x, w, z}).count w := Multiset.count_pos.mpr hw
          rw [Multiset.count_sub] at hpos
          have hc3 : 1 ≤ ({x, w, z} : Multiset ℕ).count w := Multiset.count_pos.mpr (by simp)
          omega
        have hwz : w ≠ z := by
          intro h; subst h
          have hXw : X.count w ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hwL hXm
          have hpos : 0 < (X - {x, y, w}).count w := Multiset.count_pos.mpr hw
          rw [Multiset.count_sub] at hpos
          have hc3 : 1 ≤ ({x, y, w} : Multiset ℕ).count w := Multiset.count_pos.mpr (by simp)
          omega
        have hw_not_Y : w ∉ Y := by
          intro hwY
          have hwXY : w ∈ X ∩ Y := Multiset.mem_inter.mpr ⟨hwX, hwY⟩
          rw [hXY] at hwXY
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hwXY
          rcases hwXY with rfl | rfl | rfl <;> contradiction
        -- For each `u ∈ {x, y, z}`, let `Bu` be the unique opposite block at `u` containing `w`!
        have hex_opp : ∀ u : ℕ, u ∈ ({x, y, z} : Multiset ℕ) → IsLow F F_res R u →
            ∃ Bu : Multiset ℕ, (!s₀, Bu) ∈ F_res ∧ u ∈ Bu ∧ w ∈ Bu ∧ Bu ≠ Y := by
          intro u hu huL
          have huX : u ∈ X := Multiset.mem_of_le (hXY ▸ Multiset.inter_le_left) hu
          have huw : u ≠ w := by
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> exact Ne.symm ‹_›
          obtain ⟨_, Bu, hBum, huBu, hwBu, _, _⟩ :=
            q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw hXm huw huX hwX huL hwL
          exact ⟨Bu, hBum, huBu, hwBu, fun heq => hw_not_Y (heq ▸ hwBu)⟩
        obtain ⟨Bx, hBxm, hxBx, hwBx, hBxY⟩ := hex_opp x (by simp) hxL
        obtain ⟨By, hBym, hyBy, hwBy, hByY⟩ := hex_opp y (by simp) hyL
        obtain ⟨Bz, hBzm, hzBz, hwBz, hBzY⟩ := hex_opp z (by simp) hzL
        -- `Bx, By, Bz` are pairwise distinct! Because `Y` is the unique opposite block at `X` containing `x, y` (etc.)!
        have hxX : x ∈ X := Multiset.mem_of_le (hXY ▸ Multiset.inter_le_left) (by simp)
        have hyX : y ∈ X := Multiset.mem_of_le (hXY ▸ Multiset.inter_le_left) (by simp)
        have hzX : z ∈ X := Multiset.mem_of_le (hXY ▸ Multiset.inter_le_left) (by simp)
        have hxY : x ∈ Y := Multiset.mem_of_le (hXY ▸ Multiset.inter_le_right) (by simp)
        have hyY : y ∈ Y := Multiset.mem_of_le (hXY ▸ Multiset.inter_le_right) (by simp)
        have hzY : z ∈ Y := Multiset.mem_of_le (hXY ▸ Multiset.inter_le_right) (by simp)
        have hBx_ne_By : Bx ≠ By := by
          intro heq; subst heq
          obtain ⟨_, B₀, _, _, _, _, huniq⟩ :=
            q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw hXm hxy hxX hyX hxL hyL
          exact hBxY ((huniq Bx hBxm hxBx hyBy).trans (huniq Y hYm hxY hyY).symm)
        have hBx_ne_Bz : Bx ≠ Bz := by
          intro heq; subst heq
          obtain ⟨_, B₀, _, _, _, _, huniq⟩ :=
            q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw hXm hxz hxX hzX hxL hzL
          exact hBxY ((huniq Bx hBxm hxBx hzBz).trans (huniq Y hYm hxY hzY).symm)
        have hBy_ne_Bz : By ≠ Bz := by
          intro heq; subst heq
          obtain ⟨_, B₀, _, _, _, _, huniq⟩ :=
            q5_two_lows_unique_partner hF hNoId hBdry hDecomp hTap hResNoTw hXm hyz hyX hzX hyL hzL
          exact hByY ((huniq By hBym hyBy hzBz).trans (huniq Y hYm hyY hzY).symm)
        -- Yet `w` is low, so there are at most 2 opposite blocks in `F_res` containing `w`!
        obtain ⟨X₂, W₁, W₂, _, _, _, _, _, hrem_w, _, _, _, _⟩ :=
          q5_low_at_block hF hNoId hBdry hDecomp hTap hResNoTw hXm hwX hwL
        have hinW : ∀ C : Multiset ℕ, (!s₀, C) ∈ F_res → w ∈ C → C = W₁ ∨ C = W₂ := by
          intro C hCm hwC
          have hmem4 : (!s₀, C) ∈ ({(s₀, X), (s₀, X₂), (!s₀, W₁), (!s₀, W₂)} : SignedFamily) := by
            by_contra hnot
            have hsub : (!s₀, C) ∈ F_res - {(s₀, X), (s₀, X₂), (!s₀, W₁), (!s₀, W₂)} := by
              rw [Multiset.mem_sub]
              have hc0 : ({(s₀, X), (s₀, X₂), (!s₀, W₁), (!s₀, W₂)} : SignedFamily).count (!s₀, C) = 0 :=
                Multiset.count_eq_zero.mpr hnot
              have hcf : 0 < F_res.count (!s₀, C) := Multiset.count_pos.mpr hCm
              omega
            have h0 := hrem_w (!s₀, C) hsub
            have hpos : 0 < C.count w := Multiset.count_pos.mpr hwC
            dsimp only at h0; omega
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem4
          rcases hmem4 with h | h | h | h
          · exfalso; have := congrArg Prod.fst h; cases s₀ <;> simp at this
          · exfalso; have := congrArg Prod.fst h; cases s₀ <;> simp at this
          · left; exact congrArg Prod.snd h
          · right; exact congrArg Prod.snd h
        rcases hinW Bx hBxm hwBx with rfl | rfl <;>
          rcases hinW By hBym hwBy with h1 | h1 <;>
          rcases hinW Bz hBzm hwBz with h2 | h2
        · exact hBx_ne_By h1.symm
        · exact hBx_ne_By h1.symm
        · exact hBx_ne_Bz h2.symm
        · exact hBy_ne_Bz (h1.trans h2.symm)
        · exact hBy_ne_Bz (h1.trans h2.symm)
        · exact hBx_ne_Bz h2.symm
        · exact hBx_ne_By h1.symm
        · exact hBx_ne_By h1.symm
      refine ⟨B, hBm, hAB_eq, hno4 s A B hA hBm hAB_eq, ?_⟩
      have hBA_eq : B ∩ A = {x, y, z} := by rw [Multiset.inter_comm, hAB_eq]
      exact hno4 (!s) B A (by simpa using hBm) (by simpa using hA) hBA_eq
    · -- Subcase 2: `Bxy, Bxz, Byz` are pairwise distinct!
      right
      push Not at hcommon
      rcases hcommon with ⟨h12, h13, h23⟩
      -- For `x`, the two opposite blocks at `x` in `F_res` are `Bxy` and `Bxz`!
      -- Extract the partition of `A - {x}` by `Bxy - {x}` and `Bxz - {x}`!
      have hpart_pair : ∀ (u v w : ℕ) (Buv Buw : Multiset ℕ),
          u ≠ v → u ≠ w → v ≠ w → u ∈ A → v ∈ A → w ∈ A →
          IsLow F F_res R u →
          (!s, Buv) ∈ F_res → u ∈ Buv → v ∈ Buv →
          (!s, Buw) ∈ F_res → u ∈ Buw → w ∈ Buw → Buv ≠ Buw →
          ((A - {u}) ∩ (Buv - {u})) + ((A - {u}) ∩ (Buw - {u})) = A - {u} ∧
          (A ∩ Buv).card = 3 ∧ (A ∩ Buw).card = 3 := by
        intro u v w Buv Buw _ _ _ huA _ _ huL hBuv huBuv _ hBuw huBuw _ hne
        obtain ⟨A₂, P₁, P₂, _, _, _, _, _, hrem_u, _, hc1, hc2, hp⟩ :=
          q5_low_at_block hF hNoId hBdry hDecomp hTap hResNoTw hA huA huL
        have hinP : ∀ C : Multiset ℕ, (!s, C) ∈ F_res → u ∈ C → C = P₁ ∨ C = P₂ := by
          intro C hCm huC
          have hmem4 : (!s, C) ∈ ({(s, A), (s, A₂), (!s, P₁), (!s, P₂)} : SignedFamily) := by
            by_contra hnot
            have hsub : (!s, C) ∈ F_res - {(s, A), (s, A₂), (!s, P₁), (!s, P₂)} := by
              rw [Multiset.mem_sub]
              have hc0 : ({(s, A), (s, A₂), (!s, P₁), (!s, P₂)} : SignedFamily).count (!s, C) = 0 :=
                Multiset.count_eq_zero.mpr hnot
              have hcf : 0 < F_res.count (!s, C) := Multiset.count_pos.mpr hCm
              omega
            have h0 := hrem_u (!s, C) hsub
            have hpos : 0 < C.count u := Multiset.count_pos.mpr huC
            dsimp only at h0; omega
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem4
          rcases hmem4 with h | h | h | h
          · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
          · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
          · left; exact congrArg Prod.snd h
          · right; exact congrArg Prod.snd h
        rcases hinP Buv hBuv huBuv with rfl | rfl <;> rcases hinP Buw hBuw huBuw with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hp, hc1, hc2⟩
        · exact ⟨by rw [add_comm]; exact hp, hc2, hc1⟩
        · exact absurd rfl hne
      obtain ⟨hp_x, hc_xy, hc_xz⟩ := hpart_pair x y z Bxy Bxz hxy hxz hyz hxA hyA hzA hxL
        hBxy_m hxBxy hyBxy hBxz_m hxBxz hzBxz h12
      obtain ⟨hp_y, _, hc_yz⟩ := hpart_pair y x z Bxy Byz (Ne.symm hxy) hyz hxz hyA hxA hzA hyL
        hBxy_m hyBxy hxBxy hByz_m hyByz hzByz h13
      obtain ⟨hp_z, _, _⟩ := hpart_pair z x y Bxz Byz (Ne.symm hxz) (Ne.symm hyz) hxy hzA hxA hyA hzL
        hBxz_m hzBxz hxBxz hByz_m hzByz hyByz h23
      -- Each of `A ∩ Bxy`, `A ∩ Bxz`, `A ∩ Byz` has size 3 and contains `{x,y}`, `{x,z}`, `{y,z}` respectively:
      have hex_c : ∀ (u v : ℕ) (Buv : Multiset ℕ), u ≠ v → u ∈ A → v ∈ A → u ∈ Buv → v ∈ Buv →
          (A ∩ Buv).card = 3 → ∃ c : ℕ, A ∩ Buv = {u, v, c} := by
        intro u v Buv huv huA hvA huB hvB hc3
        have hle : ({u, v} : Multiset ℕ) ≤ A ∩ Buv := by
          rw [Multiset.le_iff_count]; intro t
          rw [Multiset.count_inter]
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          by_cases htu : t = u
          · subst htu; simp [huv]; exact ⟨Multiset.count_pos.mpr huA, Multiset.count_pos.mpr huB⟩
          · by_cases htv : t = v
            · subst htv; simp [Ne.symm huv]; exact ⟨Multiset.count_pos.mpr hvA, Multiset.count_pos.mpr hvB⟩
            · simp [htu, htv]
        have hrem1 : (A ∩ Buv - {u, v}).card = 1 := by
          rw [Multiset.card_sub hle, hc3]; simp
        obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp hrem1
        refine ⟨c, ?_⟩
        have h1 : A ∩ Buv = {u, v} + {c} := by rw [← hc, add_tsub_cancel_of_le hle]
        rw [h1]; ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons]
      obtain ⟨c₁, hc₁⟩ := hex_c x y Bxy hxy hxA hyA hxBxy hyBxy hc_xy
      obtain ⟨c₂, hc₂⟩ := hex_c x z Bxz hxz hxA hzA hxBxz hzBxz hc_xz
      obtain ⟨c₃, hc₃⟩ := hex_c y z Byz hyz hyA hzA hyByz hzByz hc_yz
      -- Helper: `(A - {u}) ∩ (Buv - {u}) = (A ∩ Buv) - {u}` when `A.count u = 1` and `Buv.count u = 1`
      have hsub_inter : ∀ (u : ℕ) (Buv : Multiset ℕ), A.count u = 1 → Buv.count u = 1 →
          (A - {u}) ∩ (Buv - {u}) = (A ∩ Buv) - {u} := by
        intro u Buv hAu hBu
        ext t
        simp only [Multiset.count_inter, Multiset.count_sub, Multiset.count_singleton]
        by_cases htu : t = u
        · subst htu; simp [hAu, hBu]
        · simp [htu]
      have hBxy_x : Bxy.count x = 1 := by
        have : Bxy.count x ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hxL hBxy_m
        have := Multiset.count_pos.mpr hxBxy; omega
      have hBxz_x : Bxz.count x = 1 := by
        have : Bxz.count x ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hxL hBxz_m
        have := Multiset.count_pos.mpr hxBxz; omega
      have hBxy_y : Bxy.count y = 1 := by
        have : Bxy.count y ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hyL hBxy_m
        have := Multiset.count_pos.mpr hyBxy; omega
      have hByz_y : Byz.count y = 1 := by
        have : Byz.count y ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hyL hByz_m
        have := Multiset.count_pos.mpr hyByz; omega
      have hBxz_z : Bxz.count z = 1 := by
        have : Bxz.count z ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hzL hBxz_m
        have := Multiset.count_pos.mpr hzBxz; omega
      have hByz_z : Byz.count z = 1 := by
        have : Byz.count z ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hzL hByz_m
        have := Multiset.count_pos.mpr hzByz; omega
      -- Rewrite `hp_x`, `hp_y`, `hp_z` to express `A` directly!
      have hA_x : A = {x, y, z, c₁, c₂} := by
        rw [hsub_inter x Bxy hAx1 hBxy_x, hsub_inter x Bxz hAx1 hBxz_x, hc₁, hc₂] at hp_x
        have hadd := congrArg (· + ({x} : Multiset ℕ)) hp_x
        rw [tsub_add_cancel_of_le (Multiset.singleton_le.mpr hxA)] at hadd
        rw [← hadd]
        ext t
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_sub,
          Multiset.count_cons, Multiset.count_singleton]
        by_cases htx : t = x <;> simp [htx] <;> omega
      have hA_y : A = {x, y, z, c₁, c₃} := by
        rw [hsub_inter y Bxy hAy1 hBxy_y, hsub_inter y Byz hAy1 hByz_y, hc₁, hc₃] at hp_y
        have hadd := congrArg (· + ({y} : Multiset ℕ)) hp_y
        rw [tsub_add_cancel_of_le (Multiset.singleton_le.mpr hyA)] at hadd
        rw [← hadd]
        ext t
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_sub,
          Multiset.count_cons, Multiset.count_singleton]
        by_cases hty : t = y <;> simp [hty] <;> omega
      have hA_z : A = {x, y, z, c₂, c₃} := by
        rw [hsub_inter z Bxz hAz1 hBxz_z, hsub_inter z Byz hAz1 hByz_z, hc₂, hc₃] at hp_z
        have hadd := congrArg (· + ({z} : Multiset ℕ)) hp_z
        rw [tsub_add_cancel_of_le (Multiset.singleton_le.mpr hzA)] at hadd
        rw [← hadd]
        ext t
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_sub,
          Multiset.count_cons, Multiset.count_singleton]
        by_cases htz : t = z <;> simp [htz] <;> omega
      -- Comparing `hA_x`, `hA_y`, `hA_z` gives `c₁ = c₂ = c₃`!
      have hc23 : c₂ = c₃ := by
        have h1 : ({c₂} : Multiset ℕ) = {c₃} := by
          have heq := hA_x.symm.trans hA_y
          have h2 : ({x, y, z, c₁} : Multiset ℕ) + {c₂} = {x, y, z, c₁} + {c₃} := by
            have hL : ({x, y, z, c₁} : Multiset ℕ) + {c₂} = {x, y, z, c₁, c₂} := by
              ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons]
            have hR : ({x, y, z, c₁} : Multiset ℕ) + {c₃} = {x, y, z, c₁, c₃} := by
              ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons]
            rw [hL, hR, heq]
          exact add_left_cancel h2
        simpa using h1
      have hc12 : c₁ = c₂ := by
        have h1 : ({c₁} : Multiset ℕ) = {c₂} := by
          have heq := hA_y.symm.trans hA_z
          have h2 : ({x, y, z, c₃} : Multiset ℕ) + {c₁} = {x, y, z, c₃} + {c₂} := by
            have hL : ({x, y, z, c₃} : Multiset ℕ) + {c₁} = {x, y, z, c₁, c₃} := by
              ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
            have hR : ({x, y, z, c₃} : Multiset ℕ) + {c₂} = {x, y, z, c₂, c₃} := by
              ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
            rw [hL, hR, heq]
          exact add_left_cancel h2
        simpa using h1
      subst hc12 hc23
      -- `c₁` has multiplicity `≥ 2` in `A`, so `c₁` is NOT low!
      have hAc1_ge2 : 2 ≤ A.count c₁ := by
        rw [hA_x]; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ↓reduceIte]
        omega
      have hc1_notLow : ¬ IsLow F F_res R c₁ := fun hL => by
        have : A.count c₁ ≤ 1 := q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hL hA; omega
      -- No opposite residual block contains all three of `x, y, z`:
      have hno_all3 : ∀ B : Multiset ℕ, (!s, B) ∈ F_res → ¬ (x ∈ B ∧ y ∈ B ∧ z ∈ B) := by
        rintro B hBm ⟨hxB, hyB, hzB⟩
        exact h12 ((hBxy_u B hBm hxB hyB).symm.trans (hBxz_u B hBm hxB hzB))
      -- If `c₁ ∉ R`, prove `5 ≤ posCount F c₁`!
      have hc1_t5 : c₁ ∉ R → 5 ≤ posCount F c₁ := by
        intro hc1R
        have heq_pn := nonroot_posCount_eq_negCount (by decide) hF hBdry hc1R
        -- Count occurrences of `c₁` on the `!s`-side of `F`!
        -- First, `Bxy, Bxz, Byz` are 3 distinct `(!s)`-blocks in `F_res ≤ F`, each with `count c₁ = 1`!
        have hB_c1_eq1 : ∀ B : Multiset ℕ, (!s, B) ∈ F_res →
            (A ∩ B = {x, y, c₁} ∨ A ∩ B = {x, z, c₁} ∨ A ∩ B = {y, z, c₁}) → B.count c₁ = 1 := by
          intro B hBm hAB
          have h1 : 1 ≤ B.count c₁ := by
            have hmem : c₁ ∈ A ∩ B := by rcases hAB with h | h | h <;> (rw [h]; simp)
            exact Multiset.count_pos.mpr (Multiset.mem_inter.mp hmem).2
          by_contra hne1
          have hge2 : 2 ≤ B.count c₁ := by omega
          have hAB_c1 : 2 ≤ (A ∩ B).count c₁ := by rw [Multiset.count_inter]; omega
          have hAB_c1_le1 : (A ∩ B).count c₁ = 1 := by
            have hcx : c₁ ≠ x := fun h => hc1_notLow (h ▸ hxL)
            have hcy : c₁ ≠ y := fun h => hc1_notLow (h ▸ hyL)
            have hcz : c₁ ≠ z := fun h => hc1_notLow (h ▸ hzL)
            rcases hAB with h | h | h <;>
              (rw [h]; simp [Multiset.insert_eq_cons, hcx, hcy, hcz])
          omega
        have hBxy_c1 : Bxy.count c₁ = 1 := hB_c1_eq1 Bxy hBxy_m (Or.inl hc₁)
        have hBxz_c1 : Bxz.count c₁ = 1 := hB_c1_eq1 Bxz hBxz_m (Or.inr (Or.inl hc₂))
        have hByz_c1 : Byz.count c₁ = 1 := hB_c1_eq1 Byz hByz_m (Or.inr (Or.inr hc₃))
        -- Also, `boundary F c₁ c₁ = 0` (loop balance at `c₁ ∉ R`):
        -- Since `(s, A) ∈ F` has `A.count c₁ ≥ 2`, `ordPairCount A c₁ c₁ ≥ 2 > 0`.
        -- Thus there MUST exist an opposite block `(!s, D) ∈ F` with `D.count c₁ ≥ 2`!
        have hex_D : ∃ D : Multiset ℕ, (!s, D) ∈ F ∧ 2 ≤ D.count c₁ := by
          by_contra hall; push Not at hall
          have hloop0 : boundary F c₁ c₁ = 0 := hBdry c₁ c₁ (Or.inl hc1R)
          -- Every `(!s)`-block in `F` has `count c₁ ≤ 1`, hence `ordPairCount = 0`!
          -- Every `s`-block in `F` has `ordPairCount ≥ 0`, and `(s, A) ∈ F` has `ordPairCount ≥ 2`!
          have hpos_sum : 0 < signVal s * boundary F c₁ c₁ := by
            have hA_in_F : (s, A) ∈ F := Multiset.mem_of_le hResLe hA
            have hsplit : F = {(s, A)} + F.erase (s, A) := by simpa using (Multiset.cons_erase hA_in_F).symm
            rw [hsplit, boundary_add, mul_add]
            have hA_term : 2 ≤ signVal s * boundary {(s, A)} c₁ c₁ := by
              rw [boundary_singleton, ← mul_assoc]
              have hss : signVal s * signVal s = 1 := by cases s <;> decide
              rw [hss, one_mul]
              simp only [ordPairCount, ↓reduceIte]
              have : (2 : ℤ) ≤ (A.count c₁ : ℤ) := by exact_mod_cast hAc1_ge2
              nlinarith
            have hrest_nonneg : 0 ≤ signVal s * boundary (F.erase (s, A)) c₁ c₁ := by
              have hgen : ∀ M : SignedFamily, (∀ D : Multiset ℕ, (!s, D) ∈ M → D.count c₁ < 2) →
                  0 ≤ signVal s * boundary M c₁ c₁ := by
                intro M hM
                induction M using Multiset.induction_on with
                | empty => simp [boundary_zero]
                | cons sb M ih =>
                  have hcons : sb ::ₘ M = {sb} + M := by simp
                  rw [hcons, boundary_add, mul_add]
                  have hih := ih fun D hD => hM D (Multiset.mem_cons_of_mem hD)
                  have h1 : 0 ≤ signVal s * boundary {sb} c₁ c₁ := by
                    rw [boundary_singleton, ← mul_assoc]
                    by_cases hsb_s : sb.1 = s
                    · rw [hsb_s]
                      have hss : signVal s * signVal s = 1 := by cases s <;> decide
                      rw [hss, one_mul]
                      simp only [ordPairCount, ↓reduceIte]
                      have : (0 : ℤ) ≤ (sb.2.count c₁ : ℤ) := Nat.cast_nonneg _
                      rcases Nat.eq_zero_or_pos (sb.2.count c₁) with h0 | hp
                      · simp [h0]
                      · have : (1 : ℤ) ≤ (sb.2.count c₁ : ℤ) := by exact_mod_cast hp
                        nlinarith
                    · have hne : sb.1 = !s := by
                        cases hs1 : sb.1 <;> cases hs2 : s
                        · exact absurd (hs1.trans hs2.symm) hsb_s
                        · rfl
                        · rfl
                        · exact absurd (hs1.trans hs2.symm) hsb_s
                      have hlt2 := hM sb.2 (by rw [← hne]; exact Multiset.mem_cons_self _ _)
                      have h0 : ordPairCount sb.2 c₁ c₁ = 0 := by
                        simp only [ordPairCount, ↓reduceIte]
                        rcases (show sb.2.count c₁ = 0 ∨ sb.2.count c₁ = 1 by omega) with h | h <;> simp [h]
                      rw [h0, mul_zero]
                  linarith
              exact hgen (F.erase (s, A)) fun D hD => hall D (Multiset.mem_of_mem_erase hD)
            linarith
          rw [hloop0, mul_zero] at hpos_sum
          exact lt_irrefl 0 hpos_sum
        rcases hex_D with ⟨D, hDm, hDc1⟩
        -- `Bxy, Bxz, Byz, D` are FOUR pairwise distinct `(!s)`-blocks in `F`!
        have hD_ne_xy : D ≠ Bxy := fun h => by rw [h] at hDc1; omega
        have hD_ne_xz : D ≠ Bxz := fun h => by rw [h] at hDc1; omega
        have hD_ne_yz : D ≠ Byz := fun h => by rw [h] at hDc1; omega
        have h4opp_le : ({(!s, Bxy), (!s, Bxz), (!s, Byz), (!s, D)} : SignedFamily) ≤ F := by
          have hnodup : ({(!s, Bxy), (!s, Bxz), (!s, Byz), (!s, D)} : SignedFamily).Nodup := by
            simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
              Multiset.mem_singleton, Multiset.nodup_singleton, Prod.mk.injEq, true_and, not_or]
            exact ⟨⟨h12, h13, hD_ne_xy.symm⟩, ⟨h23, hD_ne_xz.symm⟩, hD_ne_yz.symm, trivial⟩
          rw [Multiset.le_iff_count]
          intro sb
          by_cases hmem : sb ∈ ({(!s, Bxy), (!s, Bxz), (!s, Byz), (!s, D)} : SignedFamily)
          · rw [Multiset.nodup_iff_count_eq_one.mp hnodup sb hmem]
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact Multiset.count_pos.mpr (Multiset.mem_of_le hResLe hBxy_m)
            · exact Multiset.count_pos.mpr (Multiset.mem_of_le hResLe hBxz_m)
            · exact Multiset.count_pos.mpr (Multiset.mem_of_le hResLe hByz_m)
            · exact Multiset.count_pos.mpr hDm
          · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
        -- Sum of `count c₁` over `(!s)`-blocks of `F` is at least `1 + 1 + 1 + 2 = 5`!
        have hsum_ge5 : 5 ≤ (F.map (fun sb => if sb.1 = !s then sb.2.count c₁ else 0)).sum := by
          have h1 := multiset_sum_le_of_le (Multiset.map_le_map h4opp_le (f := fun sb => if sb.1 = !s then sb.2.count c₁ else 0))
          have h2 : (({(!s, Bxy), (!s, Bxz), (!s, Byz), (!s, D)} : SignedFamily).map
              (fun sb => if sb.1 = !s then sb.2.count c₁ else 0)).sum =
              Bxy.count c₁ + Bxz.count c₁ + Byz.count c₁ + D.count c₁ := by
            simp [Multiset.insert_eq_cons]; ring
          omega
        cases s
        · have hpos_eq : (F.map (fun sb => if sb.1 = !false then sb.2.count c₁ else 0)).sum = posCount F c₁ := by
            simp [posCount]
          omega
        · have hneg_eq : (F.map (fun sb => if sb.1 = !true then sb.2.count c₁ else 0)).sum = negCount F c₁ := by
            unfold negCount; congr 1
            refine Multiset.map_congr rfl fun sb _ => by cases sb.1 <;> simp
          omega
      exact ⟨c₁, hA_x, hc1_notLow, hno_all3, hc1_t5⟩
  -- Deduce `(A.filter (IsLow F F_res R)).card ≤ 3` from `hclass`!
  refine ⟨?_, hclass⟩
  by_contra hgt3
  push Not at hgt3
  -- Every low in `A` has multiplicity `1`, so `A.filter (IsLow ...)` is `Nodup` and has ≥ 4 distinct elements!
  have hnodup : (A.filter (IsLow F F_res R)).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro w
    rw [Multiset.count_filter]
    split_ifs with hw
    · exact q5_low_count_le_one hF hNoId hBdry hDecomp hTap hResNoTw hw hA
    · exact Nat.zero_le 1
  -- Extract 4 distinct low vertices `x, y, z, w ∈ A`
  have hex4 : ∃ x y z w : ℕ, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      x ∈ A.filter (IsLow F F_res R) ∧ y ∈ A.filter (IsLow F F_res R) ∧
      z ∈ A.filter (IsLow F F_res R) ∧ w ∈ A.filter (IsLow F F_res R) := by
    let S := (A.filter (IsLow F F_res R)).toFinset
    have hScard : 4 ≤ S.card := by
      have heq : S.card = (A.filter (IsLow F F_res R)).card := Multiset.toFinset_card_of_nodup hnodup
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (S.erase x).card)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega : 0 < ((S.erase x).erase y).card)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega :
        0 < (((S.erase x).erase y).erase z).card)
    rcases Finset.mem_erase.mp hw with ⟨hwz, hw'⟩
    rcases Finset.mem_erase.mp hw' with ⟨hwy, hw''⟩
    rcases Finset.mem_erase.mp hw'' with ⟨hwx, hwS⟩
    rcases Finset.mem_erase.mp hz with ⟨hzy, hz'⟩
    rcases Finset.mem_erase.mp hz' with ⟨hzx, hzS⟩
    rcases Finset.mem_erase.mp hy with ⟨hyx, hyS⟩
    exact ⟨x, y, z, w, hyx.symm, hzx.symm, hwx.symm, hzy.symm, hwy.symm, hwz.symm,
      Multiset.mem_toFinset.mp hx, Multiset.mem_toFinset.mp hyS,
      Multiset.mem_toFinset.mp hzS, Multiset.mem_toFinset.mp hwS⟩
  rcases hex4 with ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hxF, hyF, hzF, hwF⟩
  rcases Multiset.mem_filter.mp hxF with ⟨hxA, hxL⟩
  rcases Multiset.mem_filter.mp hyF with ⟨hyA, hyL⟩
  rcases Multiset.mem_filter.mp hzF with ⟨hzA, hzL⟩
  rcases Multiset.mem_filter.mp hwF with ⟨hwA, hwL⟩
  rcases hclass x y z hxy hxz hyz hxA hyA hzA hxL hyL hzL with
    ⟨B, _, _, hnoA, _⟩ | ⟨c, hAeq, hc_notL, _, _⟩
  · have hw_in_sub : w ∈ A - {x, y, z} := by
      rw [Multiset.mem_sub]
      have hpos : 0 < A.count w := Multiset.count_pos.mpr hwA
      have hc0 : ({x, y, z} : Multiset ℕ).count w = 0 := by
        simp [Multiset.insert_eq_cons, Ne.symm hxw, Ne.symm hyw, Ne.symm hzw]
      omega
    exact hnoA w hw_in_sub hwL
  · rw [hAeq] at hwA
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hwA
    rcases hwA with rfl | rfl | rfl | rfl | rfl
    · exact hxw rfl
    · exact hyw rfl
    · exact hzw rfl
    · exact hc_notL hwL
    · exact hc_notL hwL

/-! ### Section 5.2 & Section 6: Pair-Graph Components, Exact Boundary Identity (7), and Replacements -/

/-- Exact bilinear identity for a single oriented node `+(U + S), -(U + T)`:
`boundary {(true, U + S), (false, U + T)} x y` depends linearly on `U`, `S`, `T` across both
loops (`x = y`) and non-loops (`x ≠ y`). -/
lemma node_boundary_formula (U S T : Multiset ℕ) (x y : ℕ) :
    boundary {(true, U + S), (false, U + T)} x y =
      (ordPairCount S x y - ordPairCount T x y) +
      (U.count x : ℤ) * ((S.count y : ℤ) - (T.count y : ℤ)) +
      (U.count y : ℤ) * ((S.count x : ℤ) - (T.count x : ℤ)) := by
  rw [boundary_pair]
  simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  unfold ordPairCount
  simp only [Multiset.count_add, Nat.cast_add]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]; ring
  · simp only [hxy, ↓reduceIte]; ring

/-- Reversed-orientation node `+(U + T), -(U + S)` has the exact negated boundary. -/
lemma node_neg_boundary_formula (U S T : Multiset ℕ) (x y : ℕ) :
    boundary {(true, U + T), (false, U + S)} x y =
      -(boundary {(true, U + S), (false, U + T)} x y) := by
  rw [boundary_pair, boundary_pair]
  simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  ring

/-- A **node** of a pair-graph component for fixed disjoint low-free 2-multisets `(S, T)`
is `(orient, U)` where `orient = true` represents `+(U + S), -(U + T)` and
`orient = false` represents `+(U + T), -(U + S)`. -/
def nodeBlocks (S T : Multiset ℕ) (orient : Bool) (U : Multiset ℕ) : SignedFamily :=
  if orient then {(true, U + S), (false, U + T)} else {(true, U + T), (false, U + S)}

/-- Signed family of a finite set of positive triples `PosU` and negative triples `NegU` with fixed `(S, T)`. -/
def compFamily (S T : Multiset ℕ) (PosU NegU : Finset (Multiset ℕ)) : SignedFamily :=
  PosU.val.bind (fun U => nodeBlocks S T true U) +
  NegU.val.bind (fun U => nodeBlocks S T false U)

/-- Formula (7): Exact boundary of `compFamily S T PosU NegU`!
If `H` is the sum of non-low parts of `PosU`, `K` is the sum of non-low parts of `NegU`, and
every low symbol cancels once between `PosU` and `NegU` (so `∑_{U ∈ PosU} U.count z - ∑_{U ∈ NegU} U.count z
= H.count z - K.count z` for every `z`), then
`boundary (compFamily S T PosU NegU) x y = (|PosU| - |NegU|) * (E(S) - E(T)) + (H - K) · (S - T)`. -/
lemma compFamily_boundary_formula (S T : Multiset ℕ) (PosU NegU : Finset (Multiset ℕ))
    (H K : Multiset ℕ)
    (hdiff : ∀ z : ℕ, (∑ U ∈ PosU, (U.count z : ℤ)) - (∑ U ∈ NegU, (U.count z : ℤ)) =
      (H.count z : ℤ) - (K.count z : ℤ)) (x y : ℕ) :
    boundary (compFamily S T PosU NegU) x y =
      ((PosU.card : ℤ) - (NegU.card : ℤ)) * (ordPairCount S x y - ordPairCount T x y) +
      ((H.count x : ℤ) - (K.count x : ℤ)) * ((S.count y : ℤ) - (T.count y : ℤ)) +
      ((H.count y : ℤ) - (K.count y : ℤ)) * ((S.count x : ℤ) - (T.count x : ℤ)) := by
  have hbind_pos : ∀ M : Multiset (Multiset ℕ),
      boundary (M.bind (fun U => nodeBlocks S T true U)) x y =
      (M.map (fun U => boundary (nodeBlocks S T true U) x y)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp [boundary_zero]
    | cons U M ih => simp [boundary_add, ih]
  have hbind_neg : ∀ M : Multiset (Multiset ℕ),
      boundary (M.bind (fun U => nodeBlocks S T false U)) x y =
      (M.map (fun U => boundary (nodeBlocks S T false U) x y)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp [boundary_zero]
    | cons U M ih => simp [boundary_add, ih]
  unfold compFamily
  rw [boundary_add, hbind_pos, hbind_neg]
  have hsum_pos : (PosU.val.map (fun U => boundary (nodeBlocks S T true U) x y)).sum =
      ∑ U ∈ PosU, boundary {(true, U + S), (false, U + T)} x y := by
    rw [Finset.sum_eq_multiset_sum]; rfl
  have hsum_neg : (NegU.val.map (fun U => boundary (nodeBlocks S T false U) x y)).sum =
      ∑ U ∈ NegU, -(boundary {(true, U + S), (false, U + T)} x y) := by
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun U _ => ?_
    exact node_neg_boundary_formula U S T x y
  rw [hsum_pos, hsum_neg, Finset.sum_neg_distrib]
  have hterm : ∀ U : Multiset ℕ, boundary {(true, U + S), (false, U + T)} x y =
      (ordPairCount S x y - ordPairCount T x y) +
      (U.count x : ℤ) * ((S.count y : ℤ) - (T.count y : ℤ)) +
      (U.count y : ℤ) * ((S.count x : ℤ) - (T.count x : ℤ)) :=
    fun U => node_boundary_formula U S T x y
  rw [Finset.sum_congr rfl fun U _ => hterm U, Finset.sum_congr rfl fun U _ => hterm U]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  have hdx := hdiff x
  have hdy := hdiff y
  calc (PosU.card : ℤ) * (ordPairCount S x y - ordPairCount T x y) +
        (∑ U ∈ PosU, (U.count x : ℤ)) * ((S.count y : ℤ) - (T.count y : ℤ)) +
        (∑ U ∈ PosU, (U.count y : ℤ)) * ((S.count x : ℤ) - (T.count x : ℤ)) +
      -((NegU.card : ℤ) * (ordPairCount S x y - ordPairCount T x y) +
        (∑ U ∈ NegU, (U.count x : ℤ)) * ((S.count y : ℤ) - (T.count y : ℤ)) +
        (∑ U ∈ NegU, (U.count y : ℤ)) * ((S.count x : ℤ) - (T.count x : ℤ)))
      = ((PosU.card : ℤ) - (NegU.card : ℤ)) * (ordPairCount S x y - ordPairCount T x y) +
        ((∑ U ∈ PosU, (U.count x : ℤ)) - (∑ U ∈ NegU, (U.count x : ℤ))) * ((S.count y : ℤ) - (T.count y : ℤ)) +
        ((∑ U ∈ PosU, (U.count y : ℤ)) - (∑ U ∈ NegU, (U.count y : ℤ))) * ((S.count x : ℤ) - (T.count x : ℤ)) := by ring
    _ = _ := by rw [hdx, hdy]

/-- Bipartiteness of the pair graph: if `U + S = U' + T` and `U + T = U' + S`,
then `U = U'` and hence `S = T`. -/
lemma pair_graph_bipartite {U U' S T : Multiset ℕ} (hdisj : S ∩ T = 0)
    (h1 : U + S = U' + T) (h2 : U + T = U' + S) : S = T := by
  have hUeq : U = U' := by
    have hL : (U + S) ∩ (U + T) = U := by
      ext z; simp only [Multiset.count_inter, Multiset.count_add]
      have hd := congrArg (fun M => M.count z) hdisj
      simp only [Multiset.count_inter, Multiset.count_zero] at hd
      omega
    have hR : (U' + T) ∩ (U' + S) = U' := by
      ext z; simp only [Multiset.count_inter, Multiset.count_add]
      have hd := congrArg (fun M => M.count z) hdisj
      simp only [Multiset.count_inter, Multiset.count_zero] at hd
      omega
    rw [← hL, h1, h2, hR]
  subst hUeq
  exact add_left_cancel h1

/-- Growth step of the pair graph:
If `(s, U + S), (!s, U + T) ∈ F_res` with disjoint low-free 2-multisets `S, T`, `|U| = 3`,
and `x ∈ U` is low, then the OTHER two blocks of `x` in `F_res` have the exact form
`(s, U' + T), (!s, U' + S)` with `|U'| = 3` and `x ∈ U'`. -/
lemma pair_graph_step
    {F F_res : SignedFamily} {T_tw : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 5 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T_tw + F_res)
    (hTap : ∀ t ∈ T_tw, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {s : Bool} {U S T : Multiset ℕ}
    (_hUcard : U.card = 3) (_hScard : S.card = 2) (hTcard : T.card = 2)
    (hdisj : S ∩ T = 0)
    (hSnoLow : ∀ w ∈ S, ¬ IsLow F F_res R w) (hTnoLow : ∀ w ∈ T, ¬ IsLow F F_res R w)
    (h1 : (s, U + S) ∈ F_res) (h2 : (!s, U + T) ∈ F_res)
    {x : ℕ} (hxU : x ∈ U) (hxLow : IsLow F F_res R x) :
    ∃ U' : Multiset ℕ,
      U'.card = 3 ∧ x ∈ U' ∧
      ({(s, U + S), (s, U' + T), (!s, U + T), (!s, U' + S)} : SignedFamily) ≤ F_res ∧
      (∀ sb ∈ F_res - {(s, U + S), (s, U' + T), (!s, U + T), (!s, U' + S)}, sb.2.count x = 0) := by
  have hxUS : x ∈ U + S := Multiset.mem_add.mpr (Or.inl hxU)
  obtain ⟨A₂, B₁, B₂, h4le, hAx, hA2x, hB1x, hB2x, hrem0, hnbr, _, _, _⟩ :=
    q5_low_at_block hF hNoId hBdry hDecomp hTap hResNoTw h1 hxUS hxLow
  -- `U + T` is one of `B₁, B₂`!
  have hxUT : x ∈ U + T := Multiset.mem_add.mpr (Or.inl hxU)
  have hUT_in : U + T = B₁ ∨ U + T = B₂ := by
    have hmem4 : (!s, U + T) ∈ ({(s, U + S), (s, A₂), (!s, B₁), (!s, B₂)} : SignedFamily) := by
      by_contra hnot
      have hsub : (!s, U + T) ∈ F_res - {(s, U + S), (s, A₂), (!s, B₁), (!s, B₂)} := by
        rw [Multiset.mem_sub]
        have hc0 : ({(s, U + S), (s, A₂), (!s, B₁), (!s, B₂)} : SignedFamily).count (!s, U + T) = 0 :=
          Multiset.count_eq_zero.mpr hnot
        have hcf : 0 < F_res.count (!s, U + T) := Multiset.count_pos.mpr h2
        omega
      have h0 := hrem0 (!s, U + T) hsub
      have hpos : 0 < (U + T).count x := Multiset.count_pos.mpr hxUT
      dsimp only at h0; omega
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem4
    rcases hmem4 with h | h | h | h
    · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
    · exfalso; have := congrArg Prod.fst h; cases s <;> simp at this
    · left; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
  -- Normalize `B₂` as the OTHER opposite block (not `U + T`), so `(U + S - {x}) + (A₂ - {x}) = (U + T - {x}) + (B' - {x})`
  have hOther : ∃ B' : Multiset ℕ,
      ({(s, U + S), (s, A₂), (!s, U + T), (!s, B')} : SignedFamily) ≤ F_res ∧
      (∀ sb ∈ F_res - {(s, U + S), (s, A₂), (!s, U + T), (!s, B')}, sb.2.count x = 0) ∧
      (U + S - {x}) + (A₂ - {x}) = (U + T - {x}) + (B' - {x}) ∧ B'.count x = 1 := by
    rcases hUT_in with hEq | hEq
    · exact ⟨B₂, hEq ▸ h4le, hEq ▸ hrem0, hEq ▸ hnbr, hB2x⟩
    · have hperm : ({(s, U + S), (s, A₂), (!s, B₂), (!s, B₁)} : SignedFamily) =
          {(s, U + S), (s, A₂), (!s, B₁), (!s, B₂)} := by
        ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
      exact ⟨B₁, hEq ▸ hperm ▸ h4le, hEq ▸ hperm ▸ hrem0,
        hEq ▸ by rw [add_comm (B₂ - {x})]; exact hnbr, hB1x⟩
  rcases hOther with ⟨B', h4le', hrem0', hnbr', hB'x⟩
  -- Adding `{x}` to both sides of `hnbr'` gives `U + S + A₂ = U + T + B'`, hence `S + A₂ = T + B'`!
  have hSA_TB : S + A₂ = T + B' := by
    have hUTx : (U + T).count x = 1 := by
      have hxS : x ∉ S := fun h => hSnoLow x h hxLow
      have hxT : x ∉ T := fun h => hTnoLow x h hxLow
      have hUSc : (U + S).count x = U.count x := by
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr hxS, add_zero]
      have hUTc : (U + T).count x = U.count x := by
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr hxT, add_zero]
      omega
    have hadd : (U + S) + A₂ = (U + T) + B' := by
      ext z
      have hz := congrArg (fun M => M.count z) hnbr'
      simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_singleton] at hz ⊢
      by_cases hzx : z = x
      · subst hzx
        simp only [↓reduceIte] at hz
        have h1 : U.count z + S.count z = 1 := by simpa [Multiset.count_add] using hAx
        have h2 : A₂.count z = 1 := hA2x
        have h3 : U.count z + T.count z = 1 := by simpa [Multiset.count_add] using hUTx
        have h4 : B'.count z = 1 := hB'x
        omega
      · have hsub0 : ∀ M : Multiset ℕ, (M - {x}).count z = M.count z := fun M => by
          rw [Multiset.count_sub, Multiset.count_singleton]
          simp [hzx]
        have hz' := congrArg (fun M => M.count z) hnbr'
        simp only [Multiset.count_add, hsub0] at hz' ⊢
        omega
    have h1 : U + (S + A₂) = U + (T + B') := by
      simpa [add_assoc] using hadd
    exact add_left_cancel h1
  -- Since `S ∩ T = 0`, `T ≤ A₂`, `S ≤ B'`, and `U' := A₂ - T = B' - S`!
  have hT_le_A2 : T ≤ A₂ := by
    rw [Multiset.le_iff_count]; intro z
    have hz := congrArg (fun M => M.count z) hSA_TB
    have hd := congrArg (fun M => M.count z) hdisj
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_zero] at hz hd
    omega
  have hS_le_B' : S ≤ B' := by
    rw [Multiset.le_iff_count]; intro z
    have hz := congrArg (fun M => M.count z) hSA_TB
    have hd := congrArg (fun M => M.count z) hdisj
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_zero] at hz hd
    omega
  let U' := A₂ - T
  have hA2_eq : A₂ = U' + T := (tsub_add_cancel_of_le hT_le_A2).symm
  have hB'_eq : B' = U' + S := by
    have h1 : S + (U' + T) = T + B' := hA2_eq ▸ hSA_TB
    have h2 : T + (U' + S) = T + B' := by
      rw [← h1]; ext z; simp [Multiset.count_add]; ring
    exact (add_left_cancel h2).symm
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hA2card : A₂.card = 5 := hF (s, A₂) (Multiset.mem_of_le hResLe (Multiset.mem_of_le h4le' (by simp)))
  have hU'card : U'.card = 3 := by
    have := congrArg Multiset.card hA2_eq
    rw [Multiset.card_add, hA2card, hTcard] at this; omega
  have hxU' : x ∈ U' := by
    have hxT : x ∉ T := fun h => hTnoLow x h hxLow
    have h1 := congrArg (fun M => M.count x) hA2_eq
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hxT, add_zero] at h1
    exact Multiset.count_pos.mp (by omega)
  exact ⟨U', hU'card, hxU', hA2_eq ▸ hB'_eq ▸ h4le', hA2_eq ▸ hB'_eq ▸ hrem0'⟩

/-- Small dense bipartite graph classification (§5.2, Eq. (6)):
For integers `a, b, j` with `a + b = m ≤ 6`, `j ≤ 3a`, `j ≤ 3b`, `j ≤ a * b`, `m < j`, and `b ≤ a`,
the ONLY possibilities are `(3, 2, 6), (3, 3, 7), (3, 3, 8), (3, 3, 9)`. -/
lemma small_dense_bipartite_cases {a b j : ℕ}
    (hm : a + b ≤ 6) (hba : b ≤ a) (hj1 : j ≤ 3 * a) (hj2 : j ≤ 3 * b) (hj3 : j ≤ a * b)
    (hgt : a + b < j) :
    (a = 3 ∧ b = 2 ∧ j = 6) ∨
    (a = 3 ∧ b = 3 ∧ j = 7) ∨
    (a = 3 ∧ b = 3 ∧ j = 8) ∨
    (a = 3 ∧ b = 3 ∧ j = 9) := by
  have hb2 : 2 ≤ b := by
    by_contra h
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> nlinarith
  have hb3 : b ≤ 3 := by omega
  rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
  · have ha3 : a = 3 := by nlinarith
    subst ha3; omega
  · have ha3 : a = 3 := by omega
    subst ha3; omega

/-! ### Section 6: Exact Replacement Lemma for Small Dense Components -/

/-- All-or-none closed-subfamily transfer lemma for a replacement `D ↦ D'`:
If `F = D + Rem`, `F' = D' + Rem`, `boundary D = boundary D'`, every block of `D'` contains at
least one fresh symbol from `P`, no block of `Rem` contains any symbol from `P`, and every closed
subfamily `G' ≤ F'` selects EITHER all of `D'` or none of `D'`, then:
- If `F` has `HasNoClosedSub`, then `F'` has `HasNoClosedSub`.
- If `F` is `IsMinimalClosed` and `D' ≠ 0`, then `F'` is `IsMinimalClosed`. -/
lemma replacement_preserves_open_and_minimal
    {F F' D D' Rem : SignedFamily}
    (hF : F = D + Rem) (hF' : F' = D' + Rem) (hDne : D ≠ 0)
    (hbdry : ∀ x y, boundary D x y = boundary D' x y)
    (hAllOrNone : ∀ G' : SignedFamily, G' ≤ F' → IsClosed G' →
      D' ≤ G' ∨ G' ≤ Rem) :
    (HasNoClosedSub F → HasNoClosedSub F') ∧
    (IsMinimalClosed F → D' ≠ 0 → IsMinimalClosed F') := by
  constructor
  · intro hNoCl G' hG'F' hG'ne hG'c
    rcases hAllOrNone G' hG'F' hG'c with hD'le | hRemle
    · -- Restore `D` in place of `D'`: `G := D + (G' - D') ≤ D + Rem = F`!
      let G := D + (G' - D')
      have hG_sub : G' - D' ≤ Rem := by
        have h1 : D' + (G' - D') ≤ D' + Rem := by rwa [add_tsub_cancel_of_le hD'le, ← hF']
        exact (add_le_add_iff_left D').mp h1
      have hGF : G ≤ F := by rw [hF]; exact add_le_add le_rfl hG_sub
      have hGc : IsClosed G := by
        intro x y
        have h1 := hG'c x y
        rw [← add_tsub_cancel_of_le hD'le, boundary_add] at h1
        rw [boundary_add, hbdry x y, h1]
      have hGne : G ≠ 0 := fun h0 => hDne (add_eq_zero.mp h0).1
      exact hNoCl G hGF hGne hGc
    · exact hNoCl G' (hRemle.trans (by rw [hF]; exact Multiset.le_add_left _ _)) hG'ne hG'c
  · intro hMin hD'ne
    refine ⟨by rw [hF']; exact fun h0 => hD'ne (add_eq_zero.mp h0).1,
      fun x y => by rw [hF', boundary_add, ← hbdry x y, ← boundary_add, ← hF]; exact hMin.2.1 x y,
      fun G' hG'F' hG'ne hG'c => ?_⟩
    rcases hAllOrNone G' hG'F' hG'c with hD'le | hRemle
    · -- Whole-family case: restoring `D` gives `G = D + (G' - D') ≤ F`, nonempty closed,
      -- so `G = F = D + Rem`, hence `G' - D' = Rem`, hence `G' = D' + Rem = F'`!
      let G := D + (G' - D')
      have hG_sub : G' - D' ≤ Rem := by
        have h1 : D' + (G' - D') ≤ D' + Rem := by rwa [add_tsub_cancel_of_le hD'le, ← hF']
        exact (add_le_add_iff_left D').mp h1
      have hGF : G ≤ F := by rw [hF]; exact add_le_add le_rfl hG_sub
      have hGc : IsClosed G := by
        intro x y
        have h1 := hG'c x y
        rw [← add_tsub_cancel_of_le hD'le, boundary_add] at h1
        rw [boundary_add, hbdry x y, h1]
      have hGne : G ≠ 0 := fun h0 => hDne (add_eq_zero.mp h0).1
      have hGeqF : G = F := hMin.2.2 G hGF hGne hGc
      rw [hF] at hGeqF
      have hsub_eq : G' - D' = Rem := add_left_cancel hGeqF
      rw [← add_tsub_cancel_of_le hD'le, hsub_eq, hF']
    · have hGeqF : G' = F := hMin.2.2 G' (hRemle.trans (by rw [hF]; exact Multiset.le_add_left _ _)) hG'ne hG'c
      have hcard : F.card ≤ Rem.card := hGeqF ▸ Multiset.card_le_card hRemle
      have hFcard : F.card = D.card + Rem.card := by rw [hF, Multiset.card_add]
      have hDpos : 0 < D.card := Multiset.card_pos.mpr hDne
      omega

end DKPAbsorberBarrier.MultisetTrade

end
