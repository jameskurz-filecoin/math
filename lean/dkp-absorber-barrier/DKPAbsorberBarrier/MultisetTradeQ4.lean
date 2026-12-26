module

public import DKPAbsorberBarrier.MultisetTradeBase
public import Mathlib.Tactic

/-!
# Sharp Closed-Trade Bound and Exact `d_abs(K_4) ≥ 4` Absorber Barrier via Multiset Induction

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Completes the simultaneous multiset induction `(C)` and `(O)` at `q = 4`:
1. Proves that no low nonroots (`t(x) = 2` in the twin-free residual family) exist at `q = 4`;
2. Proves the exact integer charging inequality `12 u + r + 2 h + 6 g ≤ 9 |F|`;
3. Proves the strict open slack `7 ≤ r + 2 h + 6 g` via the degree-mod-3 and mass-mod-12 obstructions;
4. Closes the simultaneous strong induction `multiset_simultaneous_q4` for both `(C)` and `(O)`;
5. Lifts `(C)` to arbitrary finite simple edge-connected closed `K_4`-trades
   (`closed_k4_trade_sharp_bound`: `4 |V(E)| ≤ |E| + 8`, sharp on the `3 × 3` Grid Trade);
6. Combines `closed_k4_trade_sharp_bound` with `doubling_reduction` to prove `d_abs(K_4) ≥ 4`
   end-to-end with strict non-attainment (`k4_absorber_sharp_barrier`, `k4_absorber_circulant_barrier`).
-/

@[expose] public section

namespace DKPAbsorberBarrier.MultisetTrade

open Finset

/-! ### Section 4: No Low Nonroots and Charging at `q = 4` -/

/-- At `q = 4`, no multiplicity-2 nonroot can appear in the twin-free residual family `F_res`. -/
lemma q4_no_low_in_residual
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 4 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {x : ℕ} (hxR : x ∉ R) (hcnt : posCount F x = 2) :
    ∀ sb ∈ F_res, x ∉ sb.2 := by
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hResUnif : IsUniform 4 F_res := isUniform_of_le hF hResLe
  have hResNoId : ¬ HasIdenticalOpp F_res := by
    rintro ⟨B, h1, h2⟩
    exact hNoId ⟨B, Multiset.mem_of_le hResLe h1, Multiset.mem_of_le hResLe h2⟩
  rcases mult_two_all_in_twins_or_all_in_res (by decide) hF hNoId hBdry hDecomp hTap hResNoTw hxR hcnt with
    hnone | ⟨A₁, A₂, B₁, B₂, h4le, hA1c, hA2c, hB1c, hB2c, hnbr⟩
  · exact hnone
  · exfalso
    have hA1mem : (true, A₁) ∈ F_res := Multiset.mem_of_le h4le (by simp)
    have hB1mem : (false, B₁) ∈ F_res := Multiset.mem_of_le h4le (by simp)
    have hB2mem : (false, B₂) ∈ F_res := Multiset.mem_of_le h4le (by simp)
    have hA1card : A₁.card = 4 := hResUnif (true, A₁) hA1mem
    have h1 : (A₁ ∩ B₁).card ≤ 2 := residual_inter_le (by decide) hResUnif hResNoId hResNoTw hA1mem hB1mem
    have h2 : (A₁ ∩ B₂).card ≤ 2 := residual_inter_le (by decide) hResUnif hResNoId hResNoTw hA1mem hB2mem
    -- Deleting `x` reduces both intersections by `1`
    have hdel : ∀ B : Multiset ℕ, B.count x = 1 → ((A₁ - {x}) ∩ (B - {x})).card + 1 = (A₁ ∩ B).card := by
      intro B hBc
      have hx_in : x ∈ A₁ ∩ B := by
        rw [← Multiset.count_pos, Multiset.count_inter, hA1c, hBc]; decide
      have heq : ((A₁ - {x}) ∩ (B - {x})) + {x} = A₁ ∩ B := by
        ext y
        simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub, Multiset.count_singleton]
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte]; omega
        · simp [hyx]
      rw [← heq, Multiset.card_add, Multiset.card_singleton]
    have hd1 := hdel B₁ hB1c
    have hd2 := hdel B₂ hB2c
    have hA1'card : (A₁ - {x}).card = 3 := by
      have hxA1 : ({x} : Multiset ℕ) ≤ A₁ := Multiset.singleton_le.mpr (Multiset.count_pos.mp (by omega))
      rw [Multiset.card_sub hxA1, hA1card, Multiset.card_singleton]
    have hlow := (low_inter_sum_ge hnbr).2
    omega

/-- Exact integer-scaled charging inequality (3) at `q = 4`:
`12 * u + r + 2 * h + 6 * g ≤ 9 * F.card`, where `u = |usedVerts F \ R|`,
`r = F_res.card`, `h = ∑_{sb ∈ F_res} |sb.2 ∩ R|`, and `g = ∑_{t ∈ T} |t.1 ∩ R|`. -/
lemma q4_residual_charge_ineq
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 4 F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTcard : ∀ t ∈ T, t.1.card = 3)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b) :
    let u := (usedVerts F \ R).card
    let r := F_res.card
    let h := (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum
    let g := (T.map (fun t => (t.1.filter (· ∈ R)).card)).sum
    12 * u + r + 2 * h + 6 * g ≤ 9 * F.card := by
  classical
  let U := usedVerts F \ R
  let r := F_res.card
  let h := (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum
  let g := (T.map (fun t => (t.1.filter (· ∈ R)).card)).sum
  -- Weight per twin slot on `x`: `6` if `x ∈ U` with `posCount F x = 2`, `4` if `x ∈ U` with `posCount F x ≥ 3`, `0` if `x ∈ R`.
  let wtSlot (x : ℕ) : ℕ := if x ∈ R then 0 else if posCount F x = 2 then 6 else 4
  -- 1. Twin budget: for every `t ∈ T`, `∑_{x ∈ t.1} wtSlot x + 6 * |t.1 ∩ R| ≤ 18`
  have hT_single : ∀ W : Multiset ℕ, W.card = 3 →
      (W.map wtSlot).sum + 6 * (W.filter (· ∈ R)).card ≤ 18 := by
    intro W hW
    have hle : (W.map wtSlot).sum + 6 * (W.filter (· ∈ R)).card ≤ 6 * W.card := by
      clear hW
      induction W using Multiset.induction_on with
      | empty => simp
      | cons x W ih =>
        by_cases hxR : x ∈ R
        · simp [wtSlot, hxR, Multiset.filter_cons_of_pos, Multiset.card_cons] at ih ⊢; omega
        · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg W hxR, Multiset.card_cons]
          have hwt : wtSlot x ≤ 6 := by simp only [wtSlot, hxR, ↓reduceIte]; split_ifs <;> omega
          have hih : (W.map wtSlot).sum + 6 * (W.filter (· ∈ R)).card ≤ 6 * W.card := ih
          have hfilt_eq : (W.filter (Membership.mem R)).card = (W.filter (· ∈ R)).card := rfl
          omega
    omega
  have hT_sum : (T.map (fun t => (t.1.map wtSlot).sum)).sum + 6 * g ≤ 18 * T.card := by
    have h1 : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ), (∀ t ∈ M, t.1.card = 3) →
        (M.map (fun t => (t.1.map wtSlot).sum)).sum +
        6 * (M.map (fun t => (t.1.filter (· ∈ R)).card)).sum ≤ 18 * M.card := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons t M ih =>
        have ht := hT_single t.1 (hM t (Multiset.mem_cons_self _ _))
        have hM' := ih fun u hu => hM u (Multiset.mem_cons_of_mem hu)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega
    exact h1 T hTcard
  -- 2. Residual budget: for every `sb ∈ F_res`, `2 * |sb.2 \ R| + 1 + 2 * |sb.2 ∩ R| = 9`
  have hResLe : F_res ≤ F := by rw [hDecomp]; exact Multiset.le_add_left _ _
  have hResUnif : IsUniform 4 F_res := isUniform_of_le hF hResLe
  have hRes_sum : 2 * (F_res.map (fun sb => (sb.2.filter (· ∉ R)).card)).sum + r + 2 * h = 9 * r := by
    have h1 : ∀ M : SignedFamily, IsUniform 4 M →
        2 * (M.map (fun sb => (sb.2.filter (· ∉ R)).card)).sum + M.card +
        2 * (M.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum = 9 * M.card := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons sb M ih =>
        have hsb := hM sb (Multiset.mem_cons_self _ _)
        have hpart : (sb.2.filter (· ∈ R)).card + (sb.2.filter (· ∉ R)).card = 4 := by
          rw [← hsb]; exact Multiset.filter_add_not (· ∈ R) sb.2 ▸ by simp [Multiset.card_add]
        have hM' := ih fun u hu => hM u (Multiset.mem_cons_of_mem hu)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega
    exact h1 F_res hResUnif
  -- 3. Express twin slot weights and residual nonroot occurrences as sums over `x ∈ U`
  have hT_verts : ∀ t ∈ T, ∀ x ∈ t.1, x ∉ R → x ∈ U := by
    intro t ht x hx hxR
    refine Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨(true, t.1 + {t.2.1}), ?_, ?_⟩, hxR⟩
    · rw [hDecomp]
      apply Multiset.mem_add.mpr; left
      unfold twinFamily
      exact Multiset.mem_bind.mpr ⟨t, ht, by simp [twinPairBlocks]⟩
    · exact Multiset.mem_add.mpr (Or.inl hx)
  have hT_swap : (T.map (fun t => (t.1.map wtSlot).sum)).sum =
      ∑ x ∈ U, wtSlot x * (T.map (fun t => t.1.count x)).sum := by
    have hsingle : ∀ t ∈ T, (t.1.map wtSlot).sum = ∑ x ∈ U, wtSlot x * t.1.count x := by
      intro t ht
      have hsub : (t.1.filter (· ∉ R)).toFinset ⊆ U := by
        intro x hx
        have hx' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)
        exact hT_verts t ht x hx'.1 hx'.2
      have h1 : ∀ W : Multiset ℕ, (∀ x ∈ W, x ∉ R → x ∈ U) →
          (W.map wtSlot).sum = ∑ x ∈ U, wtSlot x * W.count x := by
        intro W hW
        induction W using Multiset.induction_on with
        | empty => simp
        | cons z W ih =>
          have hW' := ih fun x hx => hW x (Multiset.mem_cons_of_mem hx)
          rw [Multiset.map_cons, Multiset.sum_cons, hW']
          by_cases hzR : z ∈ R
          · have hzU : z ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hzR
            simp only [wtSlot, hzR, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxz : x ≠ z := fun h => hzU (h ▸ hx)
            simp [hxz]
          · have hzU : z ∈ U := hW z (Multiset.mem_cons_self _ _) hzR
            have hterm : ∀ x ∈ U, wtSlot x * (z ::ₘ W).count x =
                wtSlot x * W.count x + (if x = z then wtSlot z else 0) := by
              intro x _
              by_cases hxz : x = z
              · subst hxz; simp; ring
              · simp [hxz]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' U z]
            simp only [hzU, ↓reduceIte]
            rw [add_comm]
      exact h1 t.1 (hT_verts t ht)
    have h2 : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ), (∀ t ∈ M, (t.1.map wtSlot).sum = ∑ x ∈ U, wtSlot x * t.1.count x) →
        (M.map (fun t => (t.1.map wtSlot).sum)).sum = ∑ x ∈ U, wtSlot x * (M.map (fun t => t.1.count x)).sum := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons t M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, hM t (Multiset.mem_cons_self _ _),
          ih (fun u hu => hM u (Multiset.mem_cons_of_mem hu)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [mul_add]
    exact h2 T hsingle
  have hRes_swap : (F_res.map (fun sb => (sb.2.filter (· ∉ R)).card)).sum =
      ∑ x ∈ U, (F_res.map (fun sb => sb.2.count x)).sum := by
    have hsingle : ∀ sb ∈ F_res, (sb.2.filter (· ∉ R)).card = ∑ x ∈ U, sb.2.count x := by
      intro sb hsb
      have hW : ∀ x ∈ sb.2, x ∉ R → x ∈ U := fun x hx hxR =>
        Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨sb, Multiset.mem_of_le hResLe hsb, hx⟩, hxR⟩
      clear hsb
      rcases sb with ⟨s, B⟩
      dsimp only at hW ⊢
      induction B using Multiset.induction_on with
      | empty => simp
      | cons z B ih =>
        have hB' := ih fun x hx => hW x (Multiset.mem_cons_of_mem hx)
        by_cases hzR : z ∈ R
        · have hzU : z ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hzR
          have hneg : ¬ (z ∉ R) := not_not.mpr hzR
          rw [Multiset.filter_cons_of_neg B hneg, hB']
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxz : x ≠ z := fun h => hzU (h ▸ hx)
          simp [hxz]
        · have hzU : z ∈ U := hW z (Multiset.mem_cons_self _ _) hzR
          rw [Multiset.filter_cons_of_pos B hzR, Multiset.card_cons, hB']
          have hterm : ∀ x ∈ U, (z ::ₘ B).count x = B.count x + if x = z then 1 else 0 := by
            intro x _
            by_cases hxz : x = z
            · subst hxz; simp
            · simp [hxz]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' U z]
          simp only [hzU, ↓reduceIte]
    have h2 : ∀ M : SignedFamily, (∀ sb ∈ M, (sb.2.filter (· ∉ R)).card = ∑ x ∈ U, sb.2.count x) →
        (M.map (fun sb => (sb.2.filter (· ∉ R)).card)).sum = ∑ x ∈ U, (M.map (fun sb => sb.2.count x)).sum := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons sb M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, hM sb (Multiset.mem_cons_self _ _),
          ih (fun u hu => hM u (Multiset.mem_cons_of_mem hu)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by simp
    exact h2 F_res hsingle
  -- 4. Per-nonroot lower bound: every `x ∈ U` gets charged at least `12`!
  have hper_x : ∀ x ∈ U,
      12 ≤ wtSlot x * (T.map (fun t => t.1.count x)).sum + 2 * (F_res.map (fun sb => sb.2.count x)).sum := by
    intro x hxU
    have hxV : x ∈ usedVerts F := (Finset.mem_sdiff.mp hxU).1
    have hxR : x ∉ R := (Finset.mem_sdiff.mp hxU).2
    have hge2 : 2 ≤ posCount F x := nonroot_count_ge_two (by decide) hF hNoId hBdry hxV hxR
    have hpn_eq : posCount F x = negCount F x := nonroot_posCount_eq_negCount (by decide) hF hBdry hxR
    -- Total occurrences of `x` in `F` = `2 * posCount F x` = `2 * T_slots(x) + F_res_occ(x)`
    have htot_F : (F.map (fun sb => sb.2.count x)).sum = posCount F x + negCount F x := by
      have hgen : ∀ M : SignedFamily, (M.map (fun sb => sb.2.count x)).sum = posCount M x + negCount M x := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp [posCount, negCount]
        | cons sb M ih =>
          rcases sb with ⟨s, B⟩
          cases s <;> simp [posCount, negCount, ih] <;> omega
      exact hgen F
    have htot_T : ((twinFamily T).map (fun sb => sb.2.count x)).sum =
        2 * (T.map (fun t => t.1.count x)).sum := by
      have hgen : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ),
          (∀ t ∈ M, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2) →
          ((twinFamily M).map (fun sb => sb.2.count x)).sum = 2 * (M.map (fun t => t.1.count x)).sum := by
        intro M hM
        induction M using Multiset.induction_on with
        | empty => simp [twinFamily]
        | cons t M ih =>
          have ht := hM t (Multiset.mem_cons_self _ _)
          have hM' := ih fun u hu => hM u (Multiset.mem_cons_of_mem hu)
          have ha : t.2.1 ≠ x := fun h => hxR (h ▸ ht.1)
          have hb : t.2.2 ≠ x := fun h => hxR (h ▸ ht.2.1)
          have htf : twinFamily (t ::ₘ M) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily M := by
            simp [twinFamily]
          rw [htf, Multiset.map_add, Multiset.sum_add, hM']
          simp [twinPairBlocks, Multiset.count_add, Ne.symm ha, Ne.symm hb]
          omega
      exact hgen T hTap
    have hocc_eq : 2 * posCount F x =
        2 * (T.map (fun t => t.1.count x)).sum + (F_res.map (fun sb => sb.2.count x)).sum := by
      have h1 : (F.map (fun sb => sb.2.count x)).sum =
          ((twinFamily T).map (fun sb => sb.2.count x)).sum + (F_res.map (fun sb => sb.2.count x)).sum := by
        rw [hDecomp, Multiset.map_add, Multiset.sum_add]
      omega
    by_cases hc2 : posCount F x = 2
    · -- No occurrences in `F_res` by `q4_no_low_in_residual`, so `T_slots(x) = 2` and `wtSlot x = 6`!
      have hres0 : (F_res.map (fun sb => sb.2.count x)).sum = 0 := by
        rw [Multiset.sum_eq_zero_iff]
        intro k hk; rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
        exact Multiset.count_eq_zero.mpr
          (q4_no_low_in_residual hF hNoId hBdry hDecomp hTap hResNoTw hxR hc2 sb hsb)
      have hts2 : (T.map (fun t => t.1.count x)).sum = 2 := by omega
      simp [wtSlot, hxR, hc2, hts2]
    · -- `posCount F x ≥ 3` and `wtSlot x = 4`, so `4 * T_slots + 2 * F_res_occ = 4 * posCount F x ≥ 12`!
      simp only [wtSlot, hxR, ↓reduceIte, hc2]
      omega
  -- 5. Combine all budgets!
  have h12u : 12 * U.card ≤
      (T.map (fun t => (t.1.map wtSlot).sum)).sum +
      2 * (F_res.map (fun sb => (sb.2.filter (· ∉ R)).card)).sum := by
    rw [hT_swap, hRes_swap, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc 12 * U.card = ∑ _x ∈ U, 12 := by simp [mul_comm]
      _ ≤ ∑ x ∈ U, (wtSlot x * (T.map (fun t => t.1.count x)).sum +
            2 * (F_res.map (fun sb => sb.2.count x)).sum) := Finset.sum_le_sum hper_x
  have hFcard : F.card = 2 * T.card + r := by
    rw [hDecomp, Multiset.card_add]
    congr 1
    have hgen : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ), (twinFamily M).card = 2 * M.card := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp [twinFamily]
      | cons t M ih =>
        have htf : twinFamily (t ::ₘ M) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily M := by
          simp [twinFamily]
        rw [htf, Multiset.card_add, ih]
        simp [twinPairBlocks]; omega
    exact hgen T
  show 12 * U.card + r + 2 * h + 6 * g ≤ 9 * F.card
  omega

/-- Strict open slack at `q = 4`: if `F` is open (nonempty, `¬ IsClosed F`, `BdrySupp F R`),
and every twin in `T` has both apices in `R`, then `7 ≤ r + 2 * h + 6 * g`. -/
lemma q4_open_slack_ge_seven
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform 4 F) (hNotCl : ¬ IsClosed F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2) :
    let r := F_res.card
    let h := (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum
    let g := (T.map (fun t => (t.1.filter (· ∈ R)).card)).sum
    7 ≤ r + 2 * h + 6 * g := by
  classical
  dsimp only
  set r := F_res.card
  set h := (F_res.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum
  set g := (T.map (fun t => (t.1.filter (· ∈ R)).card)).sum
  by_cases hg2 : 2 ≤ g
  · omega
  · by_cases hg1 : g = 1
    · by_cases hr1 : 1 ≤ r
      · omega
      · -- `g = 1` and `r = 0`: degree at apex `a` of the unique root-slot twin is `1`, not divisible by `3`!
        exfalso
        have hFres0 : F_res = 0 := Multiset.card_eq_zero.mp (by omega)
        -- Find the unique twin `t₀ = (W₀, a₀, b₀) ∈ T` with `(W₀.filter (· ∈ R)).card = 1`
        have hex_t : ∃ t₀ ∈ T, (t₀.1.filter (· ∈ R)).card = 1 ∧
            ∀ t ∈ T.erase t₀, (t.1.filter (· ∈ R)).card = 0 := by
          have hne : ∃ t ∈ T, 0 < (t.1.filter (· ∈ R)).card := by
            by_contra hall; push Not at hall
            have hz : g = 0 := by
              rw [show g = (T.map (fun t => (t.1.filter (· ∈ R)).card)).sum from rfl]
              rw [Multiset.sum_eq_zero_iff]
              intro k hk; rcases Multiset.mem_map.mp hk with ⟨t, ht, rfl⟩
              exact Nat.eq_zero_of_le_zero (hall t ht)
            omega
          rcases hne with ⟨t₀, ht₀, hpos⟩
          have hsplit : T = t₀ ::ₘ T.erase t₀ := (Multiset.cons_erase ht₀).symm
          have hsum : (t₀.1.filter (· ∈ R)).card +
              ((T.erase t₀).map (fun t => (t.1.filter (· ∈ R)).card)).sum = 1 := by
            have := congrArg (fun M => (M.map (fun t => (t.1.filter (· ∈ R)).card)).sum) hsplit
            simpa [g, hg1] using this.symm
          refine ⟨t₀, ht₀, by omega, fun t ht => ?_⟩
          have hle := Multiset.le_sum_of_mem
            (Multiset.mem_map_of_mem (fun u : Multiset ℕ × ℕ × ℕ => (u.1.filter (· ∈ R)).card) ht)
          omega
        rcases hex_t with ⟨⟨W₀, a₀, b₀⟩, ht₀, hW₀1, hTrest0⟩
        have htap₀ := hTap (W₀, a₀, b₀) ht₀
        -- Compute `∑ y ∈ R, boundary F a₀ y` in two ways!
        -- Way 1: equals `3 * signedCount F a₀`
        have hway1 : ∑ y ∈ R, boundary F a₀ y = 3 * signedCount F a₀ := by
          have hsub : ∑ y ∈ R, boundary F a₀ y = ∑ y ∈ usedVerts F ∪ R, boundary F a₀ y := by
            refine Finset.sum_subset Finset.subset_union_right fun y _ hyR => ?_
            exact hBdry a₀ y (Or.inr hyR)
          rw [hsub, degree_identity (by decide) hF Finset.subset_union_left a₀]
          norm_num
        -- Way 2: sum over twins in `T` equals `1`
        have htwin_row : ∀ (t : Multiset ℕ × ℕ × ℕ), t.2.1 ∈ R → t.2.2 ∈ R →
            ∑ y ∈ R, boundary (twinPairBlocks t.1 t.2.1 t.2.2) a₀ y =
            ((t.1.filter (· ∈ R)).card : ℤ) *
              ((if a₀ = t.2.1 then 1 else 0) - (if a₀ = t.2.2 then 1 else 0)) := by
          intro ⟨W, a, b⟩ haR hbR
          have hterm : ∀ y ∈ R, boundary (twinPairBlocks W a b) a₀ y =
              (W.count a₀ : ℤ) * ((if y = a then 1 else 0) - (if y = b then 1 else 0)) +
              (W.count y : ℤ) * ((if a₀ = a then 1 else 0) - (if a₀ = b then 1 else 0)) :=
            fun y _ => boundary_twinPairBlocks W a b a₀ y
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          have hsum_ab : ∑ y ∈ R, ((if y = a then (1 : ℤ) else 0) - (if y = b then 1 else 0)) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' R a, Finset.sum_ite_eq' R b]
            simp [haR, hbR]
          have hsum_W : ∑ y ∈ R, (W.count y : ℤ) = ((W.filter (· ∈ R)).card : ℤ) := by
            have hnat : ∀ M : Multiset ℕ, ∑ y ∈ R, M.count y = (M.filter (· ∈ R)).card := by
              intro M
              induction M using Multiset.induction_on with
              | empty => simp
              | cons z M ih =>
                by_cases hzR : z ∈ R
                · rw [Multiset.filter_cons_of_pos M hzR, Multiset.card_cons, ← ih]
                  have ht : ∀ y ∈ R, (z ::ₘ M).count y = M.count y + if y = z then 1 else 0 := by
                    intro y _; by_cases hyz : y = z
                    · subst hyz; simp
                    · simp [hyz]
                  rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_ite_eq' R z]
                  simp only [hzR, ↓reduceIte]
                · rw [Multiset.filter_cons_of_neg M hzR, ← ih]
                  refine Finset.sum_congr rfl fun y hy => ?_
                  have hyz : y ≠ z := fun h => hzR (h ▸ hy)
                  simp [hyz]
            exact_mod_cast hnat W
          rw [hsum_ab, mul_zero, zero_add, hsum_W]
        have hway2 : ∑ y ∈ R, boundary F a₀ y = 1 := by
          have hF_eq : F = twinPairBlocks W₀ a₀ b₀ + twinFamily (T.erase (W₀, a₀, b₀)) := by
            rw [hDecomp, hFres0, add_zero, ← Multiset.cons_erase ht₀]
            simp [twinFamily]
          rw [hF_eq]
          simp only [boundary_add, Finset.sum_add_distrib]
          have hrest_zero : ∑ y ∈ R, boundary (twinFamily (T.erase (W₀, a₀, b₀))) a₀ y = 0 := by
            have hgen : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ),
                (∀ t ∈ M, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ (t.1.filter (· ∈ R)).card = 0) →
                ∑ y ∈ R, boundary (twinFamily M) a₀ y = 0 := by
              intro M hM
              induction M using Multiset.induction_on with
              | empty => simp [twinFamily, boundary_zero]
              | cons t M ih =>
                have ht := hM t (Multiset.mem_cons_self _ _)
                have htf : twinFamily (t ::ₘ M) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily M := by
                  simp [twinFamily]
                rw [htf]
                simp only [boundary_add, Finset.sum_add_distrib]
                rw [htwin_row t ht.1 ht.2.1, ht.2.2, ih (fun u hu => hM u (Multiset.mem_cons_of_mem hu))]
                simp
            exact hgen (T.erase (W₀, a₀, b₀)) fun t ht =>
              let htap := hTap t (Multiset.mem_of_mem_erase ht)
              ⟨htap.1, htap.2.1, hTrest0 t ht⟩
          rw [hrest_zero, add_zero, htwin_row (W₀, a₀, b₀) htap₀.1 htap₀.2.1, hW₀1]
          simp [htap₀.2.2]
        omega
    · -- `g = 0`: every twin has 0 roots in `W`, so `boundary (twinFamily T) u v = 0` for all `u, v ∈ R`!
      have hg0 : g = 0 := by omega
      have hT_no_root : ∀ t ∈ T, (t.1.filter (· ∈ R)).card = 0 := by
        intro t ht
        have hle := Multiset.le_sum_of_mem
          (Multiset.mem_map_of_mem (fun u : Multiset ℕ × ℕ × ℕ => (u.1.filter (· ∈ R)).card) ht)
        change _ ≤ g at hle; omega
      have hT_bdry_R : ∀ u ∈ R, ∀ v ∈ R, boundary (twinFamily T) u v = 0 := by
        intro u hu v hv
        have hgen : ∀ M : Multiset (Multiset ℕ × ℕ × ℕ),
            (∀ t ∈ M, (t.1.filter (· ∈ R)).card = 0) → boundary (twinFamily M) u v = 0 := by
          intro M hM
          induction M using Multiset.induction_on with
          | empty => simp [twinFamily, boundary_zero]
          | cons t M ih =>
            have ht0 := hM t (Multiset.mem_cons_self _ _)
            have htf : twinFamily (t ::ₘ M) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily M := by
              simp [twinFamily]
            rw [htf, boundary_add, ih (fun z hz => hM z (Multiset.mem_cons_of_mem hz)), add_zero,
              boundary_twinPairBlocks]
            have hcu : t.1.count u = 0 := Multiset.count_eq_zero.mpr fun hum => by
              have hmem : u ∈ t.1.filter (· ∈ R) := Multiset.mem_filter.mpr ⟨hum, hu⟩
              have hpos : 0 < (t.1.filter (· ∈ R)).card := Multiset.card_pos_iff_exists_mem.mpr ⟨u, hmem⟩
              omega
            have hcv : t.1.count v = 0 := Multiset.count_eq_zero.mpr fun hvm => by
              have hmem : v ∈ t.1.filter (· ∈ R) := Multiset.mem_filter.mpr ⟨hvm, hv⟩
              have hpos : 0 < (t.1.filter (· ∈ R)).card := Multiset.card_pos_iff_exists_mem.mpr ⟨v, hmem⟩
              omega
            simp [hcu, hcv]
        exact hgen T hT_no_root
      -- Since `¬ IsClosed F` and `BdrySupp F R`, there exist `u, v ∈ R` with `boundary F_res u v ≠ 0`
      have hex_nz : ∃ u ∈ R, ∃ v ∈ R, boundary F_res u v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hNotCl
        intro u v
        by_cases huv : u ∈ R ∧ v ∈ R
        · rw [hDecomp, boundary_add, hT_bdry_R u huv.1 v huv.2, hall u huv.1 v huv.2, add_zero]
        · exact hBdry u v (not_and_or.mp huv)
      rcases hex_nz with ⟨u₀, hu₀, v₀, hv₀, hnz⟩
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have h0 : F_res = 0 := Multiset.card_eq_zero.mp (by omega)
        rw [h0, boundary_zero] at hnz
        exact hnz rfl
      -- Every residual block with `≤ 1` root occurrence contributes `0` to `ordPairCount` on `R × R`
      have hle1_zero : ∀ (B : Multiset ℕ), (B.filter (· ∈ R)).card ≤ 1 →
          ∀ u ∈ R, ∀ v ∈ R, ordPairCount B u v = 0 := by
        intro B hB1 u hu v hv
        unfold ordPairCount
        by_cases huv : u = v
        · subst huv
          have hc1 : B.count u ≤ 1 := by
            have hle : B.count u ≤ (B.filter (· ∈ R)).card := by
              have h1 : B.count u = (B.filter (· ∈ R)).count u := by
                rw [Multiset.count_filter]; simp [hu]
              rw [h1]; exact Multiset.count_le_card u _
            omega
          simp only [↓reduceIte]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with hc | hc <;> simp [hc]
        · simp only [huv, ↓reduceIte]
          have hsum : B.count u + B.count v ≤ (B.filter (· ∈ R)).card := by
            have hcu : B.count u = (B.filter (· ∈ R)).count u := by
              rw [Multiset.count_filter]; simp [hu]
            have hcv : B.count v = (B.filter (· ∈ R)).count v := by
              rw [Multiset.count_filter]; simp [hv]
            rw [hcu, hcv]
            have hsub : Multiset.replicate ((B.filter (· ∈ R)).count u) u +
                Multiset.replicate ((B.filter (· ∈ R)).count v) v ≤ B.filter (· ∈ R) := by
              rw [Multiset.le_iff_count]
              intro z
              rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
              by_cases hzu : z = u
              · subst hzu; simp [Ne.symm huv]
              · by_cases hzv : z = v
                · subst hzv; simp [huv]
                · simp [Ne.symm hzu, Ne.symm hzv]
            simpa [Multiset.card_add] using Multiset.card_le_card hsub
          have hprod : B.count u * B.count v = 0 := by
            rcases (show B.count u = 0 ∨ B.count v = 0 by omega) with hc | hc <;> simp [hc]
          exact_mod_cast hprod
      -- Hence some residual block has `≥ 2` root occurrences, so `h ≥ 2`
      have hex_ge2 : ∃ sb ∈ F_res, 2 ≤ (sb.2.filter (· ∈ R)).card := by
        by_contra hall; push Not at hall
        apply hnz
        unfold boundary
        refine multiset_map_sum_eq_zero fun sb hsb => ?_
        have h1 : (sb.2.filter (· ∈ R)).card ≤ 1 := by have := hall sb hsb; omega
        rw [hle1_zero sb.2 h1 u₀ hu₀ v₀ hv₀, mul_zero]
      rcases hex_ge2 with ⟨sb₀, hsb₀, hsb₀_ge2⟩
      have hh_ge2 : 2 ≤ h := by
        have := Multiset.le_sum_of_mem
          (Multiset.mem_map_of_mem (fun sb : SignedBlock => (sb.2.filter (· ∈ R)).card) hsb₀)
        change _ ≤ h at this; omega
      -- Rule out `h = 2` using the total mass identity modulo `12`!
      have hh_ne2 : h ≠ 2 := by
        intro hh2
        have hsplit : F_res = sb₀ ::ₘ F_res.erase sb₀ := (Multiset.cons_erase hsb₀).symm
        have hsum_h : (sb₀.2.filter (· ∈ R)).card +
            ((F_res.erase sb₀).map (fun sb => (sb.2.filter (· ∈ R)).card)).sum = 2 := by
          have := congrArg (fun M => (M.map (fun sb => (sb.2.filter (· ∈ R)).card)).sum) hsplit
          simpa [h, hh2] using this.symm
        have hsb₀_eq2 : (sb₀.2.filter (· ∈ R)).card = 2 := by omega
        have hrest_h0 : ∀ sb ∈ F_res.erase sb₀, (sb.2.filter (· ∈ R)).card = 0 := by
          intro sb hsb
          have hle := Multiset.le_sum_of_mem
            (Multiset.mem_map_of_mem (fun u : SignedBlock => (u.2.filter (· ∈ R)).card) hsb)
          omega
        -- Way 1: `∑ u ∈ R, ∑ v ∈ R, boundary F u v = 12 * signedCard F`
        have hmass1 : ∑ u ∈ R, ∑ v ∈ R, boundary F u v = 12 * signedCard F := by
          have h1 : ∑ u ∈ R, ∑ v ∈ R, boundary F u v =
              ∑ u ∈ usedVerts F ∪ R, ∑ v ∈ usedVerts F ∪ R, boundary F u v := by
            have hinner : ∀ u ∈ R, ∑ v ∈ R, boundary F u v = ∑ v ∈ usedVerts F ∪ R, boundary F u v :=
              fun u _ => Finset.sum_subset Finset.subset_union_right fun v _ hvR => hBdry u v (Or.inr hvR)
            rw [Finset.sum_congr rfl hinner]
            exact Finset.sum_subset Finset.subset_union_right fun u _ huR =>
              Finset.sum_eq_zero fun v _ => hBdry u v (Or.inl huR)
          rw [h1, mass_identity (by decide) hF Finset.subset_union_left]
          norm_num
        -- Way 2: equals `signVal sb₀.1 * 2 = ±2`
        have hmass_single : ∀ B : Multiset ℕ,
            ∑ u ∈ R, ∑ v ∈ R, ordPairCount B u v =
            ((B.filter (· ∈ R)).card : ℤ) * (((B.filter (· ∈ R)).card : ℤ) - 1) := by
          intro B
          have hsumB : ∑ v ∈ R, (B.count v : ℤ) = ((B.filter (· ∈ R)).card : ℤ) := by
            have hnat : ∑ v ∈ R, B.count v = (B.filter (· ∈ R)).card := by
              induction B using Multiset.induction_on with
              | empty => simp
              | cons z B ih =>
                by_cases hzR : z ∈ R
                · rw [Multiset.filter_cons_of_pos B hzR, Multiset.card_cons, ← ih]
                  have ht : ∀ v ∈ R, (z ::ₘ B).count v = B.count v + if v = z then 1 else 0 := by
                    intro v _; by_cases hvz : v = z
                    · subst hvz; simp
                    · simp [hvz]
                  rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_ite_eq' R z]
                  simp only [hzR, ↓reduceIte]
                · rw [Multiset.filter_cons_of_neg B hzR, ← ih]
                  refine Finset.sum_congr rfl fun v hv => ?_
                  have hvz : v ≠ z := fun h => hzR (h ▸ hv)
                  simp [hvz]
            exact_mod_cast hnat
          have hcnt : ∀ u ∈ R, ∑ v ∈ R, ordPairCount B u v =
              (B.count u : ℤ) * (((B.filter (· ∈ R)).card : ℤ) - 1) := by
            intro u hu
            have hterm : ∀ v ∈ R, ordPairCount B u v =
                (B.count u : ℤ) * (B.count v : ℤ) - (if v = u then (B.count u : ℤ) else 0) := by
              intro v _
              unfold ordPairCount
              by_cases huv : u = v
              · subst huv; simp; ring
              · simp [huv, Ne.symm huv]
            rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_ite_eq' R u]
            simp only [hu, ↓reduceIte]
            rw [hsumB]; ring
          rw [Finset.sum_congr rfl hcnt, ← Finset.sum_mul, hsumB]
        have hmass2 : ∑ u ∈ R, ∑ v ∈ R, boundary F u v = signVal sb₀.1 * 2 := by
          have h1 : ∀ u ∈ R, ∀ v ∈ R, boundary F u v = boundary {sb₀} u v := by
            intro u hu v hv
            rw [hDecomp, boundary_add, hT_bdry_R u hu v hv, zero_add]
            conv_lhs => rw [hsplit]
            have hcons : sb₀ ::ₘ F_res.erase sb₀ = {sb₀} + F_res.erase sb₀ := by simp
            rw [hcons, boundary_add]
            have hrest0 : boundary (F_res.erase sb₀) u v = 0 := by
              unfold boundary
              refine multiset_map_sum_eq_zero fun sb hsb => ?_
              rw [hle1_zero sb.2 (by rw [hrest_h0 sb hsb]; omega) u hu v hv, mul_zero]
            rw [hrest0, add_zero]
          rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h1 u hu v hv]
          simp only [boundary_singleton, ← Finset.mul_sum]
          rw [hmass_single sb₀.2, hsb₀_eq2]
          norm_num
        cases hs : sb₀.1 <;> simp [hs, signVal] at hmass2 <;> omega
      omega

/-- Simultaneous strong induction establishing both `(C)` and `(O)` for all multiset signed families at `q = 4`. -/
theorem multiset_simultaneous_q4 :
    ∀ (n : ℕ) (F : SignedFamily), F.card ≤ n → IsUniform 4 F →
      (IsMinimalClosed F → 2 < F.card → 4 * (usedVerts F).card ≤ 3 * F.card + 8) ∧
      (∀ R : Finset ℕ, F ≠ 0 → HasNoClosedSub F → BdrySupp F R →
        4 * (usedVerts F \ R).card + eta2 4 F.card ≤ 3 * F.card) := by
  intro n
  induction n with
  | zero =>
    intro F hcard _
    have h0 : F = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨fun hmin _ => absurd h0 hmin.1, fun _ hne => absurd h0 hne⟩
  | succ n ih =>
    intro F hcard hF
    have ihC : ∀ G : SignedFamily, G.card < F.card → IsUniform 4 G →
        IsMinimalClosed G → 2 < G.card → 4 * (usedVerts G).card ≤ 3 * G.card + 8 :=
      fun G hlt hGu => (ih G (by omega) hGu).1
    have ihO : ∀ (G : SignedFamily) (RG : Finset ℕ), G.card < F.card → IsUniform 4 G →
        G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
        4 * (usedVerts G \ RG).card + eta2 4 G.card ≤ 3 * G.card :=
      fun G RG hlt hGu => (ih G (by omega) hGu).2 RG
    constructor
    · -- Proof of `(C)`
      intro hFmin hFgt2
      by_cases htw : ∃ W a b, HasTwinWith F W a b
      · rcases htw with ⟨W, a, b, htwin⟩
        exact closed_twin_merge_step (by decide) hF hFmin hFgt2 htwin ihC ihO
      · push Not at htw
        have hNoId := no_identical_opp_of_minimal hFmin hFgt2
        have hBdry : BdrySupp F ∅ := fun x y _ => hFmin.2.1 x y
        have hch := q4_residual_charge_ineq (T := 0) (F_res := F) (R := ∅)
          hF hNoId hBdry (by simp [twinFamily]) (by simp) (by simp) htw
        dsimp only at hch
        simp only [Finset.sdiff_empty] at hch
        omega
    · -- Proof of `(O)`
      intro R hFne hNoCl hBdry
      by_cases htw : ∃ W a b, HasTwinWith F W a b ∧ (a ∉ R ∨ b ∉ R)
      · rcases htw with ⟨W, a, b, htwin, hap⟩
        exact open_twin_merge_step (by decide) hF hFne hNoCl hBdry htwin hap ihO
      · push Not at htw
        -- Every twin in `F` has both apices in `R`
        obtain ⟨T, F_res, hDecomp, hTvalid, hResNoTw⟩ := exists_max_twin_decomp (by decide) F hF
        have hTcard : ∀ t ∈ T, t.1.card = 3 := fun t ht => (hTvalid t ht).1
        have hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2 := by
          intro t ht
          have hpair : twinPairBlocks t.1 t.2.1 t.2.2 ≤ F := by
            rw [hDecomp]
            refine le_trans ?_ (Multiset.le_add_right _ _)
            rw [← Multiset.cons_erase ht]
            simp [twinFamily]
          have htw_t : HasTwinWith F t.1 t.2.1 t.2.2 :=
            ⟨(hTvalid t ht).2,
              Multiset.mem_of_le hpair (by simp [twinPairBlocks]),
              Multiset.mem_of_le hpair (by simp [twinPairBlocks])⟩
          have hnot := htw t.1 t.2.1 t.2.2 htw_t
          exact ⟨hnot.1, hnot.2, (hTvalid t ht).2⟩
        have hNoId := no_identical_opp_of_noClosedSub hNoCl
        have hNotCl : ¬ IsClosed F := hNoCl F le_rfl hFne
        have hch := q4_residual_charge_ineq hF hNoId hBdry hDecomp hTcard hTap hResNoTw
        have hslack := q4_open_slack_ge_seven hF hNotCl hBdry hDecomp hTap
        dsimp only at hch hslack
        -- `12 * u + 7 ≤ 9 * F.card`, so `3 * F.card - 4 * u ≥ 3`, and if `F.card` is even it is `≥ 4`!
        unfold eta2
        split_ifs with hodd
        · omega
        · have heven : Even F.card := Nat.not_odd_iff_even.mp (fun ho => hodd ⟨rfl, ho⟩)
          rcases heven with ⟨k, hk⟩
          omega

/-! ### Headline Theorems for `q = 4`: Multiset Trades, Simple Closed `K_4`-Trades, and `d_abs(K_4) ≥ 4` -/

/-- Headline Multiset Closed-Trade Bound at `q = 4`:
every minimal closed uniform `4`-multiset family `F` with `|F| > 2` satisfies
`4 |V(F)| ≤ 3 |F| + 8` (equivalently `w(F) ≥ 2 |V(F)| - 4`). -/
theorem multiset_closed_bound_q4 {F : SignedFamily}
    (hF : IsUniform 4 F) (hmin : IsMinimalClosed F) (hgt : 2 < F.card) :
    4 * (usedVerts F).card ≤ 3 * F.card + 8 :=
  (multiset_simultaneous_q4 F.card F le_rfl hF).1 hmin hgt

/-- Headline Multiset Open-Trade Bound at `q = 4`. -/
theorem multiset_open_bound_q4 {F : SignedFamily} {R : Finset ℕ}
    (hF : IsUniform 4 F) (hne : F ≠ 0) (hNoCl : HasNoClosedSub F) (hBdry : BdrySupp F R) :
    4 * (usedVerts F \ R).card + eta2 4 F.card ≤ 3 * F.card :=
  (multiset_simultaneous_q4 F.card F le_rfl hF).2 R hne hNoCl hBdry

/-- Sharp Closed `K_4`-Trade Bound:
every edge-connected simple closed `K_4`-trade `(T₁, T₂)` on edge set `E` satisfies
`4 |V(E)| ≤ |E| + 8` (i.e., `e(G) ≥ 4(|V(G)| - 2)`, attained with equality by the `3 × 3` Grid Trade). -/
theorem closed_k4_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 4 E T₁) (hT₂ : IsKqDecomp 4 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    4 * (vertsOf E).card ≤ E.card + 8 := by
  classical
  -- Embed the finite set `vertsOf E` injectively into `ℕ` via `Finset.equivFin`
  -- Wait: we need an injective map on all of `V`? No, restrict to the subtype `S := vertsOf E`!
  -- Actually, construct a type-level injection by first restricting cliques to `Subtype (· ∈ vertsOf E)`.
  let S := vertsOf E
  let eFin : {v : V // v ∈ S} ≃ Fin S.card := S.equivFin
  let embSub : {v : V // v ∈ S} → ℕ := fun x => (eFin x).1
  have hinjSub : Function.Injective embSub := fun x y h => eFin.injective (Fin.ext h)
  -- Restrict `E, T₁, T₂` to `{v : V // v ∈ S}` using `Finset.subtype (· ∈ S)`.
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
  have hDecomp' : ∀ (B : Finset (Finset V)), IsKqDecomp 4 E B → (∀ Q ∈ B, Q ⊆ S) →
      IsKqDecomp 4 E' (B.image toSub) := by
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
  have hT₁' : IsKqDecomp 4 E' T₁' := hDecomp' T₁ hT₁ hT1_sub
  have hT₂' : IsKqDecomp 4 E' T₂' := hDecomp' T₂ hT₂ hT2_sub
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
  -- Apply `simpleTrade_to_minimalClosed` + `multiset_closed_bound_q4`!
  obtain ⟨hUnif, hMin, hFcard, hgt2, hVcard⟩ :=
    simpleTrade_to_minimalClosed (by decide) hT₁' hT₂' hdisj' hne' hconn' hinjSub
  have hbound := multiset_closed_bound_q4 hUnif hMin hgt2
  have hE'_card : E'.card = E.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => htoSub_injOn e₁ e₂ (hE_sub e₁ he₁) (hE_sub e₂ he₂) heq
  have hV'_card : (vertsOf E').card = S.card := by
    have hV'_eq : vertsOf E' = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true, mem_vertsOf_iff]
      rcases mem_vertsOf_iff.mp x.2 with ⟨e, heE, hxe⟩
      exact ⟨toSub e, Finset.mem_image_of_mem _ heE, (htoSub_mem e x).mpr hxe⟩
    rw [hV'_eq, Finset.card_univ, Fintype.card_coe]
  have hE'_T1' : E'.card = T₁'.card * 6 := by
    have h42 : Nat.choose 4 2 = 6 := by decide
    rw [← h42]
    exact card_edges_of_decomp hT₁'
  show 4 * S.card ≤ E.card + 8
  omega

/-- End-to-End Resolution of DKP Conjecture 11.3 Lower Bound `d_abs(K_4) ≥ 4` (with strict non-attainment):
for every nonempty connected `3`-regular `K_4`-free graph `L` on vertex set `V_L` and every
`K_4`-absorber `(E_A, B₁, B₂)` for `(E_L, V_L)`, there exists an active subgraph `E_H ⊆ E_A` with
nonempty `U = vertsOf E_H \ V_L` satisfying `16 |U| + 5 |V_L| ≤ 4 |E_H| + 16`.
In particular, whenever `|V_L| ≥ 4` (e.g., for `L(4, m)` on `8m ≥ 8` vertices), `e(H)/|U| > 4` strictly! -/
theorem k4_absorber_sharp_barrier {V : Type*} [DecidableEq V]
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 4 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 4 E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = 3)
    (hLconn : IsGraphConnectedOn E_L V_L) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      16 * (vertsOf E_H \ V_L).card + 5 * V_L.card ≤ 4 * E_H.card + 16 := by
  have hbound : ∀ (D₁ D₂ E_G : Finset (Finset (Fin 2 × V))),
      IsClosedKqTrade 4 D₁ D₂ → IsKqDecomp 4 E_G D₁ → IsEdgeConnected D₁ D₂ →
      4 * (vertsOf E_G).card ≤ E_G.card + 8 := by
    intro D₁ D₂ E_G hTr hD₁ hconn
    rcases hTr with ⟨hne, hdisj, E', hD1', hD2'⟩
    have hEeq : E' = E_G := hD1'.2.1.symm.trans hD₁.2.1
    subst hEeq
    exact closed_k4_trade_sharp_bound hD₁ hD2' hdisj hne hconn
  simpa using doubling_reduction (q := 4) (C_q := 8) (by decide) hbound hAbs hLne hLfree hLreg hLconn

/-- Clean general-type `|V_L| ≥ 8` strict barrier for `q = 4`:
for ANY connected `3`-regular `K_4`-free leave `(E_L, V_L)` with `|V_L| ≥ 8` (such as `L(4, m)` for any `m ≥ 1`),
every `K_4`-absorber `(E_A, B₁, B₂)` contains an active subgraph `E_H ⊆ E_A` with nonempty
`U = vertsOf E_H \ V_L` satisfying `4 |U| + 6 ≤ |E_H|`, hence `|E_H| / |U| ≥ 4 + 6 / |U| > 4`. -/
theorem k4_absorber_strict_gt_four {V : Type*} [DecidableEq V]
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 4 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 4 E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = 3)
    (hLconn : IsGraphConnectedOn E_L V_L)
    (hVL8 : 8 ≤ V_L.card) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      4 * (vertsOf E_H \ V_L).card + 6 ≤ E_H.card ∧
      (4 : ℝ) + (6 : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤
        (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) := by
  obtain ⟨E_H, hsub, hUne, hineq⟩ := k4_absorber_sharp_barrier hAbs hLne hLfree hLreg hLconn
  have hnat : 4 * (vertsOf E_H \ V_L).card + 6 ≤ E_H.card := by omega
  have hu_pos : (0 : ℝ) < ((vertsOf E_H \ V_L).card : ℝ) := by
    exact_mod_cast hUne.card_pos
  have hrewrite : (4 : ℝ) + (6 : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) =
      (4 * ((vertsOf E_H \ V_L).card : ℝ) + 6) / ((vertsOf E_H \ V_L).card : ℝ) := by
    field_simp
  refine ⟨E_H, hsub, hUne, hnat, ?_⟩
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (le_of_lt hu_pos)

end DKPAbsorberBarrier.MultisetTrade

end
