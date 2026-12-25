module

public import BHK2.SFR2

/-!
# Server-Client Theorem (`θ(H)`)

Deduces the Column Server Potential Bound directly from Set-Level Server Fair Reception (`twoDom_boxProd_ge_sfr2`):
every feasible vector `y` for $\theta_T(H)$ lifts to an explicit single-column `SFR₂`
scheme of mass $\sum_v y_v$, yielding
$$\left(\sum_{v \in V(H)} y_v\right) \gamma(G) \le \gamma_{\{2\}}(G \square H)$$
with zero $\rho(G)$ loss.
-/

@[expose] public section

namespace BHK2

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Isolated 1-cell of a row `t`: $t(u) = 1$ and $t(N_H(u)) = 0$. -/
def isIsoOne (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) (u : W) : Prop :=
  (t u : ℕ) = 1 ∧ ∑ v ∈ openNbhd H u, (t v : ℕ) = 0

instance (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) (u : W) :
    Decidable (isIsoOne H t u) :=
  inferInstanceAs (Decidable ((t u : ℕ) = 1 ∧ ∑ v ∈ openNbhd H u, (t v : ℕ) = 0))

omit [DecidableEq W] in
lemma defRow_of_isIsoOne {H : SimpleGraph W} [DecidableRel H.Adj] {t : Row W} {u : W}
    (h : isIsoOne H t u) : defRow H t u = 1 := by
  unfold defRow
  rw [h.1, h.2]

/-- Two designated units in `openNbhd H h` for a row `t` with `h ∈ D2 H t`:
either two distinct support vertices `(u₁, u₂)` or `none` (when a single neighbor has value `2`). -/
noncomputable def choosePair (H : SimpleGraph W) [DecidableRel H.Adj]
    (t : Row W) (h : W) : Option (W × W) :=
  let suppN := (openNbhd H h).filter (fun u => 0 < (t u : ℕ))
  if hex : ∃ p : W × W, p.1 ∈ suppN ∧ p.2 ∈ suppN ∧ p.1 ≠ p.2 then
    some (Classical.choose hex)
  else
    none

/-- Single-column `SFR₂` weighting `μ_y` induced by `y : W → ℝ`. -/
def thetaMu (y : W → ℝ) (S : Finset W) : ℝ :=
  ∑ h : W, if S = {h} then y h else 0

private lemma thetaMu_singleton (y : W → ℝ) (h : W) :
    thetaMu y {h} = y h := by
  unfold thetaMu
  rw [Finset.sum_eq_single h]
  · simp
  · intro b _ hb
    have hne : ({h} : Finset W) ≠ {b} := by
      intro heq
      exact hb (Finset.singleton_injective heq).symm
    simp [hne]
  · intro habs; exact (habs (mem_univ h)).elim

private lemma thetaMu_eq_zero_of_not_singleton (y : W → ℝ) (S : Finset W)
    (hnot : ∀ h : W, S ≠ {h}) : thetaMu y S = 0 := by
  unfold thetaMu
  apply Finset.sum_eq_zero
  intro h _
  simp [hnot h]

private lemma sfr2Mass_thetaMu (y : W → ℝ) :
    sfr2Mass (thetaMu y) = ∑ h : W, y h := by
  unfold sfr2Mass thetaMu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single ({h} : Finset W)]
  · simp
  · intro S _ hne
    simp [hne]
  · intro habs; exact (habs (mem_univ _)).elim

/-- Server share `σ` for the single-column `θ → SFR₂` lifting. -/
noncomputable def thetaSigma (H : SimpleGraph W) [DecidableRel H.Adj]
    (t : Row W) (S : Finset W) (u : W) : ℝ :=
  if hS : ∃ h : W, S = {h} then
    let h := Classical.choose hS
    match choosePair H t h with
    | some (u₁, u₂) =>
        (if u = u₁ ∧ isIsoOne H t u₁ then (1 / 2 : ℝ) else 0) +
        (if u = u₂ ∧ isIsoOne H t u₂ then (1 / 2 : ℝ) else 0)
    | none => 0
  else 0

/-- Own share `o` for the single-column `θ → SFR₂` lifting. -/
noncomputable def thetaOwn (H : SimpleGraph W) [DecidableRel H.Adj]
    (t : Row W) (S : Finset W) : ℝ :=
  if hS : ∃ h : W, S = {h} then
    let h := Classical.choose hS
    match choosePair H t h with
    | some (u₁, u₂) =>
        (if isIsoOne H t u₁ then 0 else (1 / 2 : ℝ)) +
        (if isIsoOne H t u₂ then 0 else (1 / 2 : ℝ))
    | none => 1
  else 1

private lemma thetaOwn_nonneg (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) (S : Finset W) :
    0 ≤ thetaOwn H t S := by
  unfold thetaOwn
  split_ifs with hS
  · dsimp only
    cases choosePair H t (Classical.choose hS) with
    | none => norm_num
    | some p =>
      rcases p with ⟨u₁, u₂⟩
      dsimp only
      split_ifs <;> norm_num
  · norm_num

private lemma thetaSigma_nonneg (H : SimpleGraph W) [DecidableRel H.Adj]
    (t : Row W) (S : Finset W) (u : W) : 0 ≤ thetaSigma H t S u := by
  unfold thetaSigma
  split_ifs with hS
  · dsimp only
    cases choosePair H t (Classical.choose hS) with
    | none => norm_num
    | some p =>
      rcases p with ⟨u₁, u₂⟩
      dsimp only
      split_ifs <;> norm_num
  · norm_num

private lemma theta_prob (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) (S : Finset W) :
    thetaOwn H t S +
      ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u), thetaSigma H t S u = 1 := by
  unfold thetaOwn thetaSigma
  split_ifs with hS
  · dsimp only
    cases hcp : choosePair H t (Classical.choose hS) with
    | none => simp
    | some p =>
      rcases p with ⟨u₁, u₂⟩
      dsimp only
      rw [Finset.sum_add_distrib]
      have hterm : ∀ w : W,
          (∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u),
            if u = w ∧ isIsoOne H t w then (1 / 2 : ℝ) else 0) =
          if isIsoOne H t w then (1 / 2 : ℝ) else 0 := by
        intro w
        by_cases hw : isIsoOne H t w
        · have hw_mem : w ∈ Finset.univ.filter (fun u => 0 < defRow H t u) := by
            simp [defRow_of_isIsoOne hw]
          rw [Finset.sum_eq_single w]
          · simp [hw]
          · intro u _ hne; simp [hne]
          · intro habs; exact (habs hw_mem).elim
        · simp [hw]
      rw [hterm u₁, hterm u₂]
      split_ifs <;> ring
  · simp

/-- Per-cell share bound used to dominate `sfr2Cost` on every missed column `h`. -/
private noncomputable def cellShare (H : SimpleGraph W) [DecidableRel H.Adj] (c : Row W) (u : W) : ℝ :=
  if isIsoOne H c u then (1 / 4 : ℝ)
  else if (c u : ℕ) = 1 then (1 / 2 : ℝ)
  else 1

omit [DecidableEq W] in
private lemma quarter_le_cellShare (H : SimpleGraph W) [DecidableRel H.Adj] (c : Row W) (u : W) :
    (1 / 4 : ℝ) ≤ cellShare H c u := by
  unfold cellShare
  split_ifs <;> norm_num

omit [DecidableEq W] in
private lemma half_le_cellShare_of_not_iso (H : SimpleGraph W) [DecidableRel H.Adj]
    (c : Row W) (u : W) (hnot : ¬ isIsoOne H c u) :
    (1 / 2 : ℝ) ≤ cellShare H c u := by
  unfold cellShare
  split_ifs <;> norm_num

/-- For every row `c` missing `h`, `sfr2Cost` on `{h}` is bounded by `∑_{u ∈ N(h) ∩ supp c} cellShare c u`. -/
private lemma theta_cost_le_cellShare (H : SimpleGraph W) [DecidableRel H.Adj]
    (c : Row W) (h : W) (hmiss : ¬ rowHits c {h}) :
    sfr2Cost H (thetaOwn H) (thetaSigma H) c {h} ≤
      ∑ u ∈ (openNbhd H h).filter (fun u => 0 < (c u : ℕ)), cellShare H c u := by
  have hU_nn : 0 ≤ ∑ u ∈ (openNbhd H h).filter (fun u => 0 < (c u : ℕ)), cellShare H c u :=
    Finset.sum_nonneg (fun u _ => le_trans (by norm_num) (quarter_le_cellShare H c u))
  simp only [sfr2Cost, hmiss, ↓reduceIte]
  apply max_le
  · -- Own-cost branch: if {h} ⊆ D2 H c then 1/2 + (1/2) * thetaOwn H c {h} ≤ ∑ cellShare
    split_ifs with hD2
    · have hch_D2 : h ∈ D2 H c := hD2 (mem_singleton_self h)
      have hhex : ∃ h' : W, ({h} : Finset W) = {h'} := ⟨h, rfl⟩
      have hchoose : Classical.choose hhex = h :=
        (Finset.singleton_injective (Classical.choose_spec hhex)).symm
      simp only [thetaOwn, hhex, ↓reduceDIte, hchoose]
      unfold choosePair
      set suppN := (openNbhd H h).filter (fun u => 0 < (c u : ℕ))
      by_cases hex : ∃ p : W × W, p.1 ∈ suppN ∧ p.2 ∈ suppN ∧ p.1 ≠ p.2
      · simp only [hex, ↓reduceDIte]
        set p := Classical.choose hex
        have hp := Classical.choose_spec hex
        have hp1 : p.1 ∈ suppN := hp.1
        have hp2 : p.2 ∈ suppN := hp.2.1
        have hne : p.1 ≠ p.2 := hp.2.2
        have hpair_sub : ({p.1, p.2} : Finset W) ⊆ suppN := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_pair : cellShare H c p.1 + cellShare H c p.2 ≤
            ∑ u ∈ suppN, cellShare H c u := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
            (fun u _ _ => le_trans (by norm_num) (quarter_le_cellShare H c u))
          rwa [Finset.sum_pair hne] at h1
        have h1 : (1 / 4 : ℝ) + (1 / 2 : ℝ) * (if isIsoOne H c p.1 then 0 else (1 / 2 : ℝ)) ≤
            cellShare H c p.1 := by
          split_ifs with hiso
          · simp [cellShare, hiso]
          · linarith [half_le_cellShare_of_not_iso H c p.1 hiso]
        have h2 : (1 / 4 : ℝ) + (1 / 2 : ℝ) * (if isIsoOne H c p.2 then 0 else (1 / 2 : ℝ)) ≤
            cellShare H c p.2 := by
          split_ifs with hiso
          · simp [cellShare, hiso]
          · linarith [half_le_cellShare_of_not_iso H c p.2 hiso]
        linarith
      · -- No two distinct support vertices in N(h), so some u ∈ N(h) has c u = 2
        simp only [hex, ↓reduceDIte]
        have hge2 : 2 ≤ ∑ u ∈ openNbhd H h, (c u : ℕ) := (mem_filter.mp hch_D2).2.2
        have hsum_supp : ∑ u ∈ openNbhd H h, (c u : ℕ) = ∑ u ∈ suppN, (c u : ℕ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro u _
          split_ifs with hpos
          · rfl
          · omega
        have hsupp_ne : suppN.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hsum_supp
          omega
        obtain ⟨u₀, hu₀⟩ := hsupp_ne
        have hsupp_eq : suppN = {u₀} := by
          ext u
          simp only [mem_singleton]
          constructor
          · intro hu
            by_contra hne
            exact hex ⟨(u, u₀), hu, hu₀, hne⟩
          · rintro rfl; exact hu₀
        rw [hsupp_eq, Finset.sum_singleton] at hsum_supp
        have hcu2 : (c u₀ : ℕ) = 2 := by
          have := (c u₀).isLt
          omega
        have hnotiso : ¬ isIsoOne H c u₀ := fun hiso => by rw [hiso.1] at hcu2; omega
        have hshare1 : cellShare H c u₀ = 1 := by
          simp [cellShare, hnotiso, hcu2]
        rw [hsupp_eq, Finset.sum_singleton, hshare1]
        norm_num
    · exact hU_nn
  · -- Server-charge branch: every t with {h} ⊆ D2 H t contributes ≤ (1/4) per u ∈ N(h) ∩ supp c
    apply sfr2MaxServer_le H (thetaSigma H) c {h} hU_nn
    intro t _
    unfold sfr2ServerCharge
    have hhex : ∃ h' : W, ({h} : Finset W) = {h'} := ⟨h, rfl⟩
    have hchoose : Classical.choose hhex = h :=
      (Finset.singleton_injective (Classical.choose_spec hhex)).symm
    simp only [thetaSigma, hhex, ↓reduceDIte, hchoose]
    cases hcp : choosePair H t h with
    | none =>
      simp only [zero_mul, Finset.sum_const_zero, mul_zero]
      exact hU_nn
    | some p =>
      rcases p with ⟨u₁, u₂⟩
      dsimp only
      -- Extract that u₁, u₂ ∈ openNbhd H h and u₁ ≠ u₂ from choosePair
      unfold choosePair at hcp
      dsimp only at hcp
      split_ifs at hcp with hex
      · simp only [Option.some.injEq] at hcp
        have hp_spec := Classical.choose_spec hex
        rw [hcp] at hp_spec
        have hu₁_nbhd : u₁ ∈ openNbhd H h := (mem_filter.mp hp_spec.1).1
        have hu₂_nbhd : u₂ ∈ openNbhd H h := (mem_filter.mp hp_spec.2.1).1
        have hne : u₁ ≠ u₂ := hp_spec.2.2
        have hterm_le : ∀ w : W, w ∈ openNbhd H h →
            (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u),
              (if u = w ∧ isIsoOne H t w then (1 / 2 : ℝ) else 0) *
                min (1 : ℝ) ((c u : ℝ) / (defRow H t u : ℝ)) ≤
            if w ∈ (openNbhd H h).filter (fun u => 0 < (c u : ℕ)) then cellShare H c w else 0 := by
          intro w hw
          by_cases hiso : isIsoOne H t w
          · have hdef1 : defRow H t w = 1 := defRow_of_isIsoOne hiso
            have hw_mem : w ∈ Finset.univ.filter (fun u => 0 < defRow H t u) := by
              simp [hdef1]
            rw [Finset.sum_eq_single w]
            · simp only [true_and, hiso, ↓reduceIte, hdef1, Nat.cast_one, div_one]
              by_cases hcpos : 0 < (c w : ℕ)
              · have hmem : w ∈ (openNbhd H h).filter (fun u => 0 < (c u : ℕ)) :=
                  mem_filter.mpr ⟨hw, hcpos⟩
                simp only [hmem, ↓reduceIte]
                have hmin1 : min (1 : ℝ) (c w : ℝ) ≤ 1 := min_le_left _ _
                linarith [quarter_le_cellShare H c w]
              · have hc0 : (c w : ℕ) = 0 := by omega
                have hnotmem : w ∉ (openNbhd H h).filter (fun u => 0 < (c u : ℕ)) :=
                  fun hmem => hcpos (mem_filter.mp hmem).2
                simp only [hnotmem, ↓reduceIte, hc0, Nat.cast_zero, min_eq_right zero_le_one,
                  mul_zero, le_rfl]
            · intro u _ hunew; simp [hunew]
            · intro habs; exact (habs hw_mem).elim
          · simp only [hiso, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
            split_ifs
            · exact le_trans (by norm_num) (quarter_le_cellShare H c w)
            · exact le_rfl
        have hsplit :
            (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u),
              ((if u = u₁ ∧ isIsoOne H t u₁ then (1 / 2 : ℝ) else 0) +
               (if u = u₂ ∧ isIsoOne H t u₂ then (1 / 2 : ℝ) else 0)) *
                min (1 : ℝ) ((c u : ℝ) / (defRow H t u : ℝ)) =
            (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u),
              (if u = u₁ ∧ isIsoOne H t u₁ then (1 / 2 : ℝ) else 0) *
                min (1 : ℝ) ((c u : ℝ) / (defRow H t u : ℝ)) +
            (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u),
              (if u = u₂ ∧ isIsoOne H t u₂ then (1 / 2 : ℝ) else 0) *
                min (1 : ℝ) ((c u : ℝ) / (defRow H t u : ℝ)) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
        rw [hsplit]
        set suppN := (openNbhd H h).filter (fun u => 0 < (c u : ℕ))
        have h1 := hterm_le u₁ hu₁_nbhd
        have h2 := hterm_le u₂ hu₂_nbhd
        have hsum_le :
            (if u₁ ∈ suppN then cellShare H c u₁ else 0) +
            (if u₂ ∈ suppN then cellShare H c u₂ else 0) ≤
            ∑ u ∈ suppN, cellShare H c u := by
          have hnn : ∀ u ∈ suppN, 0 ≤ cellShare H c u :=
            fun u _ => le_trans (by norm_num) (quarter_le_cellShare H c u)
          by_cases h1m : u₁ ∈ suppN <;> by_cases h2m : u₂ ∈ suppN
          · simp only [h1m, h2m, ↓reduceIte]
            have hsub : ({u₁, u₂} : Finset W) ⊆ suppN := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnn u hu)
            rwa [Finset.sum_pair hne] at this
          · simp only [h1m, h2m, ↓reduceIte, add_zero]
            exact Finset.single_le_sum hnn h1m
          · simp only [h1m, h2m, ↓reduceIte, zero_add]
            exact Finset.single_le_sum hnn h2m
          · simp only [h1m, h2m, ↓reduceIte, add_zero]
            exact hU_nn
        linarith

/-- Any `IsThetaFeasible H T y` vector yields a feasible `SFR₂` scheme of mass `∑ v, y v`. -/
theorem theta_to_sfr2 (H : SimpleGraph W) [DecidableRel H.Adj]
    {T : Finset W} {y : W → ℝ} (hy : IsThetaFeasible H T y) :
    IsSFR2Feasible H (thetaMu y) (thetaOwn H) (thetaSigma H) where
  μ_nonneg S := by
    unfold thetaMu
    apply Finset.sum_nonneg
    intro h _
    split_ifs
    · exact hy.nonneg h
    · exact le_rfl
  μ_empty := thetaMu_eq_zero_of_not_singleton y ∅ (fun h => (Finset.singleton_nonempty h).ne_empty.symm)
  o_nonneg := thetaOwn_nonneg H
  σ_nonneg := thetaSigma_nonneg H
  prob t S _ _ := theta_prob H t S
  row_cond c := by
    -- Collapse sum over S to sum over singletons {h}
    have hsum_single :
        ∑ S : Finset W, thetaMu y S * sfr2Cost H (thetaOwn H) (thetaSigma H) c S =
        ∑ h : W, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h} := by
      calc ∑ S : Finset W, thetaMu y S * sfr2Cost H (thetaOwn H) (thetaSigma H) c S
          = ∑ S : Finset W, ∑ h : W,
              (if S = {h} then y h else 0) * sfr2Cost H (thetaOwn H) (thetaSigma H) c S := by
              apply Finset.sum_congr rfl; intro S _
              rw [thetaMu, Finset.sum_mul]
        _ = ∑ h : W, ∑ S : Finset W,
              (if S = {h} then y h else 0) * sfr2Cost H (thetaOwn H) (thetaSigma H) c S :=
              Finset.sum_comm
        _ = ∑ h : W, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h} := by
              apply Finset.sum_congr rfl; intro h _
              rw [Finset.sum_eq_single ({h} : Finset W)]
              · simp
              · intro S _ hne; simp [hne]
              · intro habs; exact (habs (mem_univ _)).elim
    rw [hsum_single]
    let U : Finset W := Finset.univ.filter (fun u => 0 < (c u : ℕ))
    -- Split sum over h ∈ U and h ∈ univ \ U
    have hsplit :
        ∑ h : W, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h} =
        (∑ h ∈ U, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h}) +
        (∑ h ∈ Finset.univ \ U, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h}) := by
      rw [← Finset.sum_union disjoint_sdiff]
      congr 1
      ext h; simp
    rw [hsplit]
    have hhit_U : ∑ h ∈ U, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h} = ∑ u ∈ U, y u := by
      apply Finset.sum_congr rfl
      intro u hu
      have hhit : rowHits c {u} := ⟨u, mem_singleton_self u, (mem_filter.mp hu).2⟩
      simp [sfr2Cost, hhit]
    have hmiss_bound :
        ∑ h ∈ Finset.univ \ U, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h} ≤
        ∑ u ∈ U, cellShare H c u * ∑ h ∈ openNbhd H u \ U, y h := by
      calc ∑ h ∈ Finset.univ \ U, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h}
          ≤ ∑ h ∈ Finset.univ \ U, y h *
              ∑ u ∈ (openNbhd H h).filter (fun u => 0 < (c u : ℕ)), cellShare H c u := by
              apply Finset.sum_le_sum
              intro h hh
              have hnotU : h ∉ U := (mem_sdiff.mp hh).2
              have hnohit : ¬ rowHits c {h} := by
                rintro ⟨h', hh', hpos⟩
                rw [mem_singleton.mp hh'] at hpos
                exact hnotU (mem_filter.mpr ⟨mem_univ h, hpos⟩)
              exact mul_le_mul_of_nonneg_left (theta_cost_le_cellShare H c h hnohit) (hy.nonneg h)
        _ = ∑ h ∈ Finset.univ \ U, ∑ u ∈ U,
              if H.Adj h u then y h * cellShare H c u else 0 := by
              apply Finset.sum_congr rfl
              intro h _
              rw [Finset.mul_sum, ← Finset.sum_filter]
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext u
              simp [U, mem_openNbhd, and_comm]
        _ = ∑ u ∈ U, ∑ h ∈ Finset.univ \ U,
              if H.Adj h u then y h * cellShare H c u else 0 := Finset.sum_comm
        _ = ∑ u ∈ U, cellShare H c u * ∑ h ∈ openNbhd H u \ U, y h := by
              apply Finset.sum_congr rfl
              intro u _
              rw [Finset.mul_sum, ← Finset.sum_filter]
              apply Finset.sum_congr
              · ext h
                simp [mem_openNbhd, H.adj_comm, and_comm]
              · intro h _
                ring
    rw [hhit_U]
    -- Per-cell excess bound for every u ∈ U
    let U1 : Finset W := U.filter (fun u => (c u : ℕ) = 1 ∧ ¬ isIsoOne H c u)
    have hcell_bound : ∀ u ∈ U,
        y u + cellShare H c u * ∑ h ∈ openNbhd H u \ U, y h ≤
          (c u : ℝ) + (if u ∈ U1 then (1 / 2 : ℝ) * y u else 0) -
            (1 / 2 : ℝ) * ∑ h ∈ openNbhd H u ∩ U, y h := by
      intro u hu
      have hsum_nbhd :
          (∑ h ∈ openNbhd H u \ U, y h) + (∑ h ∈ openNbhd H u ∩ U, y h) =
            ∑ h ∈ openNbhd H u, y h := by
        rw [← Finset.sum_union (disjoint_sdiff_inter (openNbhd H u) U), sdiff_union_inter]
      have hA := hy.condA u
      have hB := hy.condB u
      have hint_nn : 0 ≤ ∑ h ∈ openNbhd H u ∩ U, y h :=
        Finset.sum_nonneg (fun h _ => hy.nonneg h)
      by_cases hiso : isIsoOne H c u
      · have hcu1 : (c u : ℕ) = 1 := hiso.1
        have hnotU1 : u ∉ U1 := by simp [U1, hiso]
        have hinter_empty : openNbhd H u ∩ U = ∅ := by
          ext v
          simp only [mem_inter, mem_openNbhd, U, mem_filter, mem_univ, true_and, notMem_empty,
            iff_false, not_and]
          intro hadj hpos
          have hle := Finset.single_le_sum (f := fun x => (c x : ℕ))
            (fun _ _ => Nat.zero_le _) (mem_openNbhd.mpr hadj)
          have hzero := hiso.2
          omega
        have hshare : cellShare H c u = 1 / 4 := by simp [cellShare, hiso]
        simp only [hnotU1, ↓reduceIte, hinter_empty, Finset.sum_empty, mul_zero, sub_zero, add_zero,
          hshare, hcu1, Nat.cast_one]
        rw [hinter_empty, Finset.sum_empty, add_zero] at hsum_nbhd
        rw [hsum_nbhd]
        exact hA
      · have hcu_pos : 0 < (c u : ℕ) := (mem_filter.mp hu).2
        have hcu_lt : (c u : ℕ) < 3 := (c u).isLt
        by_cases hcu1 : (c u : ℕ) = 1
        · have huU1 : u ∈ U1 := mem_filter.mpr ⟨hu, hcu1, hiso⟩
          have hshare : cellShare H c u = 1 / 2 := by simp [cellShare, hiso, hcu1]
          simp only [huU1, ↓reduceIte, hshare, hcu1, Nat.cast_one]
          linarith
        · have hcu2 : (c u : ℕ) = 2 := by omega
          have hnotU1 : u ∉ U1 := by simp [U1, hcu2]
          have hshare : cellShare H c u = 1 := by simp [cellShare, hiso, hcu1]
          simp only [hnotU1, ↓reduceIte, add_zero, hshare, one_mul, hcu2, Nat.cast_ofNat]
          linarith
    -- Double-sum identity: ∑ u ∈ U, ∑ h ∈ N(u) ∩ U, y h ≥ ∑ u ∈ U1, y u
    have hdouble :
        ∑ u ∈ U1, y u ≤ ∑ u ∈ U, ∑ h ∈ openNbhd H u ∩ U, y h := by
      have hswap :
          ∑ u ∈ U, ∑ h ∈ openNbhd H u ∩ U, y h =
          ∑ h ∈ U, y h * ((openNbhd H h ∩ U).card : ℝ) := by
        calc ∑ u ∈ U, ∑ h ∈ openNbhd H u ∩ U, y h
            = ∑ u ∈ U, ∑ h ∈ U, if H.Adj u h then y h else 0 := by
                apply Finset.sum_congr rfl; intro u _
                rw [← Finset.sum_filter]
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext h; simp [mem_openNbhd, and_comm]
          _ = ∑ h ∈ U, ∑ u ∈ U, if H.Adj u h then y h else 0 := Finset.sum_comm
          _ = ∑ h ∈ U, y h * ((openNbhd H h ∩ U).card : ℝ) := by
                apply Finset.sum_congr rfl; intro h _
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                have hfilt : U.filter (fun u => H.Adj u h) = openNbhd H h ∩ U := by
                  ext u; simp [mem_openNbhd, H.adj_comm, and_comm]
                rw [hfilt]
      rw [hswap]
      have hU1_sub : U1 ⊆ U := filter_subset _ _
      calc ∑ u ∈ U1, y u
          ≤ ∑ u ∈ U1, y u * ((openNbhd H u ∩ U).card : ℝ) := by
              apply Finset.sum_le_sum
              intro u hu
              have hspec := mem_filter.mp hu
              have hcu1 : (c u : ℕ) = 1 := hspec.2.1
              have hnotiso : ¬ isIsoOne H c u := hspec.2.2
              have hne0 : ∑ v ∈ openNbhd H u, (c v : ℕ) ≠ 0 :=
                fun h0 => hnotiso ⟨hcu1, h0⟩
              have hex : ∃ v ∈ openNbhd H u, (c v : ℕ) ≠ 0 := by
                by_contra hall
                push Not at hall
                exact hne0 (Finset.sum_eq_zero hall)
              rcases hex with ⟨v, hv_nbhd, hv_ne0⟩
              have hv_in : v ∈ openNbhd H u ∩ U :=
                mem_inter.mpr ⟨hv_nbhd, mem_filter.mpr ⟨mem_univ v, Nat.pos_of_ne_zero hv_ne0⟩⟩
              have hcard_ge1 : (1 : ℝ) ≤ ((openNbhd H u ∩ U).card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨v, hv_in⟩
              nlinarith [hy.nonneg u]
        _ ≤ ∑ h ∈ U, y h * ((openNbhd H h ∩ U).card : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hU1_sub
              intro h _ _
              exact mul_nonneg (hy.nonneg h) (Nat.cast_nonneg _)
    -- Combine everything
    have hweight : ∑ u ∈ U, (c u : ℝ) = (rowWeight c : ℝ) := by
      unfold rowWeight
      rw [Nat.cast_sum]
      apply Finset.sum_subset (subset_univ U)
      intro u _ hu
      have hc0 : (c u : ℕ) = 0 := by
        by_contra hne
        exact hu (mem_filter.mpr ⟨mem_univ u, Nat.pos_of_ne_zero hne⟩)
      simp [hc0]
    calc (∑ u ∈ U, y u) + ∑ h ∈ Finset.univ \ U, y h * sfr2Cost H (thetaOwn H) (thetaSigma H) c {h}
        ≤ (∑ u ∈ U, y u) + ∑ u ∈ U, cellShare H c u * ∑ h ∈ openNbhd H u \ U, y h := by
            linarith
      _ = ∑ u ∈ U, (y u + cellShare H c u * ∑ h ∈ openNbhd H u \ U, y h) := by
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ u ∈ U, ((c u : ℝ) + (if u ∈ U1 then (1 / 2 : ℝ) * y u else 0) -
            (1 / 2 : ℝ) * ∑ h ∈ openNbhd H u ∩ U, y h) :=
            Finset.sum_le_sum hcell_bound
      _ = (∑ u ∈ U, (c u : ℝ)) + (1 / 2 : ℝ) * (∑ u ∈ U1, y u) -
            (1 / 2 : ℝ) * (∑ u ∈ U, ∑ h ∈ openNbhd H u ∩ U, y h) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            congr 1
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (filter_subset _ _), ← Finset.mul_sum]
      _ ≤ (rowWeight c : ℝ) := by
            rw [hweight]
            linarith

/-- **Theorem 1 (Server-Client Bound):**
For all finite simple graphs `G, H`, every target set `T ⊆ V(H)`, and every `y`
feasible for $\theta_T(H)$,
$$\left(\sum_{v \in V(H)} y_v\right) \gamma(G) \le \gamma_{\{2\}}(G \square H).$$ -/
theorem twoDom_boxProd_ge_theta (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {T : Finset W} {y : W → ℝ} (hy : IsThetaFeasible H T y) :
    (∑ v : W, y v) * (domNum G : ℝ) ≤ (twoDomNum (G □ H) : ℝ) := by
  have h := twoDom_boxProd_ge_sfr2 G H (theta_to_sfr2 H hy)
  rwa [sfr2Mass_thetaMu] at h

/-- Corollary of Theorem 1 for the full vertex set $T = V(H)$. -/
theorem twoDom_boxProd_ge_theta_univ (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {y : W → ℝ} (hy : IsThetaFeasible H Finset.univ y) :
    (∑ v : W, y v) * (domNum G : ℝ) ≤ (twoDomNum (G □ H) : ℝ) :=
  twoDom_boxProd_ge_theta G H hy

end BHK2
