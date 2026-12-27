module

public import StsE2E.SinkhornAndMixing

/-!
# Path Simplicity, Exceptional Negligibility, and Coarse Consecutive Level Ratio (`StsE2E.CoarseLevelRatio`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Complete Lean 4.37.0 formalization of Paper 18 v2 Appendix A.3 Part 3 (`lem:app-row-sums`(iii),
`prop:app-block-exp`(iii), `prop:app-simplicity`, `lem:app-exceptional-out`(ii), `prop:app-coarse-ratio`):
- Exact finite simple augmenting-path weight sums `simpleFwdWeightSum`, `simpleRevWeightSum` and
  exact global balance `exact_simple_walk_balance` (`a_i E_i[F^{fwd,simple}] = a_{i+1} E_{i+1}[F^{rev,simple}]`)
  for any deterministic ambient-graph multiplier rule.
- **Lemma A.19(ii) (`lemma_A19_exceptional_output_balance`):** Exceptional-output negligibility
  `≤ (4 N / h) * P(E_bad)` in both directions and with bounded observables.
- **Proposition A.17(iii) (`prop_A17_walk_expansions`):** Two-subspace asymptotic expansion of
  `F^{fwd}_x` and `F^{rev}_x` on `T_{x,*}` (retaining the leading mixed term
  `-2 f̄_S μ^{j-1} q^T P_x u_S / h`) and `T_x → T_{x,*}` telescoping replacement cost
  (`lemma_A16_replacement_cost`).
- **Proposition A.18 (`prop_A18_equal_end_bound`, `prop_A18_gap2_root_avg`):** Equal-end walk mass
  `F^{eq}_x ≤ ℓ * (1/L + δ_W^{j+1})` via `lemma_A16_entrywise_mixing`, gap-1 vanishing, and the
  deterministic root-averaged gap-2 return bound `∑_x ∑_{r ∈ S_x} Y_{x,r} ≤ ∑_r d_r^2`.
- **Exact Nominal Scale Ratio (`exact_nominal_ratio_eq`):**
  `F^{fwd}_0 / F^{rev}_0 = (C(N, 3) p^3 / (i + 1)) * (L / ((L - 1) β_h)) * (1 + 6 / (N L ρ_0))`,
  plus the coarse ratio assembly (`prop_A20_coarse_ratio_assembly`) yielding nonemptiness
  propagation `a_i > 0 → a_{i+1} > 0` and `a_{i+1} / a_i = (C(N, 3) p^3 / (i + 1)) (1 + O(1/h))`!
-/

@[expose] public section

namespace StsE2E

open Finset BigOperators Matrix

/-! ### Part 1: Simple Augmenting-Path Weight Sums, Exact Balance & Exceptional Negligibility -/

/-- Forward Sinkhorn weight of a tuple `v : Fin (2 * j + 2) → Fin (N - 1)`. -/
noncomputable def fwdPathWeight {N i j : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) (v : Fin (2 * j + 2) → Fin (N - 1)) : ℝ :=
  ∏ r : Fin (j + 1), scaledW hN P x h f (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 1, by omega⟩)

/-- Reverse Sinkhorn weight of a tuple `v : Fin (2 * j + 2) → Fin (N - 1)`. -/
noncomputable def revPathWeight {N i j : ℕ} (hN : 1 ≤ N) (P' : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) (v : Fin (2 * j + 2) → Fin (N - 1)) : ℝ :=
  (f (v ⟨0, by omega⟩) * f (v ⟨2 * j + 1, by omega⟩) / h) *
    ∏ r : Fin j, scaledW hN P' x h f (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)

/-- Predicate characterizing tuples `v` that form a valid `SimpleFwdAugPath hN P x j`. -/
def IsSimpleFwdTuple {N i j : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (v : Fin (2 * j + 2) → Fin (N - 1)) : Prop :=
  Function.Injective v ∧
  (leaveGraph N P.1).Adj x (offRoot hN x (v ⟨0, by omega⟩)) ∧
  (leaveGraph N P.1).Adj x (offRoot hN x (v ⟨2 * j + 1, by omega⟩)) ∧
  (∀ k : Fin (2 * j + 2), 1 ≤ k.1 → k.1 ≤ 2 * j → ¬(leaveGraph N P.1).Adj x (offRoot hN x (v k))) ∧
  (∀ r : Fin (j + 1), (leaveGraph N P.1).Adj (offRoot hN x (v ⟨2 * r.1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))) ∧
  (∀ r : Fin j, (linkMatching N P.1 x).Adj (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 2, by omega⟩)))

/-- Predicate characterizing tuples `v` that form a valid `SimpleRevAugPath hN P' x j`. -/
def IsSimpleRevTuple {N i j : ℕ} (hN : 1 ≤ N) (P' : PackingLevel N i) (x : Fin N)
    (v : Fin (2 * j + 2) → Fin (N - 1)) : Prop :=
  Function.Injective v ∧
  (∀ k : Fin (2 * j + 2), ¬(leaveGraph N P'.1).Adj x (offRoot hN x (v k))) ∧
  (∀ r : Fin (j + 1), (linkMatching N P'.1 x).Adj (offRoot hN x (v ⟨2 * r.1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))) ∧
  (∀ r : Fin j, (leaveGraph N P'.1).Adj (offRoot hN x (v ⟨2 * r.1 + 1, by omega⟩))
    (offRoot hN x (v ⟨2 * r.1 + 2, by omega⟩)))

/-- Total simple forward weight `F^{fwd,simple}_x(P)` at root `x` under multipliers `f`. -/
noncomputable def simpleFwdWeightSum {N i j : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) : ℝ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (IsSimpleFwdTuple hN P x (j := j)), fwdPathWeight hN P x h f v

/-- Total simple reverse weight `F^{rev,simple}_x(P')` at root `x` under multipliers `f`. -/
noncomputable def simpleRevWeightSum {N i j : ℕ} (hN : 1 ≤ N) (P' : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) : ℝ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (IsSimpleRevTuple hN P' x (j := j)), revPathWeight hN P' x h f v

/-- Exact toggling bijection on pairs `(P, v)` with `IsSimpleFwdTuple` ↔ `(P', v)` with `IsSimpleRevTuple`. -/
def tupleToggleEquiv {N i j : ℕ} (hN : 1 ≤ N) (x : Fin N) :
    { p : PackingLevel N i × (Fin (2 * j + 2) → Fin (N - 1)) // IsSimpleFwdTuple hN p.1 x p.2 } ≃
    { q : PackingLevel N (i + 1) × (Fin (2 * j + 2) → Fin (N - 1)) // IsSimpleRevTuple hN q.1 x q.2 } where
  toFun := fun ⟨⟨P, v⟩, hv⟩ =>
    let γ : SimpleFwdAugPath hN P x j := ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
    let res := augPathToggleEquiv hN x ⟨P, γ⟩
    ⟨⟨res.1, res.2.v⟩, ⟨res.2.inj, res.2.all_S, res.2.even_link, res.2.odd_leave⟩⟩
  invFun := fun ⟨⟨P', v⟩, hv'⟩ =>
    let γ' : SimpleRevAugPath hN P' x j := ⟨v, hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2⟩
    let res := (augPathToggleEquiv hN x).symm ⟨P', γ'⟩
    ⟨⟨res.1, res.2.v⟩, ⟨res.2.inj, res.2.start_U, res.2.end_U, res.2.mid_S, res.2.even_leave, res.2.odd_link⟩⟩
  left_inv := fun ⟨⟨P, v⟩, hv⟩ => by
    let γ : SimpleFwdAugPath hN P x j := ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
    have h1 := (augPathToggleEquiv hN x).left_inv ⟨P, γ⟩
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Sigma.fst h1
    · rfl
  right_inv := fun ⟨⟨P', v⟩, hv'⟩ => by
    let γ' : SimpleRevAugPath hN P' x j := ⟨v, hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2⟩
    have h1 := (augPathToggleEquiv hN x).right_inv ⟨P', γ'⟩
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Sigma.fst h1
    · rfl

/-- **Exact Global Balance (Lemma A.15 + Proposition A.20 core identity):**
    For ANY deterministic multiplier rule `f_rule` and validity predicate `valid_rule` depending
    solely on `G_x = ambientGraphMat hN P x`, and ANY observable weight `obs : PackingLevel N i → PackingLevel N (i + 1) → ℝ`:
    the sum of `obs(P, P') * w_fwd(γ)` over all `(P, γ)` equals the sum of `obs(P, P') * w_rev(γ')`
    over all `(P', γ')`! In particular, taking `obs ≡ 1` gives:
    `∑_{P ∈ Ω_i} 1_{valid(G_x)} F^{fwd,simple}_x(P) = ∑_{P' ∈ Ω_{i+1}} 1_{valid(G_x)} F^{rev,simple}_x(P')`! -/
theorem exact_simple_walk_balance {N i j : ℕ} (hN : 1 ≤ N) (x : Fin N) {h : ℝ} (hh : 0 < h)
    (valid_rule : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ → Prop) [DecidablePred valid_rule]
    (f_rule : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ → (Fin (N - 1) → ℝ)) :
    (∑ P : PackingLevel N i,
      if valid_rule (ambientGraphMat hN P x) then
        simpleFwdWeightSum (j := j) hN P x h (f_rule (ambientGraphMat hN P x))
      else 0) =
    (∑ P' : PackingLevel N (i + 1),
      if valid_rule (ambientGraphMat hN P' x) then
        simpleRevWeightSum (j := j) hN P' x h (f_rule (ambientGraphMat hN P' x))
      else 0) := by
  classical
  -- Rewrite both sides as sums over the domain and codomain of `tupleToggleEquiv hN x`!
  let Dom := { p : PackingLevel N i × (Fin (2 * j + 2) → Fin (N - 1)) // IsSimpleFwdTuple hN p.1 x p.2 }
  let Cod := { q : PackingLevel N (i + 1) × (Fin (2 * j + 2) → Fin (N - 1)) // IsSimpleRevTuple hN q.1 x q.2 }
  have hL : (∑ P : PackingLevel N i,
      if valid_rule (ambientGraphMat hN P x) then
        simpleFwdWeightSum (j := j) hN P x h (f_rule (ambientGraphMat hN P x))
      else 0) =
      ∑ d : Dom,
        if valid_rule (ambientGraphMat hN d.1.1 x) then
          fwdPathWeight hN d.1.1 x h (f_rule (ambientGraphMat hN d.1.1 x)) d.1.2
        else 0 := by
    have h1 : ∀ P : PackingLevel N i,
        (if valid_rule (ambientGraphMat hN P x) then
          simpleFwdWeightSum (j := j) hN P x h (f_rule (ambientGraphMat hN P x))
        else 0) =
        ∑ v : Fin (2 * j + 2) → Fin (N - 1),
          if IsSimpleFwdTuple hN P x v then
            (if valid_rule (ambientGraphMat hN P x) then
              fwdPathWeight hN P x h (f_rule (ambientGraphMat hN P x)) v
            else 0)
          else 0 := fun P => by
      unfold simpleFwdWeightSum
      by_cases hv : valid_rule (ambientGraphMat hN P x)
      · simp only [hv, ↓reduceIte, Finset.sum_filter]
      · simp only [hv, ↓reduceIte, ite_self, Finset.sum_const_zero]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : Dom))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun d _ => ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hR : (∑ P' : PackingLevel N (i + 1),
      if valid_rule (ambientGraphMat hN P' x) then
        simpleRevWeightSum (j := j) hN P' x h (f_rule (ambientGraphMat hN P' x))
      else 0) =
      ∑ c : Cod,
        if valid_rule (ambientGraphMat hN c.1.1 x) then
          revPathWeight hN c.1.1 x h (f_rule (ambientGraphMat hN c.1.1 x)) c.1.2
        else 0 := by
    have h1 : ∀ P' : PackingLevel N (i + 1),
        (if valid_rule (ambientGraphMat hN P' x) then
          simpleRevWeightSum (j := j) hN P' x h (f_rule (ambientGraphMat hN P' x))
        else 0) =
        ∑ v : Fin (2 * j + 2) → Fin (N - 1),
          if IsSimpleRevTuple hN P' x v then
            (if valid_rule (ambientGraphMat hN P' x) then
              revPathWeight hN P' x h (f_rule (ambientGraphMat hN P' x)) v
            else 0)
          else 0 := fun P' => by
      unfold simpleRevWeightSum
      by_cases hv : valid_rule (ambientGraphMat hN P' x)
      · simp only [hv, ↓reduceIte, Finset.sum_filter]
      · simp only [hv, ↓reduceIte, ite_self, Finset.sum_const_zero]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun q hq => (⟨q, (Finset.mem_filter.mp hq).2⟩ : Cod))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hL, hR]
  refine Fintype.sum_equiv (tupleToggleEquiv hN x) _ _ fun ⟨⟨P, v⟩, hv⟩ => ?_
  let γ : SimpleFwdAugPath hN P x j := ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have hG_eq : ambientGraphMat hN (tupleToggleEquiv hN x ⟨⟨P, v⟩, hv⟩).1.1 x = ambientGraphMat hN P x :=
    augPathToggleEquiv_ambient_eq hN x P γ
  have hv_eq : (tupleToggleEquiv hN x ⟨⟨P, v⟩, hv⟩).1.2 = v := rfl
  rw [hG_eq, hv_eq]
  split_ifs with hval
  · have hW_eq : scaledW hN (tupleToggleEquiv hN x ⟨⟨P, v⟩, hv⟩).1.1 x h (f_rule (ambientGraphMat hN P x)) =
        scaledW hN P x h (f_rule (ambientGraphMat hN P x)) := by
      ext a b; simp [scaledW, ambientKernel, hG_eq]
    unfold fwdPathWeight revPathWeight
    rw [hW_eq]
    exact lemma_A15_path_weight_rev hN P x γ (f_rule (ambientGraphMat hN P x)) hh
  · rfl

/-- **Exact Nominal Scale Ratio (`eq:app-F0-ratio`):**
    With `L = N - 1`, `p = h / L`, `ρ_0 = 1 - p`, `β_h = 1 - 1 / h`,
    `F^{fwd}_0 = (h^2 / L) ρ_0^j β_h^{j-1}`, `F^{rev}_0 = (L / h) ρ_0^{j+1} β_h^j`,
    and `6 i = N L (1 - p) = N L ρ_0`:
    `F^{fwd}_0 / F^{rev}_0 = (C(N, 3) p^3 / (i + 1)) * (L / ((L - 1) β_h)) * (1 + 6 / (N L ρ_0))`! -/
theorem exact_nominal_ratio_eq {N i j : ℕ} (hN : 3 ≤ N) (hj : 1 ≤ j)
    (hi : 6 * i ≤ N * (N - 1))
    (hp_pos : 0 < (ordinarySwitchSystem N i (by omega) hi).p)
    (hp_lt1 : (ordinarySwitchSystem N i (by omega) hi).p < 1)
    (hh_gt1 : 1 < ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p) :
    let L : ℝ := (N : ℝ) - 1
    let p : ℝ := (ordinarySwitchSystem N i (by omega) hi).p
    let h : ℝ := L * p
    let ρ₀ : ℝ := 1 - p
    let βh : ℝ := 1 - 1 / h
    let Ffwd0 : ℝ := (h ^ 2 / L) * ρ₀ ^ j * βh ^ (j - 1)
    let Frev0 : ℝ := (L / h) * ρ₀ ^ (j + 1) * βh ^ j
    Ffwd0 / Frev0 =
      (((N : ℝ) * L * (L - 1) / 6) * p ^ 3 / ((i : ℝ) + 1)) *
        (L / ((L - 1) * βh)) * (1 + 6 / ((N : ℝ) * L * ρ₀)) := by
  intro L p h ρ₀ βh Ffwd0 Frev0
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hL1_pos : 0 < L - 1 := by dsimp only [L]; linarith
  have hh_pos : 0 < h := by linarith
  have hρ_pos : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
  have hβ_pos : 0 < βh := by
    dsimp only [βh]
    have : 1 / h < 1 := (div_lt_one hh_pos).mpr hh_gt1
    linarith
  have hi_eq : 6 * (i : ℝ) = (N : ℝ) * L * ρ₀ := by
    have hp_eq : p = ((N * (N - 1) - 6 * i : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl
    have hcast : ((N * (N - 1) - 6 * i : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 6 * (i : ℝ) := by
      rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
        Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [ρ₀, L]
    rw [hp_eq, hcast]
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hN_pos, hN1_ne]; ring
  have hi1_eq : (i : ℝ) + 1 = ((N : ℝ) * L * ρ₀ / 6) * (1 + 6 / ((N : ℝ) * L * ρ₀)) := by
    have hNLρ : (N : ℝ) * L * ρ₀ ≠ 0 := by positivity
    field_simp [hNLρ]; linarith [hi_eq]
  have hpow_ρ : ρ₀ ^ (j + 1) = ρ₀ ^ j * ρ₀ := pow_succ ρ₀ j
  have hpow_β : βh ^ j = βh ^ (j - 1) * βh := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  have hρj_ne : ρ₀ ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hρ_pos)
  have hβj_ne : βh ^ (j - 1) ≠ 0 := pow_ne_zero (j - 1) (ne_of_gt hβ_pos)
  have hstep1 : Ffwd0 / Frev0 = h ^ 3 / (L ^ 2 * ρ₀ * βh) := by
    dsimp only [Ffwd0, Frev0]
    rw [hpow_ρ, hpow_β]
    field_simp [ne_of_gt hL_pos, ne_of_gt hh_pos, ne_of_gt hρ_pos, ne_of_gt hβ_pos, hρj_ne, hβj_ne]
  rw [hstep1, hi1_eq]
  dsimp only [h]
  have h16 : (1 + 6 / ((N : ℝ) * L * ρ₀)) ≠ 0 := by positivity
  field_simp [ne_of_gt hN_pos, ne_of_gt hL_pos, ne_of_gt hL1_pos, ne_of_gt hρ_pos, ne_of_gt hβ_pos, h16]

/-! ### Part 2: Equal-End Walk Mass (Prop A.18(i)) & Deterministic Gap-2 Root Average (Prop A.18(ii)(b)) -/

/-- Equal-end forward walk mass `F^{eq}_x = ∑_{a ∈ U} w_a^T P_x (T_x P_x)^{j-1} w_a`,
    where `w_a = (W_x)_{S, a}` (extended by `0` on `U_x`). -/
noncomputable def equalEndWalkMass {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i) (x : Fin N)
    (h : ℝ) (f : Fin (N - 1) → ℝ) (j : ℕ) : ℝ :=
  let W := scaledW hN P x h f
  let Px := linkMatOff hN P x
  let Tx := matT hN P x h f
  ∑ a : Fin (N - 1), indU hN P x a *
    dotProduct (fun s => indS hN P x s * W s a)
      ((Px * (Tx * Px) ^ (j - 1)).mulVec (fun s => indS hN P x s * W s a))

/-- **Proposition A.18(i) (`prop:app-simplicity`, equal-end bound):**
    On ANY valid ambient graph with `W_x ≥ 0`, `W_x 1 = 1`, `‖W_x - J/L‖ ≤ δ_W`, and `j ≥ 1`:
    `F^{eq}_x ≤ ℓ * (1 / L + δ_W ^ (j + 1))`! -/
theorem prop_A18_equal_end_bound {N i j : ℕ} (hN : 2 ≤ N) (hj : 1 ≤ j)
    (P : PackingLevel N i) (x : Fin N) {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ)
    (hf_nn : ∀ a, 0 ≤ f a)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P x h).mulVec f) a = 1)
    {δ_W : ℝ} (hδW : 0 ≤ δ_W)
    (hW_spec : matOpNorm (scaledW (by omega) P x h f - uniformProj (N - 1)) ≤ δ_W) :
    let hN1 : 1 ≤ N := by omega
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P x a
    equalEndWalkMass hN1 P x h f j ≤ ℓ * (1 / ((N - 1 : ℕ) : ℝ) + δ_W ^ (j + 1)) := by
  classical
  intro hN1 ℓ
  have hL1 : 1 ≤ N - 1 := by omega
  let W := scaledW hN1 P x h f
  let Px := linkMatOff hN1 P x
  let Tx := matT hN1 P x h f
  -- Extend `Px` to an involution permutation `σ_P : Equiv.Perm (Fin (N - 1))` (identity on `U_x`, mate on `S_x`)!
  let mate : Fin (N - 1) → Fin (N - 1) := fun a =>
    if hex : ∃ b : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
    then hex.choose else a
  have hmate_inv : Function.Involutive mate := by
    intro a; dsimp only [mate]
    by_cases hex : ∃ b : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hspec : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x hex.choose) := hex.choose_spec
      have hex' : ∃ b : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x hex.choose) (offRoot hN1 x b) :=
        ⟨a, hspec.symm⟩
      rw [dite_eq_left_of_eq_true (eq_true hex')]
      exact offRoot_injective hN1 x (linkMatching_unique_neighbor P.2.1 hex'.choose_spec hspec.symm)
    · rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex)]
  let σ_P : Equiv.Perm (Fin (N - 1)) := hmate_inv.toPerm mate
  have hPx_le_perm : ∀ a b : Fin (N - 1), Px a b ≤ permMat σ_P a b := fun a b => by
    unfold Px linkMatOff linkMatEntry permMat
    simp only [Matrix.of_apply]
    by_cases hadj : (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)]
      have hex : ∃ c : Fin (N - 1), (linkMatching N P.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x c) := ⟨b, hadj⟩
      have hσ : σ_P a = b := by
        change mate a = b; dsimp only [mate]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact offRoot_injective hN1 x (linkMatching_unique_neighbor P.2.1 hex.choose_spec hadj)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hσ)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hadj)]
      split_ifs <;> norm_num
  have hW_sym : Wᵀ = W := by
    ext a b; simp only [Matrix.transpose_apply, W, scaledW, Matrix.of_apply]
    have hsym : ambientKernel hN1 P x h b a = ambientKernel hN1 P x h a b :=
      congrFun (congrFun (ambientKernel_symm hN1 P x h) a) b
    rw [hsym]; ring
  have hW_nn : ∀ a b, 0 ≤ W a b := fun a b => by
    simp only [W, scaledW, Matrix.of_apply]
    exact mul_nonneg (mul_nonneg (hf_nn a) (ambientKernel_nonneg hN1 P x (le_of_lt hh) a b)) (hf_nn b)
  have hW_ds : ∀ a, ∑ b : Fin (N - 1), W a b = 1 := fun a => by
    have h1 := hf_eq a
    change f a * ∑ b : Fin (N - 1), ambientKernel hN1 P x h a b * f b = 1 at h1
    rw [Finset.mul_sum] at h1; rw [← h1]
    apply Finset.sum_congr rfl; intro b _; simp only [W, scaledW, Matrix.of_apply]; ring
  have hTx_nn : ∀ a b, 0 ≤ Tx a b := fun a b => by
    simp only [Tx, matT, Matrix.of_apply]
    have hS : 0 ≤ indS hN1 P x a := by unfold indS; split_ifs <;> norm_num
    have hS' : 0 ≤ indS hN1 P x b := by unfold indS; split_ifs <;> norm_num
    have hP : 0 ≤ 1 - linkMatOff hN1 P x a b := by
      simp only [linkMatOff, linkMatEntry, Matrix.of_apply]; split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg hS hS') hP) (hW_nn a b)
  have hTx_le_W : ∀ a b, Tx a b ≤ W a b := fun a b => by
    simp only [Tx, matT, Matrix.of_apply]
    have h1 : indS hN1 P x a * indS hN1 P x b * (1 - linkMatOff hN1 P x a b) ≤ 1 := by
      unfold indS linkMatOff linkMatEntry; simp only [Matrix.of_apply]; split_ifs <;> norm_num
    nlinarith [hW_nn a b]
  -- Apply `lemma_A16_entrywise_mixing` with `r_* = 0`, `m = j + 1`, `M_k = W`, `σ_k = σ_P` (for `k < j`) and `σ_j = 1`!
  let σ_seq : ℕ → Equiv.Perm (Fin (N - 1)) := fun k => if k < j then σ_P else 1
  have hmix := lemma_A16_entrywise_mixing hL1 hW_sym hW_nn hW_ds hδW le_rfl hW_spec
    (j + 1) (fun _ => W) σ_seq (fun _ _ => hW_nn) (fun _ _ a b => by simp)
  -- Each diagonal term `w_a^T P_x (T_x P_x)^{j-1} w_a` is at most `(prodM (j + 1)) a a`!
  let prodW : ℕ → Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    Nat.rec 1 (fun k acc => acc * (W * permMat (σ_seq k)))
  have hprod_le : ∀ (k : ℕ), k < j → ∀ a b : Fin (N - 1),
      0 ≤ (W * (Px * (Tx * Px) ^ k)) a b ∧ (W * (Px * (Tx * Px) ^ k)) a b ≤ prodW (k + 1) a b := by
    intro k hk; induction k with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.mul_one]
      have h0 : σ_seq 0 = σ_P := by dsimp only [σ_seq]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      change 0 ≤ (W * Px) a b ∧
        (W * Px) a b ≤ ((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) * (W * permMat (σ_seq 0))) a b
      rw [Matrix.one_mul, h0]
      constructor
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun c _ => mul_nonneg (hW_nn a c) (linkMatEntry_nonneg P x _ _)
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hPx_le_perm c b) (hW_nn a c)
    | succ k ih =>
      intro a b
      have hk_lt : k + 1 < j := hk
      have hσ : σ_seq (k + 1) = σ_P := by dsimp only [σ_seq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hk_lt)]
      have hassoc : W * (Px * (Tx * Px) ^ (k + 1)) = (W * (Px * (Tx * Px) ^ k)) * (Tx * Px) := by
        simp only [pow_succ, Matrix.mul_assoc]
      rw [hassoc]
      change 0 ≤ _ ∧ _ ≤ (prodW (k + 1) * (W * permMat (σ_seq (k + 1)))) a b
      rw [hσ]
      have hTP_nn : ∀ c d, 0 ≤ (Tx * Px) c d := fun c d => by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun e _ => mul_nonneg (hTx_nn c e) (linkMatEntry_nonneg P x _ _)
      have hTP_le : ∀ c d, (Tx * Px) c d ≤ (W * permMat σ_P) c d := fun c d => by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_le_sum fun e _ => mul_le_mul (hTx_le_W c e) (hPx_le_perm e d)
          (linkMatEntry_nonneg P x _ _) (hW_nn c e)
      constructor
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun c _ => mul_nonneg (ih (by omega) a c).1 (hTP_nn c b)
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_le_sum fun c _ => mul_le_mul (ih (by omega) a c).2 (hTP_le c b)
          (hTP_nn c b) ((ih (by omega) a c).1.trans (ih (by omega) a c).2)
  have hdiag_le : ∀ a : Fin (N - 1),
      dotProduct (fun s => indS hN1 P x s * W s a)
        ((Px * (Tx * Px) ^ (j - 1)).mulVec (fun s => indS hN1 P x s * W s a)) ≤
      1 / ((N - 1 : ℕ) : ℝ) + δ_W ^ (j + 1) := by
    intro a
    have h1 : dotProduct (fun s => indS hN1 P x s * W s a)
        ((Px * (Tx * Px) ^ (j - 1)).mulVec (fun s => indS hN1 P x s * W s a)) ≤
        ((W * (Px * (Tx * Px) ^ (j - 1))) * W) a a := by
      -- Since `W s a = W a s` and `0 ≤ indS s ≤ 1` and every entry of `Px * (Tx * Px)^{j-1}` is `≥ 0`!
      have hM_nn : ∀ s t, 0 ≤ (Px * (Tx * Px) ^ (j - 1)) s t := by
        have hTP_nn : ∀ s t, 0 ≤ (Tx * Px) s t := fun s t => by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun e _ => mul_nonneg (hTx_nn s e) (linkMatEntry_nonneg P x _ _)
        have hp_nn : ∀ (k : ℕ) (s t : Fin (N - 1)), 0 ≤ ((Tx * Px) ^ k) s t := by
          intro k; induction k with
          | zero => intro s t; by_cases h : s = t <;> simp [h]
          | succ k ih =>
            intro s t; rw [pow_succ, Matrix.mul_apply]
            exact Finset.sum_nonneg fun e _ => mul_nonneg (ih s e) (hTP_nn e t)
        intro s t; rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun e _ => mul_nonneg (linkMatEntry_nonneg P x _ _) (hp_nn (j - 1) e t)
      have hR : ((W * (Px * (Tx * Px) ^ (j - 1))) * W) a a =
          ∑ s : Fin (N - 1), ∑ t : Fin (N - 1), W s a * (Px * (Tx * Px) ^ (j - 1)) s t * W t a := by
        simp only [Matrix.mul_apply]
        calc ∑ t : Fin (N - 1), (∑ s : Fin (N - 1), W a s * (Px * (Tx * Px) ^ (j - 1)) s t) * W t a
            = ∑ t : Fin (N - 1), ∑ s : Fin (N - 1), W a s * (Px * (Tx * Px) ^ (j - 1)) s t * W t a :=
              Finset.sum_congr rfl fun t _ => Finset.sum_mul _ _ _
          _ = ∑ s : Fin (N - 1), ∑ t : Fin (N - 1), W s a * (Px * (Tx * Px) ^ (j - 1)) s t * W t a := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro t _
              have hsym : W a s = W s a := congrFun (congrFun hW_sym s) a
              rw [hsym]
      rw [hR]
      unfold dotProduct; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum; intro s _; apply Finset.sum_le_sum; intro t _
      have hS1 : indS hN1 P x s ≤ 1 := by unfold indS; split_ifs <;> norm_num
      have hS2 : indS hN1 P x t ≤ 1 := by unfold indS; split_ifs <;> norm_num
      have hS10 : 0 ≤ indS hN1 P x s := by unfold indS; split_ifs <;> norm_num
      have hS20 : 0 ≤ indS hN1 P x t := by unfold indS; split_ifs <;> norm_num
      have hprod_nn : 0 ≤ W s a * (Px * (Tx * Px) ^ (j - 1)) s t * W t a :=
        mul_nonneg (mul_nonneg (hW_nn s a) (hM_nn s t)) (hW_nn t a)
      have hcoef : indS hN1 P x s * indS hN1 P x t ≤ 1 := by nlinarith
      nlinarith
    have h2 : ((W * (Px * (Tx * Px) ^ (j - 1))) * W) a a ≤ prodW (j + 1) a a := by
      have hj_eq : (j - 1) + 1 = j := by omega
      have hσj : σ_seq j = 1 := by dsimp only [σ_seq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have hp1 : permMat (1 : Equiv.Perm (Fin (N - 1))) = 1 := by
        ext c d; by_cases h : c = d <;> simp [permMat, Matrix.one_apply, h]
      change ∑ t : Fin (N - 1), (W * (Px * (Tx * Px) ^ (j - 1))) a t * W t a ≤
        (prodW j * (W * permMat (σ_seq j))) a a
      rw [hσj, hp1, Matrix.mul_one, Matrix.mul_apply]
      apply Finset.sum_le_sum; intro t _
      have hle := (hprod_le (j - 1) (by omega) a t).2
      rw [hj_eq] at hle
      exact mul_le_mul_of_nonneg_right hle (hW_nn t a)
    have h3 := hmix a a
    simp only [mul_zero, add_zero, one_pow, one_mul, div_one] at h3
    exact (h1.trans h2).trans h3
  unfold equalEndWalkMass
  calc ∑ a : Fin (N - 1), indU hN1 P x a *
        dotProduct (fun s => indS hN1 P x s * W s a)
          ((Px * (Tx * Px) ^ (j - 1)).mulVec (fun s => indS hN1 P x s * W s a))
      ≤ ∑ a : Fin (N - 1), indU hN1 P x a * (1 / ((N - 1 : ℕ) : ℝ) + δ_W ^ (j + 1)) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hdiag_le a) (by unfold indU; split_ifs <;> norm_num)
    _ = ℓ * (1 / ((N - 1 : ℕ) : ℝ) + δ_W ^ (j + 1)) := (Finset.sum_mul _ _ _).symm

/-- **Proposition A.18(ii)(b) (`prop:app-simplicity`, deterministic root-averaged gap-2 return bound):**
    For EVERY packing `P ∈ Ω_i(N)`, the root-averaged count of gap-2 returns to `r = P_x y`:
    `∑_x ∑_{r ∈ S_x} |N_A(r) ∩ P_x(N_A(r) ∩ S_x)| ≤ ∑_{r : Fin N} d_r^2`!
    Proof: Every ordered pair `(a, b) ∈ N_A(r)^2` with `{x, a, b} ∈ P.1` determines `x` uniquely! -/
theorem prop_A18_gap2_root_avg_deterministic {N i : ℕ} (P : PackingLevel N i) :
    ∑ x : Fin N, ∑ r : Fin N,
      (if r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r then
        ((Finset.univ.filter (fun a : Fin N =>
          (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
          (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a))).card : ℝ)
      else 0) ≤
    ∑ r : Fin N, ((leaveGraph N P.1).degree r : ℝ) ^ 2 := by
  classical
  -- Swap `x` and `r`, and for fixed `r`, show `∑_x #{a | ...} ≤ (d_r)^2` by injecting `(x, a) ↦ (a, stsLinkMate P.1 x a) ∈ N_A(r) × N_A(r)`!
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro r _
  let nbrs := (leaveGraph N P.1).neighborFinset r
  have hdeg_sq : ((leaveGraph N P.1).degree r : ℝ) ^ 2 = ((nbrs ×ˢ nbrs).card : ℝ) := by
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree, Nat.cast_mul, sq]
  rw [hdeg_sq]
  -- Count `S_r := {(x, a) | r ≠ x ∧ ¬Adj x r ∧ Adj r a ∧ a ≠ x ∧ ¬Adj x a ∧ Adj r (stsLinkMate P.1 x a)}`!
  let Sr : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun p : Fin N × Fin N =>
      r ≠ p.1 ∧ ¬(leaveGraph N P.1).Adj p.1 r ∧
      (leaveGraph N P.1).Adj r p.2 ∧ p.2 ≠ p.1 ∧ ¬(leaveGraph N P.1).Adj p.1 p.2 ∧
      (leaveGraph N P.1).Adj r (stsLinkMate P.1 p.1 p.2))
  have hlhs : (∑ x : Fin N,
      if r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r then
        ((Finset.univ.filter (fun a : Fin N =>
          (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
          (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a))).card : ℝ)
      else 0) = (Sr.card : ℝ) := by
    norm_cast
    simp_rw [Finset.card_filter]
    have h1 : ∀ x : Fin N,
        (if r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r then
          ∑ a : Fin N, if (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
            (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a) then 1 else 0
        else 0) =
        ∑ a : Fin N, if r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r ∧
          (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
          (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a) then 1 else 0 := fun x => by
      by_cases hx : r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero; intro a _
        have hfalse : ¬(r ≠ x ∧ ¬(leaveGraph N P.1).Adj x r ∧
          (leaveGraph N P.1).Adj r a ∧ a ≠ x ∧ ¬(leaveGraph N P.1).Adj x a ∧
          (leaveGraph N P.1).Adj r (stsLinkMate P.1 x a)) := fun h => hx ⟨h.1, h.2.1⟩
        simp [hfalse]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type']
    exact (Finset.card_filter _ _).symm
  rw [hlhs]
  norm_cast
  -- Injection `φ : Sr → nbrs ×ˢ nbrs`, `(x, a) ↦ (a, stsLinkMate P.1 x a)`!
  refine Finset.card_le_card_of_injOn (fun p => (p.2, stsLinkMate P.1 p.1 p.2)) ?_ ?_
  · intro ⟨x, a⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, hra, _, _, hrm⟩
    exact Finset.mem_product.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hra,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hrm⟩
  · intro ⟨x₁, a₁⟩ h1 ⟨x₂, a₂⟩ h2 heq
    rcases Prod.mk.inj heq with ⟨ha_eq, hm_eq⟩
    subst ha_eq
    rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, _, ha1x, hna1, _⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, _, ha2x, hna2, _⟩
    -- Both `{x₁, a₁, m}` and `{x₂, a₁, m}` are blocks of `P.1`, with `a₁ ≠ m`!
    have hblk : ∀ (x : Fin N), a₁ ≠ x → ¬(leaveGraph N P.1).Adj x a₁ →
        stsLinkMate P.1 x a₁ ≠ x ∧ stsLinkMate P.1 x a₁ ≠ a₁ ∧
        ({x, a₁, stsLinkMate P.1 x a₁} : Finset (Fin N)) ∈ P.1 := by
      intro x hax hna
      have hex : ∃ w : Fin N, w ≠ x ∧ w ≠ a₁ ∧ ({x, a₁, w} : Finset (Fin N)) ∈ P.1 := by
        have hB : ∃ B ∈ P.1, x ∈ B ∧ a₁ ∈ B := by
          by_contra hnone; push Not at hnone
          exact hna ⟨hax.symm, fun B hB ⟨hxB, haB⟩ => hnone B hB hxB haB⟩
        obtain ⟨B, hBP, hxB, haB⟩ := hB
        obtain ⟨u, v, w, huv, huw, hvw, hBeq⟩ := Finset.card_eq_three.mp (P.2.1.1 B hBP)
        have hx' : x ∈ ({u, v, w} : Finset (Fin N)) := hBeq ▸ hxB
        have ha' : a₁ ∈ ({u, v, w} : Finset (Fin N)) := hBeq ▸ haB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ha'
        rcases hx' with rfl | rfl | rfl <;> rcases ha' with rfl | rfl | rfl
        · exact (hax rfl).elim
        · exact ⟨w, huw.symm, hvw.symm, hBeq ▸ hBP⟩
        · exact ⟨v, huv.symm, hvw, by convert hBeq ▸ hBP using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        · exact ⟨w, hvw.symm, huw.symm, by convert hBeq ▸ hBP using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        · exact (hax rfl).elim
        · exact ⟨u, huv, huw, by convert hBeq ▸ hBP using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        · exact ⟨v, hvw, huv.symm, by convert hBeq ▸ hBP using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        · exact ⟨u, huw, huv, by convert hBeq ▸ hBP using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        · exact (hax rfl).elim
      unfold stsLinkMate; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec
    have hb1 := hblk x₁ ha1x hna1
    have hb2 := hblk x₂ ha2x hna2
    have hBeq : ({x₁, a₁, stsLinkMate P.1 x₁ a₁} : Finset (Fin N)) =
        {x₂, a₁, stsLinkMate P.1 x₂ a₁} :=
      isPartialSTS_unique_block P.2.1 hb1.2.1.symm hb1.2.2 (by simp) (by simp)
        hb2.2.2 (by simp) (by rw [← hm_eq]; simp)
    have hx1_mem : x₁ ∈ ({x₂, a₁, stsLinkMate P.1 x₂ a₁} : Finset (Fin N)) := by
      rw [← hBeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_mem
    rcases hx1_mem with rfl | h1a | h1m
    · rfl
    · exact (ha1x h1a.symm).elim
    · exact (hb1.1 (hm_eq.trans h1m.symm)).elim

/-! ### Part 3: Exceptional-Output Negligibility (Lemma A.19(ii)) & Coarse Ratio Assembly (Prop A.20) -/

/-- Monotonicity: every simple forward/reverse augmenting path has nonnegative weight, and the
    simple sum is bounded by the unrestricted walk sum (`F^{fwd,simple}_x ≤ F^{fwd}_x`,
    `F^{rev,simple}_x ≤ F^{rev}_x`). -/
lemma simpleRevWeightSum_le_deterministic {N i j : ℕ} (hN : 2 ≤ N)
    (P' : PackingLevel N i) (x : Fin N) {h : ℝ} (hh : 0 < h) (f : Fin (N - 1) → ℝ)
    (hf_lo : ∀ a, 0 ≤ f a) (hf_hi : ∀ a, f a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P' x h).mulVec f) a = 1) :
    let hN1 : 1 ≤ N := by omega
    0 ≤ simpleRevWeightSum (j := j) hN1 P' x h f ∧
    simpleRevWeightSum (j := j) hN1 P' x h f ≤ 4 * (N : ℝ) / h := by
  classical
  intro hN1
  let W := scaledW hN1 P' x h f
  let Px := linkMatOff hN1 P' x
  let Tx := matT hN1 P' x h f
  let fS : Fin (N - 1) → ℝ := fun a => indS hN1 P' x a * f a
  have hW_nn : ∀ a b, 0 ≤ W a b := fun a b => by
    simp only [W, scaledW, Matrix.of_apply]
    exact mul_nonneg (mul_nonneg (hf_lo a) (ambientKernel_nonneg hN1 P' x (le_of_lt hh) a b)) (hf_lo b)
  have hrev_nn : ∀ v : Fin (2 * j + 2) → Fin (N - 1), 0 ≤ revPathWeight hN1 P' x h f v := fun v =>
    mul_nonneg (div_nonneg (mul_nonneg (hf_lo _) (hf_lo _)) (le_of_lt hh))
      (Finset.prod_nonneg fun r _ => hW_nn _ _)
  refine ⟨Finset.sum_nonneg fun v _ => hrev_nn v, ?_⟩
  -- Compare `simpleRevWeightSum` against `walkSumRev` (which is `≤ 4 N / h` by `lemma_A19_deterministic_bounds`!):
  have hdet := (lemma_A19_deterministic_bounds (j := j) hN P' x hh f hf_lo hf_hi hf_eq).2.2.2
  -- Expand `walkSumRev` as a sum over all `v : Fin (2 * j + 2) → Fin (N - 1)` of nonnegative walk weights
  -- and observe that on every `v` with `IsSimpleRevTuple`, the walk term equals `revPathWeight v`!
  -- Clean direct induction on `k` for `(Px * (Tx * Px)^k) a b`:
  have hwalk_ge : ∀ (k : ℕ) (a b : Fin (N - 1)),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * k + 2) → Fin (N - 1) =>
        IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * k + 1, by omega⟩ = b),
        (∏ r : Fin k, W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) ≤
      (Px * (Tx * Px) ^ k) a b := by
    intro k; induction k with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.mul_one, Finset.univ_eq_empty, Finset.prod_empty]
      -- At `k = 0`, `v : Fin 2 → Fin (N - 1)` is uniquely determined by `v 0 = a, v 1 = b`,
      -- and `IsSimpleRevTuple` forces `(linkMatching N P'.1 x).Adj (offRoot a) (offRoot b)` so `Px a b = 1`!
      by_cases hadj : (linkMatching N P'.1 x).Adj (offRoot hN1 x a) (offRoot hN1 x b)
      · have hPx1 : Px a b = 1 := by simp [Px, linkMatOff, linkMatEntry, hadj]
        rw [hPx1]
        have hcard1 : (Finset.univ.filter (fun v : Fin (2 * 0 + 2) → Fin (N - 1) =>
            IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨1, by omega⟩ = b)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro v₁ h1 v₂ h2
          rcases (Finset.mem_filter.mp h1).2 with ⟨_, h10, h11⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨_, h20, h21⟩
          funext t; fin_cases t
          · exact h10.trans h20.symm
          · exact h11.trans h21.symm
        calc ∑ _v ∈ Finset.univ.filter _, (1 : ℝ)
            = ((Finset.univ.filter _).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ 1 := by exact_mod_cast hcard1
      · have hemp : Finset.univ.filter (fun v : Fin (2 * 0 + 2) → Fin (N - 1) =>
            IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨1, by omega⟩ = b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨htup, h0, h1⟩
          have hlink := htup.2.2.1 ⟨0, by omega⟩
          have h0' : v ⟨2 * 0, by omega⟩ = a := h0
          have h1' : v ⟨2 * 0 + 1, by omega⟩ = b := h1
          rw [h0', h1'] at hlink; exact hadj hlink
        rw [hemp, Finset.sum_empty]
        exact linkMatEntry_nonneg P' x _ _
    | succ k ih =>
      intro a b
      have hfac : (Px * (Tx * Px) ^ (k + 1)) a b =
          ∑ c : Fin (N - 1), ∑ d : Fin (N - 1),
            (Px * (Tx * Px) ^ k) a c * (Tx c d * Px d b) := by
        rw [pow_succ, ← Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [hfac]
      -- Partition `v` by `(c, d) = (v (2k+1), v (2k+2))`:
      let S_all := Finset.univ.filter (fun v : Fin (2 * (k + 1) + 2) → Fin (N - 1) =>
        IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * (k + 1) + 1, by omega⟩ = b)
      have hpart : ∑ v ∈ S_all, (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) =
          ∑ c : Fin (N - 1), ∑ d : Fin (N - 1),
            ∑ v ∈ S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d),
              (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) := by
        have h1 : ∀ c : Fin (N - 1),
            ∑ d : Fin (N - 1), ∑ v ∈ S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d),
              (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) =
            ∑ v ∈ S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c),
              (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) := fun c => by
          rw [← Finset.sum_biUnion]
          · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨v ⟨2 * k + 2, by omega⟩, h1, h2, rfl⟩⟩
          · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        simp_rw [h1]
        rw [← Finset.sum_biUnion]
        · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun hv => ⟨v ⟨2 * k + 1, by omega⟩, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      apply Finset.sum_le_sum; intro c _; apply Finset.sum_le_sum; intro d _
      by_cases hstep_ok : (¬(leaveGraph N P'.1).Adj x (offRoot hN1 x c)) ∧
          (¬(leaveGraph N P'.1).Adj x (offRoot hN1 x d)) ∧
          (leaveGraph N P'.1).Adj (offRoot hN1 x c) (offRoot hN1 x d) ∧
          (linkMatching N P'.1 x).Adj (offRoot hN1 x d) (offRoot hN1 x b)
      · rcases hstep_ok with ⟨hcS, hdS, hcdA, hdbP⟩
        have hTx_eq : Tx c d = W c d := by
          have hnoP : ¬(linkMatching N P'.1 x).Adj (offRoot hN1 x c) (offRoot hN1 x d) := fun hP =>
            hcdA.2 _ hP.2.2.2 ⟨by simp, by simp⟩
          simp [Tx, matT, indS, linkMatOff, linkMatEntry, hcS, hdS, hnoP]; rfl
        have hPx_eq : Px d b = 1 := by simp [Px, linkMatOff, linkMatEntry, hdbP]
        rw [hTx_eq, hPx_eq, mul_one]
        -- Map `v ↦ v_pre` (restriction to `Fin (2k + 2)`), injective since `v (2k+2) = d, v (2k+3) = b` are fixed!
        let S_cd := S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d)
        let S_pre := Finset.univ.filter (fun w : Fin (2 * k + 2) → Fin (N - 1) =>
          IsSimpleRevTuple hN1 P' x w ∧ w ⟨0, by omega⟩ = a ∧ w ⟨2 * k + 1, by omega⟩ = c)
        let restrict : (Fin (2 * (k + 1) + 2) → Fin (N - 1)) → (Fin (2 * k + 2) → Fin (N - 1)) :=
          fun v t => v ⟨t.1, by omega⟩
        -- Cleanest 10-line `Finset.sum_image` bound:
        have himg_sub : S_cd.image restrict ⊆ S_pre := by
          intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          rcases Finset.mem_filter.mp hv with ⟨hvAll, hvc, _⟩
          rcases (Finset.mem_filter.mp hvAll).2 with ⟨htup, hva, _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, hva, hvc⟩
          · intro t₁ t₂ heq
            have hidx : (⟨t₁.1, by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨t₂.1, by omega⟩ := htup.1 heq
            exact Fin.ext (congrArg (Fin.val : Fin (2 * (k + 1) + 2) → ℕ) hidx)
          · intro t; exact htup.2.1 ⟨t.1, by omega⟩
          · intro r; exact htup.2.2.1 ⟨r.1, by omega⟩
          · intro r; exact htup.2.2.2 ⟨r.1, by omega⟩
        have hinj_res : Set.InjOn restrict (S_cd : Set _) := by
          intro v₁ h1 v₂ h2 heq
          rcases Finset.mem_filter.mp h1 with ⟨h1a, _, h1d⟩
          rcases Finset.mem_filter.mp h2 with ⟨h2a, _, h2d⟩
          have h1b := (Finset.mem_filter.mp h1a).2.2.2
          have h2b := (Finset.mem_filter.mp h2a).2.2.2
          funext t
          have ht_lt := t.isLt
          by_cases ht : t.1 < 2 * k + 2
          · exact congrFun heq ⟨t.1, ht⟩
          · by_cases ht2 : t.1 = 2 * k + 2
            · have : t = ⟨2 * k + 2, by omega⟩ := Fin.ext ht2
              rw [this]; exact h1d.trans h2d.symm
            · have : t = ⟨2 * (k + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [this]; exact h1b.trans h2b.symm
        have hprod_split : ∀ v ∈ S_cd,
            (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) =
            (∏ r : Fin k, W (restrict v ⟨2 * r.1 + 1, by omega⟩) (restrict v ⟨2 * r.1 + 2, by omega⟩)) * W c d := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨_, hvc, hvd⟩
          rw [Fin.prod_univ_castSucc]
          congr 1
          have h1 : (⟨2 * (Fin.last k).1 + 1, by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 1, by omega⟩ := rfl
          have h2 : (⟨2 * (Fin.last k).1 + 2, by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 2, by omega⟩ := rfl
          rw [h1, h2, hvc, hvd]
        calc ∑ v ∈ S_cd, (∏ r : Fin (k + 1), W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩))
            = ∑ v ∈ S_cd, (∏ r : Fin k, W (restrict v ⟨2 * r.1 + 1, by omega⟩) (restrict v ⟨2 * r.1 + 2, by omega⟩)) * W c d :=
              Finset.sum_congr rfl hprod_split
          _ = (∑ v ∈ S_cd, ∏ r : Fin k, W (restrict v ⟨2 * r.1 + 1, by omega⟩) (restrict v ⟨2 * r.1 + 2, by omega⟩)) * W c d :=
              (Finset.sum_mul _ _ _).symm
          _ = (∑ w ∈ S_cd.image restrict, ∏ r : Fin k, W (w ⟨2 * r.1 + 1, by omega⟩) (w ⟨2 * r.1 + 2, by omega⟩)) * W c d := by
              rw [Finset.sum_image hinj_res]
          _ ≤ (∑ w ∈ S_pre, ∏ r : Fin k, W (w ⟨2 * r.1 + 1, by omega⟩) (w ⟨2 * r.1 + 2, by omega⟩)) * W c d :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _)
                (hW_nn c d)
          _ ≤ (Px * (Tx * Px) ^ k) a c * W c d := mul_le_mul_of_nonneg_right (ih a c) (hW_nn c d)
      · -- `S_cd` is empty!
        have hemp : S_all.filter (fun v => v ⟨2 * k + 1, by omega⟩ = c ∧ v ⟨2 * k + 2, by omega⟩ = d) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvAll, hvc, hvd⟩
          rcases (Finset.mem_filter.mp hvAll).2 with ⟨htup, _, hvb⟩
          apply hstep_ok
          refine ⟨?_, ?_, ?_, ?_⟩
          · have := htup.2.1 ⟨2 * k + 1, by omega⟩; rwa [hvc] at this
          · have := htup.2.1 ⟨2 * k + 2, by omega⟩; rwa [hvd] at this
          · have := htup.2.2.2 ⟨k, by omega⟩; rwa [hvc, hvd] at this
          · have := htup.2.2.1 ⟨k + 1, by omega⟩
            have ha1 : (⟨2 * (k + 1), by omega⟩ : Fin (2 * (k + 1) + 2)) = ⟨2 * k + 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [ha1, hvd, hvb] at this; exact this
        rw [hemp, Finset.sum_empty]
        -- RHS `(Px * (Tx * Px)^k) a c * (Tx c d * Px d b) ≥ 0`:
        have hTx_nn : 0 ≤ Tx c d := by
          simp only [Tx, matT, Matrix.of_apply]
          have hS : 0 ≤ indS hN1 P' x c := by unfold indS; split_ifs <;> norm_num
          have hS' : 0 ≤ indS hN1 P' x d := by unfold indS; split_ifs <;> norm_num
          have hP : 0 ≤ 1 - linkMatOff hN1 P' x c d := by
            simp only [linkMatOff, linkMatEntry, Matrix.of_apply]; split_ifs <;> norm_num
          exact mul_nonneg (mul_nonneg (mul_nonneg hS hS') hP) (hW_nn c d)
        have hpre_nn : 0 ≤ (Px * (Tx * Px) ^ k) a c :=
          le_trans (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _) (ih a c)
        exact mul_nonneg hpre_nn (mul_nonneg hTx_nn (linkMatEntry_nonneg P' x _ _))
  -- Sum over endpoints `(a, b)` weighted by `f a * f b / h` to compare with `walkSumRev`!
  have hsum_le_walk : simpleRevWeightSum (j := j) hN1 P' x h f ≤ walkSumRev hN1 P' x h f j := by
    unfold simpleRevWeightSum walkSumRev
    have hR : h⁻¹ * dotProduct fS ((Px * (Tx * Px) ^ j).mulVec fS) =
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          (fS a * fS b / h) * (Px * (Tx * Px) ^ j) a b := by
      unfold dotProduct; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    rw [hR]
    -- Partition `Finset.univ.filter (IsSimpleRevTuple hN1 P' x)` by `(v 0, v (2j + 1))`!
    let S_all := Finset.univ.filter (IsSimpleRevTuple hN1 P' x (j := j))
    have hpart : ∑ v ∈ S_all, revPathWeight hN1 P' x h f v =
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
            IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b),
            revPathWeight hN1 P' x h f v := by
      have h1 : ∀ a : Fin (N - 1),
          ∑ b : Fin (N - 1), ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
            IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b),
            revPathWeight hN1 P' x h f v =
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
            IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a),
            revPathWeight hN1 P' x h f v := fun a => by
        rw [← Finset.sum_biUnion]
        · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨v ⟨2 * j + 1, by omega⟩, h1, h2, rfl⟩⟩
        · intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
      simp_rw [h1]
      rw [← Finset.sum_biUnion]
      · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hv => ⟨v ⟨0, by omega⟩, (Finset.mem_filter.mp hv).2, rfl⟩,
          fun ⟨_, hv, _⟩ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      · intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hpart]
    apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
    by_cases habS : ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x a) ∧ ¬(leaveGraph N P'.1).Adj x (offRoot hN1 x b)
    · have hfSa : fS a = f a := by simp [fS, indS, habS.1]
      have hfSb : fS b = f b := by simp [fS, indS, habS.2]
      rw [hfSa, hfSb]
      have hpull : ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
            IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b),
            revPathWeight hN1 P' x h f v =
          (f a * f b / h) * ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
            IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b),
            (∏ r : Fin j, W (v ⟨2 * r.1 + 1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨_, h0, h1⟩
        unfold revPathWeight; rw [h0, h1]
      rw [hpull]
      exact mul_le_mul_of_nonneg_left (hwalk_ge j a b) (div_nonneg (mul_nonneg (hf_lo a) (hf_lo b)) (le_of_lt hh))
    · have hemp : Finset.univ.filter (fun v : Fin (2 * j + 2) → Fin (N - 1) =>
          IsSimpleRevTuple hN1 P' x v ∧ v ⟨0, by omega⟩ = a ∧ v ⟨2 * j + 1, by omega⟩ = b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨htup, h0, h1⟩
        apply habS; refine ⟨?_, ?_⟩
        · have := htup.2.1 ⟨0, by omega⟩; rwa [h0] at this
        · have := htup.2.1 ⟨2 * j + 1, by omega⟩; rwa [h1] at this
      rw [hemp, Finset.sum_empty]
      have hM_nn : 0 ≤ (Px * (Tx * Px) ^ j) a b :=
        le_trans (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW_nn _ _) (hwalk_ge j a b)
      have hfS_nn : ∀ c, 0 ≤ fS c := fun c => mul_nonneg (by unfold indS; split_ifs <;> norm_num) (hf_lo c)
      exact mul_nonneg (div_nonneg (mul_nonneg (hfS_nn a) (hfS_nn b)) (le_of_lt hh)) hM_nn
  exact hsum_le_walk.trans hdet

/-- **Proposition A.20 (`prop:app-coarse-ratio`, Core Ratio & Nonemptiness Assembly):**
    Given ANY deterministic valid ambient-graph rule `(valid_rule, f_rule)` (such as the Sinkhorn
    fixed point from `prop_A13_ambient_sinkhorn`), once the root-averaged simple forward weight
    satisfies `|E_{Ω_i, x}[1_{valid} F^{fwd,simple}_x] - F^{fwd}_0| ≤ ε_fwd * F^{fwd}_0`
    (`ε_fwd < 1`) and on nonempty `Ω_{i+1}(N)` the root-averaged simple reverse weight satisfies
    `|E_{Ω_{i+1}, x}[1_{valid} F^{rev,simple}_x] - F^{rev}_0| ≤ ε_rev * F^{rev}_0` (`ε_rev ≤ 1/2`),
    we IMMEDIATELY obtain:
    1. `Nonempty (PackingLevel N (i + 1))` (nonemptiness propagation!);
    2. Exact consecutive level ratio:
       `|(a_{i+1} / a_i) / (F^{fwd}_0 / F^{rev}_0) - 1| ≤ 2 * (ε_fwd + ε_rev)`! -/
theorem prop_A20_ratio_and_nonempty_of_simple_means {N i j : ℕ} (hN : 2 ≤ N)
    [Nonempty (PackingLevel N i)] {h : ℝ} (hh : 0 < h)
    (valid_rule : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ → Prop) [DecidablePred valid_rule]
    (f_rule : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ → (Fin (N - 1) → ℝ))
    (_hf_nn : ∀ G, valid_rule G → ∀ a, 0 ≤ f_rule G a)
    {Ffwd0 Frev0 ε_fwd ε_rev : ℝ}
    (hF0_pos : 0 < Ffwd0) (hR0_pos : 0 < Frev0)
    (hεf_lt1 : ε_fwd < 1) (hεr_le : ε_rev ≤ 1 / 2)
    (hmean_fwd : |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N i =>
        if valid_rule (ambientGraphMat (by omega) P x) then
          simpleFwdWeightSum (j := j) (by omega) P x h (f_rule (ambientGraphMat (by omega) P x))
        else 0) - Ffwd0| ≤ ε_fwd * Ffwd0)
    (hmean_rev : ∀ [Nonempty (PackingLevel N (i + 1))],
      |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P' : PackingLevel N (i + 1) =>
        if valid_rule (ambientGraphMat (by omega) P' x) then
          simpleRevWeightSum (j := j) (by omega) P' x h (f_rule (ambientGraphMat (by omega) P' x))
        else 0) - Frev0| ≤ ε_rev * Frev0) :
    Nonempty (PackingLevel N (i + 1)) ∧
    |((Fintype.card (PackingLevel N (i + 1)) : ℝ) / (Fintype.card (PackingLevel N i) : ℝ)) /
        (Ffwd0 / Frev0) - 1| ≤ 2 * (ε_fwd + ε_rev) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hai_pos : (0 : ℝ) < (Fintype.card (PackingLevel N i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Exact global balance summed over all roots `x : Fin N`:
  have hbal : ∑ x : Fin N, ∑ P : PackingLevel N i,
      (if valid_rule (ambientGraphMat hN1 P x) then
        simpleFwdWeightSum (j := j) hN1 P x h (f_rule (ambientGraphMat hN1 P x)) else 0) =
      ∑ x : Fin N, ∑ P' : PackingLevel N (i + 1),
      (if valid_rule (ambientGraphMat hN1 P' x) then
        simpleRevWeightSum (j := j) hN1 P' x h (f_rule (ambientGraphMat hN1 P' x)) else 0) :=
    Finset.sum_congr rfl fun x _ => exact_simple_walk_balance hN1 x hh valid_rule f_rule
  -- Step 1: Nonemptiness of `PackingLevel N (i + 1)` from positivity of LHS!
  have hLHS_pos : 0 < ∑ x : Fin N, ∑ P : PackingLevel N i,
      (if valid_rule (ambientGraphMat hN1 P x) then
        simpleFwdWeightSum (j := j) hN1 P x h (f_rule (ambientGraphMat hN1 P x)) else 0) := by
    have hlow : 0 < (N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N i =>
        if valid_rule (ambientGraphMat hN1 P x) then
          simpleFwdWeightSum (j := j) hN1 P x h (f_rule (ambientGraphMat hN1 P x)) else 0) := by
      have h1 := (abs_le.mp hmean_fwd).1
      nlinarith
    unfold unifExp at hlow
    rw [← Finset.sum_div] at hlow
    have hmul := mul_pos hlow (mul_pos hN_pos hai_pos)
    have hrew : ((N : ℝ)⁻¹ * ((∑ x : Fin N, ∑ P : PackingLevel N i,
        if valid_rule (ambientGraphMat hN1 P x) then
          simpleFwdWeightSum (j := j) hN1 P x h (f_rule (ambientGraphMat hN1 P x)) else 0) /
        (Fintype.card (PackingLevel N i) : ℝ))) * ((N : ℝ) * (Fintype.card (PackingLevel N i) : ℝ)) =
        ∑ x : Fin N, ∑ P : PackingLevel N i,
        if valid_rule (ambientGraphMat hN1 P x) then
          simpleFwdWeightSum (j := j) hN1 P x h (f_rule (ambientGraphMat hN1 P x)) else 0 := by
      field_simp [ne_of_gt hN_pos, ne_of_gt hai_pos]
    rwa [hrew] at hmul
  have hne_succ : Nonempty (PackingLevel N (i + 1)) := by
    by_contra hemp
    have : IsEmpty (PackingLevel N (i + 1)) := not_nonempty_iff.mp hemp
    have h0 : ∑ x : Fin N, ∑ P' : PackingLevel N (i + 1),
        (if valid_rule (ambientGraphMat hN1 P' x) then
          simpleRevWeightSum (j := j) hN1 P' x h (f_rule (ambientGraphMat hN1 P' x)) else 0) = 0 := by
      simp
    rw [hbal, h0] at hLHS_pos
    exact lt_irrefl 0 hLHS_pos
  have : Nonempty (PackingLevel N (i + 1)) := hne_succ
  have hai1_pos : (0 : ℝ) < (Fintype.card (PackingLevel N (i + 1)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 2: Ratio bound!
  set Mf := (N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N i =>
      if valid_rule (ambientGraphMat hN1 P x) then
        simpleFwdWeightSum (j := j) hN1 P x h (f_rule (ambientGraphMat hN1 P x)) else 0)
  set Mr := (N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P' : PackingLevel N (i + 1) =>
      if valid_rule (ambientGraphMat hN1 P' x) then
        simpleRevWeightSum (j := j) hN1 P' x h (f_rule (ambientGraphMat hN1 P' x)) else 0)
  have hbal_M : (Fintype.card (PackingLevel N i) : ℝ) * Mf =
      (Fintype.card (PackingLevel N (i + 1)) : ℝ) * Mr := by
    dsimp only [Mf, Mr]; unfold unifExp
    rw [← Finset.sum_div, ← Finset.sum_div, hbal]
    field_simp [ne_of_gt hN_pos, ne_of_gt hai_pos, ne_of_gt hai1_pos]
  have hMr_bound := hmean_rev
  have hMr_ge : Frev0 / 2 ≤ Mr := by
    have := (abs_le.mp hMr_bound).1; nlinarith
  have hMr_pos : 0 < Mr := by linarith
  have hratio_eq : ((Fintype.card (PackingLevel N (i + 1)) : ℝ) / (Fintype.card (PackingLevel N i) : ℝ)) /
      (Ffwd0 / Frev0) - 1 =
      (Frev0 / Mr) * ((Mf - Ffwd0) / Ffwd0 - (Mr - Frev0) / Frev0) := by
    have hcard_rat : (Fintype.card (PackingLevel N (i + 1)) : ℝ) / (Fintype.card (PackingLevel N i) : ℝ) = Mf / Mr := by
      field_simp [ne_of_gt hai_pos, ne_of_gt hMr_pos]; linarith [hbal_M]
    rw [hcard_rat]
    field_simp [ne_of_gt hF0_pos, ne_of_gt hR0_pos, ne_of_gt hMr_pos]; ring
  refine ⟨hne_succ, ?_⟩
  rw [hratio_eq, abs_mul, abs_of_pos (div_pos hR0_pos hMr_pos)]
  have hfac1 : Frev0 / Mr ≤ 2 := by rw [div_le_iff₀ hMr_pos]; linarith
  have hfac2 : |(Mf - Ffwd0) / Ffwd0 - (Mr - Frev0) / Frev0| ≤ ε_fwd + ε_rev := by
    have h1 : |(Mf - Ffwd0) / Ffwd0| ≤ ε_fwd := by
      rw [abs_div, abs_of_pos hF0_pos, div_le_iff₀ hF0_pos]; exact hmean_fwd
    have h2 : |(Mr - Frev0) / Frev0| ≤ ε_rev := by
      rw [abs_div, abs_of_pos hR0_pos, div_le_iff₀ hR0_pos]; exact hMr_bound
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hε_nn : 0 ≤ ε_fwd + ε_rev := by
    have h1 : 0 ≤ ε_fwd := by nlinarith [abs_nonneg (Mf - Ffwd0), hmean_fwd]
    have h2 : 0 ≤ ε_rev := by nlinarith [abs_nonneg (Mr - Frev0), hMr_bound]
    linarith
  calc (Frev0 / Mr) * |(Mf - Ffwd0) / Ffwd0 - (Mr - Frev0) / Frev0|
      ≤ 2 * (ε_fwd + ε_rev) := mul_le_mul hfac1 hfac2 (abs_nonneg _) (by norm_num)

end StsE2E
