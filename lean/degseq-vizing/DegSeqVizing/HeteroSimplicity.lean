module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

/-!
# Heterogeneous Block Simplicity, Ten-Piece Identities (`R4`), and Affine `Lemma F` (`R3`) (`DegSeqVizing.HeteroSimplicity`)

Formalizes all three exact algebraic and calculus engines of Paper 12's heterogeneous
second-moment and first-moment framework (Sections 2.3, 3.2, and 7.2):

1. **`Lemma 1-H` (`lemma1H_hetero_block_reduction`):**
   For ANY irregular degree sequence `d : V → ℕ` and partition `V = P ⊔ O`, proves:
   - exact centering `∑_{v ∈ P ∪ O} d_v (d_v - d̂) = 0`;
   - exact heterogeneous block-reduction identity
     `Y = [2 B₁ - B₂ - (d̂ - 1) k' + ∑_{v ∈ P} d_v (d_v - d̂)] / M^O = 2 (λ - λ_O)`;
   - exact McKay–Wormald quadratic difference
     `(λ - λ_O)(1 + λ + λ_O) = (d̂ / 2) Y - Y² / 4`.

2. **`Lemma 10-H` Step 1 Exact Identities & Leading Overlap Constant `Γ₁`:**
   - `lemma10H_step1_identities`: for any 4-way disjoint partition `I ⊔ A ⊔ B ⊔ O`, proves exact
     `N_O = N₁ + N₂ - N_×` and `M^{U₁} - M^O = D_B + k₂ - E_{T₂→A} - E_{T₁→B} - E_{IO}`
     (so single-set terms cancel identically with ZERO heterogeneity error!), plus exact `A–O`
     right-side moment identity `∑_O c_A(c_A - 1) = ∑_{U₁} c¹(c¹ - 1) - P_B - 2 D₁ - D₃`.
   - `lemma10H_R4_leading_gamma1`: proves the exact leading heterogeneous overlap coefficient
     `Γ₁ = -(1/2) a θ̂ σ²` (exact cancellation of the `O(a d̄)` regular terms plus exact
     `(0 + 1 - 1/2 - 1) = -1/2` sum of the four `a θ̂ σ²` contributions in Section 7.2).

3. **`Lemma F` Affine Reference Profile (`lemmaF_affine_profile`):**
   - Given ANY finite probability distribution `P` on `t`-subsets `T ⊆ V` with marginals
     `p₀(v) = E[1_{v ∈ T}]`, mean `x̂ = E[D_T]`, covariance `cov(v) = Cov(1_{v ∈ T}, D_T)`,
     and variance `V̂ = Var(D_T) > 0`, proves `∑_v p₀(v) = t`, `∑_v d_v p₀(v) = x̂`,
     `∑_v cov(v) = 0`, and `∑_v d_v cov(v) = V̂`.
   - Defines `p_lin x v := p₀ v + ((x - x̂) / V̂) * cov v` and `Abar_lin φ x := ∑_v p_lin x v * φ v`,
     proving `∑_v p_lin x v = t`, `∑_v d_v p_lin x v = x`, constant first derivative
     `HasDerivAt (Abar_lin φ) ((1 / V̂) * ∑_v cov v * φ v) x`, and identically zero second
     derivative `deriv (deriv (Abar_lin φ)) x = 0` everywhere on `ℝ`.
-/

@[expose] public section

namespace DegSeqVizing

open Finset

/-! ### 1. `Lemma 1-H`: Exact Heterogeneous Block-Reduction Identity -/

section Lemma1H

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Exact degree-weighted centering identity: with `M = ∑ d_v`, `M₂ = ∑ d_v(d_v - 1)`,
and `d̂ = 1 + M₂ / M`, we have `∑_{v ∈ S} d_v (d_v - d̂) = 0`. -/
theorem sum_deg_sub_dhat_eq_zero (S : Finset V) (d : V → ℕ)
    (hM : 0 < ∑ v ∈ S, (d v : ℝ)) :
    let M : ℝ := ∑ v ∈ S, (d v : ℝ)
    let M2 : ℝ := ∑ v ∈ S, (d v : ℝ) * ((d v : ℝ) - 1)
    let dhat : ℝ := 1 + M2 / M
    ∑ v ∈ S, (d v : ℝ) * ((d v : ℝ) - dhat) = 0 := by
  intro M M2 dhat
  have hMne : M ≠ 0 := ne_of_gt hM
  have hsplit : ∑ v ∈ S, (d v : ℝ) * ((d v : ℝ) - dhat) =
      (∑ v ∈ S, (d v : ℝ) * ((d v : ℝ) - 1)) - (M2 / M) * (∑ v ∈ S, (d v : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [dhat]
    ring
  rw [hsplit]
  change M2 - (M2 / M) * M = 0
  rw [div_mul_cancel₀ _ hMne, sub_self]

/-- **Lemma 1-H (Exact Heterogeneous Block-Reduction Identity):**
For ANY irregular degree sequence `d : V → ℕ`, disjoint vertex partition `P ⊔ O`, and cut
half-edge counts `C w ≤ d w` (`w ∈ O`), proves simultaneously:
1. `∑_{v ∈ P ∪ O} d_v (d_v - d̂) = 0`;
2. `Y = 2 (λ - λ_O)` (equivalently `M₂^O / M^O = d̂ - 1 - Y`);
3. `(λ - λ_O)(1 + λ + λ_O) = (d̂ / 2) Y - Y² / 4`. -/
theorem lemma1H_hetero_block_reduction (P O : Finset V) (hdisj : Disjoint P O)
    (d C : V → ℕ) (hC : ∀ w ∈ O, C w ≤ d w)
    (hM : 0 < ∑ v ∈ P ∪ O, (d v : ℝ))
    (hMO : 0 < (∑ w ∈ O, (d w : ℝ)) - ∑ w ∈ O, (C w : ℝ)) :
    let M : ℝ := ∑ v ∈ P ∪ O, (d v : ℝ)
    let M2 : ℝ := ∑ v ∈ P ∪ O, (d v : ℝ) * ((d v : ℝ) - 1)
    let dhat : ℝ := 1 + M2 / M
    let k' : ℝ := ∑ w ∈ O, (C w : ℝ)
    let B1 : ℝ := ∑ w ∈ O, (C w : ℝ) * (d w : ℝ)
    let B2 : ℝ := ∑ w ∈ O, (C w : ℝ) * ((C w : ℝ) + 1)
    let MO : ℝ := (∑ w ∈ O, (d w : ℝ)) - k'
    let M2O : ℝ := ∑ w ∈ O, (((d w - C w : ℕ) : ℝ) * (((d w - C w : ℕ) : ℝ) - 1))
    let Y : ℝ := (2 * B1 - B2 - (dhat - 1) * k' + ∑ v ∈ P, (d v : ℝ) * ((d v : ℝ) - dhat)) / MO
    let lam : ℝ := M2 / (2 * M)
    let lamO : ℝ := M2O / (2 * MO)
    (∑ v ∈ P ∪ O, (d v : ℝ) * ((d v : ℝ) - dhat) = 0) ∧
    (Y = 2 * (lam - lamO)) ∧
    ((lam - lamO) * (1 + lam + lamO) = (dhat / 2) * Y - Y ^ 2 / 4) := by
  intro M M2 dhat k' B1 B2 MO M2O Y lam lamO
  have hMne : M ≠ 0 := ne_of_gt hM
  have hMOne : MO ≠ 0 := ne_of_gt hMO
  have hcent : ∑ v ∈ P ∪ O, (d v : ℝ) * ((d v : ℝ) - dhat) = 0 :=
    sum_deg_sub_dhat_eq_zero (P ∪ O) d hM
  have hP_eq_negO :
      ∑ v ∈ P, (d v : ℝ) * ((d v : ℝ) - dhat) = - ∑ w ∈ O, (d w : ℝ) * ((d w : ℝ) - dhat) := by
    have hsplit := Finset.sum_union hdisj (f := fun v => (d v : ℝ) * ((d v : ℝ) - dhat))
    linarith
  have hM2O_expand : M2O = (∑ w ∈ O, (d w : ℝ) * ((d w : ℝ) - 1)) - 2 * B1 + B2 := by
    change ∑ w ∈ O, (((d w - C w : ℕ) : ℝ) * (((d w - C w : ℕ) : ℝ) - 1)) =
      (∑ w ∈ O, (d w : ℝ) * ((d w : ℝ) - 1)) - 2 * (∑ w ∈ O, (C w : ℝ) * (d w : ℝ)) +
        ∑ w ∈ O, (C w : ℝ) * ((C w : ℝ) + 1)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Nat.cast_sub (hC w hw)]
    ring
  have hnum_eq :
      2 * B1 - B2 - (dhat - 1) * k' + ∑ v ∈ P, (d v : ℝ) * ((d v : ℝ) - dhat) =
        (dhat - 1) * MO - M2O := by
    rw [hP_eq_negO, hM2O_expand]
    have hO_alg :
        - (∑ w ∈ O, (d w : ℝ) * ((d w : ℝ) - dhat)) =
          (dhat - 1) * (∑ w ∈ O, (d w : ℝ)) - ∑ w ∈ O, (d w : ℝ) * ((d w : ℝ) - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [hO_alg]
    change 2 * B1 - B2 - (dhat - 1) * k' +
        ((dhat - 1) * (∑ w ∈ O, (d w : ℝ)) - ∑ w ∈ O, (d w : ℝ) * ((d w : ℝ) - 1)) =
      (dhat - 1) * ((∑ w ∈ O, (d w : ℝ)) - k') -
        ((∑ w ∈ O, (d w : ℝ) * ((d w : ℝ) - 1)) - 2 * B1 + B2)
    ring
  have hY_eq : Y = 2 * (lam - lamO) := by
    change (2 * B1 - B2 - (dhat - 1) * k' + ∑ v ∈ P, (d v : ℝ) * ((d v : ℝ) - dhat)) / MO =
      2 * (M2 / (2 * M) - M2O / (2 * MO))
    rw [hnum_eq]
    have hd1 : dhat - 1 = M2 / M := by dsimp only [dhat]; ring
    rw [hd1]
    field_simp [hMne, hMOne]
  have hquad : (lam - lamO) * (1 + lam + lamO) = (dhat / 2) * Y - Y ^ 2 / 4 := by
    have hlam_dhat : 1 + 2 * lam = dhat := by
      dsimp only [dhat, lam]
      field_simp [hMne]
    have hlamO_eq : lamO = lam - Y / 2 := by linarith
    rw [hlamO_eq]
    linear_combination (Y / 2) * hlam_dhat
  exact ⟨hcent, hY_eq, hquad⟩

end Lemma1H

/-! ### 2. `Lemma 10-H` Step 1 Exact Identities & Leading Overlap Constant `Γ₁` -/

section Lemma10H

variable {V : Type*} [DecidableEq V]

/-- `Lemma 1-H` numerator functional `N(P, Comp, c)` for removed set `P` and complement `Comp`. -/
def lemma1HNum (dhat : ℝ) (P Comp : Finset V) (d c : V → ℝ) : ℝ :=
  (∑ w ∈ Comp, (2 * c w * d w - (dhat - 1) * c w - c w * (c w + 1))) +
    ∑ v ∈ P, d v * (d v - dhat)

/-- **Lemma 10-H Step 1 Exact Finite-Sum Identities:**
For any pairwise-disjoint 4-way partition `I, A, B, O : Finset V` (with `T₁ = I ∪ A`,
`T₂ = I ∪ B`, `U₁ = B ∪ O`, `U₂ = A ∪ O`, `P = I ∪ A ∪ B`) and half-edge counts
`c_I, c_A, c_B` (so `c¹ = c_I + c_A` on `U₁`, `c² = c_I + c_B` on `U₂`, and
`C = c_I + c_A + c_B` on `O`):
1. `N_O = N₁ + N₂ - N_×` identically (zero heterogeneity error in single-set cancellation!);
2. `M^{U₁} - M^O = D_B + k₂ - E_{T₂→A} - E_{T₁→B} - E_{IO}` identically;
3. `∑_O c_A(c_A - 1) = ∑_{U₁} c¹(c¹ - 1) - ∑_B c¹(c¹ - 1) - 2 ∑_O c_A c_I - ∑_O c_I(c_I - 1)`. -/
theorem lemma10H_step1_identities (dhat : ℝ) (I A B O : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (_hIO : Disjoint I O)
    (hAB : Disjoint A B) (hAO : Disjoint A O) (hBO : Disjoint B O)
    (d cI cA cB : V → ℝ) :
    let c1 : V → ℝ := fun w => cI w + cA w
    let c2 : V → ℝ := fun w => cI w + cB w
    let C : V → ℝ := fun w => cI w + cA w + cB w
    let N1 : ℝ := lemma1HNum dhat (I ∪ A) (B ∪ O) d c1
    let N2 : ℝ := lemma1HNum dhat (I ∪ B) (A ∪ O) d c2
    let NO : ℝ := lemma1HNum dhat (I ∪ A ∪ B) O d C
    let Ncross : ℝ :=
      (∑ w ∈ O, (2 * cI w * d w - (dhat - 1) * cI w - cI w * (cI w + 1))) +
      (∑ w ∈ B, (2 * c1 w * d w - (dhat - 1) * c1 w - c1 w * (c1 w + 1))) +
      (∑ w ∈ A, (2 * c2 w * d w - (dhat - 1) * c2 w - c2 w * (c2 w + 1))) +
      2 * (∑ w ∈ O, cA w * cB w) +
      ∑ v ∈ I, d v * (d v - dhat)
    let MU1 : ℝ := (∑ w ∈ B ∪ O, d w) - ∑ w ∈ B ∪ O, c1 w
    let MO : ℝ := (∑ w ∈ O, d w) - ∑ w ∈ O, C w
    let DB : ℝ := ∑ w ∈ B, d w
    let k2 : ℝ := ∑ w ∈ A ∪ O, c2 w
    let ET2A : ℝ := ∑ w ∈ A, c2 w
    let ET1B : ℝ := ∑ w ∈ B, c1 w
    let EIO : ℝ := ∑ w ∈ O, cI w
    (NO = N1 + N2 - Ncross) ∧
    (MU1 - MO = DB + k2 - ET2A - ET1B - EIO) ∧
    (∑ w ∈ O, cA w * (cA w - 1) =
      (∑ w ∈ B ∪ O, c1 w * (c1 w - 1)) - (∑ w ∈ B, c1 w * (c1 w - 1)) -
      2 * (∑ w ∈ O, cA w * cI w) - ∑ w ∈ O, cI w * (cI w - 1)) := by
  intro c1 c2 C N1 N2 NO Ncross MU1 MO DB k2 ET2A ET1B EIO
  have hIAB : Disjoint (I ∪ A) B := Finset.disjoint_union_left.mpr ⟨hIB, hAB⟩
  -- 1. `NO = N1 + N2 - Ncross`
  have hNO : NO = N1 + N2 - Ncross := by
    dsimp only [NO, N1, N2, Ncross, lemma1HNum]
    rw [Finset.sum_union hBO, Finset.sum_union hAO,
        Finset.sum_union hIA, Finset.sum_union hIB,
        Finset.sum_union hIAB, Finset.sum_union hIA]
    have hO_pt :
        (∑ w ∈ O, (2 * C w * d w - (dhat - 1) * C w - C w * (C w + 1))) =
        (∑ w ∈ O, (2 * c1 w * d w - (dhat - 1) * c1 w - c1 w * (c1 w + 1))) +
        (∑ w ∈ O, (2 * c2 w * d w - (dhat - 1) * c2 w - c2 w * (c2 w + 1))) -
        (∑ w ∈ O, (2 * cI w * d w - (dhat - 1) * cI w - cI w * (cI w + 1))) -
        2 * (∑ w ∈ O, cA w * cB w) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [C, c1, c2]
      ring
    linarith
  -- 2. `MU1 - MO = DB + k2 - ET2A - ET1B - EIO`
  have hMO : MU1 - MO = DB + k2 - ET2A - ET1B - EIO := by
    dsimp only [MU1, MO, DB, k2, ET2A, ET1B, EIO]
    rw [Finset.sum_union hBO, Finset.sum_union hBO, Finset.sum_union hAO]
    have hO_sum : ∑ w ∈ O, C w = (∑ w ∈ O, c1 w) + (∑ w ∈ O, c2 w) - ∑ w ∈ O, cI w := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [C, c1, c2]
      ring
    linarith
  -- 3. `A-O` right moment identity
  have hAO_R : ∑ w ∈ O, cA w * (cA w - 1) =
      (∑ w ∈ B ∪ O, c1 w * (c1 w - 1)) - (∑ w ∈ B, c1 w * (c1 w - 1)) -
      2 * (∑ w ∈ O, cA w * cI w) - ∑ w ∈ O, cI w * (cI w - 1) := by
    rw [Finset.sum_union hBO]
    have hO_sq :
        ∑ w ∈ O, cA w * (cA w - 1) =
        (∑ w ∈ O, c1 w * (c1 w - 1)) - 2 * (∑ w ∈ O, cA w * cI w) - ∑ w ∈ O, cI w * (cI w - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [c1]
      ring
    linarith
  exact ⟨hNO, hMO, hAO_R⟩

/-- **`Lemma 10-H` Leading Heterogeneous Overlap Coefficient `Γ₁`:**
Combining (i) the saddle factor `g₄ = ρ_m / (1 + ω̄) = ρ` in `B–O` and (ii) the `O–O`
removed-degree term `-(d̂ / (2 M^O)) ∑_I d(d - d̂) / g`, the `O(a d̄)` regular terms cancel
identically and the exact leading heterogeneous overlap coefficient is
`Γ₁ = -(1/2) a θ̂ σ²` (from `(0 + 1 - 1/2 - 1) = -1/2`). -/
theorem lemma10H_R4_leading_gamma1 (dbar rho th s2 : ℝ) (hd : dbar ≠ 0) :
    let a : ℝ := rho * dbar
    let R2 : ℝ := dbar + th * s2
    let RI1 : ℝ := dbar + 2 * th * s2
    let RIO : ℝ := dbar + 2 * th * s2
    let RI2 : ℝ := dbar + 2 * th * s2
    let theta2 : ℝ := a
    let g4 : ℝ := rho
    let dhatI : ℝ := dbar
    let dhat : ℝ := dbar
    let k1_over_MO : ℝ := rho * (1 + th * s2 / dbar)
    let term_AO_IO : ℝ := (1 / 2 : ℝ) * a * (RI1 - RIO)
    let term_BO : ℝ := theta2 * ((1 / 2 : ℝ) * RI2 - R2) + R2 * g4 * dhatI
    let term_OO_main : ℝ := -(dhat / 2) * (2 * dhatI - dhat) * k1_over_MO
    let term_OO_removed : ℝ := -(a / 2) * (2 * th * s2)
    term_AO_IO + term_BO + term_OO_main + term_OO_removed = -(1 / 2 : ℝ) * a * th * s2 := by
  intro a R2 RI1 RIO RI2 theta2 g4 dhatI dhat k1_over_MO
    term_AO_IO term_BO term_OO_main term_OO_removed
  dsimp only [term_AO_IO, term_BO, term_OO_main, term_OO_removed,
    a, R2, RI1, RIO, RI2, theta2, g4, dhatI, dhat, k1_over_MO]
  field_simp [hd]
  ring

end Lemma10H

/-! ### 3. `Lemma F`: Affine Reference Profile `p_lin` with Identically Zero Second Derivative -/

section LemmaF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Affine reference profile of Lemma F (Section 3.2):
`p_lin(x)_v = p₀(v) + ((x - x̂) / V̂) · cov(v)`. -/
noncomputable def pLin (p0 cov : V → ℝ) (xhat Vhat x : ℝ) (v : V) : ℝ :=
  p0 v + ((x - xhat) / Vhat) * cov v

/-- Linearized reference block sum `Ā^{lin}(φ; x) = ∑_v p_lin(x)_v · φ(v)`. -/
noncomputable def AbarLin (p0 cov : V → ℝ) (xhat Vhat : ℝ) (phi : V → ℝ) (x : ℝ) : ℝ :=
  ∑ v : V, pLin p0 cov xhat Vhat x v * phi v

/-- Exact moment identities for the covariance vector `cov(v) = Cov_P(1_{v ∈ T}, D_T)` of ANY
probability distribution `P` supported on `t`-subsets `T ⊆ V`. -/
theorem cb_covariance_moment_identities (t : ℕ) (d : V → ℝ) (P : Finset V → ℝ)
    (hP_sum : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, P T = 1) :
    let Ω := (Finset.univ : Finset V).powersetCard t
    let DT : Finset V → ℝ := fun T => ∑ u ∈ T, d u
    let p0 : V → ℝ := fun v => ∑ T ∈ Ω, if v ∈ T then P T else 0
    let xhat : ℝ := ∑ T ∈ Ω, P T * DT T
    let cov : V → ℝ := fun v => ∑ T ∈ Ω, P T * ((if v ∈ T then (1 : ℝ) else 0) - p0 v) * (DT T - xhat)
    let Vhat : ℝ := ∑ T ∈ Ω, P T * (DT T - xhat) ^ 2
    (∑ v : V, p0 v = (t : ℝ)) ∧
    (∑ v : V, d v * p0 v = xhat) ∧
    (∑ v : V, cov v = 0) ∧
    (∑ v : V, d v * cov v = Vhat) := by
  intro Ω DT p0 xhat cov Vhat
  have hp0_sum : ∑ v : V, p0 v = (t : ℝ) := by
    dsimp only [p0]
    rw [Finset.sum_comm]
    calc ∑ T ∈ Ω, ∑ v : V, (if v ∈ T then P T else 0)
        = ∑ T ∈ Ω, (T.card : ℝ) * P T := by
          apply Finset.sum_congr rfl; intro T _
          rw [← Finset.sum_filter]
          have hf : (Finset.univ.filter (fun v : V => v ∈ T)) = T := by ext v; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ T ∈ Ω, (t : ℝ) * P T := by
          apply Finset.sum_congr rfl; intro T hT
          rw [(Finset.mem_powersetCard.mp hT).2]
      _ = (t : ℝ) := by rw [← Finset.mul_sum, hP_sum, mul_one]
  have hdp0_sum : ∑ v : V, d v * p0 v = xhat := by
    dsimp only [p0, xhat, DT]
    calc ∑ v : V, d v * ∑ T ∈ Ω, (if v ∈ T then P T else 0)
        = ∑ v : V, ∑ T ∈ Ω, d v * (if v ∈ T then P T else 0) := by
          apply Finset.sum_congr rfl; intro v _; rw [Finset.mul_sum]
      _ = ∑ T ∈ Ω, ∑ v : V, d v * (if v ∈ T then P T else 0) := Finset.sum_comm
      _ = ∑ T ∈ Ω, P T * ∑ u ∈ T, d u := by
          apply Finset.sum_congr rfl; intro T _
          have hf : (Finset.univ.filter (fun v : V => v ∈ T)) = T := by ext v; simp
          have h1 : ∀ v : V, d v * (if v ∈ T then P T else 0) = if v ∈ T then d v * P T else 0 := by
            intro v; split_ifs <;> ring
          simp_rw [h1]
          rw [← Finset.sum_filter, hf, ← Finset.sum_mul, mul_comm]
  have hcov_sum : ∑ v : V, cov v = 0 := by
    dsimp only [cov]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro T hT
    have hinner :
        ∑ v : V, P T * ((if v ∈ T then (1 : ℝ) else 0) - p0 v) * (DT T - xhat) =
        P T * ((∑ v : V, if v ∈ T then (1 : ℝ) else 0) - ∑ v : V, p0 v) * (DT T - xhat) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [hinner, hp0_sum]
    have hcard : (∑ v : V, if v ∈ T then (1 : ℝ) else 0) = (t : ℝ) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun v : V => v ∈ T)) = T := by ext v; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, (Finset.mem_powersetCard.mp hT).2]
    rw [hcard, sub_self, mul_zero, zero_mul]
  have hdcov_sum : ∑ v : V, d v * cov v = Vhat := by
    dsimp only [cov, Vhat]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    have hinner :
        ∑ v : V, d v * (P T * ((if v ∈ T then (1 : ℝ) else 0) - p0 v) * (DT T - xhat)) =
        P T * ((∑ v : V, d v * (if v ∈ T then (1 : ℝ) else 0)) - ∑ v : V, d v * p0 v) * (DT T - xhat) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro v _; ring
    rw [hinner, hdp0_sum]
    have hdt : (∑ v : V, d v * (if v ∈ T then (1 : ℝ) else 0)) = DT T := by
      dsimp only [DT]
      have h1 : ∀ v : V, d v * (if v ∈ T then (1 : ℝ) else 0) = if v ∈ T then d v else 0 := by
        intro v; split_ifs <;> ring
      simp_rw [h1, ← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun v : V => v ∈ T)) = T := by ext v; simp
      rw [hf]
    rw [hdt]; ring
  exact ⟨hp0_sum, hdp0_sum, hcov_sum, hdcov_sum⟩

omit [DecidableEq V] in
/-- **Lemma F (`R3`, Affine Reference Profile Exact Identities & Zero Second Derivative):**
For ANY `p₀, cov, d, φ : V → ℝ` and `t, x̂, V̂` (`V̂ ≠ 0`) with `∑ p₀ = t`, `∑ d p₀ = x̂`,
`∑ cov = 0`, and `∑ d cov = V̂`:
1. `∑_v p_lin(x)_v = t` identically for every `x ∈ ℝ`;
2. `∑_v d_v p_lin(x)_v = x` identically for every `x ∈ ℝ`;
3. `HasDerivAt (AbarLin p₀ cov x̂ V̂ φ) ((1 / V̂) * ∑_v cov_v φ_v) x` for every `x ∈ ℝ`;
4. `deriv (deriv (AbarLin p₀ cov x̂ V̂ φ)) x = 0` identically for every `x ∈ ℝ`. -/
theorem lemmaF_affine_profile (d p0 cov phi : V → ℝ) (t xhat Vhat : ℝ)
    (hV : Vhat ≠ 0)
    (hp0 : ∑ v : V, p0 v = t)
    (hdp0 : ∑ v : V, d v * p0 v = xhat)
    (hcov0 : ∑ v : V, cov v = 0)
    (hdcov : ∑ v : V, d v * cov v = Vhat) :
    (∀ x : ℝ, ∑ v : V, pLin p0 cov xhat Vhat x v = t) ∧
    (∀ x : ℝ, ∑ v : V, d v * pLin p0 cov xhat Vhat x v = x) ∧
    (∀ x : ℝ, HasDerivAt (AbarLin p0 cov xhat Vhat phi)
      ((1 / Vhat) * ∑ v : V, cov v * phi v) x) ∧
    (∀ x : ℝ, deriv (deriv (AbarLin p0 cov xhat Vhat phi)) x = 0) := by
  have h1 : ∀ x : ℝ, ∑ v : V, pLin p0 cov xhat Vhat x v = t := by
    intro x
    unfold pLin
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp0, hcov0, mul_zero, add_zero]
  have h2 : ∀ x : ℝ, ∑ v : V, d v * pLin p0 cov xhat Vhat x v = x := by
    intro x
    unfold pLin
    have hsplit : ∑ v : V, d v * (p0 v + (x - xhat) / Vhat * cov v) =
        (∑ v : V, d v * p0 v) + ((x - xhat) / Vhat) * (∑ v : V, d v * cov v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _; ring
    rw [hsplit, hdp0, hdcov, div_mul_cancel₀ _ hV]
    ring
  have hAbar_affine : ∀ x : ℝ, AbarLin p0 cov xhat Vhat phi x =
      (∑ v : V, p0 v * phi v) + ((x - xhat) / Vhat) * (∑ v : V, cov v * phi v) := by
    intro x
    unfold AbarLin pLin
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  have h3 : ∀ x : ℝ, HasDerivAt (AbarLin p0 cov xhat Vhat phi)
      ((1 / Vhat) * ∑ v : V, cov v * phi v) x := by
    intro x
    have hfun : AbarLin p0 cov xhat Vhat phi = fun y =>
        (∑ v : V, p0 v * phi v) + ((y - xhat) / Vhat) * (∑ v : V, cov v * phi v) :=
      funext hAbar_affine
    rw [hfun]
    have hd_sub : HasDerivAt (fun y : ℝ => y - xhat) 1 x := by
      simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_const x xhat)
    have hd_div : HasDerivAt (fun y : ℝ => (y - xhat) / Vhat) (1 / Vhat) x :=
      hd_sub.div_const Vhat
    have hd_mul : HasDerivAt (fun y : ℝ => ((y - xhat) / Vhat) * ∑ v : V, cov v * phi v)
        ((1 / Vhat) * ∑ v : V, cov v * phi v) x :=
      hd_div.mul_const _
    have hadd := (hasDerivAt_const x (∑ v : V, p0 v * phi v)).fun_add hd_mul
    convert hadd using 1
    ring
  have h4 : ∀ x : ℝ, deriv (deriv (AbarLin p0 cov xhat Vhat phi)) x = 0 := by
    intro x
    have hderiv_const : deriv (AbarLin p0 cov xhat Vhat phi) =
        fun _ : ℝ => (1 / Vhat) * ∑ v : V, cov v * phi v :=
      funext (fun y => (h3 y).deriv)
    rw [hderiv_const, deriv_const]
  exact ⟨h1, h2, h3, h4⟩

end LemmaF

end DegSeqVizing
