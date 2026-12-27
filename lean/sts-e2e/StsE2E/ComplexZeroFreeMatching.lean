module

public import StsE2E.Defs
public import StsE2E.AlternatingCycleAndGurvits
public import StsE2E.GaussianTakagiAndCluster
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Complex-Tilt, Nonzero-Shift Zero-Free Matching Polynomial (`StsE2E.ComplexZeroFreeMatching`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves **Theorem 3.2 (`thm:complex-zerofree`)** of Paper 18 (`v2`) unconditionally from first
principles:
- **Step 1:** Wick's pairing theorem and exact Gaussian shift representation `eq:RB-gaussian-shift`
  via Lemma 3.1 (`lemma_3_1_gaussian_completion`).
- **Step 2:** Operator-norm, row-sum, shift `‖μ‖_∞`, and scalar prefactor bounds on `|z| ≤ r^{2η}`.
- **Step 3:** Multiplicative Brydges–Battle–Federbush (BBF) forest interpolation with fixed shifts,
  derivative bounds `eq:ga-deriv-bound`, `2v`-dimensional real Gaussian realization, recursive
  rooted-tree convergence `O(d^{3/2}) = o(1)`, and telescoping single-vertex deletions giving
  `R_B(z) ≠ 0` and `sup_{|z| ≤ r^{2η}} |log R_B(z)| = o(k)`.
- **Step 4:** Inverse-Gamma representation `W_B(t) = E_X[R_B(t/X)]`, Gamma tail estimate, complex
  saddle-point / Laplace's method zero-free disc `|t| ≤ r^η`, joint holomorphy, and Cauchy Taylor
  truncation `eq:WB-truncation`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

namespace StsE2E

/-! ### Part 0: Core Definitions for Matching Polynomials and Complex Class (3.2) -/

/-- The vertex set of an unordered pair `e : Sym2 (Fin k)`. -/
def edgeVerts {k : ℕ} (e : Sym2 (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun v => v ∈ e)

lemma mem_edgeVerts {k : ℕ} {e : Sym2 (Fin k)} {v : Fin k} :
    v ∈ edgeVerts e ↔ v ∈ e := by
  simp [edgeVerts]

lemma card_edgeVerts_of_not_isDiag {k : ℕ} {e : Sym2 (Fin k)} (h : ¬ e.IsDiag) :
    (edgeVerts e).card = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h
    have hset : edgeVerts s(a, b) = {a, b} := by
      ext v; simp [edgeVerts, Sym2.mem_iff]
    rw [hset, Finset.card_pair hab]

/-- A finite set `S` of unordered pairs in `Fin k` is a **matching** if every pair is non-diagonal
    and distinct pairs are vertex-disjoint. -/
def IsMatching {k : ℕ} (S : Finset (Sym2 (Fin k))) : Prop :=
  (∀ e ∈ S, ¬ e.IsDiag) ∧
  (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (edgeVerts e₁) (edgeVerts e₂))

instance decidableIsMatching {k : ℕ} (S : Finset (Sym2 (Fin k))) : Decidable (IsMatching S) :=
  inferInstanceAs (Decidable ((∀ e ∈ S, ¬ e.IsDiag) ∧
    (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (edgeVerts e₁) (edgeVerts e₂))))

/-- Covered vertex set of a matching `S`. -/
def matchingVerts {k : ℕ} (S : Finset (Sym2 (Fin k))) : Finset (Fin k) :=
  S.biUnion edgeVerts

/-- `S` is a perfect matching of a vertex subset `U ⊆ Fin k`. -/
def IsPerfectMatchingOn {k : ℕ} (U : Finset (Fin k)) (S : Finset (Sym2 (Fin k))) : Prop :=
  IsMatching S ∧ matchingVerts S = U

instance decidableIsPerfectMatchingOn {k : ℕ} (U : Finset (Fin k)) (S : Finset (Sym2 (Fin k))) :
    Decidable (IsPerfectMatchingOn U S) :=
  inferInstanceAs (Decidable (IsMatching S ∧ matchingVerts S = U))

lemma card_matchingVerts {k : ℕ} {S : Finset (Sym2 (Fin k))} (hS : IsMatching S) :
    (matchingVerts S).card = 2 * S.card := by
  unfold matchingVerts
  rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hS.2 e₁ he₁ e₂ he₂ hne)]
  calc
    ∑ e ∈ S, (edgeVerts e).card = ∑ _e ∈ S, 2 :=
      Finset.sum_congr rfl fun e he => card_edgeVerts_of_not_isDiag (hS.1 e he)
    _ = 2 * S.card := by simp [mul_comm]

/-- Symmetrized matrix entry on an unordered pair `e : Sym2 (Fin k)`.
    When `Bᵀ = B`, `symMatEntry B s(a, b) = B a b`. -/
noncomputable def symMatEntry {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (e : Sym2 (Fin k)) : ℂ :=
  Sym2.lift ⟨fun a b => (B a b + B b a) / 2, fun a b => by ring⟩ e

lemma symMatEntry_mk_of_symm {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ} (hB : Bᵀ = B) (a b : Fin k) :
    symMatEntry B s(a, b) = B a b := by
  have hba : B b a = B a b := by
    have := congr_fun (congr_fun hB a) b
    simpa [Matrix.transpose_apply] using this
  simp [symMatEntry, hba]

lemma symMatEntry_smul {k : ℕ} (z : ℂ) (B : Matrix (Fin k) (Fin k) ℂ) (e : Sym2 (Fin k)) :
    symMatEntry (z • B) e = z * symMatEntry B e := by
  induction e using Sym2.ind with
  | _ a b => simp [symMatEntry]; ring

/-- The **all-matchings polynomial** `R_B(z) = ∑_{S matching in K_k} ∏_{e ∈ S} z B_e`. -/
noncomputable def matchingPoly {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (z : ℂ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter IsMatching,
    ∏ e ∈ S, (z * symMatEntry B e)

/-- The edge set of a perfect matching `M` of `K_k`. -/
def pmEdges {k : ℕ} (M : PerfectMatching (⊤ : SimpleGraph (Fin k))) : Finset (Sym2 (Fin k)) :=
  Finset.univ.image (fun x : Fin k => s(x, M.mate x))

lemma pmEdges_isPerfectMatchingOn {k : ℕ} (M : PerfectMatching (⊤ : SimpleGraph (Fin k))) :
    IsPerfectMatchingOn Finset.univ (pmEdges M) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    simp [Sym2.mk_isDiag_iff, (M.ne_self x).symm]
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp he₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_edgeVerts, Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
    · subst h1; exact hne (by rw [h2])
    · have hx : x₁ = M.mate x₂ := h1.symm.trans h2
      exact hne (by rw [hx, M.involutive, Sym2.eq_swap])
    · have hx : M.mate x₁ = x₂ := h1.symm.trans h2
      have hm : x₁ = M.mate x₂ := by rw [← hx, M.involutive]
      exact hne (by rw [hx, hm, Sym2.eq_swap])
    · have hx : x₁ = x₂ := M.injective (h1.symm.trans h2)
      exact hne (by subst hx; rfl)
  · ext v
    simp only [matchingVerts, Finset.mem_biUnion, mem_edgeVerts, Finset.mem_univ, iff_true]
    exact ⟨s(v, M.mate v), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- The **normalized perfect-matching polynomial**
    `W_B(t) = E_{M uniform PM of K_k} [∏_{e ∈ M} (1 + t k B_e)]`. -/
noncomputable def normPmPoly {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (t : ℂ) : ℂ :=
  ((graphPmCount (⊤ : SimpleGraph (Fin k)) : ℂ)⁻¹) *
    ∑ M : PerfectMatching (⊤ : SimpleGraph (Fin k)),
      ∏ e ∈ pmEdges M, (1 + t * (k : ℂ) * symMatEntry B e)

/-- The shifted interaction function `g(w) := (1 + w) exp(-w + w^2 / 2) - 1`. -/
noncomputable def gFunc (w : ℂ) : ℂ :=
  (1 + w) * Complex.exp (-w + w ^ 2 / 2) - 1

/-- Hypothesis class `eq:complex-B-hyp` of Theorem 3.2 (`thm:complex-zerofree`). -/
structure IsComplexZeroFreeMat {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (r H C0 : ℝ) : Prop where
  symm : Bᵀ = B
  diag_zero : ∀ a : Fin k, B a a = 0
  opNorm_le : cMatOpNorm B ≤ 3 * r ^ (-(1 / 3 : ℝ))
  rowSum_le : ∀ a : Fin k, ∑ b : Fin k, ‖B a b‖ ≤ 3
  entry_le : ∀ a b : Fin k, ‖B a b‖ ≤ C0 / r
  rowSum_inf_le : ∀ a : Fin k, ‖∑ b : Fin k, B a b‖ ≤ C0 / r
  rowSum_l1_le : ∑ a : Fin k, ‖∑ b : Fin k, B a b‖ ≤ C0 * (H + 1)

/-! ### Part 1: Step 1 — Wick's Pairing Theorem and Exact Gaussian Shift Representation -/

/-- Moment generating function of a complex linear Gaussian `C_fac Z` (with `C_fac * C_facᵀ = Ω`):
    `E[exp(aᵀ (C_fac Z))] = exp(½ aᵀ Ω a)` for EVERY `a : Fin k → ℂ` and ANY matrix `C_fac`. -/
lemma gaussExp_exp_linear {k : ℕ} (Ω C_fac : Matrix (Fin k) (Fin k) ℂ)
    (hC_fac : C_fac * C_facᵀ = Ω) (a : Fin k → ℂ) :
    gaussExp k (fun Z => Complex.exp (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i))) =
      Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, a i * Ω i j * a j) := by
  let v : Fin k → ℂ := fun j => ∑ i : Fin k, a i * C_fac i j
  have hlin : ∀ Z : Fin k → ℝ,
      ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i) = ∑ j : Fin k, v j * (Z j : ℂ) := by
    intro Z
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, v, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hprod : ∀ Z : Fin k → ℝ,
      Complex.exp (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) *
        (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ) =
      ∏ j : Fin k, Complex.exp (v j * (Z j : ℂ) - (1 : ℂ) * (Z j : ℂ) ^ 2 / 2) := by
    intro Z
    rw [hlin, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold gaussExp
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (j : Fin k) (x : ℝ) => Complex.exp (v j * (x : ℂ) - (1 : ℂ) * (x : ℂ) ^ 2 / 2))]
  have hpi_prod : (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) =
      ∏ _j : Fin k, (((2 * Real.pi : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hpi_prod, ← Finset.prod_mul_distrib]
  have hcoord : ∀ j : Fin k,
      (((2 * Real.pi : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (∫ x : ℝ, Complex.exp (v j * (x : ℂ) - (1 : ℂ) * (x : ℂ) ^ 2 / 2)) =
      Complex.exp (v j ^ 2 / 2) := by
    intro j
    have h := gaussExp_one_quad (a := (1 : ℝ)) zero_lt_one (v j)
    simpa [Real.one_rpow] using h
  simp_rw [hcoord, ← Complex.exp_sum]
  congr 1
  have hquad : ∑ j : Fin k, v j ^ 2 / 2 =
      (1 / 2 : ℂ) * ∑ i₁ : Fin k, ∑ i₂ : Fin k, a i₁ * Ω i₁ i₂ * a i₂ := by
    have hsum : ∑ j : Fin k, v j ^ 2 = ∑ i₁ : Fin k, ∑ i₂ : Fin k, a i₁ * Ω i₁ i₂ * a i₂ := by
      have h1 : ∀ j : Fin k, v j ^ 2 = ∑ i₁ : Fin k, ∑ i₂ : Fin k, a i₁ * (C_fac i₁ j * C_fac i₂ j) * a i₂ := by
        intro j; dsimp [v]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      have hΩij : Ω i₁ i₂ = ∑ j : Fin k, C_fac i₁ j * C_fac i₂ j := by
        rw [← hC_fac, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => by simp [Matrix.transpose_apply]
      rw [hΩij, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_div, hsum]; ring
  exact hquad

/-- Linear-power Wick identity: for any `m : ℕ` and `a : Fin k → ℂ`,
    - if `m = 2 r` is even, `E[(aᵀ C_fac Z)^{2r}] = (2r)! / (2^r r!) * (aᵀ Ω a)^r`;
    - if `m = 2 r + 1` is odd, `E[(aᵀ C_fac Z)^{2r+1}] = 0`. -/
lemma wick_power_linear {k : ℕ} (Ω C_fac : Matrix (Fin k) (Fin k) ℂ)
    (hC_fac : C_fac * C_facᵀ = Ω) (a : Fin k → ℂ) (m : ℕ) :
    gaussExp k (fun Z => (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ m) =
      if m % 2 = 0 then
        ((m.factorial : ℂ) / ((2 : ℂ) ^ (m / 2) * ((m / 2).factorial : ℂ))) *
          (∑ i : Fin k, ∑ j : Fin k, a i * Ω i j * a j) ^ (m / 2)
      else 0 := by
  let Q : ℂ := (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, a i * Ω i j * a j
  let aL : ℕ → ℂ := fun n => ((n.factorial : ℂ)⁻¹) *
    gaussExp k (fun Z => (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n)
  let aR : ℕ → ℂ := fun n => if n % 2 = 0 then (((n / 2).factorial : ℂ)⁻¹) * Q ^ (n / 2) else 0
  let L_a : ℝ := cVecNorm a * cMatOpNorm C_fac + 1
  have hL_a_pos : 0 < L_a := by dsimp [L_a]; nlinarith [cVecNorm_nonneg a, cMatOpNorm_nonneg C_fac]
  have hlin_bd : ∀ Z : Fin k → ℝ,
      ‖∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ≤
        L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2) := by
    intro Z
    have hcs : ‖∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ≤
        cVecNorm a * cVecNorm (C_fac.mulVec (fun j => (Z j : ℂ))) := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [norm_mul, cVecNorm, cVecNormSq] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a i‖) (fun i => ‖C_fac.mulVec (fun j => (Z j : ℂ)) i‖)
    have hzn : cVecNorm (fun j : Fin k => (Z j : ℂ)) = Real.sqrt (∑ j : Fin k, (Z j) ^ 2) := by
      unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun j _ => by simp
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le C_fac _) (cVecNorm_nonneg a))
    rw [hzn] at h1
    dsimp [L_a]; nlinarith [Real.sqrt_nonneg (∑ j : Fin k, (Z j) ^ 2)]
  let g_dom : (Fin k → ℝ) → ℝ := fun Z =>
    Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2))
  have hg_int : Integrable g_dom volume := integrable_exp_neg_quad_add_lin (by norm_num)
  let C_ser : ℝ := max (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ Z, g_dom Z) (Real.exp ‖Q‖) + 1
  have hC_nn : 0 ≤ C_ser := by
    dsimp [C_ser]; linarith [le_max_right (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) * ∫ Z, g_dom Z) (Real.exp ‖Q‖),
      Real.exp_pos ‖Q‖]
  have haL_bd : ∀ n : ℕ, ‖aL n‖ ≤ C_ser * (1 : ℝ) ^ n := by
    intro n; rw [one_pow, mul_one]
    dsimp [aL, gaussExp]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have hpt : ∀ Z : Fin k → ℝ,
        ((n.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ g_dom Z := by
      intro Z
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 : ((n.factorial : ℝ)⁻¹) * ‖∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ^ n ≤
          Real.exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) := by
        have ha1 := Real.pow_div_factorial_le_exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2))
          (mul_nonneg hL_a_pos.le (Real.sqrt_nonneg _)) n
        have ha2 := pow_le_pow_left₀ (norm_nonneg _) (hlin_bd Z) n
        calc ((n.factorial : ℝ)⁻¹) * ‖_‖ ^ n
            ≤ ((n.factorial : ℝ)⁻¹) * (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) ^ n :=
              mul_le_mul_of_nonneg_left ha2 (by positivity)
          _ = (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) ^ n / (n.factorial : ℝ) := by rw [div_eq_mul_inv]; ring
          _ ≤ _ := ha1
      calc _ = (((n.factorial : ℝ)⁻¹) * ‖∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ^ n) *
              Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := by ring
        _ ≤ Real.exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
              Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = g_dom Z := by dsimp [g_dom]; rw [← Real.exp_add]; congr 1; ring
    have hcont : Continuous (fun Z : Fin k → ℝ =>
        (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hint_n : Integrable (fun Z : Fin k → ℝ =>
        ((n.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖) volume :=
      Integrable.mono' hg_int (continuous_const.mul hcont.norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun Z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; exact hpt Z)
    have hint_le : ((n.factorial : ℝ)⁻¹) * ‖∫ Z : Fin k → ℝ,
          (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ ∫ Z, g_dom Z := by
      calc _ ≤ ((n.factorial : ℝ)⁻¹) * ∫ Z : Fin k → ℝ, ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ Z : Fin k → ℝ, ((n.factorial : ℝ)⁻¹) * ‖(∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
              (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ := (MeasureTheory.integral_const_mul _ _).symm
        _ ≤ ∫ Z, g_dom Z := MeasureTheory.integral_mono hint_n hg_int hpt
    have hstep := mul_le_mul_of_nonneg_left hint_le (show (0 : ℝ) ≤ (2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) by positivity)
    rw [← mul_assoc, mul_comm ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2)), mul_assoc] at hstep
    exact hstep.trans (le_trans (le_max_left _ _) (by dsimp [C_ser]; linarith))
  have haR_bd : ∀ n : ℕ, ‖aR n‖ ≤ C_ser * (1 : ℝ) ^ n := by
    intro n; rw [one_pow, mul_one]
    dsimp [aR]
    split_ifs
    · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, ← div_eq_inv_mul]
      exact (Real.pow_div_factorial_le_exp ‖Q‖ (norm_nonneg Q) (n / 2)).trans
        (le_trans (le_max_right _ _) (by dsimp [C_ser]; linarith))
    · simp [hC_nn]
  have hcoeff : aL m = aR m := by
    refine power_series_coeff_eq (δ := 1 / 2) (R := 1) (by norm_num) hC_nn zero_le_one (by norm_num)
      haL_bd haR_bd (fun t ht0 ht1 => ?_) m
    have hL_sum : ∑' n : ℕ, (t : ℂ) ^ n * aL n =
        gaussExp k (fun Z => Complex.exp (∑ i : Fin k, ((t : ℂ) * a i) * (C_fac.mulVec (fun j => (Z j : ℂ)) i))) := by
      have hsumm_L : Summable (fun n : ℕ => ‖(t : ℂ) ^ n * aL n‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          ((summable_geometric_of_lt_one ht0.le (by linarith)).mul_left C_ser)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        calc t ^ n * ‖aL n‖ ≤ t ^ n * (C_ser * 1 ^ n) := mul_le_mul_of_nonneg_left (haL_bd n) (by positivity)
          _ = C_ser * t ^ n := by rw [one_pow, mul_one, mul_comm]
      apply HasSum.tsum_eq
      rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_L]
      have hdom_N : ∀ (N : ℕ) (Z : Fin k → ℝ),
          ‖(∑ n ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n /
            (n.factorial : ℂ)) * (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)‖ ≤ g_dom Z := by
        intro N Z
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : ‖∑ n ∈ Finset.range N,
            ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n / (n.factorial : ℂ)‖ ≤
            Real.exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) := by
          refine (norm_sum_le _ _).trans ?_
          have h2 : ∑ n ∈ Finset.range N,
              ‖((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n / (n.factorial : ℂ)‖ =
              ∑ n ∈ Finset.range N, ‖(t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ^ n /
                (n.factorial : ℝ) := Finset.sum_congr rfl fun n _ => by rw [norm_div, norm_pow, Complex.norm_natCast]
          rw [h2]
          refine (Real.sum_le_exp_of_nonneg (norm_nonneg _) N).trans (Real.exp_le_exp.mpr ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          nlinarith [hlin_bd Z, norm_nonneg (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i))]
        calc _ ≤ Real.exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) *
              Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = g_dom Z := by dsimp [g_dom]; rw [← Real.exp_add]; congr 1; ring
      have htend := MeasureTheory.tendsto_integral_of_dominated_convergence g_dom
        (fun N => (by simp only [Matrix.mulVec, dotProduct]; fun_prop : Continuous _).aestronglyMeasurable)
        hg_int (fun N => Filter.Eventually.of_forall (hdom_N N)) (Filter.Eventually.of_forall fun Z => by
          have hser : Filter.Tendsto (fun N : ℕ =>
              ∑ n ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n /
                (n.factorial : ℂ)) Filter.atTop
              (nhds (Complex.exp ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)))) := by
            rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
            exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) _).of_norm.hasSum.tendsto_sum_nat
          have hmul : (t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i) =
              ∑ i : Fin k, ((t : ℂ) * a i) * (C_fac.mulVec (fun j => (Z j : ℂ)) i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          have hser' : Filter.Tendsto (fun N : ℕ =>
              ∑ n ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n /
                (n.factorial : ℂ)) Filter.atTop
              (nhds (Complex.exp (∑ i : Fin k, ((t : ℂ) * a i) * (C_fac.mulVec (fun j => (Z j : ℂ)) i)))) := by
            rwa [← hmul]
          exact hser'.mul_const _)
      have hterm_int : ∀ n : ℕ, Integrable (fun Z : Fin k → ℝ =>
          (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
        intro n
        have hcont : Continuous (fun Z : Fin k → ℝ =>
            (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
            (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
          simp only [Matrix.mulVec, dotProduct]; fun_prop
        refine Integrable.mono' (hg_int.const_mul (n.factorial : ℝ)) hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) ^ n ≤
            Real.exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) * (n.factorial : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
            (Real.pow_div_factorial_le_exp _ (mul_nonneg hL_a_pos.le (Real.sqrt_nonneg _)) n)
        have h2 : ‖∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)‖ ^ n ≤
            (n.factorial : ℝ) * Real.exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2)) := by
          rw [mul_comm (Real.exp _)] at h1
          exact (pow_le_pow_left₀ (norm_nonneg _) (hlin_bd Z) n).trans h1
        calc _ ≤ ((n.factorial : ℝ) * Real.exp (L_a * Real.sqrt (∑ i : Fin k, (Z i) ^ 2))) *
              Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (n.factorial : ℝ) * g_dom Z := by dsimp [g_dom]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hrew : ∀ N : ℕ, ∑ n ∈ Finset.range N, (t : ℂ) ^ n * aL n =
          (((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ∫ Z : Fin k → ℝ,
            (∑ n ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n /
              (n.factorial : ℂ)) * (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ) := by
        intro N
        have hdist : (fun Z : Fin k → ℝ =>
            (∑ n ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n /
              (n.factorial : ℂ)) * (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
          fun Z => ∑ n ∈ Finset.range N, ((t : ℂ) ^ n * ((n.factorial : ℂ)⁻¹)) *
            ((∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ n *
            (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
          funext Z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by rw [mul_pow, div_eq_mul_inv]; ring
        rw [hdist, MeasureTheory.integral_finsetSum _ fun n _ => (hterm_int n).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [MeasureTheory.integral_const_mul]; dsimp [aL, gaussExp]; ring
      simp_rw [hrew]
      exact htend.const_mul _
    have hR_sum : ∑' n : ℕ, (t : ℂ) ^ n * aR n = Complex.exp ((t : ℂ) ^ 2 * Q) := by
      have hhas : HasSum (fun r : ℕ => ((t : ℂ) ^ 2 * Q) ^ r / (r.factorial : ℂ)) (Complex.exp ((t : ℂ) ^ 2 * Q)) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
        exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) _).of_norm.hasSum
      have hinj : Function.Injective (fun r : ℕ => 2 * r) := fun r₁ r₂ h => by dsimp at h; omega
      have hhas' : HasSum (fun n : ℕ => (t : ℂ) ^ n * aR n) (Complex.exp ((t : ℂ) ^ 2 * Q)) := by
        have hcomp : HasSum (fun r : ℕ => (t : ℂ) ^ (2 * r) * aR (2 * r)) (Complex.exp ((t : ℂ) ^ 2 * Q)) := by
          refine hhas.congr_fun fun r => ?_
          dsimp [aR]
          have hev : (2 * r) % 2 = 0 := by omega
          have hdiv : (2 * r) / 2 = r := by omega
          simp only [hev, ↓reduceIte, hdiv]
          rw [mul_pow, pow_mul, div_eq_mul_inv]; ring
        have hsupp : ∀ n : ℕ, n ∉ Set.range (fun r : ℕ => 2 * r) → (t : ℂ) ^ n * aR n = 0 := by
          intro n hn
          have hodd : n % 2 ≠ 0 := fun hev => hn ⟨n / 2, by change 2 * (n / 2) = n; omega⟩
          simp [aR, hodd]
        exact (hinj.hasSum_iff hsupp).mp hcomp
      exact hhas'.tsum_eq
    rw [hL_sum, hR_sum, gaussExp_exp_linear Ω C_fac hC_fac (fun i => (t : ℂ) * a i)]
    congr 1; dsimp [Q]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  dsimp [aL, aR] at hcoeff
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmul := congrArg (fun x : ℂ => (m.factorial : ℂ) * x) hcoeff
  rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul] at hmul
  rw [hmul]
  split_ifs
  · dsimp [Q]; rw [mul_pow, one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
  · simp

/-- **Wick's Pairing Theorem** for any vertex subset `U ⊆ Fin k` and zero-diagonal symmetric `Ω = C_fac * C_facᵀ`:
    `E[∏_{a ∈ U} (C_fac Z)_a] = ∑_{S perfect matching of U} ∏_{e ∈ S} Ω_e`. -/
theorem wick_pairing_subset {k : ℕ} (Ω C_fac : Matrix (Fin k) (Fin k) ℂ)
    (hC_fac : C_fac * C_facᵀ = Ω) (_hΩdiag : ∀ i : Fin k, Ω i i = 0)
    (U : Finset (Fin k)) :
    gaussExp k (fun Z => ∏ a ∈ U, (C_fac.mulVec (fun j => (Z j : ℂ)) a)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn U),
        ∏ e ∈ S, symMatEntry Ω e := by
  have hΩsym : Ωᵀ = Ω := by
    rw [← hC_fac, Matrix.transpose_mul, Matrix.transpose_transpose]
  let m := U.card
  let E_L : (Fin m → Fin k) → ℂ := fun φ =>
    gaussExp k (fun Z => ∏ r : Fin m, C_fac.mulVec (fun j => (Z j : ℂ)) (φ r))
  -- Build MvPolynomial P_L(a) = E[(∑_i a_i (C_fac Z)_i)^m] and P_R(a) = (if even then ... else 0)
  let P_L : MvPolynomial (Fin k) ℂ :=
    ∑ φ : Fin m → Fin k, MvPolynomial.C (E_L φ) * ∏ r : Fin m, MvPolynomial.X (φ r)
  let P_R : MvPolynomial (Fin k) ℂ :=
    if m % 2 = 0 then
      MvPolynomial.C ((m.factorial : ℂ) / ((2 : ℂ) ^ (m / 2) * ((m / 2).factorial : ℂ))) *
        (∑ i : Fin k, ∑ j : Fin k, MvPolynomial.C (Ω i j) * MvPolynomial.X i * MvPolynomial.X j) ^ (m / 2)
    else 0
  have hPL_eval : ∀ a : Fin k → ℂ, MvPolynomial.eval a P_L =
      gaussExp k (fun Z => (∑ i : Fin k, a i * (C_fac.mulVec (fun j => (Z j : ℂ)) i)) ^ m) := by
    intro a
    have hexp : ∀ x : Fin k → ℂ, (∑ i : Fin k, a i * x i) ^ m =
        ∑ φ : Fin m → Fin k, (∏ r : Fin m, a (φ r)) * (∏ r : Fin m, x (φ r)) := fun x => by
      calc (∑ i : Fin k, a i * x i) ^ m
          = ∏ _r : Fin m, ∑ i : Fin k, a i * x i := by simp
        _ = ∑ φ : Fin m → Fin k, ∏ r : Fin m, (a (φ r) * x (φ r)) := Fintype.prod_sum _
        _ = _ := Finset.sum_congr rfl fun φ _ => Finset.prod_mul_distrib
    have hint : ∀ φ : Fin m → Fin k, Integrable (fun Z : Fin k → ℝ =>
        (∏ r : Fin m, C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
      intro φ
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ r : Fin m, C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)) *
          (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      let M_c : ℝ := cMatOpNorm C_fac + 1
      have hMc : 0 < M_c := by dsimp [M_c]; linarith [cMatOpNorm_nonneg C_fac]
      refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 2) (L := M_c)
          (by norm_num)).const_mul (m.factorial : ℝ)) hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => ?_)
      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      set rZ := Real.sqrt (∑ i : Fin k, (Z i) ^ 2)
      have hcoord : ∀ r : Fin m, ‖C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)‖ ≤ M_c * rZ := by
        intro r
        have h1 : ‖C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)‖ ≤ cVecNorm (C_fac.mulVec (fun j => (Z j : ℂ))) := by
          unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖C_fac.mulVec (fun j => (Z j : ℂ)) i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
        have hzn : cVecNorm (fun j : Fin k => (Z j : ℂ)) = rZ := by
          unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun j _ => by simp
        have h2 := h1.trans (cVecNorm_mulVec_le C_fac _)
        rw [hzn] at h2
        dsimp [M_c]; nlinarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
      have hprod_le : ∏ r : Fin m, ‖C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)‖ ≤ (M_c * rZ) ^ m := by
        calc ∏ r : Fin m, ‖C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)‖
            ≤ ∏ _r : Fin m, (M_c * rZ) := by gcongr with r _; exact hcoord r
          _ = (M_c * rZ) ^ m := by simp
      have hexp' : (M_c * rZ) ^ m ≤ (m.factorial : ℝ) * Real.exp (M_c * rZ) := by
        have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
          (Real.pow_div_factorial_le_exp (M_c * rZ) (mul_nonneg hMc.le (Real.sqrt_nonneg _)) m)
        rwa [mul_comm (Real.exp _)] at h
      calc _ ≤ ((m.factorial : ℝ) * Real.exp (M_c * rZ)) * Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right (hprod_le.trans hexp') (Real.exp_pos _).le
        _ = (m.factorial : ℝ) * Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + M_c * rZ) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simp only [P_L, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, E_L, gaussExp]
    simp_rw [hexp, Finset.sum_mul]
    have hdist : (fun Z : Fin k → ℝ => ∑ φ : Fin m → Fin k,
        (∏ r : Fin m, a (φ r)) * (∏ r : Fin m, C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) =
      fun Z => ∑ φ : Fin m → Fin k, (∏ r : Fin m, a (φ r)) *
        ((∏ r : Fin m, C_fac.mulVec (fun j => (Z j : ℂ)) (φ r)) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := funext fun Z =>
      Finset.sum_congr rfl fun φ _ => by ring
    rw [hdist, MeasureTheory.integral_finsetSum _ fun φ _ => (hint φ).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => by rw [MeasureTheory.integral_const_mul]; ring
  have hPR_eval : ∀ a : Fin k → ℂ, MvPolynomial.eval a P_R =
      if m % 2 = 0 then
        ((m.factorial : ℂ) / ((2 : ℂ) ^ (m / 2) * ((m / 2).factorial : ℂ))) *
          (∑ i : Fin k, ∑ j : Fin k, a i * Ω i j * a j) ^ (m / 2)
      else 0 := by
    intro a
    dsimp [P_R]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, map_pow, map_sum, MvPolynomial.eval_X]
      congr 2
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · simp
  have hP_eq : P_L = P_R := by
    refine sub_eq_zero.mp (mvPoly_eq_zero_of_real_ball k (P_L - P_R) zero_lt_one fun x _ => ?_)
    rw [map_sub, hPL_eval, hPR_eval, wick_power_linear Ω C_fac hC_fac _ m, sub_self]
  -- Extract coefficient of α_U := ∑ u ∈ U, Finsupp.single u 1!
  let α_U : Fin k →₀ ℕ := ∑ u ∈ U, Finsupp.single u 1
  have hX_prod : ∀ {n : ℕ} (ψ : Fin n → Fin k),
      (∏ r : Fin n, (MvPolynomial.X (ψ r) : MvPolynomial (Fin k) ℂ)) =
      MvPolynomial.monomial (∑ r : Fin n, Finsupp.single (ψ r) 1) 1 := by
    intro n ψ
    have h1 : ∀ s : Finset (Fin n),
        (∏ r ∈ s, (MvPolynomial.X (ψ r) : MvPolynomial (Fin k) ℂ)) =
        MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (ψ r) 1) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact h1 Finset.univ
  have hcnt_iff_bij : ∀ φ : Fin m → Fin k,
      (∑ r : Fin m, Finsupp.single (φ r) 1 = α_U) ↔
      (Function.Injective φ ∧ Finset.univ.image φ = U) := by
    intro φ
    constructor
    · intro hsum
      have hcount : ∀ v : Fin k, (Finset.univ.filter (fun r : Fin m => φ r = v)).card =
          if v ∈ U then 1 else 0 := by
        intro v
        have h1 : ∑ r : Fin m, Finsupp.single (φ r) (1 : ℕ) v = ∑ u ∈ U, Finsupp.single u (1 : ℕ) v := by
          have := congrArg (FunLike.evalAddMonoidHom (Fin k →₀ ℕ) v) hsum
          simpa only [α_U, map_sum, FunLike.evalAddMonoidHom_apply] using this
        have h2 : (∑ u ∈ U, Finsupp.single u (1 : ℕ) v) = if v ∈ U then 1 else 0 := by
          split_ifs with hv
          · rw [Finset.sum_eq_single v]
            · exact Finsupp.single_eq_same
            · intro u _ huv; exact Finsupp.single_eq_of_ne huv.symm
            · intro h; exact (h hv).elim
          · refine Finset.sum_eq_zero fun u hu => ?_
            have huv : u ≠ v := fun h => hv (h ▸ hu)
            exact Finsupp.single_eq_of_ne huv.symm
        rw [h2] at h1
        have h3 : (∑ r : Fin m, Finsupp.single (φ r) (1 : ℕ) v) =
            (Finset.univ.filter (fun r : Fin m => φ r = v)).card := by
          simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
          congr 1; ext r; simp [eq_comm]
        rw [← h3, h1]
      have hinj : Function.Injective φ := by
        intro r₁ r₂ h
        have hle : (Finset.univ.filter (fun r : Fin m => φ r = φ r₁)).card ≤ 1 := by
          rw [hcount (φ r₁)]; split_ifs <;> omega
        have hmem1 : r₁ ∈ Finset.univ.filter (fun r : Fin m => φ r = φ r₁) := by simp
        have hmem2 : r₂ ∈ Finset.univ.filter (fun r : Fin m => φ r = φ r₁) := by simp [h]
        exact Finset.card_le_one.mp hle r₁ hmem1 r₂ hmem2
      have himg : Finset.univ.image φ = U := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          have hc := hcount (φ r)
          have hpos : 0 < (Finset.univ.filter (fun r' : Fin m => φ r' = φ r)).card :=
            Finset.card_pos.mpr ⟨r, by simp⟩
          by_contra hnv
          simp only [hnv, ↓reduceIte] at hc; omega
        · intro hv
          have hc := hcount v
          simp only [hv, ↓reduceIte] at hc
          obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun r : Fin m => φ r = v)).card)
          exact ⟨r, (Finset.mem_filter.mp hr).2⟩
      exact ⟨hinj, himg⟩
    · rintro ⟨hinj, himg⟩
      dsimp [α_U]
      rw [← himg, Finset.sum_image (fun r₁ _ r₂ _ h => hinj h)]
  -- Compute coeff α_U P_L = m! * E[∏ a ∈ U, (C_fac Z)_a]!
  have hcoeff_L : P_L.coeff α_U =
      (m.factorial : ℂ) * gaussExp k (fun Z => ∏ a ∈ U, (C_fac.mulVec (fun j => (Z j : ℂ)) a)) := by
    change MvPolynomial.coeffAddMonoidHom α_U P_L = _
    simp only [P_L, map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul]
    simp_rw [hX_prod, MvPolynomial.coeff_monomial]
    let B_bij := Finset.univ.filter (fun φ : Fin m → Fin k => Function.Injective φ ∧ Finset.univ.image φ = U)
    have hfilt : ∑ φ : Fin m → Fin k, E_L φ * (if α_U = ∑ r : Fin m, Finsupp.single (φ r) 1 then (1 : ℂ) else 0) =
        ∑ φ ∈ B_bij, E_L φ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases h : ∑ r : Fin m, Finsupp.single (φ r) 1 = α_U
      · have h1 : α_U = ∑ r : Fin m, Finsupp.single (φ r) 1 := h.symm
        have h2 := (hcnt_iff_bij φ).mp h
        simp only [h1, h2, and_self, ↓reduceIte, mul_one]
      · have h1 : α_U ≠ ∑ r : Fin m, Finsupp.single (φ r) 1 := Ne.symm h
        have h2 := mt (hcnt_iff_bij φ).mpr h
        simp only [h1, h2, ↓reduceIte, mul_zero]
    rw [hfilt]
    have hconst : ∀ φ ∈ B_bij, E_L φ = gaussExp k (fun Z => ∏ a ∈ U, (C_fac.mulVec (fun j => (Z j : ℂ)) a)) := by
      intro φ hφ
      obtain ⟨hinj, himg⟩ := (Finset.mem_filter.mp hφ).2
      dsimp [E_L]; congr 1; funext Z
      rw [← himg, Finset.prod_image (fun r₁ _ r₂ _ h => hinj h)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- |B_bij| = m! (bijections Fin m ≃ U)!
    have hcard_bij : B_bij.card = m.factorial := by
      have hbij : B_bij.card = Fintype.card (Fin m ≃ U) := by
        refine Finset.card_bij (fun (φ : Fin m → Fin k) (hφ : φ ∈ B_bij) =>
          Equiv.ofBijective (fun r => (⟨φ r, by
            have := (Finset.mem_filter.mp hφ).2.2
            rw [← this]; exact Finset.mem_image_of_mem φ (Finset.mem_univ r)⟩ : U))
          ⟨fun r₁ r₂ h => (Finset.mem_filter.mp hφ).2.1 (congrArg Subtype.val h),
           fun ⟨u, hu⟩ => by
            have := (Finset.mem_filter.mp hφ).2.2
            rw [← this] at hu
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hu
            exact ⟨r, Subtype.ext hr⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun φ₁ hφ₁ φ₂ hφ₂ h => by
            funext r
            exact congrArg (fun e : Fin m ≃ U => (e r).val) h)
          (fun e _ => ⟨fun r => (e r).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨fun r₁ r₂ h => e.injective (Subtype.ext h), by
              ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨r, hr⟩ => hr ▸ (e r).2, fun hu => ⟨e.symm ⟨u, hu⟩, by simp⟩⟩⟩⟩,
            by ext r; rfl⟩)
      have hcardU : Fintype.card (Fin m ≃ U) = m.factorial := by
        have eU : U ≃ Fin m := Fintype.equivOfCardEq (by simp [m])
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) eU), Fintype.card_perm, Fintype.card_fin]
      rw [hbij, hcardU]
    exact_mod_cast hcard_bij
  have hcoeff_eq := congrArg (MvPolynomial.coeffAddMonoidHom α_U) hP_eq
  simp only [MvPolynomial.coeffAddMonoidHom_apply] at hcoeff_eq
  rw [hcoeff_L] at hcoeff_eq
  have hmfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  by_cases hpar : m % 2 = 0
  · -- Even case m = 2 * r!
    set r := m / 2
    have h2r : 2 * r = m := by omega
    simp only [P_R, hpar, ↓reduceIte, MvPolynomial.coeff_C_mul] at hcoeff_eq
    -- Expand (∑ i j, Ω i j X i X j)^r as sum over ψ : Fin r → Fin k × Fin k!
    have hpow_R : (∑ i : Fin k, ∑ j : Fin k,
        MvPolynomial.C (Ω i j) * MvPolynomial.X i * MvPolynomial.X j) ^ r =
        ∑ ψ : Fin r → Fin k × Fin k,
          MvPolynomial.C (∏ t : Fin r, Ω (ψ t).1 (ψ t).2) *
          MvPolynomial.monomial (∑ t : Fin r, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1)) 1 := by
      have hpair : ∑ i : Fin k, ∑ j : Fin k,
          MvPolynomial.C (Ω i j) * MvPolynomial.X i * MvPolynomial.X j =
          ∑ p : Fin k × Fin k, MvPolynomial.C (Ω p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2 :=
        (Fintype.sum_prod_type' _).symm
      rw [hpair]
      calc (∑ p : Fin k × Fin k, MvPolynomial.C (Ω p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2) ^ r
          = ∏ _t : Fin r, ∑ p : Fin k × Fin k, MvPolynomial.C (Ω p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2 := by simp
        _ = ∑ ψ : Fin r → Fin k × Fin k,
              ∏ t : Fin r, (MvPolynomial.C (Ω (ψ t).1 (ψ t).2) * MvPolynomial.X (ψ t).1 * MvPolynomial.X (ψ t).2) :=
            Fintype.prod_sum _
        _ = _ := Finset.sum_congr rfl fun ψ _ => ?_
      have hsplit : ∀ s : Finset (Fin r),
          ∏ t ∈ s, (MvPolynomial.C (Ω (ψ t).1 (ψ t).2) * MvPolynomial.X (ψ t).1 * MvPolynomial.X (ψ t).2) =
          MvPolynomial.C (∏ t ∈ s, Ω (ψ t).1 (ψ t).2) *
          MvPolynomial.monomial (∑ t ∈ s, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1)) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert t s ht ih =>
          rw [Finset.prod_insert ht, Finset.prod_insert ht, Finset.sum_insert ht, ih, map_mul]
          have hXX : (MvPolynomial.X (ψ t).1 : MvPolynomial (Fin k) ℂ) * MvPolynomial.X (ψ t).2 =
              MvPolynomial.monomial (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) 1 := by
            simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
          rw [mul_assoc (MvPolynomial.C (Ω (ψ t).1 (ψ t).2)), hXX]
          calc MvPolynomial.C (Ω (ψ t).1 (ψ t).2) *
                MvPolynomial.monomial (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) 1 *
                (MvPolynomial.C (∏ x ∈ s, Ω (ψ x).1 (ψ x).2) *
                  MvPolynomial.monomial (∑ x ∈ s, (Finsupp.single (ψ x).1 1 + Finsupp.single (ψ x).2 1)) 1)
              = (MvPolynomial.C (Ω (ψ t).1 (ψ t).2) * MvPolynomial.C (∏ x ∈ s, Ω (ψ x).1 (ψ x).2)) *
                (MvPolynomial.monomial (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) 1 *
                  MvPolynomial.monomial (∑ x ∈ s, (Finsupp.single (ψ x).1 1 + Finsupp.single (ψ x).2 1)) 1) := by ring
            _ = _ := by rw [MvPolynomial.monomial_mul_monomial, one_mul]
      exact hsplit Finset.univ
    rw [hpow_R] at hcoeff_eq
    have hsum_coeff : (∑ ψ : Fin r → Fin k × Fin k,
        MvPolynomial.C (∏ t : Fin r, Ω (ψ t).1 (ψ t).2) *
        MvPolynomial.monomial (∑ t : Fin r, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1)) 1).coeff α_U =
        ∑ ψ : Fin r → Fin k × Fin k, (∏ t : Fin r, Ω (ψ t).1 (ψ t).2) *
          if ∑ t : Fin r, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) = α_U then (1 : ℂ) else 0 := by
      change MvPolynomial.coeffAddMonoidHom α_U _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases h : ∑ t : Fin r, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) = α_U
      · simp only [h, ↓reduceIte, mul_one]
      · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
    rw [hsum_coeff] at hcoeff_eq
    -- Group valid ordered pairings ψ by their underlying unordered perfect matching S of U!
    let Good := Finset.univ.filter (fun ψ : Fin r → Fin k × Fin k =>
      ∑ t : Fin r, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) = α_U)
    have hgood_sum : ∑ ψ : Fin r → Fin k × Fin k, (∏ t : Fin r, Ω (ψ t).1 (ψ t).2) *
        (if ∑ t : Fin r, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) = α_U then (1 : ℂ) else 0) =
        ∑ ψ ∈ Good, ∏ t : Fin r, Ω (ψ t).1 (ψ t).2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ψ _ => by split_ifs <;> ring
    rw [hgood_sum] at hcoeff_eq
    -- For every ψ ∈ Good, its 2r endpoints are pairwise distinct and cover U, so toPM ψ is a PM of U!
    let toPM : (Fin r → Fin k × Fin k) → Finset (Sym2 (Fin k)) := fun ψ =>
      Finset.univ.image (fun t : Fin r => s((ψ t).1, (ψ t).2))
    have hgood_props : ∀ ψ ∈ Good,
        (∀ t : Fin r, (ψ t).1 ≠ (ψ t).2) ∧
        (∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
          Disjoint (edgeVerts s((ψ t₁).1, (ψ t₁).2)) (edgeVerts s((ψ t₂).1, (ψ t₂).2))) ∧
        IsPerfectMatchingOn U (toPM ψ) ∧
        (∏ t : Fin r, Ω (ψ t).1 (ψ t).2) = ∏ e ∈ toPM ψ, symMatEntry Ω e := by
      intro ψ hψ
      have hsum : ∑ t : Fin r, (Finsupp.single (ψ t).1 1 + Finsupp.single (ψ t).2 1) = α_U :=
        (Finset.mem_filter.mp hψ).2
      -- Define flat endpoint map flat : Fin r × Bool → Fin k!
      let flat : Fin r × Bool → Fin k := fun p => if p.2 then (ψ p.1).2 else (ψ p.1).1
      have hflat_sum : ∑ p : Fin r × Bool, Finsupp.single (flat p) 1 = α_U := by
        rw [Fintype.sum_prod_type]
        simpa [flat, add_comm] using hsum
      have hflat_count : ∀ v : Fin k, (Finset.univ.filter (fun p : Fin r × Bool => flat p = v)).card =
          if v ∈ U then 1 else 0 := by
        intro v
        have h1 : ∑ p : Fin r × Bool, Finsupp.single (flat p) (1 : ℕ) v = ∑ u ∈ U, Finsupp.single u (1 : ℕ) v := by
          have := congrArg (FunLike.evalAddMonoidHom (Fin k →₀ ℕ) v) hflat_sum
          simpa only [α_U, map_sum, FunLike.evalAddMonoidHom_apply] using this
        have h2 : (∑ u ∈ U, Finsupp.single u (1 : ℕ) v) = if v ∈ U then 1 else 0 := by
          split_ifs with hv
          · rw [Finset.sum_eq_single v]
            · exact Finsupp.single_eq_same
            · intro u _ huv; exact Finsupp.single_eq_of_ne huv.symm
            · intro h; exact (h hv).elim
          · refine Finset.sum_eq_zero fun u hu => ?_
            have huv : u ≠ v := fun h => hv (h ▸ hu)
            exact Finsupp.single_eq_of_ne huv.symm
        rw [h2] at h1
        have h3 : (∑ p : Fin r × Bool, Finsupp.single (flat p) (1 : ℕ) v) =
            (Finset.univ.filter (fun p : Fin r × Bool => flat p = v)).card := by
          simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
          congr 1; ext p; simp [eq_comm]
        rw [← h3, h1]
      have hflat_inj : Function.Injective flat := by
        intro p₁ p₂ h
        have hle : (Finset.univ.filter (fun p : Fin r × Bool => flat p = flat p₁)).card ≤ 1 := by
          rw [hflat_count (flat p₁)]; split_ifs <;> omega
        exact Finset.card_le_one.mp hle p₁ (by simp) p₂ (by simp [h])
      have hflat_img : Finset.univ.image flat = U := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, rfl⟩
          have hc := hflat_count (flat p)
          have hpos : 0 < (Finset.univ.filter (fun p' : Fin r × Bool => flat p' = flat p)).card :=
            Finset.card_pos.mpr ⟨p, by simp⟩
          by_contra hnv; simp only [hnv, ↓reduceIte] at hc; omega
        · intro hv
          have hc := hflat_count v; simp only [hv, ↓reduceIte] at hc
          obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun p : Fin r × Bool => flat p = v)).card)
          exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      have hne_pair : ∀ t : Fin r, (ψ t).1 ≠ (ψ t).2 := fun t h => by
        have := hflat_inj (a₁ := (t, false)) (a₂ := (t, true)) (by simpa [flat] using h)
        simp at this
      have hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
          Disjoint (edgeVerts s((ψ t₁).1, (ψ t₁).2)) (edgeVerts s((ψ t₂).1, (ψ t₂).2)) := by
        intro t₁ t₂ hne
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rw [mem_edgeVerts, Sym2.mem_iff] at hv₁ hv₂
        rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
        · exact hne (congrArg Prod.fst (hflat_inj (a₁ := (t₁, false)) (a₂ := (t₂, false)) (by simp [flat, ← h1, ← h2])))
        · exact hne (congrArg Prod.fst (hflat_inj (a₁ := (t₁, false)) (a₂ := (t₂, true)) (by simp [flat, ← h1, ← h2])))
        · exact hne (congrArg Prod.fst (hflat_inj (a₁ := (t₁, true)) (a₂ := (t₂, false)) (by simp [flat, ← h1, ← h2])))
        · exact hne (congrArg Prod.fst (hflat_inj (a₁ := (t₁, true)) (a₂ := (t₂, true)) (by simp [flat, ← h1, ← h2])))
      have hpair_inj : Function.Injective (fun t : Fin r => s((ψ t).1, (ψ t).2)) := by
        intro t₁ t₂ h
        dsimp at h
        by_contra hne
        have hd := hdisj t₁ t₂ hne
        have hmem1 : (ψ t₁).1 ∈ edgeVerts s((ψ t₁).1, (ψ t₁).2) := by simp [mem_edgeVerts]
        have hmem2 : (ψ t₁).1 ∈ edgeVerts s((ψ t₂).1, (ψ t₂).2) := by rw [← h]; exact hmem1
        exact Finset.disjoint_left.mp hd hmem1 hmem2
      refine ⟨hne_pair, hdisj, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        simp [Sym2.mk_isDiag_iff, hne_pair t]
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp he₂
        exact hdisj t₁ t₂ (fun h => hne (by subst h; rfl))
      · ext v
        rw [← hflat_img]
        simp only [matchingVerts, toPM, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
          mem_edgeVerts]
        constructor
        · rintro ⟨_, ⟨t, rfl⟩, hv⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact ⟨(t, false), rfl⟩
          · exact ⟨(t, true), rfl⟩
        · rintro ⟨⟨t, b⟩, rfl⟩
          refine ⟨s((ψ t).1, (ψ t).2), ⟨t, rfl⟩, ?_⟩
          cases b <;> simp [flat]
      · dsimp [toPM]
        rw [Finset.prod_image (fun t₁ _ t₂ _ h => hpair_inj h)]
        refine Finset.prod_congr rfl fun t _ => (symMatEntry_mk_of_symm hΩsym _ _).symm
    -- Fiber cardinality: for every PM S of U, |{ψ ∈ Good : toPM ψ = S}| = 2^r * r!
    let PM_U := (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn U)
    have hfiber : ∀ S ∈ PM_U,
        (Good.filter (fun ψ => toPM ψ = S)).card = 2 ^ r * r.factorial := by
      intro S hS
      have hS_pm : IsPerfectMatchingOn U S := (Finset.mem_filter.mp hS).2
      have hScard : S.card = r := by
        have h1 := card_matchingVerts hS_pm.1
        rw [hS_pm.2] at h1
        have : 2 * S.card = 2 * r := by rw [← h1, h2r]
        omega
      -- Choose a canonical orientation (a_e, b_e) with a_e ≠ b_e for each e ∈ S!
      have hex_pair : ∀ e : S, ∃ p : Fin k × Fin k, s(p.1, p.2) = e.val ∧ p.1 ≠ p.2 := by
        intro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by
            have := hS_pm.1.1 s(a, b) he
            simpa [Sym2.mk_isDiag_iff] using this
          exact ⟨(a, b), rfl, hab⟩
      choose orient horient_eq horient_ne using hex_pair
      -- Biject (Fin r ≃ S) × (Fin r → Bool) with Good.filter (fun ψ => toPM ψ = S)!
      let mkψ : (Fin r ≃ S) × (Fin r → Bool) → (Fin r → Fin k × Fin k) := fun ⟨σ, flip⟩ t =>
        let p := orient (σ t)
        if flip t then (p.2, p.1) else (p.1, p.2)
      have hmk_mem : ∀ x : (Fin r ≃ S) × (Fin r → Bool), mkψ x ∈ Good.filter (fun ψ => toPM ψ = S) := by
        rintro ⟨σ, flip⟩
        have htoPM : toPM (mkψ (σ, flip)) = S := by
          ext e
          simp only [toPM, mkψ, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, rfl⟩
            have heq : s((if flip t then (orient (σ t)).2 else (orient (σ t)).1),
                (if flip t then (orient (σ t)).1 else (orient (σ t)).2)) = (σ t).val := by
              cases flip t
              · simpa using horient_eq (σ t)
              · simpa [Sym2.eq_swap] using horient_eq (σ t)
            have hstep : (if flip t then ((orient (σ t)).2, (orient (σ t)).1) else ((orient (σ t)).1, (orient (σ t)).2)) =
                ((if flip t then (orient (σ t)).2 else (orient (σ t)).1),
                 (if flip t then (orient (σ t)).1 else (orient (σ t)).2)) := by cases flip t <;> rfl
            rw [hstep, heq]; exact (σ t).2
          · intro he
            refine ⟨σ.symm ⟨e, he⟩, ?_⟩
            cases flip (σ.symm ⟨e, he⟩)
            · simpa using horient_eq ⟨e, he⟩
            · simpa [Sym2.eq_swap] using horient_eq ⟨e, he⟩
        have hsum_α : ∑ t : Fin r,
            (Finsupp.single (mkψ (σ, flip) t).1 1 + Finsupp.single (mkψ (σ, flip) t).2 1) = α_U := by
          have hterm : ∀ t : Fin r,
              Finsupp.single (mkψ (σ, flip) t).1 1 + Finsupp.single (mkψ (σ, flip) t).2 1 =
              ∑ v ∈ edgeVerts (σ t).val, Finsupp.single v 1 := by
            intro t
            have hset : edgeVerts (σ t).val = {(orient (σ t)).1, (orient (σ t)).2} := by
              rw [← horient_eq (σ t)]
              ext v; simp [edgeVerts, Sym2.mem_iff]
            rw [hset, Finset.sum_pair (horient_ne (σ t))]
            dsimp [mkψ]
            by_cases hf : flip t = true
            · simp [hf, add_comm]
            · simp [hf]
          simp_rw [hterm]
          have hreind : ∑ t : Fin r, ∑ v ∈ edgeVerts (σ t).val, Finsupp.single v 1 =
              ∑ e ∈ S, ∑ v ∈ edgeVerts e, Finsupp.single v 1 := by
            rw [← Finset.sum_attach S (fun e => ∑ v ∈ edgeVerts e, Finsupp.single v 1)]
            exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
          rw [hreind, ← Finset.sum_biUnion (fun e₁ he₁ e₂ he₂ hne => hS_pm.1.2 e₁ he₁ e₂ he₂ hne)]
          change ∑ v ∈ matchingVerts S, Finsupp.single v 1 = α_U
          rw [hS_pm.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_α⟩, htoPM⟩
      have hmk_inj : Function.Injective mkψ := by
        rintro ⟨σ₁, flip₁⟩ ⟨σ₂, flip₂⟩ h
        have hσ : σ₁ = σ₂ := by
          refine Equiv.ext fun t => ?_
          have ht := congrFun h t
          have he : ∀ (σ : Fin r ≃ S) (flip : Fin r → Bool),
              s((mkψ (σ, flip) t).1, (mkψ (σ, flip) t).2) = (σ t).val := fun σ flip => by
            dsimp [mkψ]
            by_cases hf : flip t = true
            · simp only [hf, ↓reduceIte]; rw [Sym2.eq_swap]; exact horient_eq (σ t)
            · simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact horient_eq (σ t)
          have h1 := he σ₁ flip₁
          have h2 := he σ₂ flip₂
          rw [ht] at h1; exact Subtype.ext (h1.symm.trans h2)
        subst hσ
        have hflip : flip₁ = flip₂ := by
          funext t
          have ht := congrFun h t
          have hne := horient_ne (σ₁ t)
          dsimp [mkψ] at ht
          by_cases hf1 : flip₁ t = true <;> by_cases hf2 : flip₂ t = true
          · rw [hf1, hf2]
          · simp only [hf1, hf2, ↓reduceIte] at ht
            exact (hne (congrArg Prod.snd ht)).elim
          · simp only [hf1, hf2, ↓reduceIte] at ht
            exact (hne (congrArg Prod.fst ht)).elim
          · have h1 : flip₁ t = false := Bool.eq_false_iff.mpr hf1
            have h2 : flip₂ t = false := Bool.eq_false_iff.mpr hf2
            rw [h1, h2]
        rw [hflip]
      have hmk_surj : ∀ ψ ∈ Good.filter (fun ψ => toPM ψ = S), ∃ x, mkψ x = ψ := by
        intro ψ hψ
        obtain ⟨hψG, hψS⟩ := Finset.mem_filter.mp hψ
        obtain ⟨hne_p, hdisj_p, _, _⟩ := hgood_props ψ hψG
        have hinS : ∀ t : Fin r, s((ψ t).1, (ψ t).2) ∈ S := fun t => by
          rw [← hψS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
        have htoS_inj : Function.Injective (fun t : Fin r => (⟨s((ψ t).1, (ψ t).2), hinS t⟩ : S)) := by
          intro t₁ t₂ h
          by_contra hne
          have hval : s((ψ t₁).1, (ψ t₁).2) = s((ψ t₂).1, (ψ t₂).2) := congrArg Subtype.val h
          have hd := hdisj_p t₁ t₂ hne
          have hm1 : (ψ t₁).1 ∈ edgeVerts s((ψ t₁).1, (ψ t₁).2) := by simp [mem_edgeVerts]
          have hm2 : (ψ t₁).1 ∈ edgeVerts s((ψ t₂).1, (ψ t₂).2) := by rw [← hval]; exact hm1
          exact Finset.disjoint_left.mp hd hm1 hm2
        have hcard_eq : Fintype.card (Fin r) = Fintype.card S := by simp [hScard]
        let σ : Fin r ≃ S := Equiv.ofBijective (fun t => ⟨s((ψ t).1, (ψ t).2), hinS t⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoS_inj, hcard_eq⟩)
        let flip : Fin r → Bool := fun t => decide ((ψ t).1 ≠ (orient (σ t)).1)
        refine ⟨(σ, flip), ?_⟩
        funext t
        have heq : s((orient (σ t)).1, (orient (σ t)).2) = s((ψ t).1, (ψ t).2) := horient_eq (σ t)
        rw [Sym2.eq_iff] at heq
        dsimp [mkψ, flip]
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hf : decide ((ψ t).1 ≠ (orient (σ t)).1) = false := by simp [h1]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact Prod.ext h1 h2
        · have hne : (ψ t).1 ≠ (orient (σ t)).1 := by rw [← h2]; exact (horient_ne (σ t)).symm
          have hf : decide ((ψ t).1 ≠ (orient (σ t)).1) = true := by simp [hne]
          simp only [hf, ↓reduceIte]; exact Prod.ext h2 h1
      have hcard_eq : (Good.filter (fun ψ => toPM ψ = S)).card =
          Fintype.card ((Fin r ≃ S) × (Fin r → Bool)) := by
        symm
        refine Finset.card_bij (fun x _ => mkψ x) (fun x _ => hmk_mem x)
          (fun x₁ _ x₂ _ h => hmk_inj h) (fun ψ hψ => ?_)
        obtain ⟨x, hx⟩ := hmk_surj ψ hψ
        exact ⟨x, Finset.mem_univ x, hx⟩
      have heqS : Fintype.card (Fin r ≃ S) = r.factorial := by
        have eS : S ≃ Fin r := Fintype.equivOfCardEq (by simp [hScard])
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin r)) eS), Fintype.card_perm, Fintype.card_fin]
      rw [hcard_eq, Fintype.card_prod, heqS, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
    -- Sum over fibers!
    have hgroup : ∑ ψ ∈ Good, ∏ t : Fin r, Ω (ψ t).1 (ψ t).2 =
        ((2 : ℂ) ^ r * (r.factorial : ℂ)) * ∑ S ∈ PM_U, ∏ e ∈ S, symMatEntry Ω e := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := Good) (t := PM_U) (g := toPM)
        (fun ψ hψ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgood_props ψ hψ).2.2.1⟩)
        (fun ψ => ∏ t : Fin r, Ω (ψ t).1 (ψ t).2)
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcongr : ∑ ψ ∈ Good.filter (fun ψ => toPM ψ = S), ∏ t : Fin r, Ω (ψ t).1 (ψ t).2 =
          ∑ _ψ ∈ Good.filter (fun ψ => toPM ψ = S), ∏ e ∈ S, symMatEntry Ω e :=
        Finset.sum_congr rfl fun ψ hψ => by
          obtain ⟨hψG, hψS⟩ := Finset.mem_filter.mp hψ
          rw [(hgood_props ψ hψG).2.2.2, hψS]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfiber S hS]
      push_cast; ring
    rw [hgroup] at hcoeff_eq
    have hden_ne : ((2 : ℂ) ^ r * (r.factorial : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero r (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    have hcancel : ((m.factorial : ℂ) / ((2 : ℂ) ^ r * (r.factorial : ℂ))) *
        (((2 : ℂ) ^ r * (r.factorial : ℂ)) * ∑ S ∈ PM_U, ∏ e ∈ S, symMatEntry Ω e) =
        (m.factorial : ℂ) * ∑ S ∈ PM_U, ∏ e ∈ S, symMatEntry Ω e := by
      field_simp [hden_ne]
    rw [hcancel] at hcoeff_eq
    exact mul_left_cancel₀ hmfac_ne hcoeff_eq
  · -- Odd case: LHS = 0 and no perfect matching of U exists!
    simp only [P_R, hpar, ↓reduceIte] at hcoeff_eq
    have hL0 : gaussExp k (fun Z => ∏ a ∈ U, (C_fac.mulVec (fun j => (Z j : ℂ)) a)) = 0 :=
      (mul_eq_zero.mp hcoeff_eq).resolve_left hmfac_ne
    have hR0 : ∑ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn U),
        ∏ e ∈ S, symMatEntry Ω e = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hpm := (Finset.mem_filter.mp hS).2
      have hcard := card_matchingVerts hpm.1
      rw [hpm.2] at hcard
      exfalso; omega
    rw [hL0, hR0]

/-- **Wick's Pairing Identity for the All-Matchings Polynomial**:
    for `Ω = z • B = C_fac * C_facᵀ` with `B a a = 0`,
    `gaussExp k (fun Z => ∏ a : Fin k, (1 + (C_fac Z) a)) = matchingPoly B z`. -/
theorem wick_matchingPoly {k : ℕ} (B C_fac : Matrix (Fin k) (Fin k) ℂ) (z : ℂ)
    (hBdiag : ∀ a : Fin k, B a a = 0) (hC_fac : C_fac * C_facᵀ = z • B) :
    gaussExp k (fun Z => ∏ a : Fin k, (1 + C_fac.mulVec (fun j => (Z j : ℂ)) a)) =
      matchingPoly B z := by
  have hΩdiag : ∀ a : Fin k, (z • B) a a = 0 := fun a => by simp [hBdiag a]
  -- Expand ∏ a, (1 + x a) = ∑ U ⊆ Fin k, ∏ a ∈ U, x a!
  have hexp : ∀ Z : Fin k → ℝ,
      (∏ a : Fin k, (1 + C_fac.mulVec (fun j => (Z j : ℂ)) a)) =
      ∑ U : Finset (Fin k), ∏ a ∈ U, C_fac.mulVec (fun j => (Z j : ℂ)) a := fun Z => by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hint : ∀ U : Finset (Fin k), Integrable (fun Z : Fin k → ℝ =>
      (∏ a ∈ U, C_fac.mulVec (fun j => (Z j : ℂ)) a) *
      (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) volume := by
    intro U
    have hcont : Continuous (fun Z : Fin k → ℝ =>
        (∏ a ∈ U, C_fac.mulVec (fun j => (Z j : ℂ)) a) *
        (Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) : ℂ)) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    let M_c : ℝ := cMatOpNorm C_fac + 1
    have hMc : 0 < M_c := by dsimp [M_c]; linarith [cMatOpNorm_nonneg C_fac]
    refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 2) (L := M_c)
        (by norm_num)).const_mul (U.card.factorial : ℝ)) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun Z => ?_)
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    set rZ := Real.sqrt (∑ i : Fin k, (Z i) ^ 2)
    have hcoord : ∀ a ∈ U, ‖C_fac.mulVec (fun j => (Z j : ℂ)) a‖ ≤ M_c * rZ := by
      intro a _
      have h1 : ‖C_fac.mulVec (fun j => (Z j : ℂ)) a‖ ≤ cVecNorm (C_fac.mulVec (fun j => (Z j : ℂ))) := by
        unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖C_fac.mulVec (fun j => (Z j : ℂ)) i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
      have hzn : cVecNorm (fun j : Fin k => (Z j : ℂ)) = rZ := by
        unfold cVecNorm cVecNormSq; congr 1; refine Finset.sum_congr rfl fun j _ => by simp
      have h2 := h1.trans (cVecNorm_mulVec_le C_fac _)
      rw [hzn] at h2
      dsimp [M_c]; nlinarith [Real.sqrt_nonneg (∑ i : Fin k, (Z i) ^ 2)]
    have hprod_le : ∏ a ∈ U, ‖C_fac.mulVec (fun j => (Z j : ℂ)) a‖ ≤ (M_c * rZ) ^ U.card := by
      calc ∏ a ∈ U, ‖C_fac.mulVec (fun j => (Z j : ℂ)) a‖
          ≤ ∏ _a ∈ U, (M_c * rZ) := by gcongr with a ha; exact hcoord a ha
        _ = (M_c * rZ) ^ U.card := by simp
    have hexp' : (M_c * rZ) ^ U.card ≤ (U.card.factorial : ℝ) * Real.exp (M_c * rZ) := by
      have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos U.card))).mp
        (Real.pow_div_factorial_le_exp (M_c * rZ) (mul_nonneg hMc.le (Real.sqrt_nonneg _)) U.card)
      rwa [mul_comm (Real.exp _)] at h
    calc _ ≤ ((U.card.factorial : ℝ) * Real.exp (M_c * rZ)) * Real.exp (-(∑ i : Fin k, (Z i) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (hprod_le.trans hexp') (Real.exp_pos _).le
      _ = (U.card.factorial : ℝ) * Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin k, (Z i) ^ 2) + M_c * rZ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsum_gauss : gaussExp k (fun Z => ∏ a : Fin k, (1 + C_fac.mulVec (fun j => (Z j : ℂ)) a)) =
      ∑ U : Finset (Fin k), gaussExp k (fun Z => ∏ a ∈ U, C_fac.mulVec (fun j => (Z j : ℂ)) a) := by
    unfold gaussExp
    simp_rw [hexp, Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum _ fun U _ => hint U, Finset.mul_sum]
  rw [hsum_gauss]
  simp_rw [wick_pairing_subset (z • B) C_fac hC_fac hΩdiag]
  unfold matchingPoly
  -- Partition Finset.univ.filter IsMatching by covered vertex set matchingVerts S!
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter IsMatching)
    (t := (Finset.univ : Finset (Finset (Fin k))))
    (g := matchingVerts) (fun _ _ => Finset.mem_univ _)
    (fun S => ∏ e ∈ S, (z * symMatEntry B e))
  rw [← hpart]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hfilt_eq : (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn U) =
      ((Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter IsMatching).filter (fun S => matchingVerts S = U) := by
    ext S; simp [IsPerfectMatchingOn]
  rw [hfilt_eq]
  refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun e _ => symMatEntry_smul z B e

/-- **Theorem 3.2 Part (i) (`eq:RB-gaussian-shift`)**:
    For any complex symmetric zero-diagonal matrix `B` and `z : ℂ` with `cMatOpNorm (z • B) < 1 / 16`,
    putting `Ω = z • B`, `Γ = (1 + Ω)⁻¹ * Ω`, `μ = Γ *ᵥ 1`, and Takagi factor `A_T` of `Γ`:
    `R_B(z) = det(I + Ω)^{-1/2} exp(½ 1ᵀ Γ 1) * E[∏ a, (1 + g(μ a + (A_T Z) a))]`. -/
theorem theorem_3_2_part_i {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (z : ℂ)
    (hBsym : Bᵀ = B) (hBdiag : ∀ a : Fin k, B a a = 0)
    (hΩ_lt : cMatOpNorm (z • B) < 1 / 16) :
    let Ω : Matrix (Fin k) (Fin k) ℂ := z • B
    let Γ : Matrix (Fin k) (Fin k) ℂ := (1 + Ω)⁻¹ * Ω
    let μ : Fin k → ℂ := Γ.mulVec (fun _ => 1)
    ∀ (A_T : Matrix (Fin k) (Fin k) ℂ),
      A_T * A_Tᵀ = Γ → cMatOpNorm A_T ^ 2 = cMatOpNorm Γ →
      matchingPoly B z =
        detInvSqrtOneAdd Ω *
        Complex.exp ((1 / 2 : ℂ) * ∑ i : Fin k, Γ.mulVec (fun _ => 1) i) *
        gaussExp k (fun Z => ∏ a : Fin k, (1 + gFunc (μ a + A_T.mulVec (fun j => (Z j : ℂ)) a))) := by
  intro Ω Γ μ A_T hA_fac hA_op
  have hΩsym : Ωᵀ = Ω := by dsimp [Ω]; rw [hBsym]
  obtain ⟨C_fac, hC_fac, hC_op, _⟩ := exists_takagi_factor Ω hΩsym
  rw [← wick_matchingPoly B C_fac z hBdiag hC_fac]
  let f : (Fin k → ℂ) → ℂ := fun x => ∏ a : Fin k, (1 + x a)
  have hf_anal : AnalyticOnNhd ℂ f Set.univ := by
    dsimp [f]
    refine Finset.analyticOnNhd_fun_prod Finset.univ fun a _ =>
      analyticOnNhd_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) a).analyticOnNhd Set.univ)
  -- Growth bound: 1 + t ≤ exp(t^2 / 4 + 1) for all t ≥ 0, so ‖f x‖ ≤ exp(k) * exp((1/4) ‖x‖²)!
  have hf_bd : ∀ x : Fin k → ℂ, ‖f x‖ ≤ Real.exp (k : ℝ) * Real.exp ((1 / 4 : ℝ) * cVecNormSq x) := by
    intro x
    dsimp [f]
    rw [norm_prod]
    have hterm : ∀ a : Fin k, ‖1 + x a‖ ≤ Real.exp (1 + (1 / 4 : ℝ) * ‖x a‖ ^ 2) := fun a => by
      have h1 : ‖1 + x a‖ ≤ 1 + ‖x a‖ := by simpa using norm_add_le (1 : ℂ) (x a)
      have h2 : 1 + ‖x a‖ ≤ Real.exp ‖x a‖ := by linarith [Real.add_one_le_exp ‖x a‖]
      have h3 : ‖x a‖ ≤ 1 + (1 / 4 : ℝ) * ‖x a‖ ^ 2 := by nlinarith [sq_nonneg (‖x a‖ - 2)]
      exact (h1.trans h2).trans (Real.exp_le_exp.mpr h3)
    calc ∏ a : Fin k, ‖1 + x a‖ ≤ ∏ a : Fin k, Real.exp (1 + (1 / 4 : ℝ) * ‖x a‖ ^ 2) := by
          gcongr with a _; exact hterm a
      _ = Real.exp (∑ a : Fin k, (1 + (1 / 4 : ℝ) * ‖x a‖ ^ 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (k : ℝ) * Real.exp ((1 / 4 : ℝ) * cVecNormSq x) := by
          rw [← Real.exp_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]; rfl
  let w : Fin k → ℂ := fun _ => 1
  have hw : ∀ i : Fin k, ‖w i‖ ≤ 2 := fun _ => by simp [w]
  have hP1 : Matrix.diagonal (fun i : Fin k => w i ^ 2) = (1 : Matrix (Fin k) (Fin k) ℂ) := by
    simp [w, Matrix.diagonal_one]
  have hA_fac' : A_T * A_Tᵀ = (1 + Ω * Matrix.diagonal (fun i : Fin k => w i ^ 2))⁻¹ * Ω := by
    rwa [hP1, Matrix.mul_one]
  have hA_op' : cMatOpNorm A_T ^ 2 = cMatOpNorm ((1 + Ω * Matrix.diagonal (fun i : Fin k => w i ^ 2))⁻¹ * Ω) := by
    rwa [hP1, Matrix.mul_one]
  have hcomp := lemma_3_1_gaussian_completion Ω C_fac A_T hΩsym hC_fac
    (δ_cut := cMatOpNorm Ω) (cMatOpNorm_nonneg Ω) hΩ_lt le_rfl hC_op w hw hA_fac' hA_op'
    f hf_anal (Real.exp_pos _).le (by norm_num) (by linarith) hf_bd
  simp only [hP1, Matrix.mul_one, Matrix.one_mulVec, w, one_mul] at hcomp
  rw [hcomp]
  congr 1; congr 1; funext Z
  dsimp [f, gFunc]
  set x : Fin k → ℂ := fun a => μ a + A_T.mulVec (fun j => (Z j : ℂ)) a
  have hexp_prod : Complex.exp (-(∑ a : Fin k, x a) + (1 / 2 : ℂ) * ∑ a : Fin k, x a * x a) =
      ∏ a : Fin k, Complex.exp (-x a + x a ^ 2 / 2) := by
    rw [← Complex.exp_sum]; congr 1
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexp_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => by ring

/-! ### Part 2: Step 2 — Covariance, Shift, and Scalar Prefactor Bounds on `|z| ≤ r^{2η}` -/

/-- Exact telescoping identity `Γ = ∑_{m < M} (-Ω)^m Ω + (-Ω)^M Γ` for `Γ = (I + Ω)⁻¹ Ω`. -/
lemma gamma_neumann_trunc {k : ℕ} (Ω : Matrix (Fin k) (Fin k) ℂ) (hΩ : cMatOpNorm Ω < 1) (M : ℕ) :
    let Γ := (1 + Ω)⁻¹ * Ω
    Γ = (∑ m ∈ Finset.range M, (-Ω) ^ m * Ω) + (-Ω) ^ M * Γ := by
  intro Γ
  have hdet : IsUnit (1 + Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_cMatOpNorm_lt_one Ω hΩ)
  have hrec : Γ = Ω + (-Ω) * Γ := by
    have h1 : (1 + Ω) * Γ = Ω := by
      dsimp [Γ]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    have h2 : Γ + Ω * Γ = Ω := by simpa [add_mul, Matrix.one_mul] using h1
    calc Γ = Ω - Ω * Γ := eq_sub_of_add_eq h2
      _ = Ω + (-Ω) * Γ := by rw [sub_eq_add_neg, neg_mul]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih]
    congr 1
    conv_lhs => rw [hrec]
    rw [mul_add, pow_succ, Matrix.mul_assoc]

/-- `ℓ∞` row-sum norm is submultiplicative: if `max_a ∑_b |X a b| ≤ R₁` and `max_a ∑_b |Y a b| ≤ R₂`,
    then `max_a ∑_b |(X * Y) a b| ≤ R₁ * R₂`. -/
lemma rowSum_mul_le {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ) {R₁ R₂ : ℝ} (_hR₁ : 0 ≤ R₁)
    (hX : ∀ a, ∑ b : Fin k, ‖X a b‖ ≤ R₁) (hY : ∀ a, ∑ b : Fin k, ‖Y a b‖ ≤ R₂) :
    ∀ a, ∑ b : Fin k, ‖(X * Y) a b‖ ≤ R₁ * R₂ := by
  intro a
  calc ∑ b : Fin k, ‖(X * Y) a b‖
      ≤ ∑ b : Fin k, ∑ c : Fin k, ‖X a c‖ * ‖Y c b‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by rw [norm_mul])
    _ = ∑ c : Fin k, ‖X a c‖ * ∑ b : Fin k, ‖Y c b‖ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ c : Fin k, ‖X a c‖ * R₂ :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hY c) (norm_nonneg _)
    _ = (∑ c : Fin k, ‖X a c‖) * R₂ := (Finset.sum_mul _ _ _).symm
    _ ≤ R₁ * R₂ := by
        have hR₂ : 0 ≤ R₂ := by
          by_cases hk : k = 0
          · subst hk; exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hY (Fin.elim0 (by omega)))
          · exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hY ⟨0, Nat.pos_of_ne_zero hk⟩)
        exact mul_le_mul_of_nonneg_right (hX a) hR₂

lemma rowSum_pow_le {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hX : ∀ a, ∑ b : Fin k, ‖X a b‖ ≤ R) :
    ∀ (m : ℕ) (a : Fin k), ∑ b : Fin k, ‖(X ^ m) a b‖ ≤ R ^ m := by
  intro m
  induction m with
  | zero =>
    intro a
    simp only [pow_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ m ih =>
    intro a
    rw [pow_succ]
    exact (rowSum_mul_le (X ^ m) X (pow_nonneg hR m) ih hX a).trans (by rw [pow_succ])

/-- Cauchy–Schwarz bound: `∑_b |X a b| ≤ √k * cMatOpNorm X` for any `k × k` complex matrix `X`. -/
lemma rowSum_le_sqrt_mul_cMatOpNorm {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) (a : Fin k) :
    ∑ b : Fin k, ‖X a b‖ ≤ Real.sqrt (k : ℝ) * cMatOpNorm X := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin k))
    (fun _ => (1 : ℝ)) (fun b => ‖X a b‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hrow_l2 : Real.sqrt (∑ b : Fin k, ‖X a b‖ ^ 2) ≤ cMatOpNorm X := by
    have hvec : (∑ b : Fin k, ‖X a b‖ ^ 2) = cVecNormSq (Xᵀ.mulVec (Pi.single a (1 : ℂ))) := by
      unfold cVecNormSq
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply]
    rw [hvec]
    change cVecNorm (Xᵀ.mulVec (Pi.single a (1 : ℂ))) ≤ cMatOpNorm X
    have h1 := cVecNorm_mulVec_le Xᵀ (Pi.single a (1 : ℂ))
    have h2 : cVecNorm (Pi.single a (1 : ℂ)) = 1 := by
      unfold cVecNorm cVecNormSq
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h2, mul_one, cMatOpNorm_transpose] at h1
    exact h1
  exact hcs.trans (mul_le_mul_of_nonneg_left hrow_l2 (Real.sqrt_nonneg _))

/-- Step 2 algebraic bounds for `Ω = z • B`, `Γ = (I + Ω)⁻¹ Ω`, `μ = Γ 1` whenever `‖Ω‖ ≤ d/2 < 1/16`:
    - `Γᵀ = Γ`, `‖Γ‖ ≤ d`,
    - `μ = (I - Γ) *ᵥ (Ω *ᵥ 1)`,
    - `|½ tr Log(I + Ω)| ≤ k * ‖Ω‖²` (when `tr Ω = 0`),
    - `|½ 1ᵀ Γ 1| ≤ ‖z‖ ‖B 1‖₁ + ‖z‖² ‖B 1‖₁ * R_inf` (when `∀ a, ‖(B 1) a‖ ≤ R_inf`). -/
lemma complex_zerofree_step2_algebra {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (z : ℂ)
    (hBsym : Bᵀ = B) (hBdiag : ∀ a, B a a = 0)
    {d R_inf : ℝ} (hd_pos : 0 < d) (hd_lt : d < 1 / 8) (_hRinf : 0 ≤ R_inf)
    (hB1_inf : ∀ a : Fin k, ‖∑ b : Fin k, B a b‖ ≤ R_inf)
    (hΩ_op : cMatOpNorm (z • B) ≤ d / 2) :
    let Ω := z • B
    let Γ := (1 + Ω)⁻¹ * Ω
    let μ := Γ.mulVec (fun _ => 1)
    (Γᵀ = Γ) ∧
    (cMatOpNorm Γ ≤ d) ∧
    (μ = (1 - Γ).mulVec (Ω.mulVec (fun _ => 1))) ∧
    (‖(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ω)‖ ≤ (k : ℝ) * cMatOpNorm Ω ^ 2) ∧
    (‖(1 / 2 : ℂ) * ∑ i : Fin k, Γ.mulVec (fun _ => 1) i‖ ≤
      ‖z‖ * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) +
      ‖z‖ ^ 2 * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * R_inf) := by
  intro Ω Γ μ
  have hΩsym : Ωᵀ = Ω := by dsimp [Ω]; rw [hBsym]
  have hΩ_lt1 : cMatOpNorm Ω < 1 := by linarith
  have hΩ_lt_half : cMatOpNorm Ω < 1 / 2 := by linarith
  have hdet : IsUnit (1 + Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_cMatOpNorm_lt_one Ω hΩ_lt1)
  have hinv_le : cMatOpNorm (1 + Ω)⁻¹ ≤ 2 :=
    (cMatOpNorm_inv_one_add_le Ω hΩ_lt1).trans (by
      rw [inv_le_comm₀ (by linarith : (0 : ℝ) < 1 - cMatOpNorm Ω) (by norm_num)]; linarith)
  have hΓ_sym : Γᵀ = Γ := by
    have hpart := lemma_3_1_part_i Ω hΩsym (δ_cut := d / 2) (by linarith) (by linarith) hΩ_op
      (fun _ => 1) (fun _ => by simp)
    simpa [Γ, Matrix.diagonal_one, Matrix.mul_one] using hpart.2.1
  have hΓ_op : cMatOpNorm Γ ≤ d := by
    calc cMatOpNorm Γ ≤ cMatOpNorm (1 + Ω)⁻¹ * cMatOpNorm Ω := cMatOpNorm_mul_le _ _
      _ ≤ 2 * (d / 2) := mul_le_mul hinv_le hΩ_op (cMatOpNorm_nonneg _) (by norm_num)
      _ = d := by ring
  have h1subΓ : 1 - Γ = (1 + Ω)⁻¹ := by
    have hmul : (1 + Ω) * (1 - Γ) = 1 := by
      rw [mul_sub, Matrix.mul_one]
      have h1 : (1 + Ω) * Γ = Ω := by
        dsimp [Γ]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      rw [h1]; abel
    calc 1 - Γ = ((1 + Ω)⁻¹ * (1 + Ω)) * (1 - Γ) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 + Ω)⁻¹ * ((1 + Ω) * (1 - Γ)) := Matrix.mul_assoc _ _ _
      _ = (1 + Ω)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hμ_eq : μ = (1 - Γ).mulVec (Ω.mulVec (fun _ => 1)) := by
    dsimp [μ, Γ]; rw [h1subΓ, Matrix.mulVec_mulVec]
  -- Bound |½ tr Log(I + Ω)| ≤ k ‖Ω‖² since tr Ω = 0!
  have htr_bd : ‖(1 / 2 : ℂ) * Matrix.trace (matLogOneAdd Ω)‖ ≤ (k : ℝ) * cMatOpNorm Ω ^ 2 := by
    rw [trace_matLogOneAdd Ω hΩ_lt1, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hsumm : Summable (fun m : ℕ => ‖(((-1 : ℂ) ^ m) / ((m + 1 : ℕ) : ℂ)) * Matrix.trace (Ω ^ (m + 1))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        ((summable_geometric_of_lt_one (cMatOpNorm_nonneg Ω) hΩ_lt1).mul_left ((k : ℝ) * cMatOpNorm Ω))
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      have htrm : ‖Matrix.trace (Ω ^ (m + 1))‖ ≤ (k : ℝ) * cMatOpNorm Ω ^ (m + 1) := by
        unfold Matrix.trace Matrix.diag
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin k, ‖(Ω ^ (m + 1)) i i‖ ≤ ∑ _i : Fin k, cMatOpNorm (Ω ^ (m + 1)) :=
              Finset.sum_le_sum fun i _ => norm_entry_le_cMatOpNorm _ i i
          _ = (k : ℝ) * cMatOpNorm (Ω ^ (m + 1)) := by simp
          _ ≤ (k : ℝ) * cMatOpNorm Ω ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (cMatOpNorm_pow_le Ω (m + 1) (Nat.succ_pos m)) (Nat.cast_nonneg _)
      have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos m)
      calc (1 / ((m + 1 : ℕ) : ℝ)) * ‖Matrix.trace (Ω ^ (m + 1))‖
          ≤ 1 * ((k : ℝ) * cMatOpNorm Ω ^ (m + 1)) := mul_le_mul h1 htrm (norm_nonneg _) zero_le_one
        _ = (k : ℝ) * cMatOpNorm Ω * cMatOpNorm Ω ^ m := by rw [one_mul, pow_succ']; ring
    have htr0 : Matrix.trace (Ω ^ 1) = 0 := by
      simp [Matrix.trace, Matrix.diag, Ω, hBdiag]
    rw [hsumm.of_norm.tsum_eq_zero_add]
    simp only [pow_zero, Nat.cast_one, div_one, one_mul, htr0, zero_add]
    have hsumm_shift : Summable (fun m : ℕ =>
        ‖(((-1 : ℂ) ^ (m + 1)) / ((m + 2 : ℕ) : ℂ)) * Matrix.trace (Ω ^ (m + 2))‖) :=
      hsumm.comp_injective (add_left_injective 1)
    have hgeom : Summable (fun m : ℕ => ((k : ℝ) * cMatOpNorm Ω ^ 2) * cMatOpNorm Ω ^ m) :=
      (summable_geometric_of_lt_one (cMatOpNorm_nonneg Ω) hΩ_lt1).mul_left _
    have hterm_le : ∀ m : ℕ, ‖(((-1 : ℂ) ^ (m + 1)) / ((m + 2 : ℕ) : ℂ)) * Matrix.trace (Ω ^ (m + 2))‖ ≤
        ((k : ℝ) * cMatOpNorm Ω ^ 2) * cMatOpNorm Ω ^ m := by
      intro m
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      have htrm : ‖Matrix.trace (Ω ^ (m + 2))‖ ≤ (k : ℝ) * cMatOpNorm Ω ^ (m + 2) := by
        unfold Matrix.trace Matrix.diag
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin k, ‖(Ω ^ (m + 2)) i i‖ ≤ ∑ _i : Fin k, cMatOpNorm (Ω ^ (m + 2)) :=
              Finset.sum_le_sum fun i _ => norm_entry_le_cMatOpNorm _ i i
          _ = (k : ℝ) * cMatOpNorm (Ω ^ (m + 2)) := by simp
          _ ≤ (k : ℝ) * cMatOpNorm Ω ^ (m + 2) :=
              mul_le_mul_of_nonneg_left (cMatOpNorm_pow_le Ω (m + 2) (by omega)) (Nat.cast_nonneg _)
      have h1 : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ m + 2))
      calc (1 / ((m + 2 : ℕ) : ℝ)) * ‖Matrix.trace (Ω ^ (m + 2))‖
          ≤ 1 * ((k : ℝ) * cMatOpNorm Ω ^ (m + 2)) := mul_le_mul h1 htrm (norm_nonneg _) zero_le_one
        _ = ((k : ℝ) * cMatOpNorm Ω ^ 2) * cMatOpNorm Ω ^ m := by rw [one_mul, pow_add]; ring
    have hle_sum : ‖∑' m : ℕ, (((-1 : ℂ) ^ (m + 1)) / ((m + 2 : ℕ) : ℂ)) * Matrix.trace (Ω ^ (m + 2))‖ ≤
        ((k : ℝ) * cMatOpNorm Ω ^ 2) * (1 - cMatOpNorm Ω)⁻¹ := by
      calc _ ≤ ∑' m : ℕ, ‖(((-1 : ℂ) ^ (m + 1)) / ((m + 2 : ℕ) : ℂ)) * Matrix.trace (Ω ^ (m + 2))‖ :=
            norm_tsum_le_tsum_norm hsumm_shift
        _ ≤ ∑' m : ℕ, ((k : ℝ) * cMatOpNorm Ω ^ 2) * cMatOpNorm Ω ^ m :=
            hsumm_shift.tsum_le_tsum hterm_le hgeom
        _ = ((k : ℝ) * cMatOpNorm Ω ^ 2) * (1 - cMatOpNorm Ω)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (cMatOpNorm_nonneg Ω) hΩ_lt1]
    have hinv2 : (1 - cMatOpNorm Ω)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    calc (1 / 2 : ℝ) * ‖∑' m : ℕ, _‖
        ≤ (1 / 2 : ℝ) * (((k : ℝ) * cMatOpNorm Ω ^ 2) * (1 - cMatOpNorm Ω)⁻¹) :=
          mul_le_mul_of_nonneg_left hle_sum (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (((k : ℝ) * cMatOpNorm Ω ^ 2) * 2) := by
          gcongr
      _ = (k : ℝ) * cMatOpNorm Ω ^ 2 := by ring
  -- Bound |½ 1ᵀ Γ 1| ≤ ‖z‖ ‖B 1‖₁ + ‖z‖² ‖B 1‖₁ * R_inf!
  have h1Γ1_bd : ‖(1 / 2 : ℂ) * ∑ i : Fin k, Γ.mulVec (fun _ => 1) i‖ ≤
      ‖z‖ * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) +
      ‖z‖ ^ 2 * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * R_inf := by
    -- Algebraic identity: Γ = Ω - Ω (1 + Ω)⁻¹ Ω!
    have hΓ_decomp : Γ = Ω - Ω * (1 + Ω)⁻¹ * Ω := by
      have h1 : (1 + Ω)⁻¹ * Ω = Ω - (1 + Ω)⁻¹ * (Ω * Ω) := by
        have h2 : (1 + Ω) * ((1 + Ω)⁻¹ * Ω + (1 + Ω)⁻¹ * (Ω * Ω)) = (1 + Ω) * Ω := by
          rw [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
            Matrix.one_mul, Matrix.one_mul, add_mul, Matrix.one_mul]
        have h3 : ((1 + Ω)⁻¹ * (1 + Ω)) * ((1 + Ω)⁻¹ * Ω + (1 + Ω)⁻¹ * (Ω * Ω)) = ((1 + Ω)⁻¹ * (1 + Ω)) * Ω := by
          simp only [Matrix.mul_assoc]
          exact congrArg ((1 + Ω)⁻¹ * ·) h2
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.one_mul] at h3
        exact eq_sub_of_add_eq h3
      have hcomm : (1 + Ω)⁻¹ * Ω = Ω * (1 + Ω)⁻¹ := by
        have h1' : (1 + Ω) * Ω = Ω * (1 + Ω) := by rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
        calc (1 + Ω)⁻¹ * Ω = (1 + Ω)⁻¹ * Ω * ((1 + Ω) * (1 + Ω)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          _ = (1 + Ω)⁻¹ * (Ω * (1 + Ω)) * (1 + Ω)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = (1 + Ω)⁻¹ * ((1 + Ω) * Ω) * (1 + Ω)⁻¹ := by rw [← h1']
          _ = ((1 + Ω)⁻¹ * (1 + Ω)) * Ω * (1 + Ω)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Ω * (1 + Ω)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      dsimp [Γ]; rw [h1, ← Matrix.mul_assoc, hcomm]
    let v : Fin k → ℂ := B.mulVec (fun _ => 1)
    have hv_apply : ∀ a : Fin k, v a = ∑ b : Fin k, B a b := fun a => by
      simp [v, Matrix.mulVec, dotProduct]
    have hsum_eq : ∑ i : Fin k, Γ.mulVec (fun _ => 1) i =
        z * (∑ a : Fin k, v a) - z ^ 2 * (dotProduct v ((1 + Ω)⁻¹.mulVec v)) := by
      have h1 : ∑ i : Fin k, Γ.mulVec (fun _ => 1) i = dotProduct (fun _ => (1 : ℂ)) (Γ.mulVec (fun _ => 1)) := by
        simp [dotProduct]
      rw [h1, hΓ_decomp, Matrix.sub_mulVec, dotProduct_sub]
      have ht1 : dotProduct (fun _ => (1 : ℂ)) (Ω.mulVec (fun _ => 1)) = z * ∑ a : Fin k, v a := by
        simp only [dotProduct, one_mul, Ω, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, v]
      have ht2 : dotProduct (fun _ => (1 : ℂ)) ((Ω * (1 + Ω)⁻¹ * Ω).mulVec (fun _ => 1)) =
          z ^ 2 * dotProduct v ((1 + Ω)⁻¹.mulVec v) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩsym]
        have hΩ1 : Ω.mulVec (fun _ => 1) = z • v := by
          ext a; simp [Ω, v, Matrix.smul_mulVec]
        rw [hΩ1, ← Matrix.mulVec_mulVec, hΩ1, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [ht1, ht2]
    rw [hsum_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hnorm1 : ‖z * ∑ a : Fin k, v a‖ ≤ ‖z‖ * ∑ a : Fin k, ‖∑ b : Fin k, B a b‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp [hv_apply])) (norm_nonneg z)
    have hnorm2 : ‖z ^ 2 * dotProduct v ((1 + Ω)⁻¹.mulVec v)‖ ≤
        2 * ‖z‖ ^ 2 * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * R_inf := by
      rw [norm_mul, norm_pow]
      have hdot : ‖dotProduct v ((1 + Ω)⁻¹.mulVec v)‖ ≤ 2 * cVecNormSq v := by
        unfold dotProduct
        have hcs : ‖∑ i : Fin k, v i * ((1 + Ω)⁻¹.mulVec v i)‖ ≤ cVecNorm v * cVecNorm ((1 + Ω)⁻¹.mulVec v) := by
          refine (norm_sum_le _ _).trans ?_
          simpa only [norm_mul, cVecNorm, cVecNormSq] using
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) (fun i => ‖(1 + Ω)⁻¹.mulVec v i‖)
        calc ‖∑ i : Fin k, v i * ((1 + Ω)⁻¹.mulVec v i)‖
            ≤ cVecNorm v * (cMatOpNorm (1 + Ω)⁻¹ * cVecNorm v) :=
              hcs.trans (mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le _ v) (cVecNorm_nonneg v))
          _ ≤ cVecNorm v * (2 * cVecNorm v) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_le (cVecNorm_nonneg v)) (cVecNorm_nonneg v)
          _ = 2 * cVecNormSq v := by rw [← cVecNorm_sq]; ring
      have hv_sq : cVecNormSq v ≤ (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * R_inf := by
        unfold cVecNormSq; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hv_apply a, sq]
        exact mul_le_mul_of_nonneg_left (hB1_inf a) (norm_nonneg _)
      calc ‖z‖ ^ 2 * ‖dotProduct v ((1 + Ω)⁻¹.mulVec v)‖
          ≤ ‖z‖ ^ 2 * (2 * ((∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * R_inf)) :=
            mul_le_mul_of_nonneg_left (hdot.trans (mul_le_mul_of_nonneg_left hv_sq (by norm_num))) (by positivity)
        _ = 2 * ‖z‖ ^ 2 * (∑ a : Fin k, ‖∑ b : Fin k, B a b‖) * R_inf := by ring
    have htri := (norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)
    have hnn1 : 0 ≤ ‖z‖ * ∑ a : Fin k, ‖∑ b : Fin k, B a b‖ :=
      mul_nonneg (norm_nonneg z) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith
  exact ⟨hΓ_sym, hΓ_op, hμ_eq, htr_bd, h1Γ1_bd⟩

/-! ### Part 3: Step 3 — Derivative Bounds, Block Pinching, 2v-Real Gaussian Realization & BBF Expansion -/

/-- Explicit derivatives of `g(w) = (1 + w) exp(-w + w^2 / 2) - 1`:
    - `g'(w) = w^2 exp(-w + w^2 / 2)`
    - `g''(w) = w (2 - w + w^2) exp(-w + w^2 / 2)`. -/
lemma hasDerivAt_gFunc (w : ℂ) :
    HasDerivAt gFunc (w ^ 2 * Complex.exp (-w + w ^ 2 / 2)) w := by
  unfold gFunc
  have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 w := by
    simpa using (hasDerivAt_id w).const_add (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => -z + z ^ 2 / 2) (-1 + w) w := by
    have ha : HasDerivAt (fun z : ℂ => -z) (-1) w := (hasDerivAt_id w).neg
    have hb : HasDerivAt (fun z : ℂ => z ^ 2 / 2) w w := by
      have h := (hasDerivAt_pow 2 w).div_const (2 : ℂ)
      convert h using 1; ring
    exact ha.add hb
  have h3 := (h1.mul h2.cexp).sub (hasDerivAt_const w (1 : ℂ))
  convert h3 using 1; ring

lemma hasDerivAt_deriv_gFunc (w : ℂ) :
    HasDerivAt (fun z : ℂ => z ^ 2 * Complex.exp (-z + z ^ 2 / 2))
      (w * (2 - w + w ^ 2) * Complex.exp (-w + w ^ 2 / 2)) w := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * w) w := by
    simpa using hasDerivAt_pow 2 w
  have h2 : HasDerivAt (fun z : ℂ => -z + z ^ 2 / 2) (-1 + w) w := by
    have ha : HasDerivAt (fun z : ℂ => -z) (-1) w := (hasDerivAt_id w).neg
    have hb : HasDerivAt (fun z : ℂ => z ^ 2 / 2) w w := by
      have h := (hasDerivAt_pow 2 w).div_const (2 : ℂ)
      convert h using 1; ring
    exact ha.add hb
  have h3 := h1.mul h2.cexp
  convert h3 using 1; ring

lemma differentiable_gFunc : Differentiable ℂ gFunc :=
  fun w => (hasDerivAt_gFunc w).differentiableAt

lemma deriv_gFunc_eq (w : ℂ) :
    deriv gFunc w = w ^ 2 * Complex.exp (-w + w ^ 2 / 2) :=
  (hasDerivAt_gFunc w).deriv

lemma iteratedDeriv_gFunc_two (w : ℂ) :
    iteratedDeriv 2 gFunc w = w * (2 - w + w ^ 2) * Complex.exp (-w + w ^ 2 / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv gFunc = fun z => z ^ 2 * Complex.exp (-z + z ^ 2 / 2) := funext deriv_gFunc_eq
  rw [hfun]
  exact (hasDerivAt_deriv_gFunc w).deriv

/-- Order-3 zero bound for `g(w)` on all of `ℂ`: `‖g(w)‖ ≤ 4 * ‖w‖^3 * exp(‖w‖^2)`. -/
lemma norm_gFunc_le (w : ℂ) :
    ‖gFunc w‖ ≤ 4 * ‖w‖ ^ 3 * Real.exp (‖w‖ ^ 2) := by
  -- Use integral form g(w) = ∫_0^1 (w^3 t^2) exp(-t w + t^2 w^2 / 2) dt!
  have hftc : gFunc w = ∫ t in (0 : ℝ)..1,
      w * ((t : ℂ) * w) ^ 2 * Complex.exp (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2) := by
    let φ : ℝ → ℂ := fun t => gFunc ((t : ℂ) * w)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt φ (w * ((t : ℂ) * w) ^ 2 * Complex.exp (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      have hc := (hasDerivAt_gFunc ((t : ℂ) * w)).comp t hlin
      exact hc.congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun t : ℝ => w * ((t : ℂ) * w) ^ 2 * Complex.exp (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2))
        volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have h0 : φ 0 = 0 := by simp [φ, gFunc]
    have h1 : φ 1 = gFunc w := by simp [φ]
    rw [h1, h0, sub_zero] at h
    exact h.symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖w * ((t : ℂ) * w) ^ 2 * Complex.exp (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2)‖ ≤
      4 * ‖w‖ ^ 3 * Real.exp (‖w‖ ^ 2) := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
      Complex.norm_exp]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hre : (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2).re ≤ 1 + ‖w‖ ^ 2 := by
      have h1 : ‖-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2‖ ≤ t * ‖w‖ + t ^ 2 * ‖w‖ ^ 2 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht0, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, mul_pow]
      have h2 : t * ‖w‖ ≤ 1 / 2 + ‖w‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
      have h3 : t ^ 2 * ‖w‖ ^ 2 / 2 ≤ ‖w‖ ^ 2 / 2 := by nlinarith [sq_nonneg ‖w‖]
      exact (Complex.re_le_norm _).trans (h1.trans (by linarith))
    have hexp : Real.exp (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2).re ≤ 4 * Real.exp (‖w‖ ^ 2) := by
      calc Real.exp (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2).re
          ≤ Real.exp (1 + ‖w‖ ^ 2) := Real.exp_le_exp.mpr hre
        _ = Real.exp 1 * Real.exp (‖w‖ ^ 2) := Real.exp_add 1 _
        _ ≤ 4 * Real.exp (‖w‖ ^ 2) := by
            have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
            exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    have hpow : ‖w‖ * (t * ‖w‖) ^ 2 ≤ ‖w‖ ^ 3 := by
      rw [mul_pow]; nlinarith [pow_nonneg (norm_nonneg w) 3]
    calc ‖w‖ * (t * ‖w‖) ^ 2 * Real.exp (-((t : ℂ) * w) + ((t : ℂ) * w) ^ 2 / 2).re
        ≤ ‖w‖ ^ 3 * (4 * Real.exp (‖w‖ ^ 2)) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (norm_nonneg w) 3)
      _ = 4 * ‖w‖ ^ 3 * Real.exp (‖w‖ ^ 2) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * ‖w‖ ^ 3 * Real.exp (‖w‖ ^ 2)) hbd
  simpa using hint_le

/-- Elementary factorial bound: `m! ≤ m^m` for all `m ≥ 1`, hence `m! / m^{m/2} ≤ √(m!)`. -/
lemma factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hmono : m ^ m ≤ (m + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ m) m
    exact Nat.mul_le_mul_left (m + 1) (ih.trans hmono)

/-- **Uniform derivative bound (`eq:ga-deriv-bound`)**:
    for an explicit absolute constant `C₁ := 32`, for EVERY `d ∈ (0, 1/4]`, EVERY shift `μ_a : ℂ`
    with `‖μ_a‖ ≤ √d`, EVERY `m : ℕ`, and EVERY `x : ℂ`:
    `‖iteratedDeriv m (fun z => gFunc (μ_a + z)) x‖ ≤ C₁ ^ (m + 1) * √(m!) * (‖x‖ + √d) ^ (3 - m) * exp(2 * ‖x‖^2)`.
    (Note: in `ℕ`, `3 - m = max(3 - m, 0)` automatically!) -/
theorem ga_deriv_bound {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1 / 4)
    {μ_a : ℂ} (hμ : ‖μ_a‖ ≤ Real.sqrt d) (m : ℕ) (x : ℂ) :
    ‖iteratedDeriv m (fun z : ℂ => gFunc (μ_a + z)) x‖ ≤
      (32 : ℝ) ^ (m + 1) * Real.sqrt (m.factorial : ℝ) *
      (‖x‖ + Real.sqrt d) ^ (3 - m) * Real.exp (2 * ‖x‖ ^ 2) := by
  have hshift : iteratedDeriv m (fun z : ℂ => gFunc (μ_a + z)) x = iteratedDeriv m gFunc (μ_a + x) := by
    have hfun : (fun z : ℂ => gFunc (μ_a + z)) = fun z => gFunc (z + μ_a) := funext fun z => by rw [add_comm]
    rw [hfun, iteratedDeriv_comp_add_const, add_comm]
  have hsd_le : Real.sqrt d ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hd_le
  have hw_le : ‖μ_a + x‖ ≤ ‖x‖ + Real.sqrt d := (norm_add_le _ _).trans (by linarith)
  have hw_sq : ‖μ_a + x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 1 / 2 := by
    have h1 : ‖μ_a + x‖ ^ 2 ≤ (‖x‖ + Real.sqrt d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
    have h2 : (‖x‖ + Real.sqrt d) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * (Real.sqrt d) ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - Real.sqrt d)]
    rw [Real.sq_sqrt hd_pos.le] at h2
    linarith
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  match m with
  | 0 =>
    rw [hshift, iteratedDeriv_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, mul_one, Nat.sub_zero, zero_add, pow_one]
    calc ‖gFunc (μ_a + x)‖ ≤ 4 * ‖μ_a + x‖ ^ 3 * Real.exp (‖μ_a + x‖ ^ 2) := norm_gFunc_le _
      _ ≤ 4 * (‖x‖ + Real.sqrt d) ^ 3 * Real.exp (2 * ‖x‖ ^ 2 + 1 / 2) := by
          gcongr
      _ = (4 * Real.exp (1 / 2)) * (‖x‖ + Real.sqrt d) ^ 3 * Real.exp (2 * ‖x‖ ^ 2) := by
          rw [Real.exp_add]; ring
      _ ≤ 32 * (‖x‖ + Real.sqrt d) ^ 3 * Real.exp (2 * ‖x‖ ^ 2) := by
          gcongr; linarith
  | 1 =>
    rw [hshift, iteratedDeriv_one, deriv_gFunc_eq]
    simp only [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, mul_one, norm_mul, norm_pow, Complex.norm_exp]
    have hre : (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re ≤ 1 / 2 + ‖μ_a + x‖ ^ 2 := by
      have h1 : ‖-(μ_a + x) + (μ_a + x) ^ 2 / 2‖ ≤ ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have h2 : ‖μ_a + x‖ ≤ 1 / 2 + ‖μ_a + x‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖μ_a + x‖ - 1)]
      exact (Complex.re_le_norm _).trans (h1.trans (by linarith))
    have hexp : Real.exp (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re ≤ 4 * Real.exp (2 * ‖x‖ ^ 2) := by
      calc Real.exp (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re
          ≤ Real.exp (1 + 2 * ‖x‖ ^ 2) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (2 * ‖x‖ ^ 2) := Real.exp_add 1 _
        _ ≤ 4 * Real.exp (2 * ‖x‖ ^ 2) := by
            gcongr; linarith [Real.exp_one_lt_d9]
    calc ‖μ_a + x‖ ^ 2 * Real.exp (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re
        ≤ (‖x‖ + Real.sqrt d) ^ 2 * (4 * Real.exp (2 * ‖x‖ ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) hexp (Real.exp_pos _).le (by positivity)
      _ ≤ (32 : ℝ) ^ (1 + 1) * (‖x‖ + Real.sqrt d) ^ (3 - 1) * Real.exp (2 * ‖x‖ ^ 2) := by
          simp only [show 3 - 1 = 2 by rfl]
          have h4 : (4 : ℝ) ≤ (32 : ℝ) ^ (1 + 1) := by norm_num
          have hnn : 0 ≤ (‖x‖ + Real.sqrt d) ^ 2 * Real.exp (2 * ‖x‖ ^ 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_right h4 hnn
          linarith
  | 2 =>
    rw [hshift, iteratedDeriv_gFunc_two]
    simp only [Nat.factorial_two, Nat.cast_ofNat, norm_mul, Complex.norm_exp]
    have hre : (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re ≤ 1 / 2 + ‖μ_a + x‖ ^ 2 := by
      have h1 : ‖-(μ_a + x) + (μ_a + x) ^ 2 / 2‖ ≤ ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have h2 : ‖μ_a + x‖ ≤ 1 / 2 + ‖μ_a + x‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖μ_a + x‖ - 1)]
      exact (Complex.re_le_norm _).trans (h1.trans (by linarith))
    have hpoly : ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ ≤ 3 * Real.exp (‖μ_a + x‖ ^ 2 / 2) := by
      have h1 : ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ ≤ 2 + ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 := by
        calc ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖
            ≤ ‖2 - (μ_a + x)‖ + ‖(μ_a + x) ^ 2‖ := norm_add_le _ _
          _ ≤ (‖(2 : ℂ)‖ + ‖μ_a + x‖) + ‖μ_a + x‖ ^ 2 := by
              rw [norm_pow]; gcongr; exact norm_sub_le _ _
          _ = 2 + ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 := by norm_num
      have h2 : 2 + ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 ≤ 3 * (1 + ‖μ_a + x‖ ^ 2 / 2) := by
        nlinarith [sq_nonneg (‖μ_a + x‖ - 1)]
      have h3 : 1 + ‖μ_a + x‖ ^ 2 / 2 ≤ Real.exp (‖μ_a + x‖ ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (‖μ_a + x‖ ^ 2 / 2)]
      linarith
    -- Wait: with 3/2 * ‖μ_a + x‖^2 we'd get 3 * ‖x‖^2, so keep exp(1/2 * ‖μ_a+x‖^2 + ‖μ_a+x‖) ≤ C exp(2 ‖x‖^2)!
    have hquad_exp : ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ * Real.exp (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re ≤
        100 * Real.exp (2 * ‖x‖ ^ 2) := by
      have h1 : ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ ≤ 3 + (3 / 2 : ℝ) * ‖μ_a + x‖ ^ 2 := by
        have ha : ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ ≤ 2 + ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 := by
          calc ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖
              ≤ ‖2 - (μ_a + x)‖ + ‖(μ_a + x) ^ 2‖ := norm_add_le _ _
            _ ≤ (‖(2 : ℂ)‖ + ‖μ_a + x‖) + ‖μ_a + x‖ ^ 2 := by rw [norm_pow]; gcongr; exact norm_sub_le _ _
            _ = 2 + ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 := by norm_num
        nlinarith [sq_nonneg (‖μ_a + x‖ - 1)]
      have h2 : 3 + (3 / 2 : ℝ) * ‖μ_a + x‖ ^ 2 ≤ 12 * Real.exp ((1 / 4 : ℝ) * ‖μ_a + x‖ ^ 2) := by
        have := Real.add_one_le_exp ((1 / 4 : ℝ) * ‖μ_a + x‖ ^ 2)
        nlinarith [sq_nonneg ‖μ_a + x‖]
      have hre2 : (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re ≤ 1 + (3 / 4 : ℝ) * ‖μ_a + x‖ ^ 2 := by
        have ha : ‖-(μ_a + x) + (μ_a + x) ^ 2 / 2‖ ≤ ‖μ_a + x‖ + ‖μ_a + x‖ ^ 2 / 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        have hb : ‖μ_a + x‖ ≤ 1 + (1 / 4 : ℝ) * ‖μ_a + x‖ ^ 2 := by nlinarith [sq_nonneg (‖μ_a + x‖ - 2)]
        exact (Complex.re_le_norm _).trans (ha.trans (by linarith))
      calc ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ * Real.exp (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re
          ≤ (12 * Real.exp ((1 / 4 : ℝ) * ‖μ_a + x‖ ^ 2)) * Real.exp (1 + (3 / 4 : ℝ) * ‖μ_a + x‖ ^ 2) :=
            mul_le_mul (h1.trans h2) (Real.exp_le_exp.mpr hre2) (Real.exp_pos _).le (by positivity)
        _ = 12 * Real.exp (1 + ‖μ_a + x‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 12 * Real.exp (3 / 2 + 2 * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ = (12 * Real.exp 1 * Real.exp (1 / 2)) * Real.exp (2 * ‖x‖ ^ 2) := by
            rw [show (3 / 2 : ℝ) + 2 * ‖x‖ ^ 2 = (1 + 1 / 2) + 2 * ‖x‖ ^ 2 by ring,
              Real.exp_add, Real.exp_add]; ring
        _ ≤ 100 * Real.exp (2 * ‖x‖ ^ 2) := by
            have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have hc : 12 * Real.exp 1 * Real.exp (1 / 2) ≤ 100 := by
              nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2 : ℝ)]
            exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc ‖μ_a + x‖ * ‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ * Real.exp (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re
        = ‖μ_a + x‖ * (‖2 - (μ_a + x) + (μ_a + x) ^ 2‖ * Real.exp (-(μ_a + x) + (μ_a + x) ^ 2 / 2).re) := by ring
      _ ≤ (‖x‖ + Real.sqrt d) * (100 * Real.exp (2 * ‖x‖ ^ 2)) :=
          mul_le_mul hw_le hquad_exp (by positivity) (by positivity)
      _ ≤ (32 : ℝ) ^ (2 + 1) * Real.sqrt 2 * (‖x‖ + Real.sqrt d) ^ (3 - 2) * Real.exp (2 * ‖x‖ ^ 2) := by
          have hc : (100 : ℝ) ≤ (32 : ℝ) ^ (2 + 1) * Real.sqrt 2 := by
            have h32 : (32 : ℝ) ^ (2 + 1) = 32768 := by norm_num
            rw [h32]; linarith
          simp only [show 3 - 2 = 1 by rfl, pow_one]
          have hnn : 0 ≤ (‖x‖ + Real.sqrt d) * Real.exp (2 * ‖x‖ ^ 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hc hnn
          linarith
  | m + 3 =>
    set n := m + 3
    have hn_pos : 0 < n := by omega
    have hn_ge3 : 3 ≤ n := by omega
    have hsub0 : 3 - n = 0 := by omega
    rw [hsub0, pow_zero, mul_one]
    -- Cauchy estimate on circle |ζ - x| = √n!
    let R_c : ℝ := Real.sqrt (n : ℝ)
    have hRc_pos : 0 < R_c := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hRc_sq : R_c ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsphere_bd : ∀ ζ ∈ Metric.sphere x R_c,
        ‖gFunc (μ_a + ζ)‖ ≤ (32 : ℝ) ^ (n + 1) * Real.exp (2 * ‖x‖ ^ 2) := by
      intro ζ hζ
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      set u := μ_a + ζ
      have hu_le : ‖u‖ ≤ ‖x‖ + R_c + 1 / 2 := by
        have h1 : ‖ζ‖ ≤ ‖x‖ + R_c := by
          calc ‖ζ‖ = ‖(ζ - x) + x‖ := by ring_nf
            _ ≤ ‖ζ - x‖ + ‖x‖ := norm_add_le _ _
            _ = R_c + ‖x‖ := by rw [hζ]
            _ = ‖x‖ + R_c := add_comm _ _
        calc ‖μ_a + ζ‖ ≤ ‖μ_a‖ + ‖ζ‖ := norm_add_le _ _
          _ ≤ 1 / 2 + (‖x‖ + R_c) := by linarith
          _ = ‖x‖ + R_c + 1 / 2 := by ring
      have hu_sq : ‖u‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 4 * (n : ℝ) + 1 := by
        have h1 : ‖u‖ ^ 2 ≤ (‖x‖ + (R_c + 1 / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        have h2 : (‖x‖ + (R_c + 1 / 2)) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * (R_c + 1 / 2) ^ 2 := by
          nlinarith [sq_nonneg (‖x‖ - (R_c + 1 / 2))]
        have h3 : 2 * (R_c + 1 / 2) ^ 2 ≤ 4 * R_c ^ 2 + 1 := by
          nlinarith [sq_nonneg (R_c - 1 / 2)]
        rw [hRc_sq] at h3
        linarith
      -- Bound ‖gFunc u‖ ≤ 1 + (1 + ‖u‖) exp(‖u‖ + ‖u‖^2 / 2) ≤ 2 exp(2 ‖u‖ + ‖u‖^2 / 2) ≤ 2 exp(‖u‖^2 + 2)!
      have hg_u : ‖gFunc u‖ ≤ 2 * Real.exp (‖u‖ ^ 2 + 2) := by
        dsimp [gFunc]
        have h1 : ‖(1 + u) * Complex.exp (-u + u ^ 2 / 2) - 1‖ ≤
            (1 + ‖u‖) * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) + 1 := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
          rw [norm_mul, Complex.norm_exp]
          have h1u : ‖1 + u‖ ≤ 1 + ‖u‖ := by simpa using norm_add_le (1 : ℂ) u
          have hre : (-u + u ^ 2 / 2).re ≤ ‖u‖ + ‖u‖ ^ 2 / 2 := by
            refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
            rw [norm_neg, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
          exact mul_le_mul h1u (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
        have h2 : (1 + ‖u‖) * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) ≤ Real.exp (‖u‖ ^ 2 + 2) := by
          have ha : 1 + ‖u‖ ≤ Real.exp ‖u‖ := by linarith [Real.add_one_le_exp ‖u‖]
          calc (1 + ‖u‖) * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2)
              ≤ Real.exp ‖u‖ * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
            _ = Real.exp (2 * ‖u‖ + ‖u‖ ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (‖u‖ ^ 2 + 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖u‖ - 2)])
        have h3 : (1 : ℝ) ≤ Real.exp (‖u‖ ^ 2 + 2) := Real.one_le_exp (by positivity)
        linarith
      -- 2 * exp(4 n + 3) ≤ 32^(n + 1) since exp 4 < 60? Wait: exp 4 ≈ 54.6 > 32!
      -- Use tighter bound: ‖u‖^2 / 2 + 2 ‖u‖ ≤ 2 ‖x‖^2 + (5/2) n + 4!
      -- Let's check: ‖u‖ ≤ ‖x‖ + R_c + 1/2, so:
      --   ½ ‖u‖^2 + 2 ‖u‖ ≤ ½ (2 ‖x‖^2 + 4 n + 1) + 2 (‖x‖ + √n + 1/2)
      --                    = ‖x‖^2 + 2 n + 1/2 + 2 ‖x‖ + 2 √n + 1
      --                    ≤ (‖x‖^2 + 2 ‖x‖) + 2 n + 2 √n + 3/2
      --                    ≤ 2 ‖x‖^2 + 1 + 2 n + (n + 1) + 3/2 = 2 ‖x‖^2 + 3 n + 7/2!
      -- And e^3 ≈ 20.085 < 32, and 2 * e^{7/2} ≈ 66.2? Wait: e^3 * 2 * e^{1/2} = 2 e^{3.5} ≈ 66.2, and 32^(n+1) = 32 * 32^n!
      -- For n ≥ 3: (32 / e^3)^n ≥ (32/21)^3 > 3.5, and 32 * 3.5 = 112 > 66.2!!
      -- EVEN SIMPLER: 2 * e^{3.5} ≤ 32 * (32/22)^3, or just bound 2 ‖u‖ + ½ ‖u‖^2 ≤ 2 ‖x‖^2 + 2.5 n + 3.5?
      -- Wait: check ½ (‖x‖ + √n + 1/2)^2 + 2 (‖x‖ + √n + 1/2):
      --   (‖x‖ + (√n + 1/2))^2 ≤ 3 ‖x‖^2 + (3/2) (√n + 1/2)^2!  (since 2ab ≤ 2a^2 + ½ b^2!)
      --   SO ½ (‖x‖ + √n + 1/2)^2 ≤ (3/2) ‖x‖^2 + (3/4)(√n + 1/2)^2 ≤ (3/2) ‖x‖^2 + (3/2) n + 3/8!
      --   And 2 ‖x‖ ≤ ½ ‖x‖^2 + 2!
      --   And 2 √n ≤ n/2 + 2!
      --   TOTAL: (3/2 + 1/2) ‖x‖^2 + (3/2 + 1/2) n + (3/8 + 2 + 2 + 1) = 2 ‖x‖^2 + 2 n + 5.375!
      --   Wait: e^2 < 8, and 2 * e^{5.375} ≤ 2 * 3^{5.5} ... even better, e^2 < 8, 2 * e^{6} < 2 * 3^6 = 1458,
      --   and for n ≥ 3: 32^{n+1} / 8^n = 32 * 4^n ≥ 32 * 64 = 2048 > 1458!!
      --   OH!! 32 * 4^3 = 2048 > 1458 = 2 * 3^6 > 2 * e^6!! THAT'S 100% ELEMENTARY RATIONAL ARITHMETIC!!
      have htight : 2 * ‖u‖ + ‖u‖ ^ 2 / 2 ≤ 2 * ‖x‖ ^ 2 + 2 * (n : ℝ) + 6 := by
        have hsq1 : (‖x‖ + (R_c + 1 / 2)) ^ 2 ≤ 3 * ‖x‖ ^ 2 + (3 / 2 : ℝ) * (R_c + 1 / 2) ^ 2 := by
          nlinarith [sq_nonneg (2 * ‖x‖ - (R_c + 1 / 2))]
        have hsq2 : (R_c + 1 / 2) ^ 2 ≤ 2 * R_c ^ 2 + 1 / 2 := by
          nlinarith [sq_nonneg (R_c - 1 / 2)]
        have hu_sq2 : ‖u‖ ^ 2 / 2 ≤ (3 / 2 : ℝ) * ‖x‖ ^ 2 + (3 / 2 : ℝ) * (n : ℝ) + 3 / 8 := by
          have hle : ‖u‖ ^ 2 ≤ (‖x‖ + (R_c + 1 / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
          rw [hRc_sq] at hsq2
          linarith
        have h2x : 2 * ‖x‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖x‖ - 2)]
        have h2R : 2 * R_c ≤ (1 / 2 : ℝ) * (n : ℝ) + 2 := by
          have h := sq_nonneg (R_c - 2)
          nlinarith [hRc_sq]
        linarith
      have hgu_tight : ‖gFunc u‖ ≤ 2 * Real.exp (2 * ‖x‖ ^ 2 + 2 * (n : ℝ) + 6) := by
        dsimp [gFunc]
        have h1 : ‖(1 + u) * Complex.exp (-u + u ^ 2 / 2) - 1‖ ≤
            (1 + ‖u‖) * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) + 1 := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
          rw [norm_mul, Complex.norm_exp]
          have h1u : ‖1 + u‖ ≤ 1 + ‖u‖ := by simpa using norm_add_le (1 : ℂ) u
          have hre : (-u + u ^ 2 / 2).re ≤ ‖u‖ + ‖u‖ ^ 2 / 2 := by
            refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
            rw [norm_neg, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
          exact mul_le_mul h1u (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
        have h2 : (1 + ‖u‖) * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) ≤ Real.exp (2 * ‖x‖ ^ 2 + 2 * (n : ℝ) + 6) := by
          have ha : 1 + ‖u‖ ≤ Real.exp ‖u‖ := by linarith [Real.add_one_le_exp ‖u‖]
          calc (1 + ‖u‖) * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2)
              ≤ Real.exp ‖u‖ * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
            _ = Real.exp (2 * ‖u‖ + ‖u‖ ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (2 * ‖x‖ ^ 2 + 2 * (n : ℝ) + 6) := Real.exp_le_exp.mpr htight
        have h3 : (1 : ℝ) ≤ Real.exp (2 * ‖x‖ ^ 2 + 2 * (n : ℝ) + 6) := Real.one_le_exp (by positivity)
        linarith
      have hconst_le : 2 * Real.exp (2 * (n : ℝ) + 6) ≤ (32 : ℝ) ^ (n + 1) := by
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have he2 : Real.exp 2 ≤ 8 := by
          have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
          have h2 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos 1]
        have he6 : Real.exp 6 ≤ 729 := by
          have h1 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [h1]; exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 6).trans (by norm_num)
        have he2n : Real.exp (2 * (n : ℝ)) ≤ (8 : ℝ) ^ n := by
          rw [show (2 : ℝ) * (n : ℝ) = (n : ℕ) * (2 : ℝ) by ring, Real.exp_natCast_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 2).le he2 n
        have h4n : (64 : ℝ) ≤ (4 : ℝ) ^ n := by
          calc (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
            _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_ge3
        calc 2 * Real.exp (2 * (n : ℝ) + 6)
            = 2 * Real.exp 6 * Real.exp (2 * (n : ℝ)) := by rw [Real.exp_add]; ring
          _ ≤ 2 * 729 * (8 : ℝ) ^ n := by gcongr
          _ ≤ (32 * (4 : ℝ) ^ n) * (8 : ℝ) ^ n := by
              refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (32 : ℝ) ^ (n + 1) := by
              rw [mul_assoc, ← mul_pow, show (4 : ℝ) * 8 = 32 by norm_num, ← pow_succ']
      calc ‖gFunc u‖ ≤ 2 * Real.exp (2 * ‖x‖ ^ 2 + 2 * (n : ℝ) + 6) := hgu_tight
        _ = (2 * Real.exp (2 * (n : ℝ) + 6)) * Real.exp (2 * ‖x‖ ^ 2) := by
            rw [show 2 * ‖x‖ ^ 2 + 2 * (n : ℝ) + 6 = (2 * (n : ℝ) + 6) + 2 * ‖x‖ ^ 2 by ring,
              Real.exp_add]; ring
        _ ≤ (32 : ℝ) ^ (n + 1) * Real.exp (2 * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hconst_le (Real.exp_pos _).le
    have hdiff_shift : Differentiable ℂ (fun z : ℂ => gFunc (μ_a + z)) := fun z =>
      (differentiable_gFunc (μ_a + z)).comp z ((differentiableAt_const μ_a).add differentiableAt_id)
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (n := n) (c := x) (R := R_c) (C := (32 : ℝ) ^ (n + 1) * Real.exp (2 * ‖x‖ ^ 2))
      hRc_pos hdiff_shift.diffContOnCl hsphere_bd
    -- Bound n! / R_c^n ≤ √(n!) using n! ≤ n^n!
    have hfac_div : (n.factorial : ℝ) / R_c ^ n ≤ Real.sqrt (n.factorial : ℝ) := by
      have hR_pow_pos : 0 < R_c ^ n := pow_pos hRc_pos n
      rw [div_le_iff₀ hR_pow_pos]
      have hsq : ((n.factorial : ℝ)) ^ 2 ≤ (Real.sqrt (n.factorial : ℝ) * R_c ^ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul, hRc_sq]
        have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow_self n
        rw [sq]; exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      exact le_of_sq_le_sq hsq (by positivity)
    calc ‖iteratedDeriv n (fun z : ℂ => gFunc (μ_a + z)) x‖
        ≤ (n.factorial : ℝ) * ((32 : ℝ) ^ (n + 1) * Real.exp (2 * ‖x‖ ^ 2)) / R_c ^ n := hcauchy
      _ = ((n.factorial : ℝ) / R_c ^ n) * ((32 : ℝ) ^ (n + 1) * Real.exp (2 * ‖x‖ ^ 2)) := by ring
      _ ≤ Real.sqrt (n.factorial : ℝ) * ((32 : ℝ) ^ (n + 1) * Real.exp (2 * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hfac_div (by positivity)
      _ = (32 : ℝ) ^ (n + 1) * Real.sqrt (n.factorial : ℝ) * Real.exp (2 * ‖x‖ ^ 2) := by ring

/-- Block pinching `blockPinch C A` keeps entries within `C × C` and `Cᶜ × Cᶜ` and zeros cross entries. -/
def blockPinch {k : ℕ} (C : Finset (Fin k)) (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if (i ∈ C ↔ j ∈ C) then A i j else 0

lemma blockPinch_symm {k : ℕ} (C : Finset (Fin k)) {A : Matrix (Fin k) (Fin k) ℂ} (hA : Aᵀ = A) :
    (blockPinch C A)ᵀ = blockPinch C A := by
  ext i j
  simp only [Matrix.transpose_apply, blockPinch, Matrix.of_apply]
  have hji : A j i = A i j := by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply] using this
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [hi, hj, hji]

/-- Block pinching is an operator-norm contraction: `cMatOpNorm (blockPinch C A) ≤ cMatOpNorm A`. -/
theorem cMatOpNorm_blockPinch_le {k : ℕ} (C : Finset (Fin k)) (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (blockPinch C A) ≤ cMatOpNorm A := by
  refine cMatOpNorm_le_of_mulVec _ (cMatOpNorm_nonneg A) fun v => ?_
  let v₁ : Fin k → ℂ := fun i => if i ∈ C then v i else 0
  let v₂ : Fin k → ℂ := fun i => if i ∉ C then v i else 0
  have hrow : ∀ i : Fin k,
      (blockPinch C A).mulVec v i = if i ∈ C then A.mulVec v₁ i else A.mulVec v₂ i := by
    intro i
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct, blockPinch, Matrix.of_apply, v₁]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ C <;> simp [hj]
    · simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct, blockPinch, Matrix.of_apply, v₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ C <;> simp [hj]
  have hsum_split : ∑ i : Fin k, ‖(blockPinch C A).mulVec v i‖ ^ 2 ≤
      cVecNormSq (A.mulVec v₁) + cVecNormSq (A.mulVec v₂) := by
    unfold cVecNormSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hrow i]
    split_ifs
    · linarith [sq_nonneg ‖A.mulVec v₂ i‖]
    · linarith [sq_nonneg ‖A.mulVec v₁ i‖]
  have hv1_le : cVecNormSq (A.mulVec v₁) ≤ cMatOpNorm A ^ 2 * cVecNormSq v₁ := by
    rw [← cVecNorm_sq, ← cVecNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (cVecNorm_nonneg _) (cVecNorm_mulVec_le A v₁) 2
  have hv2_le : cVecNormSq (A.mulVec v₂) ≤ cMatOpNorm A ^ 2 * cVecNormSq v₂ := by
    rw [← cVecNorm_sq, ← cVecNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (cVecNorm_nonneg _) (cVecNorm_mulVec_le A v₂) 2
  have hv_pyth : cVecNormSq v₁ + cVecNormSq v₂ = ∑ i : Fin k, ‖v i‖ ^ 2 := by
    unfold cVecNormSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C <;> simp [v₁, v₂, hi]
  have hsq : cVecNormSq ((blockPinch C A).mulVec v) ≤ cMatOpNorm A ^ 2 * cVecNormSq v := by
    calc cVecNormSq ((blockPinch C A).mulVec v)
        ≤ cVecNormSq (A.mulVec v₁) + cVecNormSq (A.mulVec v₂) := hsum_split
      _ ≤ cMatOpNorm A ^ 2 * cVecNormSq v₁ + cMatOpNorm A ^ 2 * cVecNormSq v₂ := add_le_add hv1_le hv2_le
      _ = cMatOpNorm A ^ 2 * (cVecNormSq v₁ + cVecNormSq v₂) := by ring
      _ = cMatOpNorm A ^ 2 * cVecNormSq v := by rw [hv_pyth]; rfl
  unfold cVecNorm
  rw [← Real.sqrt_sq (mul_nonneg (cMatOpNorm_nonneg A) (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt (cVecNormSq_nonneg v)]
  exact Real.sqrt_le_sqrt hsq

/-- Convex interpolation `interpCov C s A = s A + (1 - s) blockPinch C A` for `s ∈ [0, 1]`. -/
noncomputable def interpCov {k : ℕ} (C : Finset (Fin k)) (s : ℝ)
    (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  (s : ℂ) • A + ((1 - s : ℝ) : ℂ) • blockPinch C A

lemma interpCov_symm {k : ℕ} (C : Finset (Fin k)) (s : ℝ) {A : Matrix (Fin k) (Fin k) ℂ} (hA : Aᵀ = A) :
    (interpCov C s A)ᵀ = interpCov C s A := by
  dsimp [interpCov]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hA, blockPinch_symm C hA]

lemma cMatOpNorm_interpCov_le {k : ℕ} (C : Finset (Fin k)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    cMatOpNorm (interpCov C s A) ≤ cMatOpNorm A := by
  dsimp [interpCov]
  calc cMatOpNorm ((s : ℂ) • A + ((1 - s : ℝ) : ℂ) • blockPinch C A)
      ≤ cMatOpNorm ((s : ℂ) • A) + cMatOpNorm (((1 - s : ℝ) : ℂ) • blockPinch C A) := cMatOpNorm_add_le _ _
    _ = s * cMatOpNorm A + (1 - s) * cMatOpNorm (blockPinch C A) := by
        rw [cMatOpNorm_smul, cMatOpNorm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by linarith)]
    _ ≤ s * cMatOpNorm A + (1 - s) * cMatOpNorm A := by
        have hbp := cMatOpNorm_blockPinch_le C A
        nlinarith
    _ = cMatOpNorm A := by ring

/-- The `2v × 2v` real symmetric covariance matrix
    `V(Sig, d) = d I_{2v} + ½ [[Re Sig, Im Sig], [Im Sig, -Re Sig]]` on `Fin v ⊕ Fin v`
    used to realize a complex symmetric Gaussian `ξ ~ N_ℂ(0, Sig)` as `ζ = X + i Y` with `(X, Y) ~ N_ℝ(0, V)`. -/
noncomputable def realCov2v {v : ℕ} (Sig : Matrix (Fin v) (Fin v) ℂ) (d : ℝ) :
    Matrix (Fin v ⊕ Fin v) (Fin v ⊕ Fin v) ℝ :=
  Matrix.of fun p q =>
    (if p = q then d else 0) +
    match p, q with
    | Sum.inl i, Sum.inl j => (1 / 2 : ℝ) * (Sig i j).re
    | Sum.inl i, Sum.inr j => (1 / 2 : ℝ) * (Sig i j).im
    | Sum.inr i, Sum.inl j => (1 / 2 : ℝ) * (Sig i j).im
    | Sum.inr i, Sum.inr j => -(1 / 2 : ℝ) * (Sig i j).re

/-- `realCov2v Sig d` is real symmetric whenever `Sigᵀ = Sig`, and satisfies
    `½ d ‖w‖² ≤ wᵀ V w ≤ (3/2) d ‖w‖²` whenever `cMatOpNorm Sig ≤ d`. -/
lemma realCov2v_symm_and_bounds {v : ℕ} (Sig : Matrix (Fin v) (Fin v) ℂ) (hSig : Sigᵀ = Sig)
    {d : ℝ} (_hd_pos : 0 < d) (hSig_op : cMatOpNorm Sig ≤ d) :
    (realCov2v Sig d).IsHermitian ∧
    (∀ w : Fin v ⊕ Fin v → ℝ,
      (d / 2) * (∑ p : Fin v ⊕ Fin v, (w p) ^ 2) ≤
        dotProduct w ((realCov2v Sig d).mulVec w) ∧
      dotProduct w ((realCov2v Sig d).mulVec w) ≤
        (3 * d / 2) * (∑ p : Fin v ⊕ Fin v, (w p) ^ 2)) := by
  have hSigji : ∀ i j : Fin v, Sig j i = Sig i j := fun i j => by
    have := congr_fun (congr_fun hSig i) j
    simpa [Matrix.transpose_apply] using this
  have hsym : (realCov2v Sig d).IsHermitian := by
    rw [Matrix.IsHermitian]; ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, realCov2v, Matrix.of_apply]
    cases p <;> cases q <;> simp [eq_comm, hSigji]
  refine ⟨hsym, fun w => ?_⟩
  let x : Fin v → ℝ := fun i => w (Sum.inl i)
  let y : Fin v → ℝ := fun i => w (Sum.inr i)
  let z : Fin v → ℂ := fun i => (x i : ℂ) + Complex.I * (y i : ℂ)
  let zbar : Fin v → ℂ := fun i => (x i : ℂ) - Complex.I * (y i : ℂ)
  have hnorm_sum : ∑ p : Fin v ⊕ Fin v, (w p) ^ 2 = cVecNormSq z := by
    rw [Fintype.sum_sum_type]
    unfold cVecNormSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [x, y, z]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hzbar_sq : cVecNormSq zbar = cVecNormSq z := by
    unfold cVecNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [z, zbar]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
  -- Exact identity: wᵀ (realCov2v Sig d) w = d ‖z‖² + ½ Re(∑ i j, z i * Sig i j * zbar j) ... wait:
  -- Check: Re((x_i - i y_i) (a + i b) (x_j - i y_j)) = Re((a + i b)((x_i x_j - y_i y_j) - i(x_i y_j + y_i x_j)))
  --       = a (x_i x_j - y_i y_j) + b (x_i y_j + y_i x_j)!!
  have hquad_eq : dotProduct w ((realCov2v Sig d).mulVec w) =
      d * cVecNormSq z + (1 / 2 : ℝ) * (∑ i : Fin v, ∑ j : Fin v, zbar i * Sig i j * zbar j).re := by
    have hexp1 : dotProduct w ((realCov2v Sig d).mulVec w) =
        d * (∑ p : Fin v ⊕ Fin v, (w p) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin v, ∑ j : Fin v,
          ((Sig i j).re * (x i * x j - y i * y j) + (Sig i j).im * (x i * y j + y i * x j))) := by
      -- Split diagonal d term and Sig term!
      have hdiag : ∀ p : Fin v ⊕ Fin v,
          (∑ q : Fin v ⊕ Fin v, w p * ((if p = q then d else 0) * w q)) = d * (w p) ^ 2 := fun p => by
        rw [Finset.sum_eq_single p]
        · simp [sq]; ring
        · intro q _ hqp; simp [Ne.symm hqp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hfull : dotProduct w ((realCov2v Sig d).mulVec w) =
          (∑ p : Fin v ⊕ Fin v, d * (w p) ^ 2) +
          (∑ i : Fin v, ∑ j : Fin v,
            (1 / 2 : ℝ) * ((Sig i j).re * (x i * x j - y i * y j) + (Sig i j).im * (x i * y j + y i * x j))) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, realCov2v, Matrix.of_apply]
        have hsep : ∀ p : Fin v ⊕ Fin v,
            (∑ q : Fin v ⊕ Fin v, w p * (((if p = q then d else 0) +
              match p, q with
              | Sum.inl i, Sum.inl j => (1 / 2 : ℝ) * (Sig i j).re
              | Sum.inl i, Sum.inr j => (1 / 2 : ℝ) * (Sig i j).im
              | Sum.inr i, Sum.inl j => (1 / 2 : ℝ) * (Sig i j).im
              | Sum.inr i, Sum.inr j => -(1 / 2 : ℝ) * (Sig i j).re) * w q)) =
            d * (w p) ^ 2 +
            (∑ q : Fin v ⊕ Fin v, w p * ((match p, q with
              | Sum.inl i, Sum.inl j => (1 / 2 : ℝ) * (Sig i j).re
              | Sum.inl i, Sum.inr j => (1 / 2 : ℝ) * (Sig i j).im
              | Sum.inr i, Sum.inl j => (1 / 2 : ℝ) * (Sig i j).im
              | Sum.inr i, Sum.inr j => -(1 / 2 : ℝ) * (Sig i j).re) * w q)) := fun p => by
          rw [← hdiag p, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
        simp_rw [hsep, Finset.sum_add_distrib]
        congr 1
        rw [Fintype.sum_sum_type]
        simp_rw [Fintype.sum_sum_type]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [x, y]; ring
      rw [hfull, ← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hexp1, hnorm_sum]
    congr 1; congr 1
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [zbar]
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  -- Bound |Re(∑ i j, zbar i * Sig i j * zbar j)| ≤ d * cVecNormSq z!
  have hcross_bd : |(∑ i : Fin v, ∑ j : Fin v, zbar i * Sig i j * zbar j).re| ≤ d * cVecNormSq z := by
    have h1 : |(∑ i : Fin v, ∑ j : Fin v, zbar i * Sig i j * zbar j).re| ≤
        ‖∑ i : Fin v, ∑ j : Fin v, zbar i * Sig i j * zbar j‖ := Complex.abs_re_le_norm _
    have h2 : ∑ i : Fin v, ∑ j : Fin v, zbar i * Sig i j * zbar j = ∑ i : Fin v, zbar i * (Sig.mulVec zbar i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcs : ‖∑ i : Fin v, zbar i * (Sig.mulVec zbar i)‖ ≤ cVecNorm zbar * cVecNorm (Sig.mulVec zbar) := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [norm_mul, cVecNorm, cVecNormSq] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖zbar i‖) (fun i => ‖Sig.mulVec zbar i‖)
    calc |(∑ i : Fin v, ∑ j : Fin v, zbar i * Sig i j * zbar j).re|
        ≤ ‖∑ i : Fin v, zbar i * (Sig.mulVec zbar i)‖ := by rw [← h2]; exact h1
      _ ≤ cVecNorm zbar * (cMatOpNorm Sig * cVecNorm zbar) :=
          hcs.trans (mul_le_mul_of_nonneg_left (cVecNorm_mulVec_le Sig zbar) (cVecNorm_nonneg zbar))
      _ = cMatOpNorm Sig * cVecNormSq z := by rw [← mul_assoc, mul_comm (cVecNorm zbar), mul_assoc, ← sq, cVecNorm_sq, hzbar_sq]
      _ ≤ d * cVecNormSq z := mul_le_mul_of_nonneg_right hSig_op (cVecNormSq_nonneg z)
  rw [hnorm_sum, hquad_eq]
  have habs := abs_le.mp hcross_bd
  constructor <;> linarith

/-- Elementary 1D complex Gaussian moment bound:
    for `0 < d ≤ 1/12` and `q ≤ 3`, with `ζ = √(3 d / 2) * (Z₁ + i Z₂)` (`Z₁, Z₂ ~ N(0, 1)`):
    `((2π)^{-1}) * ∫ u, ∫ v, (‖√(3d/2)(u + i v)‖ + √d)^q * exp(2 ‖√(3d/2)(u + i v)‖^2) * exp(-(u^2 + v^2)/2) ≤ 16384 * d^{q/2}`. -/
lemma complex_gaussian_1d_moment_le {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1 / 12)
    {q : ℕ} (hq : q ≤ 3) :
    ((2 * Real.pi : ℝ)⁻¹) *
      (∫ p : ℝ × ℝ,
        (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ + Real.sqrt d) ^ q *
        Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2) *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) ≤
    16384 * (Real.sqrt d) ^ q := by
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hpt : ∀ p : ℝ × ℝ,
      (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ + Real.sqrt d) ^ q *
      Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2) *
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) ≤
      (Real.sqrt d) ^ q *
      ((64 * Real.exp (-(p.1 ^ 2) / 8)) * (64 * Real.exp (-(p.2 ^ 2) / 8))) := by
    intro ⟨u, v⟩
    have hnorm_uv : ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))‖ =
        Real.sqrt (3 * d / 2) * Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      congr 1
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    have hnorm_sq : ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))‖ ^ 2 =
        (3 * d / 2) * (u ^ 2 + v ^ 2) := by
      rw [hnorm_uv, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hlin : Real.sqrt (3 * d / 2) * Real.sqrt (u ^ 2 + v ^ 2) + Real.sqrt d ≤
        Real.sqrt d * ((1 + (5 / 4 : ℝ) * |u|) * (1 + (5 / 4 : ℝ) * |v|)) := by
      have h32 : Real.sqrt (3 * d / 2) ≤ (5 / 4 : ℝ) * Real.sqrt d := by
        rw [show 3 * d / 2 = (3 / 2 : ℝ) * d by ring, Real.sqrt_mul (by norm_num)]
        have h1 : Real.sqrt (3 / 2 : ℝ) ≤ 5 / 4 := by
          have : (Real.sqrt (3 / 2 : ℝ)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right h1 hsd_pos.le
      have htri : Real.sqrt (u ^ 2 + v ^ 2) ≤ |u| + |v| := by
        rw [← Real.sqrt_sq (add_nonneg (abs_nonneg u) (abs_nonneg v))]
        apply Real.sqrt_le_sqrt
        rw [add_sq, sq_abs, sq_abs]
        nlinarith [abs_nonneg u, abs_nonneg v]
      have hstep : Real.sqrt (3 * d / 2) * Real.sqrt (u ^ 2 + v ^ 2) + Real.sqrt d ≤
          Real.sqrt d * (1 + (5 / 4 : ℝ) * |u| + (5 / 4 : ℝ) * |v|) := by
        have h1 : Real.sqrt (3 * d / 2) * Real.sqrt (u ^ 2 + v ^ 2) ≤
            ((5 / 4 : ℝ) * Real.sqrt d) * (|u| + |v|) :=
          mul_le_mul h32 htri (Real.sqrt_nonneg _) (by positivity)
        linarith
      refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hsd_pos.le)
      nlinarith [abs_nonneg u, abs_nonneg v]
    have h1d : ∀ t : ℝ, (1 + (5 / 4 : ℝ) * |t|) ^ q ≤ 64 * Real.exp (t ^ 2 / 8) := fun t => by
      have h1 : 1 + (5 / 4 : ℝ) * |t| ≤ 4 * Real.exp (t ^ 2 / 24) := by
        have hquad : 1 + (5 / 4 : ℝ) * |t| ≤ 4 * (1 + t ^ 2 / 24) := by
          have hsq : 0 ≤ (|t| - 15 / 4) ^ 2 := sq_nonneg _
          have habs : |t| ^ 2 = t ^ 2 := sq_abs t
          nlinarith
        exact hquad.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t ^ 2 / 24)]) (by norm_num))
      have hge1 : (1 : ℝ) ≤ 4 * Real.exp (t ^ 2 / 24) := by
        have := Real.one_le_exp (show 0 ≤ t ^ 2 / 24 by positivity); linarith
      calc (1 + (5 / 4 : ℝ) * |t|) ^ q ≤ (4 * Real.exp (t ^ 2 / 24)) ^ q :=
            pow_le_pow_left₀ (by positivity) h1 q
        _ ≤ (4 * Real.exp (t ^ 2 / 24)) ^ 3 := pow_le_pow_right₀ hge1 hq
        _ = 64 * (Real.exp (t ^ 2 / 24)) ^ 3 := by rw [mul_pow]; norm_num
        _ = 64 * Real.exp (t ^ 2 / 8) := by rw [← Real.exp_natCast_mul]; congr 2; ring
    have hpow : (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))‖ + Real.sqrt d) ^ q ≤
        (Real.sqrt d) ^ q * ((64 * Real.exp (u ^ 2 / 8)) * (64 * Real.exp (v ^ 2 / 8))) := by
      rw [hnorm_uv]
      calc (Real.sqrt (3 * d / 2) * Real.sqrt (u ^ 2 + v ^ 2) + Real.sqrt d) ^ q
          ≤ (Real.sqrt d * ((1 + (5 / 4 : ℝ) * |u|) * (1 + (5 / 4 : ℝ) * |v|))) ^ q :=
            pow_le_pow_left₀ (by positivity) hlin q
        _ = (Real.sqrt d) ^ q * ((1 + (5 / 4 : ℝ) * |u|) ^ q * (1 + (5 / 4 : ℝ) * |v|) ^ q) := by
            rw [mul_pow, mul_pow]
        _ ≤ (Real.sqrt d) ^ q * ((64 * Real.exp (u ^ 2 / 8)) * (64 * Real.exp (v ^ 2 / 8))) := by
            gcongr; exact h1d u; exact h1d v
    have hexp_comb : 2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))‖ ^ 2 +
        (-(u ^ 2 + v ^ 2) / 2) ≤ -(u ^ 2) / 4 - v ^ 2 / 4 := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg u, sq_nonneg v]
    calc _ = (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))‖ + Real.sqrt d) ^ q *
            Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))‖ ^ 2 +
              (-(u ^ 2 + v ^ 2) / 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ ((Real.sqrt d) ^ q * ((64 * Real.exp (u ^ 2 / 8)) * (64 * Real.exp (v ^ 2 / 8)))) *
            Real.exp (-(u ^ 2) / 4 - v ^ 2 / 4) :=
          mul_le_mul hpow (Real.exp_le_exp.mpr hexp_comb) (Real.exp_pos _).le (by positivity)
      _ = (Real.sqrt d) ^ q * ((64 * Real.exp (-(u ^ 2) / 8)) * (64 * Real.exp (-(v ^ 2) / 8))) := by
          have hex : Real.exp (u ^ 2 / 8) * Real.exp (v ^ 2 / 8) * Real.exp (-(u ^ 2) / 4 - v ^ 2 / 4) =
              Real.exp (-(u ^ 2) / 8) * Real.exp (-(v ^ 2) / 8) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc ((Real.sqrt d) ^ q * ((64 * Real.exp (u ^ 2 / 8)) * (64 * Real.exp (v ^ 2 / 8)))) *
                Real.exp (-(u ^ 2) / 4 - v ^ 2 / 4)
              = (Real.sqrt d) ^ q * 64 * 64 * (Real.exp (u ^ 2 / 8) * Real.exp (v ^ 2 / 8) *
                  Real.exp (-(u ^ 2) / 4 - v ^ 2 / 4)) := by ring
            _ = (Real.sqrt d) ^ q * 64 * 64 * (Real.exp (-(u ^ 2) / 8) * Real.exp (-(v ^ 2) / 8)) := by rw [hex]
            _ = (Real.sqrt d) ^ q * ((64 * Real.exp (-(u ^ 2) / 8)) * (64 * Real.exp (-(v ^ 2) / 8))) := by ring
  have h1d_int : Integrable (fun t : ℝ => 64 * Real.exp (-(t ^ 2) / 8)) volume := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 64
    refine h.congr (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)
  have hrhs_int : Integrable (fun p : ℝ × ℝ =>
      (Real.sqrt d) ^ q * ((64 * Real.exp (-(p.1 ^ 2) / 8)) * (64 * Real.exp (-(p.2 ^ 2) / 8)))) volume :=
    (h1d_int.mul_prod h1d_int).const_mul _
  have hlhs_cont : Continuous (fun p : ℝ × ℝ =>
      (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ + Real.sqrt d) ^ q *
      Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2) *
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by fun_prop
  have hlhs_int : Integrable (fun p : ℝ × ℝ =>
      (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ + Real.sqrt d) ^ q *
      Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2) *
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) volume :=
    hrhs_int.mono' hlhs_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt p)
  have hgauss_val : ∫ t : ℝ, 64 * Real.exp (-(t ^ 2) / 8) = 64 * Real.sqrt (8 * Real.pi) := by
    rw [MeasureTheory.integral_const_mul]
    have hrew : (fun t : ℝ => Real.exp (-(t ^ 2) / 8)) = fun t => Real.exp (-(1 / 8 : ℝ) * t ^ 2) :=
      funext fun t => by congr 1; ring
    rw [hrew, integral_gaussian (1 / 8 : ℝ)]
    congr 2; ring
  have hprod_val : ∫ p : ℝ × ℝ,
      (Real.sqrt d) ^ q * ((64 * Real.exp (-(p.1 ^ 2) / 8)) * (64 * Real.exp (-(p.2 ^ 2) / 8))) =
      (Real.sqrt d) ^ q * (32768 * Real.pi) := by
    rw [MeasureTheory.integral_const_mul]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_mul (f := fun x : ℝ => 64 * Real.exp (-(x ^ 2) / 8))
        (g := fun y : ℝ => 64 * Real.exp (-(y ^ 2) / 8)), hgauss_val]
    congr 1
    have hsq : Real.sqrt (8 * Real.pi) * Real.sqrt (8 * Real.pi) = 8 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    linarith [show (64 * Real.sqrt (8 * Real.pi)) * (64 * Real.sqrt (8 * Real.pi)) =
        4096 * (Real.sqrt (8 * Real.pi) * Real.sqrt (8 * Real.pi)) by ring]
  have hint_le : ∫ p : ℝ × ℝ,
      (‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ + Real.sqrt d) ^ q *
      Real.exp (2 * ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2) *
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) ≤ (Real.sqrt d) ^ q * (32768 * Real.pi) := by
    rw [← hprod_val]
    exact MeasureTheory.integral_mono hlhs_int hrhs_int hpt
  calc ((2 * Real.pi : ℝ)⁻¹) * ∫ p, _
      ≤ ((2 * Real.pi : ℝ)⁻¹) * ((Real.sqrt d) ^ q * (32768 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 16384 * (Real.sqrt d) ^ q := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]; ring

/-- Rectangular complex linear Gaussian MGF: for ANY `T : Matrix (Fin v) (Fin m) ℂ` and `a : Fin v → ℂ`,
    `E_{Z ~ N(0, I_m)}[exp(aᵀ (T Z))] = exp(½ aᵀ (T Tᵀ) a)`. -/
lemma gaussExp_rect_exp_linear {v m : ℕ} (T : Matrix (Fin v) (Fin m) ℂ) (a : Fin v → ℂ) :
    gaussExp m (fun Z => Complex.exp (∑ i : Fin v, a i * (T.mulVec (fun j => (Z j : ℂ)) i))) =
      Complex.exp ((1 / 2 : ℂ) * ∑ i₁ : Fin v, ∑ i₂ : Fin v, a i₁ * ((T * Tᵀ) i₁ i₂) * a i₂) := by
  let u : Fin m → ℂ := fun j => ∑ i : Fin v, a i * T i j
  have hlin : ∀ Z : Fin m → ℝ,
      ∑ i : Fin v, a i * (T.mulVec (fun j => (Z j : ℂ)) i) = ∑ j : Fin m, u j * (Z j : ℂ) := by
    intro Z
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, u, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hprod : ∀ Z : Fin m → ℝ,
      Complex.exp (∑ i : Fin v, a i * (T.mulVec (fun j => (Z j : ℂ)) i)) *
        (Real.exp (-(∑ j : Fin m, (Z j) ^ 2) / 2) : ℂ) =
      ∏ j : Fin m, Complex.exp (u j * (Z j : ℂ) - (1 : ℂ) * (Z j : ℂ) ^ 2 / 2) := by
    intro Z
    rw [hlin, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  unfold gaussExp
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (j : Fin m) (x : ℝ) => Complex.exp (u j * (x : ℂ) - (1 : ℂ) * (x : ℂ) ^ 2 / 2))]
  have hpi_prod : (((2 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) =
      ∏ _j : Fin m, (((2 * Real.pi : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow]
    congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [hpi_prod, ← Finset.prod_mul_distrib]
  have hcoord : ∀ j : Fin m,
      (((2 * Real.pi : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (∫ x : ℝ, Complex.exp (u j * (x : ℂ) - (1 : ℂ) * (x : ℂ) ^ 2 / 2)) =
      Complex.exp (u j ^ 2 / 2) := fun j => by
    simpa [Real.one_rpow] using gaussExp_one_quad (a := (1 : ℝ)) zero_lt_one (u j)
  simp_rw [hcoord, ← Complex.exp_sum]
  congr 1
  have hsum : ∑ j : Fin m, u j ^ 2 = ∑ i₁ : Fin v, ∑ i₂ : Fin v, a i₁ * ((T * Tᵀ) i₁ i₂) * a i₂ := by
    have h1 : ∀ j : Fin m, u j ^ 2 = ∑ i₁ : Fin v, ∑ i₂ : Fin v, a i₁ * (T i₁ j * T i₂ j) * a i₂ := by
      intro j; dsimp [u]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    simp only [Matrix.transpose_apply]
  rw [← Finset.sum_div, hsum]; ring

/-- **Master Gaussian Covariance-Invariance Theorem**:
    If `T₁ : Matrix (Fin v) (Fin m₁) ℂ` and `T₂ : Matrix (Fin v) (Fin m₂) ℂ` realize the same
    complex symmetric covariance `T₁ * T₁ᵀ = T₂ * T₂ᵀ` with `ℓ²`-norm bounds
    `cVecNormSq (T₁ *ᵥ Z) ≤ d₁ * ‖Z‖²` and `cVecNormSq (T₂ *ᵥ W) ≤ d₂ * ‖W‖²`,
    then for EVERY entire `f : (Fin v → ℂ) → ℂ` with `‖f x‖ ≤ C_f * exp(c_f * ‖x‖²)`
    satisfying `1.21 * c_f * d₁ < 1 / 2` and `1.21 * c_f * d₂ < 1 / 2`:
    `gaussExp m₁ (fun Z => f (T₁ *ᵥ Z)) = gaussExp m₂ (fun W => f (T₂ *ᵥ W))`. -/
theorem gaussExp_real_map_eq_of_cov {v m₁ m₂ : ℕ}
    (T₁ : Matrix (Fin v) (Fin m₁) ℂ) (T₂ : Matrix (Fin v) (Fin m₂) ℂ)
    (hcov : T₁ * T₁ᵀ = T₂ * T₂ᵀ)
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hT₁ : ∀ Z : Fin m₁ → ℝ, cVecNormSq (T₁.mulVec (fun j => (Z j : ℂ))) ≤ d₁ * ∑ j : Fin m₁, (Z j) ^ 2)
    (hT₂ : ∀ W : Fin m₂ → ℝ, cVecNormSq (T₂.mulVec (fun j => (W j : ℂ))) ≤ d₂ * ∑ j : Fin m₂, (W j) ^ 2)
    (f : (Fin v → ℂ) → ℂ) (hf_anal : AnalyticOnNhd ℂ f Set.univ)
    {C_f c_f : ℝ} (hCf : 0 ≤ C_f) (hcf : 0 ≤ c_f)
    (hc₁ : 1.21 * c_f * d₁ < 1 / 2) (hc₂ : 1.21 * c_f * d₂ < 1 / 2)
    (hf_bd : ∀ x : Fin v → ℂ, ‖f x‖ ≤ C_f * Real.exp (c_f * cVecNormSq x)) :
    gaussExp m₁ (fun Z => f (T₁.mulVec (fun j => (Z j : ℂ)))) =
      gaussExp m₂ (fun W => f (T₂.mulVec (fun j => (W j : ℂ)))) := by
  have hT₁_norm : ∀ Z : Fin m₁ → ℝ,
      cVecNorm (T₁.mulVec (fun j => (Z j : ℂ))) ≤ Real.sqrt d₁ * Real.sqrt (∑ j : Fin m₁, (Z j) ^ 2) := by
    intro Z; unfold cVecNorm
    rw [← Real.sqrt_mul hd₁]
    exact Real.sqrt_le_sqrt (hT₁ Z)
  have hT₂_norm : ∀ W : Fin m₂ → ℝ,
      cVecNorm (T₂.mulVec (fun j => (W j : ℂ))) ≤ Real.sqrt d₂ * Real.sqrt (∑ j : Fin m₂, (W j) ^ 2) := by
    intro W; unfold cVecNorm
    rw [← Real.sqrt_mul hd₂]
    exact Real.sqrt_le_sqrt (hT₂ W)
  -- Step 1: Equal linear powers E[(aᵀ T₁ Z)^n] = E[(aᵀ T₂ W)^n]!
  have hpow_eq : ∀ (n : ℕ) (a : Fin v → ℂ),
      gaussExp m₁ (fun Z => (∑ i : Fin v, a i * (T₁.mulVec (fun j => (Z j : ℂ)) i)) ^ n) =
      gaussExp m₂ (fun W => (∑ i : Fin v, a i * (T₂.mulVec (fun j => (W j : ℂ)) i)) ^ n) := by
    intro n a
    let L_a : ℝ := cVecNorm a * (Real.sqrt d₁ + Real.sqrt d₂) + 1
    have hLa_pos : 0 < L_a := by dsimp [L_a]; nlinarith [cVecNorm_nonneg a, Real.sqrt_nonneg d₁, Real.sqrt_nonneg d₂]
    have hlin₁ : ∀ Z : Fin m₁ → ℝ,
        ‖∑ i : Fin v, a i * (T₁.mulVec (fun j => (Z j : ℂ)) i)‖ ≤ L_a * Real.sqrt (∑ j : Fin m₁, (Z j) ^ 2) := by
      intro Z
      have hcs : ‖∑ i : Fin v, a i * (T₁.mulVec (fun j => (Z j : ℂ)) i)‖ ≤
          cVecNorm a * cVecNorm (T₁.mulVec (fun j => (Z j : ℂ))) := by
        refine (norm_sum_le _ _).trans ?_
        simpa only [norm_mul, cVecNorm, cVecNormSq] using
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a i‖) (fun i => ‖T₁.mulVec (fun j => (Z j : ℂ)) i‖)
      have h1 := hcs.trans (mul_le_mul_of_nonneg_left (hT₁_norm Z) (cVecNorm_nonneg a))
      have hcoef : cVecNorm a * Real.sqrt d₁ ≤ L_a := by
        dsimp [L_a]; nlinarith [cVecNorm_nonneg a, Real.sqrt_nonneg d₂]
      exact h1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))
    have hlin₂ : ∀ W : Fin m₂ → ℝ,
        ‖∑ i : Fin v, a i * (T₂.mulVec (fun j => (W j : ℂ)) i)‖ ≤ L_a * Real.sqrt (∑ j : Fin m₂, (W j) ^ 2) := by
      intro W
      have hcs : ‖∑ i : Fin v, a i * (T₂.mulVec (fun j => (W j : ℂ)) i)‖ ≤
          cVecNorm a * cVecNorm (T₂.mulVec (fun j => (W j : ℂ))) := by
        refine (norm_sum_le _ _).trans ?_
        simpa only [norm_mul, cVecNorm, cVecNormSq] using
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a i‖) (fun i => ‖T₂.mulVec (fun j => (W j : ℂ)) i‖)
      have h1 := hcs.trans (mul_le_mul_of_nonneg_left (hT₂_norm W) (cVecNorm_nonneg a))
      have hcoef : cVecNorm a * Real.sqrt d₂ ≤ L_a := by
        dsimp [L_a]; nlinarith [cVecNorm_nonneg a, Real.sqrt_nonneg d₁]
      exact h1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))
    let g₁ : (Fin m₁ → ℝ) → ℝ := fun Z =>
      Real.exp (-(1 / 2 : ℝ) * (∑ j : Fin m₁, (Z j) ^ 2) + L_a * Real.sqrt (∑ j : Fin m₁, (Z j) ^ 2))
    let g₂ : (Fin m₂ → ℝ) → ℝ := fun W =>
      Real.exp (-(1 / 2 : ℝ) * (∑ j : Fin m₂, (W j) ^ 2) + L_a * Real.sqrt (∑ j : Fin m₂, (W j) ^ 2))
    have hg₁ : Integrable g₁ volume := integrable_exp_neg_quad_add_lin (by norm_num)
    have hg₂ : Integrable g₂ volume := integrable_exp_neg_quad_add_lin (by norm_num)
    let C_s : ℝ := max (((2 * Real.pi : ℝ) ^ (-(m₁ : ℝ) / 2) : ℝ) * ∫ Z, g₁ Z)
      (((2 * Real.pi : ℝ) ^ (-(m₂ : ℝ) / 2) : ℝ) * ∫ W, g₂ W) + 1
    have hCs_nn : 0 ≤ C_s := by
      dsimp [C_s]
      have h1 : 0 ≤ ((2 * Real.pi : ℝ) ^ (-(m₁ : ℝ) / 2) : ℝ) * ∫ Z, g₁ Z :=
        mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun Z => (Real.exp_pos _).le)
      linarith [le_max_left (((2 * Real.pi : ℝ) ^ (-(m₁ : ℝ) / 2) : ℝ) * ∫ Z, g₁ Z)
        (((2 * Real.pi : ℝ) ^ (-(m₂ : ℝ) / 2) : ℝ) * ∫ W, g₂ W)]
    let a₁ : ℕ → ℂ := fun j => ((j.factorial : ℂ)⁻¹) *
      gaussExp m₁ (fun Z => (∑ i : Fin v, a i * (T₁.mulVec (fun l => (Z l : ℂ)) i)) ^ j)
    let a₂ : ℕ → ℂ := fun j => ((j.factorial : ℂ)⁻¹) *
      gaussExp m₂ (fun W => (∑ i : Fin v, a i * (T₂.mulVec (fun l => (W l : ℂ)) i)) ^ j)
    have hbd_gen : ∀ {m : ℕ} (T : Matrix (Fin v) (Fin m) ℂ)
        (hlin : ∀ Z : Fin m → ℝ, ‖∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)‖ ≤
          L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) (j : ℕ),
        ‖((j.factorial : ℂ)⁻¹) * gaussExp m (fun Z => (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j)‖ ≤
          ((2 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) *
            ∫ Z : Fin m → ℝ, Real.exp (-(1 / 2 : ℝ) * (∑ l : Fin m, (Z l) ^ 2) + L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) := by
      intro m T hlin j
      dsimp [gaussExp]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      let g : (Fin m → ℝ) → ℝ := fun Z =>
        Real.exp (-(1 / 2 : ℝ) * (∑ l : Fin m, (Z l) ^ 2) + L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2))
      have hg : Integrable g volume := integrable_exp_neg_quad_add_lin (by norm_num)
      have hpt : ∀ Z : Fin m → ℝ,
          ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)‖ ≤ g Z := by
        intro Z
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 := Real.pow_div_factorial_le_exp (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2))
          (mul_nonneg hLa_pos.le (Real.sqrt_nonneg _)) j
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hlin Z) j
        have h3 : ((j.factorial : ℝ)⁻¹) * ‖∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j ≤
            Real.exp (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) := by
          calc ((j.factorial : ℝ)⁻¹) * ‖_‖ ^ j
              ≤ ((j.factorial : ℝ)⁻¹) * (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) ^ j :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) ^ j / (j.factorial : ℝ) := by rw [div_eq_mul_inv]; ring
            _ ≤ _ := h1
        calc _ = (((j.factorial : ℝ)⁻¹) * ‖∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j) *
                Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) := by ring
          _ ≤ Real.exp (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) *
                Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = g Z := by dsimp [g]; rw [← Real.exp_add]; congr 1; ring
      have hcont : Continuous (fun Z : Fin m → ℝ =>
          (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hint_j : Integrable (fun Z : Fin m → ℝ =>
          ((j.factorial : ℝ)⁻¹) * ‖(∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)‖) volume :=
        Integrable.mono' hg (continuous_const.mul hcont.norm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; exact hpt Z)
      have hint_le : ((j.factorial : ℝ)⁻¹) * ‖∫ Z : Fin m → ℝ,
          (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)‖ ≤ ∫ Z, g Z := by
        calc _ ≤ ((j.factorial : ℝ)⁻¹) * ∫ Z, ‖_‖ :=
              mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
          _ = ∫ Z, ((j.factorial : ℝ)⁻¹) * ‖_‖ := (MeasureTheory.integral_const_mul _ _).symm
          _ ≤ ∫ Z, g Z := MeasureTheory.integral_mono hint_j hg hpt
      rw [← mul_assoc, mul_comm ((j.factorial : ℝ)⁻¹), mul_assoc]
      exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    have hsum_gen : ∀ {m : ℕ} (T : Matrix (Fin v) (Fin m) ℂ)
        (hlin : ∀ Z : Fin m → ℝ, ‖∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)‖ ≤
          L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) (t : ℝ), 0 < t → t < 1 / 2 →
        ∑' j : ℕ, (t : ℂ) ^ j * (((j.factorial : ℂ)⁻¹) *
          gaussExp m (fun Z => (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j)) =
        gaussExp m (fun Z => Complex.exp (∑ i : Fin v, ((t : ℂ) * a i) * (T.mulVec (fun l => (Z l : ℂ)) i))) := by
      intro m T hlin t ht0 ht1
      let g : (Fin m → ℝ) → ℝ := fun Z =>
        Real.exp (-(1 / 2 : ℝ) * (∑ l : Fin m, (Z l) ^ 2) + L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2))
      have hg : Integrable g volume := integrable_exp_neg_quad_add_lin (by norm_num)
      have hsumm : Summable (fun j : ℕ => ‖(t : ℂ) ^ j * (((j.factorial : ℂ)⁻¹) *
          gaussExp m (fun Z => (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j))‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
          ((summable_geometric_of_lt_one ht0.le (by linarith)).mul_left
            (((2 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) * ∫ Z, g Z))
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        calc t ^ j * ‖_‖ ≤ t ^ j * (((2 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) * ∫ Z, g Z) :=
              mul_le_mul_of_nonneg_left (hbd_gen T hlin j) (by positivity)
          _ = (((2 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) * ∫ Z, g Z) * t ^ j := mul_comm _ _
      apply HasSum.tsum_eq
      rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
      have hdom_N : ∀ (N : ℕ) (Z : Fin m → ℝ),
          ‖(∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
            (j.factorial : ℂ)) * (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)‖ ≤ g Z := by
        intro N Z
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : ‖∑ j ∈ Finset.range N,
            ((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j / (j.factorial : ℂ)‖ ≤
            Real.exp (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) := by
          refine (norm_sum_le _ _).trans ?_
          have h2 : ∑ j ∈ Finset.range N,
              ‖((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j / (j.factorial : ℂ)‖ =
              ∑ j ∈ Finset.range N, ‖(t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)‖ ^ j /
                (j.factorial : ℝ) := Finset.sum_congr rfl fun j _ => by rw [norm_div, norm_pow, Complex.norm_natCast]
          rw [h2]
          refine (Real.sum_le_exp_of_nonneg (norm_nonneg _) N).trans (Real.exp_le_exp.mpr ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          nlinarith [hlin Z, norm_nonneg (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i))]
        calc _ ≤ Real.exp (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) *
              Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = g Z := by dsimp [g]; rw [← Real.exp_add]; congr 1; ring
      have htend := MeasureTheory.tendsto_integral_of_dominated_convergence g
        (fun N => (by simp only [Matrix.mulVec, dotProduct]; fun_prop : Continuous _).aestronglyMeasurable)
        hg (fun N => Filter.Eventually.of_forall (hdom_N N)) (Filter.Eventually.of_forall fun Z => by
          have hser : Filter.Tendsto (fun N : ℕ =>
              ∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
                (j.factorial : ℂ)) Filter.atTop
              (nhds (Complex.exp ((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)))) := by
            rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
            exact (NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) _).of_norm.hasSum.tendsto_sum_nat
          have hmul : (t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i) =
              ∑ i : Fin v, ((t : ℂ) * a i) * (T.mulVec (fun l => (Z l : ℂ)) i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          have hser' : Filter.Tendsto (fun N : ℕ =>
              ∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
                (j.factorial : ℂ)) Filter.atTop
              (nhds (Complex.exp (∑ i : Fin v, ((t : ℂ) * a i) * (T.mulVec (fun l => (Z l : ℂ)) i)))) := by
            rwa [← hmul]
          exact hser'.mul_const _)
      have hterm_int : ∀ j : ℕ, Integrable (fun Z : Fin m → ℝ =>
          (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
          (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) volume := by
        intro j
        have hcont : Continuous (fun Z : Fin m → ℝ =>
            (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) := by
          simp only [Matrix.mulVec, dotProduct]; fun_prop
        refine Integrable.mono' (hg.const_mul (j.factorial : ℝ)) hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) ^ j ≤
            Real.exp (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)) * (j.factorial : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mp
            (Real.pow_div_factorial_le_exp _ (mul_nonneg hLa_pos.le (Real.sqrt_nonneg _)) j)
        rw [mul_comm (Real.exp _)] at h1
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) (hlin Z) j).trans h1
        calc _ ≤ ((j.factorial : ℝ) * Real.exp (L_a * Real.sqrt (∑ l : Fin m, (Z l) ^ 2))) *
              Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (j.factorial : ℝ) * g Z := by dsimp [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hrew : ∀ N : ℕ, ∑ j ∈ Finset.range N, (t : ℂ) ^ j * (((j.factorial : ℂ)⁻¹) *
            gaussExp m (fun Z => (∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j)) =
          (((2 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∫ Z : Fin m → ℝ,
            (∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
              (j.factorial : ℂ)) * (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ) := by
        intro N
        have hdist : (fun Z : Fin m → ℝ =>
            (∑ j ∈ Finset.range N, ((t : ℂ) * ∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j /
              (j.factorial : ℂ)) * (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) =
          fun Z => ∑ j ∈ Finset.range N, ((t : ℂ) ^ j * ((j.factorial : ℂ)⁻¹)) *
            ((∑ i : Fin v, a i * (T.mulVec (fun l => (Z l : ℂ)) i)) ^ j *
            (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) := funext fun Z => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, div_eq_mul_inv]; ring
        rw [hdist, MeasureTheory.integral_finsetSum _ fun j _ => (hterm_int j).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MeasureTheory.integral_const_mul]; dsimp [gaussExp]; ring
      simp_rw [hrew]; exact htend.const_mul _
    have hcoeff := power_series_coeff_eq (δ := 1 / 2) (R := 1) (by norm_num) hCs_nn zero_le_one (by norm_num)
      (fun j => by rw [one_pow, mul_one]; exact (hbd_gen T₁ hlin₁ j).trans (le_trans (le_max_left _ _) (by dsimp [C_s]; linarith)))
      (fun j => by rw [one_pow, mul_one]; exact (hbd_gen T₂ hlin₂ j).trans (le_trans (le_max_right _ _) (by dsimp [C_s]; linarith)))
      (fun t ht0 ht1 => by
        rw [hsum_gen T₁ hlin₁ t ht0 ht1, hsum_gen T₂ hlin₂ t ht0 ht1,
          gaussExp_rect_exp_linear T₁, gaussExp_rect_exp_linear T₂, hcov]) n
    have hfac_ne : ((n.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    exact mul_left_cancel₀ hfac_ne hcoeff
  -- Step 2: Equal monomials E[∏ r, (T₁ Z)_{φ r}] = E[∏ r, (T₂ W)_{φ r}]!
  have hmon_int : ∀ {m : ℕ} (T : Matrix (Fin v) (Fin m) ℂ) {d : ℝ} (hd : 0 ≤ d)
      (hT : ∀ Z : Fin m → ℝ, cVecNorm (T.mulVec (fun l => (Z l : ℂ))) ≤ Real.sqrt d * Real.sqrt (∑ l : Fin m, (Z l) ^ 2))
      (n : ℕ) (φ : Fin n → Fin v),
      Integrable (fun Z : Fin m → ℝ =>
        (∏ r : Fin n, T.mulVec (fun l => (Z l : ℂ)) (φ r)) *
        (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) volume := by
    intro m T d hd hT n φ
    have hcont : Continuous (fun Z : Fin m → ℝ =>
        (∏ r : Fin n, T.mulVec (fun l => (Z l : ℂ)) (φ r)) *
        (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    let M_d : ℝ := Real.sqrt d + 1
    have hMd : 0 < M_d := by dsimp [M_d]; linarith [Real.sqrt_nonneg d]
    refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 2) (L := M_d)
        (by norm_num)).const_mul (n.factorial : ℝ)) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun Z => ?_)
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    set rZ := Real.sqrt (∑ l : Fin m, (Z l) ^ 2)
    have hcoord : ∀ r : Fin n, ‖T.mulVec (fun l => (Z l : ℂ)) (φ r)‖ ≤ M_d * rZ := fun r => by
      have h1 : ‖T.mulVec (fun l => (Z l : ℂ)) (φ r)‖ ≤ cVecNorm (T.mulVec (fun l => (Z l : ℂ))) := by
        unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖T.mulVec (fun l => (Z l : ℂ)) i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
      have h2 := h1.trans (hT Z)
      dsimp [M_d]; nlinarith [Real.sqrt_nonneg (∑ l : Fin m, (Z l) ^ 2)]
    have hprod_le : ∏ r : Fin n, ‖T.mulVec (fun l => (Z l : ℂ)) (φ r)‖ ≤ (M_d * rZ) ^ n := by
      calc ∏ r : Fin n, ‖T.mulVec (fun l => (Z l : ℂ)) (φ r)‖
          ≤ ∏ _r : Fin n, (M_d * rZ) := by gcongr with r _; exact hcoord r
        _ = (M_d * rZ) ^ n := by simp
    have hexp' : (M_d * rZ) ^ n ≤ (n.factorial : ℝ) * Real.exp (M_d * rZ) := by
      have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
        (Real.pow_div_factorial_le_exp (M_d * rZ) (mul_nonneg hMd.le (Real.sqrt_nonneg _)) n)
      rwa [mul_comm (Real.exp _)] at h
    calc _ ≤ ((n.factorial : ℝ) * Real.exp (M_d * rZ)) * Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (hprod_le.trans hexp') (Real.exp_pos _).le
      _ = (n.factorial : ℝ) * Real.exp (-(1 / 2 : ℝ) * (∑ l : Fin m, (Z l) ^ 2) + M_d * rZ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmon_eq : ∀ (n : ℕ) (φ : Fin n → Fin v),
      gaussExp m₁ (fun Z => ∏ r : Fin n, T₁.mulVec (fun l => (Z l : ℂ)) (φ r)) =
      gaussExp m₂ (fun W => ∏ r : Fin n, T₂.mulVec (fun l => (W l : ℂ)) (φ r)) := by
    intro n φ
    let E₁ : (Fin n → Fin v) → ℂ := fun ψ => gaussExp m₁ (fun Z => ∏ r : Fin n, T₁.mulVec (fun l => (Z l : ℂ)) (ψ r))
    let E₂ : (Fin n → Fin v) → ℂ := fun ψ => gaussExp m₂ (fun W => ∏ r : Fin n, T₂.mulVec (fun l => (W l : ℂ)) (ψ r))
    let P_diff : MvPolynomial (Fin v) ℂ :=
      ∑ ψ : Fin n → Fin v, MvPolynomial.C (E₁ ψ - E₂ ψ) * ∏ r : Fin n, MvPolynomial.X (ψ r)
    have hP0 : P_diff = 0 := by
      refine mvPoly_eq_zero_of_real_ball v P_diff zero_lt_one fun x _ => ?_
      set a : Fin v → ℂ := fun i => (x i : ℂ)
      have hexp : ∀ y : Fin v → ℂ, (∑ i : Fin v, a i * y i) ^ n =
          ∑ ψ : Fin n → Fin v, (∏ r : Fin n, a (ψ r)) * (∏ r : Fin n, y (ψ r)) := fun y => by
        calc (∑ i : Fin v, a i * y i) ^ n = ∏ _r : Fin n, ∑ i : Fin v, a i * y i := by simp
          _ = ∑ ψ : Fin n → Fin v, ∏ r : Fin n, (a (ψ r) * y (ψ r)) := Fintype.prod_sum _
          _ = _ := Finset.sum_congr rfl fun ψ _ => Finset.prod_mul_distrib
      have h1_sum : gaussExp m₁ (fun Z => (∑ i : Fin v, a i * (T₁.mulVec (fun l => (Z l : ℂ)) i)) ^ n) =
          ∑ ψ : Fin n → Fin v, E₁ ψ * ∏ r : Fin n, a (ψ r) := by
        dsimp [E₁, gaussExp]; simp_rw [hexp, Finset.sum_mul]
        have hdist : (fun Z : Fin m₁ → ℝ => ∑ ψ : Fin n → Fin v,
            (∏ r : Fin n, a (ψ r)) * (∏ r : Fin n, T₁.mulVec (fun l => (Z l : ℂ)) (ψ r)) *
            (Real.exp (-(∑ l : Fin m₁, (Z l) ^ 2) / 2) : ℂ)) =
          fun Z => ∑ ψ : Fin n → Fin v, (∏ r : Fin n, a (ψ r)) *
            ((∏ r : Fin n, T₁.mulVec (fun l => (Z l : ℂ)) (ψ r)) *
            (Real.exp (-(∑ l : Fin m₁, (Z l) ^ 2) / 2) : ℂ)) := funext fun Z => Finset.sum_congr rfl fun _ _ => by ring
        rw [hdist, MeasureTheory.integral_finsetSum _ fun ψ _ => (hmon_int T₁ hd₁ hT₁_norm n ψ).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ => by rw [MeasureTheory.integral_const_mul]; ring
      have h2_sum : gaussExp m₂ (fun W => (∑ i : Fin v, a i * (T₂.mulVec (fun l => (W l : ℂ)) i)) ^ n) =
          ∑ ψ : Fin n → Fin v, E₂ ψ * ∏ r : Fin n, a (ψ r) := by
        dsimp [E₂, gaussExp]; simp_rw [hexp, Finset.sum_mul]
        have hdist : (fun W : Fin m₂ → ℝ => ∑ ψ : Fin n → Fin v,
            (∏ r : Fin n, a (ψ r)) * (∏ r : Fin n, T₂.mulVec (fun l => (W l : ℂ)) (ψ r)) *
            (Real.exp (-(∑ l : Fin m₂, (W l) ^ 2) / 2) : ℂ)) =
          fun W => ∑ ψ : Fin n → Fin v, (∏ r : Fin n, a (ψ r)) *
            ((∏ r : Fin n, T₂.mulVec (fun l => (W l : ℂ)) (ψ r)) *
            (Real.exp (-(∑ l : Fin m₂, (W l) ^ 2) / 2) : ℂ)) := funext fun W => Finset.sum_congr rfl fun _ _ => by ring
        rw [hdist, MeasureTheory.integral_finsetSum _ fun ψ _ => (hmon_int T₂ hd₂ hT₂_norm n ψ).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ => by rw [MeasureTheory.integral_const_mul]; ring
      simp only [P_diff, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
        sub_mul, Finset.sum_sub_distrib, ← h1_sum, ← h2_sum, hpow_eq n a, sub_self]
    let cnt : (Fin n → Fin v) → (Fin v →₀ ℕ) := fun ψ => ∑ r : Fin n, Finsupp.single (ψ r) 1
    have hX_prod : ∀ ψ : Fin n → Fin v,
        (∏ r : Fin n, (MvPolynomial.X (ψ r) : MvPolynomial (Fin v) ℂ)) = MvPolynomial.monomial (cnt ψ) 1 := by
      intro ψ
      have h1 : ∀ s : Finset (Fin n),
          (∏ r ∈ s, (MvPolynomial.X (ψ r) : MvPolynomial (Fin v) ℂ)) =
          MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (ψ r) 1) 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert r s hr ih => rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      exact h1 Finset.univ
    have hE_eq : ∀ ψ : Fin n → Fin v, cnt ψ = cnt φ → E₁ ψ = E₁ φ ∧ E₂ ψ = E₂ φ := by
      intro ψ hcnt
      have hprod_eq : ∀ y : Fin v → ℂ, (∏ r : Fin n, y (ψ r)) = ∏ r : Fin n, y (φ r) := fun y => by
        have hval : ∀ τ : Fin n → Fin v, (∏ r : Fin n, y (τ r)) =
            MvPolynomial.eval y (MvPolynomial.monomial (cnt τ) (1 : ℂ)) := fun τ => by rw [← hX_prod τ]; simp
        rw [hval ψ, hval φ, hcnt]
      exact ⟨by dsimp [E₁]; congr 1; funext Z; exact hprod_eq _,
             by dsimp [E₂]; congr 1; funext W; exact hprod_eq _⟩
    have hcoeff0 := congrArg (MvPolynomial.coeffAddMonoidHom (cnt φ)) hP0
    simp only [P_diff, map_zero, map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul] at hcoeff0
    simp_rw [hX_prod, MvPolynomial.coeff_monomial] at hcoeff0
    have hsum_cnt : (∑ ψ : Fin n → Fin v, (E₁ ψ - E₂ ψ) * (if cnt φ = cnt ψ then (1 : ℂ) else 0)) =
        (((Finset.univ.filter (fun ψ : Fin n → Fin v => cnt ψ = cnt φ)).card : ℕ) : ℂ) * (E₁ φ - E₂ φ) := by
      have h1 : (∑ ψ : Fin n → Fin v, (E₁ ψ - E₂ ψ) * (if cnt φ = cnt ψ then (1 : ℂ) else 0)) =
          ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin n → Fin v => cnt ψ = cnt φ), (E₁ ψ - E₂ ψ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ψ _ => ?_
        by_cases h : cnt ψ = cnt φ
        · simp [h]
        · simp [h, Ne.symm h]
      rw [h1]
      have h2 : ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin n → Fin v => cnt ψ = cnt φ), (E₁ ψ - E₂ ψ) =
          ∑ _ψ ∈ Finset.univ.filter (fun ψ : Fin n → Fin v => cnt ψ = cnt φ), (E₁ φ - E₂ φ) :=
        Finset.sum_congr rfl fun ψ hψ => by obtain ⟨ha, hb⟩ := hE_eq ψ (Finset.mem_filter.mp hψ).2; rw [ha, hb]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_cnt] at hcoeff0
    have hcard_ne : (((Finset.univ.filter (fun ψ : Fin n → Fin v => cnt ψ = cnt φ)).card : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < (Finset.univ.filter (fun ψ : Fin n → Fin v => cnt ψ = cnt φ)).card :=
        Finset.card_pos.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ φ, rfl⟩⟩
      exact Nat.cast_ne_zero.mpr hpos.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hcard_ne)
  -- Step 3: Extend from monomials to entire sub-Gaussian f via Cauchy slice + Dominated Convergence!
  obtain ⟨p, r_p, hp⟩ := hf_anal 0 (Set.mem_univ _)
  let M_x : (Fin v → ℂ) → ℝ := fun x => C_f * Real.exp (1.21 * c_f * cVecNormSq x)
  have hM_nn : ∀ x, 0 ≤ M_x x := fun x => mul_nonneg hCf (Real.exp_pos _).le
  have hp_eval : ∀ x : Fin v → ℂ,
      (∀ n : ℕ, ‖p n (fun _ => x)‖ ≤ (10 / 11 : ℝ) ^ n * M_x x) ∧
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, p n (fun _ => x)) Filter.atTop (nhds (f x)) := by
    intro x
    let h_x : ℂ → ℂ := fun z => f (z • x)
    have hh_diff : Differentiable ℂ h_x := fun z =>
      ((hf_anal (z • x) (Set.mem_univ _)).differentiableAt).comp z ((differentiableAt_id).smul_const x)
    let rad : NNReal := ⟨11 / 10, by norm_num⟩
    have hrad_pos : (0 : NNReal) < rad := by change (0 : ℝ) < 11 / 10; norm_num
    have hfps := hh_diff.differentiableOn.hasFPowerSeriesOnBall (c := 0) (R := rad) hrad_pos
    let Lx : ℂ →L[ℂ] (Fin v → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) x
    have hh_eq : h_x = f ∘ Lx := funext fun z => by simp [h_x, Lx]
    have hp_comp_ball : HasFPowerSeriesOnBall h_x (p.compContinuousLinearMap Lx) 0 (r_p / ‖Lx‖ₑ) := by
      have hp0 : HasFPowerSeriesOnBall f p (Lx 0) r_p := by rwa [map_zero]
      simpa [hh_eq] using hp0.compContinuousLinearMap
    have hseries_eq : cauchyPowerSeries h_x 0 rad = p.compContinuousLinearMap Lx :=
      hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_comp_ball.hasFPowerSeriesAt
    have hcoeff_match : ∀ n : ℕ, (cauchyPowerSeries h_x 0 rad) n (fun _ => 1) = p n (fun _ => x) := fun n => by
      rw [hseries_eq]; simp [FormalMultilinearSeries.compContinuousLinearMap, Lx]
    have htend : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, p n (fun _ => x)) Filter.atTop (nhds (f x)) := by
      have hmem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (rad : ENNReal) := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_one]
        exact ENNReal.coe_lt_coe.mpr (by change (1 : ℝ) < 11 / 10; norm_num)
      have hhas := hfps.hasSum hmem
      simp only [zero_add, h_x, one_smul] at hhas
      exact (hhas.congr_fun fun n => (hcoeff_match n).symm).tendsto_sum_nat
    have hbd : ∀ n : ℕ, ‖p n (fun _ => x)‖ ≤ (10 / 11 : ℝ) ^ n * M_x x := by
      intro n
      have hderiv_bd : ‖iteratedDeriv n h_x 0‖ ≤ (n.factorial : ℝ) * M_x x / ((11 / 10 : ℝ) ^ n) := by
        have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
          (n := n) (c := (0 : ℂ)) (R := (11 / 10 : ℝ)) (C := M_x x) (by norm_num)
          (hh_diff.diffContOnCl) (fun z hz => by
            rw [Metric.mem_sphere, dist_zero_right] at hz
            have hsq : cVecNormSq (z • x) = (11 / 10 : ℝ) ^ 2 * cVecNormSq x := by
              unfold cVecNormSq; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by simp [mul_pow, hz]
            refine (hf_bd (z • x)).trans (le_of_eq ?_)
            rw [hsq]; dsimp [M_x]; congr 2; ring)
        simpa using h1
      have hiter_eq : iteratedDeriv n h_x 0 = (n.factorial : ℂ) * p n (fun _ => x) := by
        have h1 := hp_comp_ball.factorial_smul (y := (1 : ℂ)) n
        rw [iteratedDeriv_eq_iteratedFDeriv, ← h1]
        simp [FormalMultilinearSeries.compContinuousLinearMap, Lx, nsmul_eq_mul]
      rw [hiter_eq, norm_mul, Complex.norm_natCast] at hderiv_bd
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hpow_pos : (0 : ℝ) < (11 / 10 : ℝ) ^ n := by positivity
      have h1 : ‖p n (fun _ => x)‖ ≤ M_x x / ((11 / 10 : ℝ) ^ n) := by
        rw [le_div_iff₀ hpow_pos]; rw [le_div_iff₀ hpow_pos] at hderiv_bd; nlinarith
      refine h1.trans (le_of_eq ?_); rw [div_eq_mul_inv, ← inv_pow]; norm_num; ring
    exact ⟨hbd, htend⟩
  have hpoly_expand : ∀ (n : ℕ) (x : Fin v → ℂ),
      p n (fun _ => x) = ∑ φ : Fin n → Fin v, p n (fun r => Pi.single (φ r) 1) * ∏ r : Fin n, x (φ r) := by
    intro n x
    have hx_sum : (fun _ : Fin n => x) = fun _ : Fin n => ∑ j ∈ (Finset.univ : Finset (Fin v)),
        x j • Pi.single j (1 : ℂ) := by
      funext _ l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    change (p n).toMultilinearMap (fun _ : Fin n => ∑ j ∈ (Finset.univ : Finset (Fin v)), x j • Pi.single j (1 : ℂ)) = _
    rw [MultilinearMap.map_sum_finset]
    have hpi : Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin v))) = Finset.univ := by ext φ; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun φ _ => ?_
    change (p n) (fun r => x (φ r) • Pi.single (φ r) (1 : ℂ)) = _
    rw [(p n).map_smul_univ, smul_eq_mul, mul_comm]
  have hstep : ∀ N : ℕ,
      gaussExp m₁ (fun Z => ∑ n ∈ Finset.range N, p n (fun _ => T₁.mulVec (fun l => (Z l : ℂ)))) =
      gaussExp m₂ (fun W => ∑ n ∈ Finset.range N, p n (fun _ => T₂.mulVec (fun l => (W l : ℂ)))) := by
    intro N
    have hexp_gen : ∀ {m : ℕ} (T : Matrix (Fin v) (Fin m) ℂ) {d : ℝ} (hd : 0 ≤ d)
        (hT : ∀ Z : Fin m → ℝ, cVecNorm (T.mulVec (fun l => (Z l : ℂ))) ≤ Real.sqrt d * Real.sqrt (∑ l : Fin m, (Z l) ^ 2)),
        gaussExp m (fun Z => ∑ n ∈ Finset.range N, p n (fun _ => T.mulVec (fun l => (Z l : ℂ)))) =
        ∑ n ∈ Finset.range N, ∑ φ : Fin n → Fin v, p n (fun r => Pi.single (φ r) 1) *
          gaussExp m (fun Z => ∏ r : Fin n, T.mulVec (fun l => (Z l : ℂ)) (φ r)) := by
      intro m T d hd hT
      dsimp [gaussExp]; simp_rw [hpoly_expand]
      have hdist : (fun Z : Fin m → ℝ =>
          (∑ n ∈ Finset.range N, ∑ φ : Fin n → Fin v,
            p n (fun r => Pi.single (φ r) 1) * ∏ r : Fin n, T.mulVec (fun l => (Z l : ℂ)) (φ r)) *
          (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) =
        fun Z => ∑ n ∈ Finset.range N, ∑ φ : Fin n → Fin v, p n (fun r => Pi.single (φ r) 1) *
          ((∏ r : Fin n, T.mulVec (fun l => (Z l : ℂ)) (φ r)) *
          (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) := funext fun Z => by
        simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hdist, MeasureTheory.integral_finsetSum _ fun n _ =>
        MeasureTheory.integrable_finsetSum _ fun φ _ => (hmon_int T hd hT n φ).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun φ _ => (hmon_int T hd hT n φ).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => by rw [MeasureTheory.integral_const_mul]; ring
    rw [hexp_gen T₁ hd₁ hT₁_norm, hexp_gen T₂ hd₂ hT₂_norm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun φ _ => by rw [hmon_eq n φ]
  have hgeom_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((10 / 11 : ℝ) ^ n) ≤ 11 := fun N => by
    have h1 := geom_sum_eq (x := (10 / 11 : ℝ)) (by norm_num) N
    rw [h1, show (10 / 11 : ℝ) - 1 = -(1 / 11 : ℝ) by norm_num]
    have hpow_nn : (0 : ℝ) ≤ (10 / 11 : ℝ) ^ N := by positivity
    linarith
  have htend_gen : ∀ {m : ℕ} (T : Matrix (Fin v) (Fin m) ℂ) {d : ℝ} (hd : 0 ≤ d)
      (hT : ∀ Z : Fin m → ℝ, cVecNormSq (T.mulVec (fun l => (Z l : ℂ))) ≤ d * ∑ l : Fin m, (Z l) ^ 2)
      (hc : 1.21 * c_f * d < 1 / 2),
      Filter.Tendsto (fun N : ℕ =>
        gaussExp m (fun Z => ∑ n ∈ Finset.range N, p n (fun _ => T.mulVec (fun l => (Z l : ℂ)))))
        Filter.atTop (nhds (gaussExp m (fun Z => f (T.mulVec (fun l => (Z l : ℂ)))))) := by
    intro m T d hd hT hc
    let bound : (Fin m → ℝ) → ℝ := fun Z =>
      (11 * C_f) * Real.exp (-(1 / 2 - 1.21 * c_f * d) * ∑ l : Fin m, (Z l) ^ 2)
    have hbound_int : Integrable bound volume := by
      have h1 := (integrable_exp_neg_quad_add_lin (k := m) (c := 1 / 2 - 1.21 * c_f * d) (L := 0)
        (by linarith)).const_mul (11 * C_f)
      refine h1.congr (Filter.Eventually.of_forall fun Z => by dsimp [bound]; simp)
    have hmeas : ∀ N, AEStronglyMeasurable (fun Z : Fin m → ℝ =>
        (∑ n ∈ Finset.range N, p n (fun _ => T.mulVec (fun l => (Z l : ℂ)))) *
        (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) volume := by
      intro N
      have hT_cont : Continuous (fun Z : Fin m → ℝ => T.mulVec (fun l => (Z l : ℂ))) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hp_cont : ∀ n : ℕ, Continuous (fun Z : Fin m → ℝ => p n (fun _ => T.mulVec (fun l => (Z l : ℂ)))) :=
        fun n => (p n).coe_continuous.comp (continuous_pi fun _ => hT_cont)
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    have hbd : ∀ N, ∀ᵐ Z ∂volume,
        ‖(∑ n ∈ Finset.range N, p n (fun _ => T.mulVec (fun l => (Z l : ℂ)))) *
          (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)‖ ≤ bound Z := fun N =>
      Filter.Eventually.of_forall fun Z => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        set x := T.mulVec (fun l => (Z l : ℂ))
        have hsum_bd : ‖∑ n ∈ Finset.range N, p n (fun _ => x)‖ ≤ 11 * M_x x := by
          calc ‖∑ n ∈ Finset.range N, p n (fun _ => x)‖
              ≤ ∑ n ∈ Finset.range N, ‖p n (fun _ => x)‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.range N, (10 / 11 : ℝ) ^ n * M_x x := Finset.sum_le_sum fun n _ => (hp_eval x).1 n
            _ = (∑ n ∈ Finset.range N, (10 / 11 : ℝ) ^ n) * M_x x := (Finset.sum_mul _ _ _).symm
            _ ≤ 11 * M_x x := mul_le_mul_of_nonneg_right (hgeom_sum N) (hM_nn x)
        calc ‖∑ n ∈ Finset.range N, p n (fun _ => x)‖ * Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2)
            ≤ (11 * M_x x) * Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right hsum_bd (Real.exp_pos _).le
          _ = (11 * C_f) * Real.exp (1.21 * c_f * cVecNormSq x + -(∑ l : Fin m, (Z l) ^ 2) / 2) := by
              dsimp [M_x]; rw [Real.exp_add]; ring
          _ ≤ bound Z := by
              dsimp [bound]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hle : 1.21 * c_f * cVecNormSq x ≤ 1.21 * c_f * (d * ∑ l : Fin m, (Z l) ^ 2) :=
                mul_le_mul_of_nonneg_left (hT Z) (by positivity)
              linarith
    have hlim : ∀ᵐ (Z : Fin m → ℝ) ∂volume, Filter.Tendsto (fun N =>
        (∑ n ∈ Finset.range N, p n (fun _ => T.mulVec (fun l => (Z l : ℂ)))) *
        (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ)) Filter.atTop
        (nhds (f (T.mulVec (fun l => (Z l : ℂ))) * (Real.exp (-(∑ l : Fin m, (Z l) ^ 2) / 2) : ℂ))) :=
      Filter.Eventually.of_forall fun Z => ((hp_eval _).2).mul_const _
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence bound hmeas hbound_int hbd hlim
    simpa [gaussExp] using htend.const_mul (((2 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ)
  have h1 := htend_gen T₁ hd₁ hT₁ hc₁
  have h2 := htend_gen T₂ hd₂ hT₂ hc₂
  have h2' : Filter.Tendsto (fun N : ℕ =>
      gaussExp m₁ (fun Z => ∑ n ∈ Finset.range N, p n (fun _ => T₁.mulVec (fun l => (Z l : ℂ)))))
      Filter.atTop (nhds (gaussExp m₂ (fun W => f (T₂.mulVec (fun l => (W l : ℂ)))))) := by
    simpa only [hstep] using h2
  exact tendsto_nhds_unique h1 h2'

private lemma measurePreserving_fin2v_pair {v : ℕ} (eSum : Fin v ⊕ Fin v ≃ Fin (2 * v)) :
    let e : (Fin v → ℝ × ℝ) ≃ᵐ (Fin (2 * v) → ℝ) :=
      { toFun := fun f p => match eSum.symm p with
          | Sum.inl a => (f a).1
          | Sum.inr a => (f a).2
        invFun := fun y a => (y (eSum (Sum.inl a)), y (eSum (Sum.inr a)))
        left_inv := fun f => by funext a; simp
        right_inv := fun y => by
          funext p
          cases hp : eSum.symm p with
          | inl a =>
            have h1 : p = eSum (Sum.inl a) := (eSum.symm_apply_eq).mp hp
            simp [h1]
          | inr a =>
            have h1 : p = eSum (Sum.inr a) := (eSum.symm_apply_eq).mp hp
            simp [h1]
        measurable_toFun := by
          refine measurable_pi_iff.mpr fun p => ?_
          cases hp : eSum.symm p with
          | inl a =>
            have h1 : (fun f : Fin v → ℝ × ℝ => match eSum.symm p with | Sum.inl a => (f a).1 | Sum.inr a => (f a).2) =
                fun f => (f a).1 := funext fun f => by simp [hp]
            exact h1 ▸ measurable_fst.comp (measurable_pi_apply a)
          | inr a =>
            have h1 : (fun f : Fin v → ℝ × ℝ => match eSum.symm p with | Sum.inl a => (f a).1 | Sum.inr a => (f a).2) =
                fun f => (f a).2 := funext fun f => by simp [hp]
            exact h1 ▸ measurable_snd.comp (measurable_pi_apply a)
        measurable_invFun := by
          refine measurable_pi_iff.mpr fun a => Measurable.prodMk
            (measurable_pi_apply (eSum (Sum.inl a))) (measurable_pi_apply (eSum (Sum.inr a))) }
    MeasurePreserving e volume volume := by
  intro e
  refine ⟨e.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun a : Fin v => s (eSum (Sum.inl a)) ×ˢ s (eSum (Sum.inr a))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
    constructor
    · intro h a
      exact ⟨by simpa using h (eSum (Sum.inl a)), by simpa using h (eSum (Sum.inr a))⟩
    · intro h p
      cases hp : eSum.symm p with
      | inl a =>
        have h1 : p = eSum (Sum.inl a) := (eSum.symm_apply_eq).mp hp
        simpa [h1] using (h a).1
      | inr a =>
        have h1 : p = eSum (Sum.inr a) := (eSum.symm_apply_eq).mp hp
        simpa [h1] using (h a).2
  rw [hpre]
  change (Measure.pi (fun _ : Fin v => (volume : Measure ℝ).prod (volume : Measure ℝ))) _ = _
  rw [Measure.pi_pi]
  simp_rw [Measure.prod_prod]
  rw [Finset.prod_mul_distrib, ← Fintype.prod_sum_type (fun r : Fin v ⊕ Fin v => volume (s (eSum r)))]
  exact Equiv.prod_comp eSum (fun p => volume (s p))

private lemma measurePreserving_fin2k_prod {k : ℕ} (eSum : Fin k ⊕ Fin k ≃ Fin (2 * k)) :
    let e : ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (2 * k) → ℝ) :=
      { toFun := fun f p => match eSum.symm p with
          | Sum.inl a => f.1 a
          | Sum.inr a => f.2 a
        invFun := fun y => (fun a => y (eSum (Sum.inl a)), fun a => y (eSum (Sum.inr a)))
        left_inv := fun ⟨f1, f2⟩ => by ext a <;> simp
        right_inv := fun y => by
          funext p
          cases hp : eSum.symm p with
          | inl a =>
            have h1 : p = eSum (Sum.inl a) := (eSum.symm_apply_eq).mp hp
            simp [h1]
          | inr a =>
            have h1 : p = eSum (Sum.inr a) := (eSum.symm_apply_eq).mp hp
            simp [h1]
        measurable_toFun := by
          refine measurable_pi_iff.mpr fun p => ?_
          cases hp : eSum.symm p with
          | inl a =>
            have h1 : (fun f : (Fin k → ℝ) × (Fin k → ℝ) => match eSum.symm p with | Sum.inl a => f.1 a | Sum.inr a => f.2 a) =
                fun f => f.1 a := funext fun f => by simp [hp]
            exact h1 ▸ (measurable_pi_apply a).comp measurable_fst
          | inr a =>
            have h1 : (fun f : (Fin k → ℝ) × (Fin k → ℝ) => match eSum.symm p with | Sum.inl a => f.1 a | Sum.inr a => f.2 a) =
                fun f => f.2 a := funext fun f => by simp [hp]
            exact h1 ▸ (measurable_pi_apply a).comp measurable_snd
        measurable_invFun := Measurable.prodMk
          (measurable_pi_iff.mpr fun a => measurable_pi_apply (eSum (Sum.inl a)))
          (measurable_pi_iff.mpr fun a => measurable_pi_apply (eSum (Sum.inr a))) }
    MeasurePreserving e volume volume := by
  intro e
  refine ⟨e.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun a : Fin k => s (eSum (Sum.inl a))) ×ˢ
      (Set.univ.pi fun a : Fin k => s (eSum (Sum.inr a))) := by
    ext ⟨f1, f2⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
    constructor
    · intro h
      exact ⟨fun a => by simpa using h (eSum (Sum.inl a)), fun a => by simpa using h (eSum (Sum.inr a))⟩
    · rintro ⟨h1, h2⟩ p
      cases hp : eSum.symm p with
      | inl a =>
        have h' : p = eSum (Sum.inl a) := (eSum.symm_apply_eq).mp hp
        simpa [h'] using h1 a
      | inr a =>
        have h' : p = eSum (Sum.inr a) := (eSum.symm_apply_eq).mp hp
        simpa [h'] using h2 a
  rw [hpre]
  change ((Measure.pi (fun _ : Fin k => (volume : Measure ℝ))).prod
    (Measure.pi (fun _ : Fin k => (volume : Measure ℝ)))) _ = _
  rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Fintype.prod_sum_type (fun r : Fin k ⊕ Fin k => volume (s (eSum r)))]
  exact Equiv.prod_comp eSum (fun p => volume (s p))

/-- Canonical complex Gaussian expectation `E_Sig[f(ξ)]` using the Takagi factor of `Sig = Sigᵀ`. -/
noncomputable def complexGaussExp {v : ℕ} (Sig : Matrix (Fin v) (Fin v) ℂ) (hSig : Sigᵀ = Sig)
    (f : (Fin v → ℂ) → ℂ) : ℂ :=
  let C_T := (exists_takagi_factor Sig hSig).choose
  gaussExp v (fun Z => f (C_T.mulVec (fun j => (Z j : ℂ))))

lemma takagiFactor_spec {v : ℕ} (Sig : Matrix (Fin v) (Fin v) ℂ) (hSig : Sigᵀ = Sig) :
    let C_T := (exists_takagi_factor Sig hSig).choose
    C_T * C_Tᵀ = Sig ∧ cMatOpNorm C_T ^ 2 = cMatOpNorm Sig :=
  let ⟨h1, h2, _⟩ := (exists_takagi_factor Sig hSig).choose_spec
  ⟨h1, h2⟩

/-- **Real-Gaussian Domination Bound (`paper.tex` lines 604–615)**:
    for ANY complex symmetric `Sig : Matrix (Fin v) (Fin v) ℂ` with `cMatOpNorm Sig ≤ d`, `0 < d`,
    and ANY family of entire functions `h : Fin v → ℂ → ℂ` with `‖h a w‖ ≤ K a * exp(c_f * ‖w‖²)`
    (`0 ≤ c_f`, `c_f * d ≤ 1 / 6`):
    `‖complexGaussExp Sig hSig (fun x => ∏ a, h a (x a))‖ ≤ 3^v * ∏ a, ((2π)⁻¹ * ∫ p : ℝ × ℝ, ‖h a (√(3d/2)(p.1 + i p.2))‖ * exp(-(p.1² + p.2²)/2))`. -/
theorem complexGaussExp_prod_norm_le {v : ℕ} (Sig : Matrix (Fin v) (Fin v) ℂ) (hSig : Sigᵀ = Sig)
    {d c_f : ℝ} (hd_pos : 0 < d) (hcf : 0 ≤ c_f) (hcfd : c_f * d ≤ 1 / 6) (hSig_op : cMatOpNorm Sig ≤ d)
    (h : Fin v → ℂ → ℂ) (hh_anal : ∀ a : Fin v, AnalyticOnNhd ℂ (h a) Set.univ)
    (K : Fin v → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hh_bd : ∀ (a : Fin v) (w : ℂ), ‖h a w‖ ≤ K a * Real.exp (c_f * ‖w‖ ^ 2)) :
    ‖complexGaussExp Sig hSig (fun x => ∏ a : Fin v, h a (x a))‖ ≤
      (3 : ℝ) ^ v * ∏ a : Fin v,
        ((2 * Real.pi : ℝ)⁻¹ *
          ∫ p : ℝ × ℝ, ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
  -- Reindex Fin v ⊕ Fin v ≃ Fin (2 * v)
  let eSum : Fin v ⊕ Fin v ≃ Fin (2 * v) :=
    (Equiv.sumCongr (Equiv.refl (Fin v)) (Equiv.refl (Fin v))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let V0 := realCov2v Sig d
  have ⟨hV0_sym, hV0_bds⟩ := realCov2v_symm_and_bounds Sig hSig hd_pos hSig_op
  let V : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := Matrix.of fun p q => V0 (eSum.symm p) (eSum.symm q)
  have hV_sym : V.IsHermitian := by
    rw [Matrix.IsHermitian]; ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, V, Matrix.of_apply]
    have := congr_fun (congr_fun hV0_sym (eSum.symm q)) (eSum.symm p)
    simpa [Matrix.conjTranspose_apply, star_trivial, V0] using this.symm
  have hV_bds : ∀ w : Fin (2 * v) → ℝ,
      (d / 2) * (∑ p : Fin (2 * v), (w p) ^ 2) ≤ dotProduct w (V.mulVec w) ∧
      dotProduct w (V.mulVec w) ≤ (3 * d / 2) * (∑ p : Fin (2 * v), (w p) ^ 2) := by
    intro w
    let w0 : Fin v ⊕ Fin v → ℝ := fun r => w (eSum r)
    have hsum : ∑ p : Fin (2 * v), (w p) ^ 2 = ∑ r : Fin v ⊕ Fin v, (w0 r) ^ 2 :=
      (Equiv.sum_comp eSum (fun p => (w p) ^ 2)).symm
    have hquad : dotProduct w (V.mulVec w) = dotProduct w0 (V0.mulVec w0) := by
      simp only [dotProduct, Matrix.mulVec, V, Matrix.of_apply]
      rw [← Equiv.sum_comp eSum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [w0]; congr 1
      rw [← Equiv.sum_comp eSum]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hsum, hquad]; exact hV0_bds w0
  -- Spectral decomposition of V = U * diag(lam) * Uᵀ with d/2 ≤ lam p ≤ 3d/2!
  let U : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := (hV_sym.eigenvectorUnitary : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ)
  let lam : Fin (2 * v) → ℝ := hV_sym.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hV_sym.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hV_sym.eigenvectorUnitary
  have hV_diag : V = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hV_sym.spectral_theorem
  have hlam_bds : ∀ p : Fin (2 * v), d / 2 ≤ lam p ∧ lam p ≤ 3 * d / 2 := by
    intro p
    let vp : Fin (2 * v) → ℝ := WithLp.ofLp (hV_sym.eigenvectorBasis p)
    have hv1 : ∑ q : Fin (2 * v), (vp q) ^ 2 = 1 := by
      have h1 : ‖hV_sym.eigenvectorBasis p‖ ^ 2 = 1 := by rw [hV_sym.eigenvectorBasis.orthonormal.1 p, one_pow]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
      simpa [vp, Real.norm_eq_abs, sq_abs] using h1
    have hVvp : V.mulVec vp = lam p • vp := hV_sym.mulVec_eigenvectorBasis p
    have hdot : dotProduct vp (V.mulVec vp) = lam p := by
      rw [hVvp, dotProduct_smul, smul_eq_mul]
      have : dotProduct vp vp = 1 := by simpa [dotProduct, sq] using hv1
      rw [this, mul_one]
    have hb := hV_bds vp
    rw [hv1, mul_one, mul_one, hdot] at hb
    exact hb
  have hlam_pos : ∀ p : Fin (2 * v), 0 < lam p := fun p => by linarith [(hlam_bds p).1]
  -- Real symmetric square root V_sqrt = U * diag(√lam) * Uᵀ and its inverse V_isqrt = U * diag(1/√lam) * Uᵀ!
  let V_sqrt : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := U * Matrix.diagonal (fun p => Real.sqrt (lam p)) * Uᵀ
  let V_isqrt : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := U * Matrix.diagonal (fun p => (Real.sqrt (lam p))⁻¹) * Uᵀ
  have hVs_sym : V_sqrtᵀ = V_sqrt := by
    dsimp [V_sqrt]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hVs_sq : V_sqrt * V_sqrtᵀ = V := by
    rw [hVs_sym]; dsimp [V_sqrt]
    calc (U * Matrix.diagonal (fun p => Real.sqrt (lam p)) * Uᵀ) *
          (U * Matrix.diagonal (fun p => Real.sqrt (lam p)) * Uᵀ)
        = U * (Matrix.diagonal (fun p => Real.sqrt (lam p)) * (Uᵀ * U) *
            Matrix.diagonal (fun p => Real.sqrt (lam p))) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun p => Real.sqrt (lam p) * Real.sqrt (lam p)) * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal lam * Uᵀ := by
          congr 2; ext p q; simp only [Matrix.diagonal_apply]; split_ifs
          · exact Real.mul_self_sqrt (hlam_pos p).le
          · rfl
      _ = V := hV_diag.symm
  have hVs_inv1 : V_sqrt * V_isqrt = 1 := by
    dsimp [V_sqrt, V_isqrt]
    calc (U * Matrix.diagonal (fun p => Real.sqrt (lam p)) * Uᵀ) *
          (U * Matrix.diagonal (fun p => (Real.sqrt (lam p))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun p => Real.sqrt (lam p)) * (Uᵀ * U) *
            Matrix.diagonal (fun p => (Real.sqrt (lam p))⁻¹)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun p => Real.sqrt (lam p) * (Real.sqrt (lam p))⁻¹) * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          have hd1 : Matrix.diagonal (fun p => Real.sqrt (lam p) * (Real.sqrt (lam p))⁻¹) = 1 := by
            ext p q; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs
            · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos p)).ne'
            · rfl
          rw [hd1, Matrix.mul_one, hU1]
  have hVs_inv2 : V_isqrt * V_sqrt = 1 := by
    dsimp [V_sqrt, V_isqrt]
    calc (U * Matrix.diagonal (fun p => (Real.sqrt (lam p))⁻¹) * Uᵀ) *
          (U * Matrix.diagonal (fun p => Real.sqrt (lam p)) * Uᵀ)
        = U * (Matrix.diagonal (fun p => (Real.sqrt (lam p))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun p => Real.sqrt (lam p))) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun p => (Real.sqrt (lam p))⁻¹ * Real.sqrt (lam p)) * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          have hd1 : Matrix.diagonal (fun p => (Real.sqrt (lam p))⁻¹ * Real.sqrt (lam p)) = 1 := by
            ext p q; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs
            · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos p)).ne'
            · rfl
          rw [hd1, Matrix.mul_one, hU1]
  -- Define complex map T₂ : Matrix (Fin v) (Fin (2 * v)) ℂ with T₂ * T₂ᵀ = Sig!
  let J : Matrix (Fin v) (Fin (2 * v)) ℂ :=
    Matrix.of fun i p =>
      match eSum.symm p with
      | Sum.inl j => if i = j then 1 else 0
      | Sum.inr j => if i = j then Complex.I else 0
  let T₂ : Matrix (Fin v) (Fin (2 * v)) ℂ := J * V_sqrt.map Complex.ofReal
  have hT₂_apply : ∀ (W : Fin (2 * v) → ℝ) (i : Fin v),
      T₂.mulVec (fun p => (W p : ℂ)) i =
        ((V_sqrt.mulVec W (eSum (Sum.inl i)) : ℝ) : ℂ) +
        Complex.I * ((V_sqrt.mulVec W (eSum (Sum.inr i)) : ℝ) : ℂ) := by
    intro W i
    dsimp [T₂]
    rw [← Matrix.mulVec_mulVec]
    have hVmap : (V_sqrt.map Complex.ofReal).mulVec (fun p => (W p : ℂ)) =
        fun p => ((V_sqrt.mulVec W p : ℝ) : ℂ) := by
      ext p; simp [Matrix.mulVec, dotProduct]
    rw [hVmap]
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply]
    rw [← Equiv.sum_comp eSum]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hT₂_cov : T₂ * T₂ᵀ = Sig := by
    have hVmap_sq : V_sqrt.map Complex.ofReal * (V_sqrt.map Complex.ofReal)ᵀ = V.map Complex.ofReal := by
      rw [← hVs_sq]; ext p q; simp [Matrix.mul_apply]
    have h1 : T₂ * T₂ᵀ = J * V.map Complex.ofReal * Jᵀ := by
      dsimp [T₂]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V_sqrt.map Complex.ofReal),
        hVmap_sq, Matrix.mul_assoc]
    rw [h1]
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [← Equiv.sum_comp eSum]
    simp only [Equiv.symm_apply_apply]
    have hinner : ∀ s : Fin v ⊕ Fin v,
        (∑ p : Fin (2 * v), (match eSum.symm p with
            | Sum.inl l => if i = l then (1 : ℂ) else 0
            | Sum.inr l => if i = l then Complex.I else 0) * (V p (eSum s) : ℂ)) =
        (V0 (Sum.inl i) s : ℂ) + Complex.I * (V0 (Sum.inr i) s : ℂ) := by
      intro s
      rw [← Equiv.sum_comp eSum]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, V, Matrix.of_apply]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, Fintype.sum_sum_type]
    have hL : ∑ l : Fin v, ((V0 (Sum.inl i) (Sum.inl l) : ℂ) + Complex.I * (V0 (Sum.inr i) (Sum.inl l) : ℂ)) *
        (if j = l then (1 : ℂ) else 0) =
        (V0 (Sum.inl i) (Sum.inl j) : ℂ) + Complex.I * (V0 (Sum.inr i) (Sum.inl j) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ l : Fin v, ((V0 (Sum.inl i) (Sum.inr l) : ℂ) + Complex.I * (V0 (Sum.inr i) (Sum.inr l) : ℂ)) *
        (if j = l then Complex.I else 0) =
        ((V0 (Sum.inl i) (Sum.inr j) : ℂ) + Complex.I * (V0 (Sum.inr i) (Sum.inr j) : ℂ)) * Complex.I := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    apply Complex.ext
    · by_cases hij : i = j
      · subst hij; simp [V0, realCov2v]; ring
      · simp [V0, realCov2v, hij]; ring
    · by_cases hij : i = j
      · subst hij; simp [V0, realCov2v]; ring
      · simp [V0, realCov2v, hij]; ring
  have hT₂_norm : ∀ W : Fin (2 * v) → ℝ,
      cVecNormSq (T₂.mulVec (fun p => (W p : ℂ))) ≤ (3 * d / 2) * ∑ p : Fin (2 * v), (W p) ^ 2 := by
    intro W
    have hsq : cVecNormSq (T₂.mulVec (fun p => (W p : ℂ))) = ∑ p : Fin (2 * v), (V_sqrt.mulVec W p) ^ 2 := by
      unfold cVecNormSq
      rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT₂_apply W i, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hsq]
    have hdot : ∑ p : Fin (2 * v), (V_sqrt.mulVec W p) ^ 2 = dotProduct W (V.mulVec W) := by
      have h1 : dotProduct (V_sqrt.mulVec W) (V_sqrt.mulVec W) = dotProduct W (V.mulVec W) := by
        calc dotProduct (V_sqrt.mulVec W) (V_sqrt.mulVec W)
            = dotProduct W (V_sqrtᵀ.mulVec (V_sqrt.mulVec W)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
          _ = dotProduct W ((V_sqrt * V_sqrtᵀ).mulVec W) := by rw [Matrix.mulVec_mulVec, hVs_sym]
          _ = dotProduct W (V.mulVec W) := by rw [hVs_sq]
      simpa [dotProduct, sq] using h1
    rw [hdot]; exact (hV_bds W).2
  -- Apply gaussExp_real_map_eq_of_cov to switch from Takagi factor C_T to T₂!
  let C_T := (exists_takagi_factor Sig hSig).choose
  have ⟨hCT_fac, hCT_op⟩ := takagiFactor_spec Sig hSig
  have hCT_norm : ∀ Z : Fin v → ℝ,
      cVecNormSq (C_T.mulVec (fun j => (Z j : ℂ))) ≤ d * ∑ j : Fin v, (Z j) ^ 2 := by
    intro Z
    rw [← cVecNorm_sq]
    have h1 := cVecNorm_mulVec_le C_T (fun j => (Z j : ℂ))
    have hzn : cVecNormSq (fun j : Fin v => (Z j : ℂ)) = ∑ j : Fin v, (Z j) ^ 2 := by
      unfold cVecNormSq; refine Finset.sum_congr rfl fun j _ => by simp
    calc cVecNorm (C_T.mulVec (fun j => (Z j : ℂ))) ^ 2
        ≤ (cMatOpNorm C_T * cVecNorm (fun j => (Z j : ℂ))) ^ 2 := pow_le_pow_left₀ (cVecNorm_nonneg _) h1 2
      _ = cMatOpNorm Sig * ∑ j : Fin v, (Z j) ^ 2 := by rw [mul_pow, hCT_op, cVecNorm_sq, hzn]
      _ ≤ d * ∑ j : Fin v, (Z j) ^ 2 := mul_le_mul_of_nonneg_right hSig_op (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let F : (Fin v → ℂ) → ℂ := fun x => ∏ a : Fin v, h a (x a)
  have hF_anal : AnalyticOnNhd ℂ F Set.univ :=
    Finset.analyticOnNhd_fun_prod Finset.univ fun a _ =>
      (hh_anal a).comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin v => ℂ) a).analyticOnNhd Set.univ)
        (fun _ _ => Set.mem_univ _)
  have hF_bd : ∀ x : Fin v → ℂ, ‖F x‖ ≤ (∏ a : Fin v, K a) * Real.exp (c_f * cVecNormSq x) := by
    intro x; dsimp [F]; rw [norm_prod]
    calc ∏ a : Fin v, ‖h a (x a)‖ ≤ ∏ a : Fin v, (K a * Real.exp (c_f * ‖x a‖ ^ 2)) := by
          gcongr with a _; exact hh_bd a (x a)
      _ = (∏ a : Fin v, K a) * ∏ a : Fin v, Real.exp (c_f * ‖x a‖ ^ 2) := Finset.prod_mul_distrib
      _ = (∏ a : Fin v, K a) * Real.exp (c_f * cVecNormSq x) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]; rfl
  have heq_V : complexGaussExp Sig hSig F = gaussExp (2 * v) (fun W => F (T₂.mulVec (fun p => (W p : ℂ)))) := by
    change gaussExp v (fun Z => F (C_T.mulVec (fun j => (Z j : ℂ)))) = _
    exact gaussExp_real_map_eq_of_cov C_T T₂ (hCT_fac.trans hT₂_cov.symm)
      hd_pos.le (by positivity) hCT_norm hT₂_norm F hF_anal
      (Finset.prod_nonneg fun a _ => hK a) hcf (by nlinarith) (by nlinarith) hF_bd
  rw [heq_V]
  -- Change of variables y = √(2 / (3d)) * V_sqrt *ᵥ W (so W = √(3d / 2) * V_isqrt *ᵥ y)!
  let sc : ℝ := Real.sqrt (3 * d / 2)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hsc_sq : sc ^ 2 = 3 * d / 2 := Real.sq_sqrt (by positivity)
  let A_chg : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := sc • V_isqrt
  let A_inv : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := sc⁻¹ • V_sqrt
  have hA1 : A_chg * A_inv = 1 := by
    dsimp [A_chg, A_inv]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsc_pos.ne', one_smul, hVs_inv2]
  have hA2 : A_inv * A_chg = 1 := by
    dsimp [A_chg, A_inv]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsc_pos.ne', one_smul, hVs_inv1]
  let eChg : (Fin (2 * v) → ℝ) ≃ₗ[ℝ] (Fin (2 * v) → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin A_chg) (Matrix.mulVecLin A_inv)
      (by apply LinearMap.ext; intro y; change A_chg.mulVec (A_inv.mulVec y) = y
          rw [Matrix.mulVec_mulVec, hA1, Matrix.one_mulVec])
      (by apply LinearMap.ext; intro y; change A_inv.mulVec (A_chg.mulVec y) = y
          rw [Matrix.mulVec_mulVec, hA2, Matrix.one_mulVec])
  -- Compute |det eChg| = (∏ p, sc / √(lam p)) ≤ 3^v!
  have hdet_A : |A_chg.det| ≤ (3 : ℝ) ^ v := by
    have hUdet : |U.det| = 1 := by
      have hsq : U.det ^ 2 = 1 := by
        calc U.det ^ 2 = U.det * Uᵀ.det := by rw [sq, Matrix.det_transpose]
          _ = (U * Uᵀ).det := (Matrix.det_mul U Uᵀ).symm
          _ = 1 := by rw [hU1, Matrix.det_one]
      have habs : |U.det| ^ 2 = 1 := by rw [sq_abs, hsq]
      nlinarith [abs_nonneg U.det]
    have hdet_eq : A_chg.det = (∏ p : Fin (2 * v), (sc * (Real.sqrt (lam p))⁻¹)) * U.det ^ 2 := by
      dsimp [A_chg, V_isqrt]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hdet_eq, abs_mul, abs_pow, hUdet, one_pow, mul_one,
      abs_of_nonneg (Finset.prod_nonneg fun p _ => by positivity)]
    have hterm : ∀ p : Fin (2 * v), sc * (Real.sqrt (lam p))⁻¹ ≤ Real.sqrt 3 := fun p => by
      have h1 : Real.sqrt (d / 2) ≤ Real.sqrt (lam p) := Real.sqrt_le_sqrt (hlam_bds p).1
      have h2 : (Real.sqrt (lam p))⁻¹ ≤ (Real.sqrt (d / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) h1
      calc sc * (Real.sqrt (lam p))⁻¹ ≤ sc * (Real.sqrt (d / 2))⁻¹ := mul_le_mul_of_nonneg_left h2 hsc_pos.le
        _ = Real.sqrt 3 := by
            dsimp [sc]
            rw [show 3 * d / 2 = 3 * (d / 2) by ring, Real.sqrt_mul (by norm_num),
              mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
    calc ∏ p : Fin (2 * v), (sc * (Real.sqrt (lam p))⁻¹)
        ≤ ∏ _p : Fin (2 * v), Real.sqrt 3 := by gcongr with p _; exact hterm p
      _ = (Real.sqrt 3) ^ (2 * v) := by simp
      _ = (3 : ℝ) ^ v := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
  -- Also ‖A_chg *ᵥ y‖² ≥ ‖y‖² for every y (since sc / √(lam p) ≥ 1)!
  have hquad_ge : ∀ y : Fin (2 * v) → ℝ,
      ∑ p : Fin (2 * v), (y p) ^ 2 ≤ ∑ p : Fin (2 * v), (A_chg.mulVec y p) ^ 2 := by
    intro y
    let z := Uᵀ.mulVec y
    have hnorm_y : ∑ p : Fin (2 * v), (y p) ^ 2 = ∑ p : Fin (2 * v), (z p) ^ 2 := by
      have h1 : dotProduct z z = dotProduct y y := by
        dsimp [z]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1.symm
    have hnorm_A : ∑ p : Fin (2 * v), (A_chg.mulVec y p) ^ 2 =
        ∑ p : Fin (2 * v), (sc ^ 2 / lam p) * (z p) ^ 2 := by
      have h1 : A_chg.mulVec y = U.mulVec (fun p => (sc * (Real.sqrt (lam p))⁻¹) * z p) := by
        dsimp [A_chg, V_isqrt, z]
        rw [Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
        congr 1; ext p
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]; ring
      have h2 : dotProduct (A_chg.mulVec y) (A_chg.mulVec y) =
          dotProduct (fun p => (sc * (Real.sqrt (lam p))⁻¹) * z p)
            (fun p => (sc * (Real.sqrt (lam p))⁻¹) * z p) := by
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      have h3 : ∑ p : Fin (2 * v), (A_chg.mulVec y p) ^ 2 =
          ∑ p : Fin (2 * v), ((sc * (Real.sqrt (lam p))⁻¹) * z p) ^ 2 := by
        simpa [dotProduct, sq] using h2
      rw [h3]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (hlam_pos p).le, div_eq_mul_inv]
    rw [hnorm_y, hnorm_A]
    refine Finset.sum_le_sum fun p _ => ?_
    have hge1 : 1 ≤ sc ^ 2 / lam p := by
      rw [hsc_sq, one_le_div (hlam_pos p)]; exact (hlam_bds p).2
    nlinarith [sq_nonneg (z p)]
  -- Under W = A_chg *ᵥ y, V_sqrt *ᵥ W = sc • y!
  have hVs_A : ∀ y : Fin (2 * v) → ℝ, V_sqrt.mulVec (A_chg.mulVec y) = sc • y := fun y => by
    dsimp [A_chg]; rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hVs_inv1, Matrix.one_mulVec]
  -- Apply change of variables W = eChg y inside gaussExp (2 * v)!
  dsimp [gaussExp]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le]
  let G : (Fin (2 * v) → ℝ) → ℂ := fun W =>
    F (T₂.mulVec (fun p => (W p : ℂ))) * (Real.exp (-(∑ p : Fin (2 * v), (W p) ^ 2) / 2) : ℂ)
  have hchg_int : ∫ W : Fin (2 * v) → ℝ, G W = |A_chg.det| • ∫ y : Fin (2 * v) → ℝ, G (A_chg.mulVec y) := by
    have hmap : Measure.map eChg volume = ENNReal.ofReal |A_chg.det|⁻¹ • (volume : Measure (Fin (2 * v) → ℝ)) := by
      have he_meas : Measurable (⇑eChg) := eChg.toContinuousLinearEquiv.continuous.measurable
      ext s hs
      rw [Measure.map_apply he_meas hs, smul_apply, smul_eq_mul]
      have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (Fin (2 * v) → ℝ))) eChg s
      rw [hpre]
      have hdet_symm : |LinearMap.det (eChg.symm : (Fin (2 * v) → ℝ) →ₗ[ℝ] (Fin (2 * v) → ℝ))| = |A_chg.det|⁻¹ := by
        have h1 : LinearMap.det (eChg.symm : (Fin (2 * v) → ℝ) →ₗ[ℝ] (Fin (2 * v) → ℝ)) = A_inv.det :=
          Matrix.det_mulVecLin A_inv
        have h2 : A_chg.det * A_inv.det = 1 := by rw [← Matrix.det_mul, hA1, Matrix.det_one]
        have hne : A_chg.det ≠ 0 := left_ne_zero_of_mul_eq_one h2
        rw [h1, ← abs_inv]; congr 1
        exact eq_inv_of_mul_eq_one_right h2
      rw [hdet_symm]
    have h1 := eChg.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map (μ := volume) (g := G)
    rw [show ⇑eChg.toContinuousLinearEquiv.toHomeomorph = ⇑eChg from rfl, hmap, integral_smul_measure] at h1
    have hdet_pos : 0 < |A_chg.det| := by
      have h2 : A_chg.det * A_inv.det = 1 := by rw [← Matrix.det_mul, hA1, Matrix.det_one]
      exact abs_pos.mpr (left_ne_zero_of_mul_eq_one h2)
    have h2 : ENNReal.toReal (ENNReal.ofReal |A_chg.det|⁻¹) = |A_chg.det|⁻¹ :=
      ENNReal.toReal_ofReal (inv_nonneg.mpr hdet_pos.le)
    rw [h2] at h1
    have h3 := congrArg (fun x : ℂ => |A_chg.det| • x) h1.symm
    rw [smul_smul, mul_inv_cancel₀ hdet_pos.ne', one_smul] at h3
    simpa [eChg, Matrix.mulVecLin_apply] using h3.symm
  rw [hchg_int, norm_smul, Real.norm_of_nonneg (abs_nonneg _)]
  -- Bound ‖∫ y, G (A_chg *ᵥ y)‖ ≤ ∫ y, ∏ a, ‖h a (sc (y_{inl a} + i y_{inr a}))‖ * exp(-(y_{inl a}² + y_{inr a}²)/2)!
  let H_prod : (Fin (2 * v) → ℝ) → ℝ := fun y =>
    ∏ a : Fin v,
      (‖h a ((sc : ℂ) * ((y (eSum (Sum.inl a)) : ℂ) + Complex.I * (y (eSum (Sum.inr a)) : ℂ)))‖ *
        Real.exp (-((y (eSum (Sum.inl a))) ^ 2 + (y (eSum (Sum.inr a))) ^ 2) / 2))
  have hG_le : ∀ y : Fin (2 * v) → ℝ, ‖G (A_chg.mulVec y)‖ ≤ H_prod y := by
    intro y
    dsimp [G, F, H_prod]
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Finset.prod_mul_distrib, ← Real.exp_sum]
    have harg : ∀ a : Fin v,
        T₂.mulVec (fun p => (A_chg.mulVec y p : ℂ)) a =
        (sc : ℂ) * ((y (eSum (Sum.inl a)) : ℂ) + Complex.I * (y (eSum (Sum.inr a)) : ℂ)) := fun a => by
      rw [hT₂_apply, hVs_A]; simp [Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [harg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hsum_y : ∑ a : Fin v, -((y (eSum (Sum.inl a))) ^ 2 + (y (eSum (Sum.inr a))) ^ 2) / 2 =
        -(∑ p : Fin (2 * v), (y p) ^ 2) / 2 := by
      rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
        Finset.sum_div]
    rw [hsum_y]
    have hq := hquad_ge y
    linarith
  have hH_int : Integrable H_prod volume := by
    have hcont : Continuous H_prod := by
      dsimp [H_prod]
      have hh_cont : ∀ a : Fin v, Continuous (h a) := fun a => continuousOn_univ.mp (hh_anal a).continuousOn
      fun_prop
    have hdom_bd : ∀ y : Fin (2 * v) → ℝ, H_prod y ≤
        (∏ a : Fin v, K a) * Real.exp (-(1 / 4 : ℝ) * ∑ p : Fin (2 * v), (y p) ^ 2) := by
      intro y
      dsimp [H_prod]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      have h1 : ∏ a : Fin v, ‖h a ((sc : ℂ) * ((y (eSum (Sum.inl a)) : ℂ) + Complex.I * (y (eSum (Sum.inr a)) : ℂ)))‖ ≤
          (∏ a : Fin v, K a) * Real.exp ((1 / 4 : ℝ) * ∑ p : Fin (2 * v), (y p) ^ 2) := by
        calc _ ≤ ∏ a : Fin v, (K a * Real.exp (c_f * ‖(sc : ℂ) * ((y (eSum (Sum.inl a)) : ℂ) + Complex.I * (y (eSum (Sum.inr a)) : ℂ))‖ ^ 2)) := by
              gcongr with a _; exact hh_bd a _
          _ = (∏ a : Fin v, K a) * Real.exp (∑ a : Fin v, c_f * ((3 * d / 2) * ((y (eSum (Sum.inl a))) ^ 2 + (y (eSum (Sum.inr a))) ^ 2))) := by
              rw [Finset.prod_mul_distrib, ← Real.exp_sum]
              congr 2; refine Finset.sum_congr rfl fun a _ => ?_
              rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, hsc_sq,
                Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          _ ≤ (∏ a : Fin v, K a) * Real.exp ((1 / 4 : ℝ) * ∑ p : Fin (2 * v), (y p) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun a _ => hK a)
              rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_le_sum fun a _ => ?_
              have hle : c_f * (3 * d / 2) ≤ 1 / 4 := by linarith
              nlinarith [sq_nonneg (y (eSum (Sum.inl a))), sq_nonneg (y (eSum (Sum.inr a)))]
      have hsum_y : ∑ a : Fin v, -((y (eSum (Sum.inl a))) ^ 2 + (y (eSum (Sum.inr a))) ^ 2) / 2 =
          -(∑ p : Fin (2 * v), (y p) ^ 2) / 2 := by
        rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
          Finset.sum_div]
      rw [hsum_y]
      calc _ ≤ ((∏ a : Fin v, K a) * Real.exp ((1 / 4 : ℝ) * ∑ p : Fin (2 * v), (y p) ^ 2)) *
              Real.exp (-(∑ p : Fin (2 * v), (y p) ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (∏ a : Fin v, K a) * Real.exp (-(1 / 4 : ℝ) * ∑ p : Fin (2 * v), (y p) ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hdom_int : Integrable (fun y : Fin (2 * v) → ℝ =>
        (∏ a : Fin v, K a) * Real.exp (-(1 / 4 : ℝ) * ∑ p : Fin (2 * v), (y p) ^ 2)) volume := by
      have h1 := (integrable_exp_neg_quad_add_lin (k := 2 * v) (c := 1 / 4) (L := 0) (by norm_num)).const_mul (∏ a : Fin v, K a)
      refine h1.congr (Filter.Eventually.of_forall fun y => by simp)
    exact hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun a _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact hdom_bd y)
  have hG_norm_int : Integrable (fun y : Fin (2 * v) → ℝ => ‖G (A_chg.mulVec y)‖) volume := by
    have hh_cont : ∀ a : Fin v, Continuous (h a) := fun a => continuousOn_univ.mp (hh_anal a).continuousOn
    have hcont : Continuous (fun y : Fin (2 * v) → ℝ => G (A_chg.mulVec y)) := by
      dsimp [G, F]; simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact hH_int.mono' hcont.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG_le y)
  -- Factor ∫ y, H_prod y = ∏ a, ∫ p : ℝ × ℝ, ‖h a (sc (p.1 + i p.2))‖ * exp(-(p.1² + p.2²)/2) via orthogonal coordinate permutation!
  have hH_factor : ∫ y : Fin (2 * v) → ℝ, H_prod y =
      ∏ a : Fin v, ∫ p : ℝ × ℝ,
        ‖h a ((sc : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
    let mePair : (Fin v → ℝ × ℝ) ≃ᵐ (Fin (2 * v) → ℝ) :=
      { toFun := fun f p => match eSum.symm p with
          | Sum.inl a => (f a).1
          | Sum.inr a => (f a).2
        invFun := fun y a => (y (eSum (Sum.inl a)), y (eSum (Sum.inr a)))
        left_inv := fun f => by funext a; simp
        right_inv := fun y => by
          funext p
          cases hp : eSum.symm p with
          | inl a =>
            have h1 : p = eSum (Sum.inl a) := (eSum.symm_apply_eq).mp hp
            simp [h1]
          | inr a =>
            have h1 : p = eSum (Sum.inr a) := (eSum.symm_apply_eq).mp hp
            simp [h1]
        measurable_toFun := by
          refine measurable_pi_iff.mpr fun p => ?_
          cases hp : eSum.symm p with
          | inl a =>
            have h1 : (fun f : Fin v → ℝ × ℝ => match eSum.symm p with | Sum.inl a => (f a).1 | Sum.inr a => (f a).2) =
                fun f => (f a).1 := funext fun f => by simp [hp]
            exact h1 ▸ measurable_fst.comp (measurable_pi_apply a)
          | inr a =>
            have h1 : (fun f : Fin v → ℝ × ℝ => match eSum.symm p with | Sum.inl a => (f a).1 | Sum.inr a => (f a).2) =
                fun f => (f a).2 := funext fun f => by simp [hp]
            exact h1 ▸ measurable_snd.comp (measurable_pi_apply a)
        measurable_invFun := by
          refine measurable_pi_iff.mpr fun a => Measurable.prodMk
            (measurable_pi_apply (eSum (Sum.inl a))) (measurable_pi_apply (eSum (Sum.inr a))) }
    have hmp_all : MeasurePreserving mePair volume volume := measurePreserving_fin2v_pair eSum
    have hcomp_eq : ∀ f : Fin v → ℝ × ℝ, H_prod (mePair f) =
        ∏ a : Fin v, (‖h a ((sc : ℂ) * (((f a).1 : ℂ) + Complex.I * ((f a).2 : ℂ)))‖ *
          Real.exp (-(((f a).1) ^ 2 + ((f a).2) ^ 2) / 2)) := by
      intro f; dsimp [H_prod, mePair]
      refine Finset.prod_congr rfl fun a _ => by simp
    have hint_eq := hmp_all.integral_comp mePair.measurableEmbedding H_prod
    rw [← hint_eq]
    simp_rw [hcomp_eq]
    exact MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (a : Fin v) (p : ℝ × ℝ) =>
        ‖h a ((sc : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
  have hint_bd : ‖∫ y : Fin (2 * v) → ℝ, G (A_chg.mulVec y)‖ ≤
      ∏ a : Fin v, ∫ p : ℝ × ℝ,
        ‖h a ((sc : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
    rw [← hH_factor]
    calc ‖∫ y, G (A_chg.mulVec y)‖ ≤ ∫ y, ‖G (A_chg.mulVec y)‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ y, H_prod y := MeasureTheory.integral_mono hG_norm_int hH_int hG_le
  have hpi_pow : ((2 * Real.pi : ℝ) ^ (-((2 * v : ℕ) : ℝ) / 2)) = ∏ _a : Fin v, (2 * Real.pi : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_neg_one,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  calc ((2 * Real.pi : ℝ) ^ (-((2 * v : ℕ) : ℝ) / 2)) * (|A_chg.det| * ‖∫ y, G (A_chg.mulVec y)‖)
      ≤ ((2 * Real.pi : ℝ) ^ (-((2 * v : ℕ) : ℝ) / 2)) * ((3 : ℝ) ^ v *
          ∏ a : Fin v, ∫ p : ℝ × ℝ,
            ‖h a ((sc : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
        gcongr
    _ = (3 : ℝ) ^ v * ∏ a : Fin v, ((2 * Real.pi : ℝ)⁻¹ *
          ∫ p : ℝ × ℝ, ‖h a ((sc : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
        rw [Finset.prod_mul_distrib, ← hpi_pow]; ring

/-! ### Part 3B: Block-Pinching Factorization, Sub-Cluster Bound, and Gaussian IBP -/

lemma cVecNormSq_mulVec_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ) :
    cVecNormSq (A.mulVec v) ≤ cMatOpNorm A ^ 2 * cVecNormSq v := by
  rw [← cVecNorm_sq, ← cVecNorm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (cVecNorm_nonneg _) (cVecNorm_mulVec_le A v) 2

/-- **Block-Pinching Factorization**: under `blockPinch C Sig`, the coordinates inside `C` and outside
    `C` are independent complex Gaussians, so `E_{blockPinch C Sig}[∏ a, h_a(x_a)]` factors into
    `E_Sig[∏_{a ∈ C} h_a(x_a)] * E_Sig[∏_{a ∉ C} h_a(x_a)]`. -/
theorem complexGaussExp_blockPinch_factor {k : ℕ} (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig)
    (C : Finset (Fin k)) {d c_f : ℝ} (hd_nn : 0 ≤ d) (hcf : 0 ≤ c_f) (hcfd : c_f * d ≤ 1 / 4)
    (hSig_op : cMatOpNorm Sig ≤ d)
    (h : Fin k → ℂ → ℂ) (hh_anal : ∀ a : Fin k, AnalyticOnNhd ℂ (h a) Set.univ)
    (K : Fin k → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hh_bd : ∀ (a : Fin k) (w : ℂ), ‖h a w‖ ≤ K a * Real.exp (c_f * ‖w‖ ^ 2)) :
    complexGaussExp (blockPinch C Sig) (blockPinch_symm C hSig) (fun x => ∏ a : Fin k, h a (x a)) =
      complexGaussExp Sig hSig (fun x => ∏ a ∈ C, h a (x a)) *
      complexGaussExp Sig hSig (fun x => ∏ a ∈ Cᶜ, h a (x a)) := by
  let S := (exists_takagi_factor Sig hSig).choose
  have ⟨hS_cov, hS_op⟩ := takagiFactor_spec Sig hSig
  have hS_bd : ∀ Z : Fin k → ℝ,
      cVecNormSq (S.mulVec (fun j => (Z j : ℂ))) ≤ d * ∑ j : Fin k, (Z j) ^ 2 := by
    intro Z
    have h1 := cVecNormSq_mulVec_le S (fun j => (Z j : ℂ))
    have h2 : cVecNormSq (fun j : Fin k => (Z j : ℂ)) = ∑ j : Fin k, (Z j) ^ 2 := by
      simp [cVecNormSq]
    rw [h2, hS_op] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hSig_op (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Build k × (2k) matrix T_bp splitting rows C and Cᶜ across independent blocks of size k!
  let eSum : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.refl (Fin k))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let T_bp : Matrix (Fin k) (Fin (2 * k)) ℂ := Matrix.of fun a p =>
    match eSum.symm p with
    | Sum.inl j => if a ∈ C then S a j else 0
    | Sum.inr j => if a ∈ C then 0 else S a j
  have hTbp_apply : ∀ (W : Fin (2 * k) → ℝ) (a : Fin k),
      T_bp.mulVec (fun p => (W p : ℂ)) a =
        if a ∈ C then S.mulVec (fun j => (W (eSum (Sum.inl j)) : ℂ)) a
        else S.mulVec (fun j => (W (eSum (Sum.inr j)) : ℂ)) a := by
    intro W a
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
    by_cases ha : a ∈ C
    · simp [T_bp, ha]
    · simp [T_bp, ha]
  have hTbp_cov : T_bp * T_bpᵀ = blockPinch C Sig := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
    have hS_ab : ∑ j : Fin k, S a j * S b j = Sig a b := by
      have := congr_fun (congr_fun hS_cov a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [T_bp, blockPinch, ha, hb, hS_ab]
  have hTbp_bd : ∀ W : Fin (2 * k) → ℝ,
      cVecNormSq (T_bp.mulVec (fun p => (W p : ℂ))) ≤ d * ∑ p : Fin (2 * k), (W p) ^ 2 := by
    intro W
    unfold cVecNormSq
    have hsplit : ∑ a : Fin k, ‖T_bp.mulVec (fun p => (W p : ℂ)) a‖ ^ 2 ≤
        cVecNormSq (S.mulVec (fun j => (W (eSum (Sum.inl j)) : ℂ))) +
        cVecNormSq (S.mulVec (fun j => (W (eSum (Sum.inr j)) : ℂ))) := by
      unfold cVecNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hTbp_apply]
      split_ifs <;> linarith [sq_nonneg ‖S.mulVec (fun j => (W (eSum (Sum.inl j)) : ℂ)) a‖,
        sq_nonneg ‖S.mulVec (fun j => (W (eSum (Sum.inr j)) : ℂ)) a‖]
    have hsumW : ∑ p : Fin (2 * k), (W p) ^ 2 =
        (∑ j : Fin k, (W (eSum (Sum.inl j))) ^ 2) + ∑ j : Fin k, (W (eSum (Sum.inr j))) ^ 2 := by
      rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
    rw [hsumW, mul_add]
    exact hsplit.trans (add_le_add (hS_bd _) (hS_bd _))
  -- Apply gaussExp_real_map_eq_of_cov between takagiFactor (blockPinch C Sig) and T_bp!
  let F : (Fin k → ℂ) → ℂ := fun x => ∏ a : Fin k, h a (x a)
  have hF_anal : AnalyticOnNhd ℂ F Set.univ :=
    Finset.analyticOnNhd_fun_prod Finset.univ fun a _ =>
      (hh_anal a).comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) a).analyticOnNhd Set.univ)
        (fun _ _ => Set.mem_univ _)
  have hF_bd : ∀ x : Fin k → ℂ, ‖F x‖ ≤ (∏ a : Fin k, K a) * Real.exp (c_f * cVecNormSq x) := by
    intro x
    dsimp [F, cVecNormSq]
    rw [norm_prod]
    calc ∏ a : Fin k, ‖h a (x a)‖
        ≤ ∏ a : Fin k, (K a * Real.exp (c_f * ‖x a‖ ^ 2)) := by gcongr with a _; exact hh_bd a (x a)
      _ = (∏ a : Fin k, K a) * Real.exp (c_f * ∑ a : Fin k, ‖x a‖ ^ 2) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  let S_bp := (exists_takagi_factor (blockPinch C Sig) (blockPinch_symm C hSig)).choose
  have ⟨hSbp_cov, hSbp_op⟩ := takagiFactor_spec (blockPinch C Sig) (blockPinch_symm C hSig)
  have hSbp_bd : ∀ Z : Fin k → ℝ,
      cVecNormSq (S_bp.mulVec (fun j => (Z j : ℂ))) ≤ d * ∑ j : Fin k, (Z j) ^ 2 := by
    intro Z
    have h1 := cVecNormSq_mulVec_le S_bp (fun j => (Z j : ℂ))
    have h2 : cVecNormSq (fun j : Fin k => (Z j : ℂ)) = ∑ j : Fin k, (Z j) ^ 2 := by simp [cVecNormSq]
    rw [h2, hSbp_op] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((cMatOpNorm_blockPinch_le C Sig).trans hSig_op)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hrew : complexGaussExp (blockPinch C Sig) (blockPinch_symm C hSig) F =
      gaussExp (2 * k) (fun W => F (T_bp.mulVec (fun p => (W p : ℂ)))) := by
    unfold complexGaussExp
    exact gaussExp_real_map_eq_of_cov S_bp T_bp (hSbp_cov.trans hTbp_cov.symm)
      hd_nn hd_nn hSbp_bd hTbp_bd F hF_anal (Finset.prod_nonneg fun a _ => hK a) hcf
      (by linarith) (by linarith) hF_bd
  rw [hrew]
  -- Now factor gaussExp (2 * k) via MeasurePreserving equivalence ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (2 * k) → ℝ)!
  let meProd : ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (2 * k) → ℝ) :=
    { toFun := fun f p => match eSum.symm p with
        | Sum.inl a => f.1 a
        | Sum.inr a => f.2 a
      invFun := fun y => (fun a => y (eSum (Sum.inl a)), fun a => y (eSum (Sum.inr a)))
      left_inv := fun ⟨f1, f2⟩ => by ext a <;> simp
      right_inv := fun y => by
        funext p
        cases hp : eSum.symm p with
        | inl a =>
          have h1 : p = eSum (Sum.inl a) := (eSum.symm_apply_eq).mp hp
          simp [h1]
        | inr a =>
          have h1 : p = eSum (Sum.inr a) := (eSum.symm_apply_eq).mp hp
          simp [h1]
      measurable_toFun := by
        refine measurable_pi_iff.mpr fun p => ?_
        cases hp : eSum.symm p with
        | inl a =>
          have h1 : (fun f : (Fin k → ℝ) × (Fin k → ℝ) => match eSum.symm p with | Sum.inl a => f.1 a | Sum.inr a => f.2 a) =
              fun f => f.1 a := funext fun f => by simp [hp]
          exact h1 ▸ (measurable_pi_apply a).comp measurable_fst
        | inr a =>
          have h1 : (fun f : (Fin k → ℝ) × (Fin k → ℝ) => match eSum.symm p with | Sum.inl a => f.1 a | Sum.inr a => f.2 a) =
              fun f => f.2 a := funext fun f => by simp [hp]
          exact h1 ▸ (measurable_pi_apply a).comp measurable_snd
      measurable_invFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun a => measurable_pi_apply (eSum (Sum.inl a)))
        (measurable_pi_iff.mpr fun a => measurable_pi_apply (eSum (Sum.inr a))) }
  have hmp : MeasurePreserving meProd volume volume := measurePreserving_fin2k_prod eSum
  let G1 : (Fin k → ℝ) → ℂ := fun Z₁ =>
    (∏ a ∈ C, h a (S.mulVec (fun j => (Z₁ j : ℂ)) a)) *
      (Real.exp (-(∑ j : Fin k, (Z₁ j) ^ 2) / 2) : ℂ)
  let G2 : (Fin k → ℝ) → ℂ := fun Z₂ =>
    (∏ a ∈ Cᶜ, h a (S.mulVec (fun j => (Z₂ j : ℂ)) a)) *
      (Real.exp (-(∑ j : Fin k, (Z₂ j) ^ 2) / 2) : ℂ)
  have hcomp_eq : ∀ p : (Fin k → ℝ) × (Fin k → ℝ),
      F (T_bp.mulVec (fun q => (meProd p q : ℂ))) *
        (Real.exp (-(∑ q : Fin (2 * k), (meProd p q) ^ 2) / 2) : ℂ) = G1 p.1 * G2 p.2 := by
    intro ⟨Z₁, Z₂⟩
    have hme_inl : ∀ j : Fin k, meProd (Z₁, Z₂) (eSum (Sum.inl j)) = Z₁ j := fun j => by
      simp [meProd]
    have hme_inr : ∀ j : Fin k, meProd (Z₁, Z₂) (eSum (Sum.inr j)) = Z₂ j := fun j => by
      simp [meProd]
    have hF_split : F (T_bp.mulVec (fun q => (meProd (Z₁, Z₂) q : ℂ))) =
        (∏ a ∈ C, h a (S.mulVec (fun j => (Z₁ j : ℂ)) a)) *
        (∏ a ∈ Cᶜ, h a (S.mulVec (fun j => (Z₂ j : ℂ)) a)) := by
      dsimp [F]
      rw [← Finset.prod_mul_prod_compl C]
      congr 1
      · refine Finset.prod_congr rfl fun a ha => ?_
        rw [hTbp_apply]; simp only [ha, ↓reduceIte]; simp_rw [hme_inl]
      · refine Finset.prod_congr rfl fun a ha => ?_
        rw [hTbp_apply]; simp only [Finset.mem_compl.mp ha, ↓reduceIte]; simp_rw [hme_inr]
    have hexp_split : (Real.exp (-(∑ q : Fin (2 * k), (meProd (Z₁, Z₂) q) ^ 2) / 2) : ℂ) =
        (Real.exp (-(∑ j : Fin k, (Z₁ j) ^ 2) / 2) : ℂ) *
        (Real.exp (-(∑ j : Fin k, (Z₂ j) ^ 2) / 2) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
      simp_rw [hme_inl, hme_inr]; ring
    rw [hF_split, hexp_split]; dsimp [G1, G2]; ring
  have hint_eq := hmp.integral_comp meProd.measurableEmbedding
    (fun W : Fin (2 * k) → ℝ => F (T_bp.mulVec (fun q => (W q : ℂ))) *
      (Real.exp (-(∑ q : Fin (2 * k), (W q) ^ 2) / 2) : ℂ))
  dsimp [complexGaussExp, gaussExp]
  rw [← hint_eq]
  simp_rw [hcomp_eq]
  have hprod_int : ∫ x : (Fin k → ℝ) × (Fin k → ℝ), G1 x.1 * G2 x.2 =
      (∫ x : Fin k → ℝ, G1 x) * (∫ y : Fin k → ℝ, G2 y) := by
    change ∫ x : (Fin k → ℝ) × (Fin k → ℝ), G1 x.1 * G2 x.2 ∂(volume.prod volume) = _
    exact MeasureTheory.integral_prod_mul G1 G2
  rw [hprod_int]
  have hpi : ((2 * Real.pi : ℝ) ^ (-((2 * k : ℕ) : ℝ) / 2) : ℝ) =
      ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2)) * ((2 * Real.pi : ℝ) ^ (-(k : ℝ) / 2)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
  rw [hpi, Complex.ofReal_mul]; dsimp [G1, G2]; ring

/-- Subset corollary of `complexGaussExp_blockPinch_factor`: for any `U : Finset (Fin k)`,
    `E_{blockPinch C Sig}[∏_{a ∈ U} h_a(x_a)] = E_Sig[∏_{a ∈ U ∩ C} h_a(x_a)] * E_Sig[∏_{a ∈ U \ C} h_a(x_a)]`. -/
theorem complexGaussExp_blockPinch_factor_subset {k : ℕ} (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig)
    (C U : Finset (Fin k)) {d c_f : ℝ} (hd_nn : 0 ≤ d) (hcf : 0 ≤ c_f) (hcfd : c_f * d ≤ 1 / 4)
    (hSig_op : cMatOpNorm Sig ≤ d)
    (h : Fin k → ℂ → ℂ) (hh_anal : ∀ a : Fin k, AnalyticOnNhd ℂ (h a) Set.univ)
    (K : Fin k → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hh_bd : ∀ (a : Fin k) (w : ℂ), ‖h a w‖ ≤ K a * Real.exp (c_f * ‖w‖ ^ 2)) :
    complexGaussExp (blockPinch C Sig) (blockPinch_symm C hSig) (fun x => ∏ a ∈ U, h a (x a)) =
      complexGaussExp Sig hSig (fun x => ∏ a ∈ U ∩ C, h a (x a)) *
      complexGaussExp Sig hSig (fun x => ∏ a ∈ U \ C, h a (x a)) := by
  let h' : Fin k → ℂ → ℂ := fun a w => if a ∈ U then h a w else 1
  let K' : Fin k → ℝ := fun a => if a ∈ U then K a else 1
  have hh'_anal : ∀ a : Fin k, AnalyticOnNhd ℂ (h' a) Set.univ := fun a => by
    dsimp [h']; split_ifs
    · exact hh_anal a
    · exact analyticOnNhd_const
  have hK' : ∀ a, 0 ≤ K' a := fun a => by dsimp [K']; split_ifs <;> [exact hK a; norm_num]
  have hh'_bd : ∀ (a : Fin k) (w : ℂ), ‖h' a w‖ ≤ K' a * Real.exp (c_f * ‖w‖ ^ 2) := fun a w => by
    dsimp [h', K']; split_ifs
    · exact hh_bd a w
    · rw [norm_one, one_mul]; exact Real.one_le_exp (mul_nonneg hcf (sq_nonneg _))
  have hfac := complexGaussExp_blockPinch_factor Sig hSig C hd_nn hcf hcfd hSig_op h' hh'_anal K' hK' hh'_bd
  have hL : (fun x : Fin k → ℂ => ∏ a : Fin k, h' a (x a)) = fun x => ∏ a ∈ U, h a (x a) := funext fun x => by
    dsimp [h']; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; simp
  have hR1 : (fun x : Fin k → ℂ => ∏ a ∈ C, h' a (x a)) = fun x => ∏ a ∈ U ∩ C, h a (x a) := funext fun x => by
    dsimp [h']; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext a; simp [and_comm]
  have hR2 : (fun x : Fin k → ℂ => ∏ a ∈ Cᶜ, h' a (x a)) = fun x => ∏ a ∈ U \ C, h a (x a) := funext fun x => by
    dsimp [h']; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext a; simp [and_comm]
  rwa [hL, hR1, hR2] at hfac

/-- **Sub-Cluster Real-Gaussian Domination Bound**: restricting `complexGaussExp_prod_norm_le` to a
    subset `U ⊆ Fin k` replaces the prefactor `3^k` by `3^{|U|}`! -/
theorem complexGaussExp_sub_norm_le {k : ℕ} (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig)
    (U : Finset (Fin k)) {d c_f : ℝ} (hd_pos : 0 < d) (hcf : 0 ≤ c_f) (hcfd : c_f * d ≤ 1 / 6)
    (hSig_op : cMatOpNorm Sig ≤ d)
    (h : Fin k → ℂ → ℂ) (hh_anal : ∀ a : Fin k, AnalyticOnNhd ℂ (h a) Set.univ)
    (K : Fin k → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hh_bd : ∀ (a : Fin k) (w : ℂ), ‖h a w‖ ≤ K a * Real.exp (c_f * ‖w‖ ^ 2)) :
    ‖complexGaussExp Sig hSig (fun x => ∏ a ∈ U, h a (x a))‖ ≤
      (3 : ℝ) ^ U.card * ∏ a ∈ U,
        ((2 * Real.pi : ℝ)⁻¹ *
          ∫ p : ℝ × ℝ, ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
  let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let Sig_U : Matrix (Fin U.card) (Fin U.card) ℂ := Matrix.of fun i j => Sig (eU i).1 (eU j).1
  have hSigU_sym : Sig_Uᵀ = Sig_U := by
    ext i j; simp only [Matrix.transpose_apply, Sig_U, Matrix.of_apply]
    have := congr_fun (congr_fun hSig (eU i).1) (eU j).1
    simpa [Matrix.transpose_apply] using this
  have hSigU_op : cMatOpNorm Sig_U ≤ d := by
    refine cMatOpNorm_le_of_mulVec Sig_U hd_pos.le fun v => ?_
    let v_ext : Fin k → ℂ := fun a => if ha : a ∈ U then v (eU.symm ⟨a, ha⟩) else 0
    have hv_norm : cVecNormSq v_ext = cVecNormSq v := by
      unfold cVecNormSq
      have h1 : ∑ a : Fin k, ‖v_ext a‖ ^ 2 = ∑ a ∈ U, ‖v_ext a‖ ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ U) fun a _ ha => by simp [v_ext, ha]
      rw [h1, ← Finset.sum_coe_sort U, ← Equiv.sum_comp eU]
      refine Finset.sum_congr rfl fun i _ => by simp [v_ext]
    have hmv_eq : ∀ i : Fin U.card, Sig_U.mulVec v i = Sig.mulVec v_ext (eU i).1 := fun i => by
      simp only [Matrix.mulVec, dotProduct, Sig_U, Matrix.of_apply]
      have h1 : ∑ a : Fin k, Sig (eU i).1 a * v_ext a = ∑ a ∈ U, Sig (eU i).1 a * v_ext a := by
        symm; refine Finset.sum_subset (Finset.subset_univ U) fun a _ ha => by simp [v_ext, ha]
      rw [h1, ← Finset.sum_coe_sort U, ← Equiv.sum_comp eU]
      refine Finset.sum_congr rfl fun j _ => by simp [v_ext]
    have hsq_le : cVecNormSq (Sig_U.mulVec v) ≤ cVecNormSq (Sig.mulVec v_ext) := by
      unfold cVecNormSq
      simp_rw [hmv_eq]
      rw [Equiv.sum_comp eU (fun u : U => ‖Sig.mulVec v_ext u.1‖ ^ 2),
        Finset.sum_coe_sort U (fun a => ‖Sig.mulVec v_ext a‖ ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => sq_nonneg _
    have h2 : cVecNorm (Sig_U.mulVec v) ≤ cVecNorm (Sig.mulVec v_ext) := Real.sqrt_le_sqrt hsq_le
    have h3 : cVecNorm (Sig.mulVec v_ext) ≤ cMatOpNorm Sig * cVecNorm v_ext := cVecNorm_mulVec_le Sig v_ext
    have hv_eq : cVecNorm v_ext = cVecNorm v := by unfold cVecNorm; rw [hv_norm]
    rw [hv_eq] at h3
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right hSig_op (cVecNorm_nonneg v)))
  -- Match complexGaussExp Sig (∏ a ∈ U, h a (x a)) = complexGaussExp Sig_U (∏ i, h (eU i) (z i))!
  let S := (exists_takagi_factor Sig hSig).choose
  have ⟨hS_cov, hS_op⟩ := takagiFactor_spec Sig hSig
  let S_U := (exists_takagi_factor Sig_U hSigU_sym).choose
  have ⟨hSU_cov, hSU_op⟩ := takagiFactor_spec Sig_U hSigU_sym
  let T_U : Matrix (Fin U.card) (Fin k) ℂ := Matrix.of fun i l => S (eU i).1 l
  have hTU_cov : S_U * S_Uᵀ = T_U * T_Uᵀ := by
    rw [hSU_cov]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Sig_U, T_U, Matrix.of_apply]
    have := congr_fun (congr_fun hS_cov (eU i).1) (eU j).1
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this.symm
  have hSU_bd : ∀ Z : Fin U.card → ℝ,
      cVecNormSq (S_U.mulVec (fun j => (Z j : ℂ))) ≤ d * ∑ j : Fin U.card, (Z j) ^ 2 := by
    intro Z
    have h1 := cVecNormSq_mulVec_le S_U (fun j => (Z j : ℂ))
    have h2 : cVecNormSq (fun j : Fin U.card => (Z j : ℂ)) = ∑ j : Fin U.card, (Z j) ^ 2 := by simp [cVecNormSq]
    rw [h2, hSU_op] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hSigU_op (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hTU_bd : ∀ W : Fin k → ℝ,
      cVecNormSq (T_U.mulVec (fun j => (W j : ℂ))) ≤ d * ∑ j : Fin k, (W j) ^ 2 := by
    intro W
    have hle : cVecNormSq (T_U.mulVec (fun j => (W j : ℂ))) ≤
        cVecNormSq (S.mulVec (fun j => (W j : ℂ))) := by
      unfold cVecNormSq
      have hrow : ∀ i : Fin U.card, T_U.mulVec (fun j => (W j : ℂ)) i = S.mulVec (fun j => (W j : ℂ)) (eU i).1 :=
        fun _ => rfl
      simp_rw [hrow]
      rw [Equiv.sum_comp eU (fun u : U => ‖S.mulVec (fun j => (W j : ℂ)) u.1‖ ^ 2),
        Finset.sum_coe_sort U (fun a => ‖S.mulVec (fun j => (W j : ℂ)) a‖ ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => sq_nonneg _
    have h1 := cVecNormSq_mulVec_le S (fun j => (W j : ℂ))
    have h2 : cVecNormSq (fun j : Fin k => (W j : ℂ)) = ∑ j : Fin k, (W j) ^ 2 := by simp [cVecNormSq]
    rw [h2, hS_op] at h1
    exact hle.trans (h1.trans (mul_le_mul_of_nonneg_right hSig_op (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  let F_U : (Fin U.card → ℂ) → ℂ := fun z => ∏ i : Fin U.card, h (eU i).1 (z i)
  have hFU_anal : AnalyticOnNhd ℂ F_U Set.univ :=
    Finset.analyticOnNhd_fun_prod Finset.univ fun i _ =>
      (hh_anal (eU i).1).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin U.card => ℂ) i).analyticOnNhd Set.univ)
        (fun _ _ => Set.mem_univ _)
  have hFU_bd : ∀ z : Fin U.card → ℂ,
      ‖F_U z‖ ≤ (∏ i : Fin U.card, K (eU i).1) * Real.exp (c_f * cVecNormSq z) := by
    intro z; dsimp [F_U, cVecNormSq]; rw [norm_prod]
    calc ∏ i : Fin U.card, ‖h (eU i).1 (z i)‖
        ≤ ∏ i : Fin U.card, (K (eU i).1 * Real.exp (c_f * ‖z i‖ ^ 2)) := by
          gcongr with i _; exact hh_bd (eU i).1 (z i)
      _ = (∏ i : Fin U.card, K (eU i).1) * Real.exp (c_f * ∑ i : Fin U.card, ‖z i‖ ^ 2) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  have hEq : complexGaussExp Sig_U hSigU_sym F_U = complexGaussExp Sig hSig (fun x => ∏ a ∈ U, h a (x a)) := by
    have h1 := gaussExp_real_map_eq_of_cov S_U T_U hTU_cov hd_pos.le hd_pos.le hSU_bd hTU_bd
      F_U hFU_anal (Finset.prod_nonneg fun i _ => hK (eU i).1) hcf (by linarith) (by linarith) hFU_bd
    unfold complexGaussExp
    rw [h1]; congr 1; funext W
    dsimp [F_U]
    have hrow : ∀ i : Fin U.card, T_U.mulVec (fun j => (W j : ℂ)) i = S.mulVec (fun j => (W j : ℂ)) (eU i).1 :=
      fun _ => rfl
    simp_rw [hrow]
    rw [Equiv.prod_comp eU (fun u : U => h u.1 (S.mulVec (fun j => (W j : ℂ)) u.1)),
      Finset.prod_coe_sort U (fun a => h a (S.mulVec (fun j => (W j : ℂ)) a))]
  rw [← hEq]
  have hbd := complexGaussExp_prod_norm_le Sig_U hSigU_sym hd_pos hcf hcfd hSigU_op
    (fun i => h (eU i).1) (fun i => hh_anal (eU i).1) (fun i => K (eU i).1) (fun i => hK (eU i).1)
    (fun i w => hh_bd (eU i).1 w)
  have hprod_rew :
      ∏ i : Fin U.card, ((2 * Real.pi : ℝ)⁻¹ *
        ∫ p : ℝ × ℝ, ‖h (eU i).1 (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
      ∏ a ∈ U, ((2 * Real.pi : ℝ)⁻¹ *
        ∫ p : ℝ × ℝ, ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
    rw [Equiv.prod_comp eU (fun u : U => ((2 * Real.pi : ℝ)⁻¹ *
      ∫ p : ℝ × ℝ, ‖h u.1 (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))),
      Finset.prod_coe_sort U (fun a => ((2 * Real.pi : ℝ)⁻¹ *
        ∫ p : ℝ × ℝ, ‖h a (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)))]
  rwa [hprod_rew] at hbd

/-- **Uniform Sub-Gaussian Bound on Taylor Partial Sums of an Entire Function**:
    if `h : ℂ → ℂ` is entire with `‖h z‖ ≤ K * exp(c * ‖z‖²)` (`0 ≤ K`, `0 < c`), then
    its Taylor coefficients `c_n = h^{(n)}(0) / n!` satisfy:
    - `HasSum (fun n => c_n * z^n) (h z)` for all `z`,
    - `∑_{n=0}^{N-1} ‖c_n * z^n‖ ≤ 4 * K * exp(2 * c * ‖z‖²)` uniformly in `N` and `z`. -/
lemma entire_subgaussian_taylor_bound (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (hbd : ∀ z : ℂ, ‖h z‖ ≤ K * Real.exp (c * ‖z‖ ^ 2)) :
    (∀ z : ℂ, HasSum (fun n : ℕ => (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n) (h z)) ∧
    (∀ (N : ℕ) (z : ℂ), ∑ n ∈ Finset.range N,
      ‖(iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n‖ ≤ 4 * K * Real.exp (2 * c * ‖z‖ ^ 2)) := by
  -- Step 1: For every R > 0 and z, Taylor series converges to h z (via cauchyPowerSeries).
  have hhasSum : ∀ z : ℂ,
      HasSum (fun n : ℕ => (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n) (h z) := by
    intro z
    let rad : NNReal := ⟨‖z‖ + 1, by positivity⟩
    have hrad_pos : (0 : NNReal) < rad := by change (0 : ℝ) < ‖z‖ + 1; positivity
    have hfps := hh.differentiableOn.hasFPowerSeriesOnBall (c := 0) (R := rad) hrad_pos
    have hz_ball : z ∈ Metric.eball (0 : ℂ) rad := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by change (0 : ℝ) < ‖z‖ + 1; positivity)).mpr (by change ‖z‖ < ‖z‖ + 1; linarith)
    have hs := hfps.hasSum hz_ball
    have hcoeff : ∀ n : ℕ, cauchyPowerSeries h 0 rad n (fun _ => z) =
        (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n := by
      intro n
      have hfac := hfps.factorial_smul 1 n
      have hsm : cauchyPowerSeries h 0 rad n (fun _ => z) =
          z ^ n • cauchyPowerSeries h 0 rad n (fun _ => 1) := by
        simp
      rw [hsm, smul_eq_mul]
      have h1 : (n.factorial : ℂ) * cauchyPowerSeries h 0 rad n (fun _ => 1) = iteratedDeriv n h 0 := by
        simpa [nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hfac
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2 : cauchyPowerSeries h 0 rad n (fun _ => 1) = iteratedDeriv n h 0 / (n.factorial : ℂ) :=
        eq_div_of_mul_eq hfn (by rwa [mul_comm])
      rw [h2, mul_comm]
    simpa only [zero_add, hcoeff] using hs
  -- Step 2: Sharp Cauchy coefficient bound ‖c_n‖ * ‖z‖^n ≤ K * (1/√2)^n * exp(2*c*‖z‖²)!
  have hterm_bd : ∀ (n : ℕ) (z : ℂ),
      ‖(iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n‖ ≤
        K * ((Real.sqrt 2)⁻¹) ^ n * Real.exp (2 * c * ‖z‖ ^ 2) := by
    intro n z
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
      have h0 := hbd 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one] at h0
      exact h0.trans (le_mul_of_one_le_right hK (Real.one_le_exp (by positivity)))
    | succ m =>
      set n := m + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      let R : ℝ := Real.sqrt ((n : ℝ) / (2 * c))
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hn_pos (by positivity))
      have hR_sq : R ^ 2 = (n : ℝ) / (2 * c) := Real.sq_sqrt (div_nonneg hn_pos.le (by positivity))
      -- Cauchy bound on circle of radius R around 0: ‖c_n‖ ≤ K * exp(c * R²) / R^n!
      have hcauchy : ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ≤ K * Real.exp ((n : ℝ) / 2) / R ^ n := by
        have hball_bd : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖h w‖ ≤ K * Real.exp ((n : ℝ) / 2) := by
          intro w hw
          have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
          calc ‖h w‖ ≤ K * Real.exp (c * ‖w‖ ^ 2) := hbd w
            _ = K * Real.exp ((n : ℝ) / 2) := by
                rw [hw_norm, hR_sq]; congr 2; field_simp [hc.ne']
        have hcb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
          (n := n) (c := 0) (R := R) (C := K * Real.exp ((n : ℝ) / 2)) hR_pos hh.diffContOnCl hball_bd
        rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        calc ‖iteratedDeriv n h 0‖ ≤ (n.factorial : ℝ) * (K * Real.exp ((n : ℝ) / 2)) / R ^ n := hcb
          _ = (K * Real.exp ((n : ℝ) / 2) / R ^ n) * (n.factorial : ℝ) := by ring
      -- Now multiply by ‖z‖^n and use log(u) ≤ u - 1 on u = 4 * c * ‖z‖² / n!
      rw [norm_mul, norm_pow]
      by_cases hz : z = 0
      · subst hz; rw [norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero]
        positivity
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hexp_trick : (Real.exp ((n : ℝ) / 2) / R ^ n) * ‖z‖ ^ n ≤
            ((Real.sqrt 2)⁻¹) ^ n * Real.exp (2 * c * ‖z‖ ^ 2) := by
          have hlog : Real.log ((Real.sqrt 2) ^ n * ((Real.exp ((n : ℝ) / 2) / R ^ n) * ‖z‖ ^ n)) ≤
              2 * c * ‖z‖ ^ 2 := by
            have hpos1 : 0 < (Real.sqrt 2) ^ n := by positivity
            have hpos2 : 0 < Real.exp ((n : ℝ) / 2) / R ^ n := by positivity
            have hpos3 : 0 < ‖z‖ ^ n := by positivity
            rw [Real.log_mul hpos1.ne' (mul_pos hpos2 hpos3).ne',
              Real.log_mul hpos2.ne' hpos3.ne',
              Real.log_div (Real.exp_pos _).ne' (pow_pos hR_pos n).ne',
              Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow]
            have hR_log : Real.log R = (1 / 2 : ℝ) * Real.log ((n : ℝ) / (2 * c)) := by
              rw [show R = ((n : ℝ) / (2 * c)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
                Real.log_rpow (div_pos hn_pos (by positivity))]
            have h2_log : Real.log (Real.sqrt 2) = (1 / 2 : ℝ) * Real.log 2 := by
              rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
            have hz_log : Real.log ‖z‖ = (1 / 2 : ℝ) * Real.log (‖z‖ ^ 2) := by
              rw [Real.log_pow]; push_cast; ring
            rw [hR_log, h2_log, hz_log]
            have hcombine :
                (n : ℝ) * ((1 / 2 : ℝ) * Real.log 2) + ((n : ℝ) / 2 - (n : ℝ) * ((1 / 2 : ℝ) * Real.log ((n : ℝ) / (2 * c)))) +
                  (n : ℝ) * ((1 / 2 : ℝ) * Real.log (‖z‖ ^ 2)) =
                ((n : ℝ) / 2) * (1 + Real.log (4 * c * ‖z‖ ^ 2 / (n : ℝ))) := by
              have hdiv : Real.log (4 * c * ‖z‖ ^ 2 / (n : ℝ)) =
                  Real.log 2 + Real.log (‖z‖ ^ 2) - Real.log ((n : ℝ) / (2 * c)) := by
                rw [Real.log_div (by positivity) hn_pos.ne',
                  Real.log_div hn_pos.ne' (by positivity),
                  Real.log_mul (by positivity) (pow_pos hz_pos 2).ne',
                  Real.log_mul (by norm_num) hc.ne',
                  Real.log_mul (by norm_num) hc.ne',
                  show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
                ring
              rw [hdiv]; ring
            rw [← add_assoc, hcombine]
            have hlu := Real.log_le_sub_one_of_pos (show 0 < 4 * c * ‖z‖ ^ 2 / (n : ℝ) by positivity)
            have hstep : 1 + Real.log (4 * c * ‖z‖ ^ 2 / (n : ℝ)) ≤ 4 * c * ‖z‖ ^ 2 / (n : ℝ) := by linarith
            calc ((n : ℝ) / 2) * (1 + Real.log (4 * c * ‖z‖ ^ 2 / (n : ℝ)))
                ≤ ((n : ℝ) / 2) * (4 * c * ‖z‖ ^ 2 / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hstep (by positivity)
              _ = 2 * c * ‖z‖ ^ 2 := by field_simp [hn_pos.ne']; ring
          have hexp := Real.exp_le_exp.mpr hlog
          rw [Real.exp_log (by positivity)] at hexp
          have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ ((Real.sqrt 2)⁻¹) ^ n by positivity)
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
            one_pow, one_mul] at hmul
          exact hmul
        calc ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ * ‖z‖ ^ n
            ≤ (K * Real.exp ((n : ℝ) / 2) / R ^ n) * ‖z‖ ^ n :=
              mul_le_mul_of_nonneg_right hcauchy (by positivity)
          _ = K * ((Real.exp ((n : ℝ) / 2) / R ^ n) * ‖z‖ ^ n) := by ring
          _ ≤ K * (((Real.sqrt 2)⁻¹) ^ n * Real.exp (2 * c * ‖z‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_trick hK
          _ = K * ((Real.sqrt 2)⁻¹) ^ n * Real.exp (2 * c * ‖z‖ ^ 2) := by ring
  refine ⟨hhasSum, fun N z => ?_⟩
  have hgeom : ∑ n ∈ Finset.range N, ((Real.sqrt 2)⁻¹) ^ n ≤ 4 := by
    set q : ℝ := (Real.sqrt 2)⁻¹
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < 1 := by
      dsimp [q]; rw [inv_lt_one_iff₀]; right
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hsum_eq := geom_sum_eq (x := q) hq_lt.ne
    have hle : ∑ n ∈ Finset.range N, q ^ n ≤ (1 - q)⁻¹ := by
      rw [hsum_eq, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      refine mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) ?_
      linarith [pow_nonneg hq_nn N]
    have hinv_le : (1 - q)⁻¹ ≤ 4 := by
      have hsq2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hq_le : q ≤ 3 / 4 := by
        dsimp [q]; rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact hle.trans hinv_le
  calc ∑ n ∈ Finset.range N, ‖(iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n‖
      ≤ ∑ n ∈ Finset.range N, (K * ((Real.sqrt 2)⁻¹) ^ n * Real.exp (2 * c * ‖z‖ ^ 2)) :=
        Finset.sum_le_sum fun n _ => hterm_bd n z
    _ = K * Real.exp (2 * c * ‖z‖ ^ 2) * ∑ n ∈ Finset.range N, ((Real.sqrt 2)⁻¹) ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ K * Real.exp (2 * c * ‖z‖ ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hK (Real.exp_pos _).le)
    _ = 4 * K * Real.exp (2 * c * ‖z‖ ^ 2) := by ring

/-- Cauchy bound on the first derivative of a sub-Gaussian entire function:
    if `‖h z‖ ≤ K * exp(c * ‖z‖²)`, then `‖deriv h z‖ ≤ (K * exp(2c)) * exp(2c * ‖z‖²)`. -/
lemma entire_subgaussian_deriv_bound (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hbd : ∀ z : ℂ, ‖h z‖ ≤ K * Real.exp (c * ‖z‖ ^ 2)) :
    ∀ z : ℂ, ‖deriv h z‖ ≤ (K * Real.exp (2 * c)) * Real.exp (2 * c * ‖z‖ ^ 2) := by
  intro z
  have hball_bd : ∀ w ∈ Metric.sphere z (1 : ℝ), ‖h w‖ ≤ (K * Real.exp (2 * c)) * Real.exp (2 * c * ‖z‖ ^ 2) := by
    intro w hw
    have hw_dist : ‖w - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_add_le (w - z) z
      rw [sub_add_cancel, hw_dist] at this; linarith
    have hsq : ‖w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
      have h1 : ‖w‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
      nlinarith [sq_nonneg (‖z‖ - 1)]
    calc ‖h w‖ ≤ K * Real.exp (c * ‖w‖ ^ 2) := hbd w
      _ ≤ K * Real.exp (c * (2 * ‖z‖ ^ 2 + 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hc)) hK
      _ = (K * Real.exp (2 * c)) * Real.exp (2 * c * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (n := 1) (c := z) (R := 1) (C := (K * Real.exp (2 * c)) * Real.exp (2 * c * ‖z‖ ^ 2))
    zero_lt_one hh.diffContOnCl hball_bd
  simpa [iteratedDeriv_one] using hcb

set_option maxHeartbeats 800000 in
/-- **Exact Wick Polynomial Formula for Complex Gaussian Monomial Expectations**:
    for any symmetric `Sig : Matrix (Fin k) (Fin k) ℂ` and multi-index `α : Fin k → ℕ`,
    `complexGaussExp Sig hSig (fun x => ∏ u, (x u)^(α u))` equals `(∏ u, (α u)!)` times the
    `α`-coefficient of `(1 / (n/2)!) * ((1/2) ∑ u v, Sig u v * X_u * X_v)^(n/2)` (when `n = ∑ α` is even,
    and `0` when `n` is odd). -/
lemma complexGaussExp_monomial_eq_wickPoly {k : ℕ} (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig)
    (α : Fin k → ℕ) :
    let Q_Sig : MvPolynomial (Fin k) ℂ :=
      (1 / 2 : ℂ) • ∑ u : Fin k, ∑ v : Fin k, MvPolynomial.C (Sig u v) * MvPolynomial.X u * MvPolynomial.X v
    let n : ℕ := ∑ u : Fin k, α u
    let P_Sig : MvPolynomial (Fin k) ℂ :=
      if Even n then (((n / 2).factorial : ℂ)⁻¹) • (Q_Sig ^ (n / 2)) else 0
    complexGaussExp Sig hSig (fun x => ∏ u : Fin k, (x u) ^ (α u)) =
      (∏ u : Fin k, ((α u).factorial : ℂ)) *
        P_Sig.coeff (Finsupp.equivFunOnFinite.symm α) := by
  intro Q_Sig n P_Sig
  -- Generalize over the Takagi factor S so whnf never unfolds Classical.choose!
  suffices hgen : ∀ (S : Matrix (Fin k) (Fin k) ℂ), S * Sᵀ = Sig →
      gaussExp k (fun Z => ∏ u : Fin k, (S.mulVec (fun j => (Z j : ℂ)) u) ^ (α u)) =
        (∏ u : Fin k, ((α u).factorial : ℂ)) *
          P_Sig.coeff (Finsupp.equivFunOnFinite.symm α) by
    exact hgen (exists_takagi_factor Sig hSig).choose (takagiFactor_spec Sig hSig).1
  intro S hS_cov
  -- Step 1: For every t : Fin k → ℂ, (1/n!) * E_S[(∑ u, t u * (S Z)_u)^n] = MvPolynomial.eval t P_Sig (from wick_power_linear)!
  have hlin_pow : ∀ t : Fin k → ℂ,
      ((n.factorial : ℂ)⁻¹) * gaussExp k (fun Z => (∑ u : Fin k, t u * (S.mulVec (fun j => (Z j : ℂ)) u)) ^ n) =
        MvPolynomial.eval t P_Sig := by
    intro t
    have hq_eq : MvPolynomial.eval t Q_Sig = (1 / 2 : ℂ) * ∑ u : Fin k, ∑ v : Fin k, t u * Sig u v * t v := by
      dsimp only [Q_Sig]
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]; ring
    rw [wick_power_linear Sig S hS_cov t n]
    have hev_iff : n % 2 = 0 ↔ Even n := by
      rw [Nat.even_iff]
    by_cases hev : Even n
    · have hmod : n % 2 = 0 := hev_iff.mpr hev
      dsimp only [P_Sig]
      simp only [hmod, hev, ↓reduceIte]
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow, hq_eq, mul_pow]
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfn2 : ((n / 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2pow : ((2 : ℂ) ^ (n / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hfn, hfn2, h2pow]
      rw [mul_comm ((2 : ℂ) ^ (n / 2)), mul_assoc, ← mul_pow]
      norm_num
    · have hmod : ¬ (n % 2 = 0) := mt hev_iff.mp hev
      dsimp only [P_Sig]
      simp only [hmod, hev, ↓reduceIte, mul_zero, map_zero]
  -- Step 2: Both sides are MvPolynomial (Fin k) ℂ evaluated at t; match the α-coefficient!
  let cnt : (Fin n → Fin k) → (Fin k →₀ ℕ) := fun φ => ∑ r : Fin n, Finsupp.single (φ r) 1
  let P_L : MvPolynomial (Fin k) ℂ :=
    ((n.factorial : ℂ)⁻¹) • ∑ φ : Fin n → Fin k,
      MvPolynomial.C (gaussExp k (fun Z => ∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r))) *
        ∏ r : Fin n, MvPolynomial.X (φ r)
  have hpow_sum : ∀ {R : Type} [CommSemiring R] (f : Fin k → R) (m : ℕ),
      (∑ u : Fin k, f u) ^ m = ∑ φ : Fin m → Fin k, ∏ r : Fin m, f (φ r) := by
    intro R _ f m
    calc (∑ u : Fin k, f u) ^ m = ∏ _r : Fin m, ∑ u : Fin k, f u := by simp
      _ = ∑ φ : Fin m → Fin k, ∏ r : Fin m, f (φ r) := by
          simpa using Finset.prod_univ_sum (t := fun _ : Fin m => (Finset.univ : Finset (Fin k))) (f := fun _ u => f u)
  have hPL_eval : ∀ t : Fin k → ℂ,
      MvPolynomial.eval t P_L = ((n.factorial : ℂ)⁻¹) * gaussExp k (fun Z => (∑ u : Fin k, t u * (S.mulVec (fun j => (Z j : ℂ)) u)) ^ n) := by
    intro t
    have hpow : ∀ x : Fin k → ℂ, (∑ u : Fin k, t u * x u) ^ n =
        ∑ φ : Fin n → Fin k, (∏ r : Fin n, t (φ r)) * (∏ r : Fin n, x (φ r)) := fun x => by
      rw [hpow_sum (fun u => t u * x u) n]
      refine Finset.sum_congr rfl fun φ _ => Finset.prod_mul_distrib
    have hint_φ : ∀ φ : Fin n → Fin k, Integrable (fun Z : Fin k → ℝ =>
        (∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r)) *
          (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) volume := fun φ => by
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r)) *
            (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      let M_s : ℝ := cMatOpNorm S + 1
      have hMs : 0 < M_s := by dsimp [M_s]; linarith [cMatOpNorm_nonneg S]
      refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 2) (L := M_s)
          (by norm_num)).const_mul (n.factorial : ℝ)) hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => ?_)
      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hcoord : ∀ r : Fin n, ‖S.mulVec (fun j => (Z j : ℂ)) (φ r)‖ ≤
          M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2) := fun r => by
        have h1 : ‖S.mulVec (fun j => (Z j : ℂ)) (φ r)‖ ≤ cVecNorm (S.mulVec (fun j => (Z j : ℂ))) := by
          unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun u => ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
        have h2 := h1.trans (cVecNorm_mulVec_le S (fun j => (Z j : ℂ)))
        have hZ : cVecNorm (fun j : Fin k => (Z j : ℂ)) = Real.sqrt (∑ j : Fin k, (Z j) ^ 2) := by
          simp [cVecNorm, cVecNormSq]
        rw [hZ] at h2; dsimp [M_s]; nlinarith [Real.sqrt_nonneg (∑ j : Fin k, (Z j) ^ 2)]
      have hprod : ∏ r : Fin n, ‖S.mulVec (fun j => (Z j : ℂ)) (φ r)‖ ≤
          (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) ^ n :=
        calc ∏ r : Fin n, ‖S.mulVec (fun j => (Z j : ℂ)) (φ r)‖
            ≤ ∏ _r : Fin n, (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) := by
              gcongr with r _; exact hcoord r
          _ = (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) ^ n := by simp
      have hexp := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
        (Real.pow_div_factorial_le_exp (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2))
          (mul_nonneg hMs.le (Real.sqrt_nonneg _)) n)
      rw [mul_comm (Real.exp _)] at hexp
      calc _ ≤ ((n.factorial : ℝ) * Real.exp (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2))) *
            Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) := mul_le_mul_of_nonneg_right (hprod.trans hexp) (Real.exp_pos _).le
        _ = (n.factorial : ℝ) * Real.exp (-(1 / 2 : ℝ) * (∑ j : Fin k, (Z j) ^ 2) + M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    dsimp only [P_L]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
    congr 1
    dsimp only [gaussExp]
    simp_rw [hpow, Finset.sum_mul, mul_assoc]
    rw [MeasureTheory.integral_finsetSum _ fun φ _ => (hint_φ φ).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp only [MvPolynomial.eval_X]
    rw [MeasureTheory.integral_const_mul]; ring
  have hpoly_eq : P_L = P_Sig := by
    have h0 : P_L - P_Sig = 0 := mvPoly_eq_zero_of_real_ball k (P_L - P_Sig) zero_lt_one fun y _ => by
      rw [map_sub, hPL_eval, hlin_pow, sub_self]
    exact sub_eq_zero.mp h0
  -- Extract the α-coefficient of P_L = P_Sig!
  let α_fs : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hX_prod : ∀ φ : Fin n → Fin k,
      (∏ r : Fin n, (MvPolynomial.X (φ r) : MvPolynomial (Fin k) ℂ)) = MvPolynomial.monomial (cnt φ) 1 := by
    intro φ
    have h1 : ∀ s : Finset (Fin n),
        (∏ r ∈ s, (MvPolynomial.X (φ r) : MvPolynomial (Fin k) ℂ)) =
        MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (φ r) 1) 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact h1 Finset.univ
  have hprod_eq_α : ∀ φ : Fin n → Fin k, cnt φ = α_fs →
      ∀ x : Fin k → ℂ, (∏ r : Fin n, x (φ r)) = ∏ u : Fin k, (x u) ^ (α u) := by
    intro φ hcnt x
    have h1 : (∏ r : Fin n, x (φ r)) = MvPolynomial.eval x (MvPolynomial.monomial (cnt φ) (1 : ℂ)) := by
      rw [← hX_prod φ]; simp
    have h2 : (∏ u : Fin k, (x u) ^ (α u)) = MvPolynomial.eval x (MvPolynomial.monomial α_fs (1 : ℂ)) := by
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      refine Finset.prod_congr rfl fun u _ => rfl
    rw [h1, h2, hcnt]
  -- Cardinality of {φ : Fin n → Fin k | cnt φ = α_fs} is the multinomial coefficient n! / ∏ u, (α u)!
  have hcard_multinom :
      (Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs)).card * (∏ u : Fin k, (α u).factorial) =
        n.factorial := by
    -- Bijection with Finset.univ of Equiv.Perm (Fin n) acting on a canonical φ₀ with fiber size ∏ u, (α u)!!
    -- Even faster: compare the α_fs-coefficient of (∑ u, X u)^n in MvPolynomial (Fin k) ℕ!
    have hpoly_nat :
        ((∑ u : Fin k, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ n).coeff α_fs =
          (Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs)).card := by
      rw [hpow_sum (fun u => (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) n]
      have hX_nat : ∀ φ : Fin n → Fin k,
          (∏ r : Fin n, (MvPolynomial.X (φ r) : MvPolynomial (Fin k) ℕ)) = MvPolynomial.monomial (cnt φ) 1 := by
        intro φ
        have h1 : ∀ s : Finset (Fin n),
            (∏ r ∈ s, (MvPolynomial.X (φ r) : MvPolynomial (Fin k) ℕ)) =
            MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (φ r) 1) 1 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert r s hr ih =>
            rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, one_mul]
        exact h1 Finset.univ
      simp_rw [hX_nat]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun φ _ => by
        by_cases h : cnt φ = α_fs
        · simp [h]
        · have h' : α_fs ≠ cnt φ := Ne.symm h
          simp [h, h']
    have hcoeff_fac :
        ((∑ u : Fin k, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ n).coeff α_fs *
          (∏ u : Fin k, (α u).factorial) = n.factorial := by
      suffices hgen : ∀ (s : Finset (Fin k)) (β : Fin k → ℕ),
          ((∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ (∑ u ∈ s, β u)).coeff
            (Finsupp.equivFunOnFinite.symm (fun u => if u ∈ s then β u else 0)) *
            (∏ u ∈ s, (β u).factorial) = (∑ u ∈ s, β u).factorial by
        simpa [n, α_fs] using hgen Finset.univ α
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro β
        simp only [Finset.sum_empty, pow_zero, Finset.notMem_empty, ↓reduceIte, Finset.prod_empty, mul_one, Nat.factorial_zero]
        have h0 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin k => (0 : ℕ))) = 0 := by ext u; simp
        rw [h0, MvPolynomial.coeff_one]; simp
      | insert a s ha ih =>
        intro β
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, add_pow, MvPolynomial.coeff_sum]
        let f_ins : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun u => if u ∈ insert a s then β u else 0)
        let f_s : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun u => if u ∈ s then β u else 0)
        have hf_eq : f_ins = Finsupp.single a (β a) + f_s := by
          ext u
          change (if u ∈ insert a s then β u else 0) =
            Finsupp.single a (β a) u + (if u ∈ s then β u else 0)
          simp only [Finset.mem_insert, Finsupp.single_apply]
          by_cases hua : u = a
          · subst hua; simp [ha]
          · simp [hua]
        have hterm : ∀ m ∈ Finset.range (β a + ∑ u ∈ s, β u + 1),
            ((MvPolynomial.X a : MvPolynomial (Fin k) ℕ) ^ m *
              (∑ u ∈ s, MvPolynomial.X u) ^ (β a + ∑ u ∈ s, β u - m) *
              (↑((β a + ∑ u ∈ s, β u).choose m) : MvPolynomial (Fin k) ℕ)).coeff f_ins =
            if m = β a then ((β a + ∑ u ∈ s, β u).choose (β a)) *
              ((∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ (∑ u ∈ s, β u)).coeff f_s
            else 0 := by
          intro m _
          rw [mul_comm _ ((↑((β a + ∑ u ∈ s, β u).choose m) : MvPolynomial (Fin k) ℕ)),
            ← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul]
          have hXa : (MvPolynomial.X a : MvPolynomial (Fin k) ℕ) ^ m = MvPolynomial.monomial (Finsupp.single a m) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          rw [hXa, MvPolynomial.coeff_monomial_mul']
          have hnotmem : ∀ (r : ℕ) (d : Fin k →₀ ℕ),
              ((∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ r).coeff d ≠ 0 → d a = 0 := by
            intro r
            induction r with
            | zero =>
              intro d hd; rw [pow_zero, MvPolynomial.coeff_one] at hd
              split_ifs at hd with h0
              · subst h0; simp
              · exact (hd rfl).elim
            | succ r ihr =>
              intro d hd
              rw [pow_succ, MvPolynomial.coeff_mul] at hd
              obtain ⟨⟨d1, d2⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
              have hd12 : d1 + d2 = d := Finset.mem_antidiagonal.mp hmem
              have hne1 : ((∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ r).coeff d1 ≠ 0 :=
                left_ne_zero_of_mul hne
              have hne2 : (∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)).coeff d2 ≠ 0 :=
                right_ne_zero_of_mul hne
              rw [MvPolynomial.coeff_sum] at hne2
              obtain ⟨u, hus, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
              rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hu_ne
              have hd2 : d2 = Finsupp.single u 1 := by
                by_contra h; exact hu_ne (by simp [h])
              have hua : u ≠ a := fun h => ha (h ▸ hus)
              rw [← hd12, add_apply, ihr d1 hne1, hd2, Finsupp.single_eq_of_ne hua.symm, add_zero]
          split_ifs with hle hm hm2
          · subst hm
            have hsub : f_ins - Finsupp.single a (β a) = f_s := by rw [hf_eq, add_tsub_cancel_left]
            rw [hsub, Nat.add_sub_cancel_left, one_mul, Nat.cast_id]
          · have hzero : ((∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ (β a + ∑ u ∈ s, β u - m)).coeff
                (f_ins - Finsupp.single a m) = 0 := by
              by_contra hne
              have hda := hnotmem _ _ hne
              have hda2 : (f_ins - Finsupp.single a m) a = β a - m := by
                simp [f_ins, Finsupp.tsub_apply, Finsupp.single_eq_same]
              have hle_a : m ≤ β a := by
                have := hle a; simp [f_ins, Finsupp.single_eq_same] at this; exact this
              omega
            rw [hzero, mul_zero, mul_zero]
          · exfalso; apply hle; rw [hf_eq, hm2]; exact le_self_add
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hmem_rg : β a ∈ Finset.range (β a + ∑ u ∈ s, β u + 1) := Finset.mem_range.mpr (by omega)
        simp only [hmem_rg, ↓reduceIte]
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (β a) (∑ u ∈ s, β u))
        rw [Nat.add_sub_cancel_left] at hch
        calc ((β a + ∑ u ∈ s, β u).choose (β a)) *
              ((∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ (∑ u ∈ s, β u)).coeff f_s *
              ((β a).factorial * ∏ u ∈ s, (β u).factorial)
            = ((β a + ∑ u ∈ s, β u).choose (β a)) * (β a).factorial *
              (((∑ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin k) ℕ)) ^ (∑ u ∈ s, β u)).coeff f_s *
                ∏ u ∈ s, (β u).factorial) := by ring
          _ = ((β a + ∑ u ∈ s, β u).choose (β a)) * (β a).factorial * (∑ u ∈ s, β u).factorial := by rw [ih β]
          _ = (β a + ∑ u ∈ s, β u).factorial := hch
    rw [← hpoly_nat]; exact hcoeff_fac
  have hcoeff_eq : P_L.coeff α_fs = P_Sig.coeff α_fs := congrArg (fun P : MvPolynomial (Fin k) ℂ => P.coeff α_fs) hpoly_eq
  have hPL_rew : P_L = MvPolynomial.C ((n.factorial : ℂ)⁻¹) *
      ∑ φ : Fin n → Fin k,
        MvPolynomial.C (gaussExp k (fun Z => ∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r))) *
        ∏ r : Fin n, MvPolynomial.X (φ r) := by
    dsimp [P_L]; rw [MvPolynomial.smul_eq_C_mul]
  rw [hPL_rew, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at hcoeff_eq
  simp_rw [MvPolynomial.coeff_C_mul, hX_prod, MvPolynomial.coeff_monomial] at hcoeff_eq
  have hsum_eq :
      ∑ φ : Fin n → Fin k,
        gaussExp k (fun Z => ∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r)) * (if α_fs = cnt φ then (1 : ℂ) else 0) =
      ((Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs)).card : ℂ) *
        gaussExp k (fun Z => ∏ u : Fin k, (S.mulVec (fun j => (Z j : ℂ)) u) ^ (α u)) := by
    have h1 : (∑ φ : Fin n → Fin k,
        gaussExp k (fun Z => ∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r)) * (if α_fs = cnt φ then (1 : ℂ) else 0)) =
        ∑ φ ∈ Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs),
          gaussExp k (fun Z => ∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun φ _ => by
        by_cases h : cnt φ = α_fs
        · simp [h]
        · have h' : α_fs ≠ cnt φ := Ne.symm h
          simp [h, h']
    rw [h1]
    have h2 : ∑ φ ∈ Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs),
        gaussExp k (fun Z => ∏ r : Fin n, S.mulVec (fun j => (Z j : ℂ)) (φ r)) =
        ∑ _φ ∈ Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs),
          gaussExp k (fun Z => ∏ u : Fin k, (S.mulVec (fun j => (Z j : ℂ)) u) ^ (α u)) :=
      Finset.sum_congr rfl fun φ hφ => by
        congr 1; funext Z; exact hprod_eq_α φ (Finset.mem_filter.mp hφ).2 _
    rw [h2, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hcoeff_eq
  have hcard_C : ((Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs)).card : ℂ) *
      (∏ u : Fin k, ((α u).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast hcard_multinom
  have hfn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod_ne : (∏ u : Fin k, ((α u).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcard_div : ((n.factorial : ℂ)⁻¹) * ((Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs)).card : ℂ) =
      (∏ u : Fin k, ((α u).factorial : ℂ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    calc (∏ u : Fin k, ((α u).factorial : ℂ)) *
          (((n.factorial : ℂ)⁻¹) * ((Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs)).card : ℂ))
        = ((n.factorial : ℂ)⁻¹) * (((Finset.univ.filter (fun φ : Fin n → Fin k => cnt φ = α_fs)).card : ℂ) *
            (∏ u : Fin k, ((α u).factorial : ℂ))) := by ring
      _ = ((n.factorial : ℂ)⁻¹) * (n.factorial : ℂ) := by rw [hcard_C]
      _ = 1 := inv_mul_cancel₀ hfn_ne
  rw [← mul_assoc, hcard_div] at hcoeff_eq
  calc gaussExp k (fun Z => ∏ u : Fin k, (S.mulVec (fun j => (Z j : ℂ)) u) ^ (α u))
      = (∏ u : Fin k, ((α u).factorial : ℂ)) *
          ((∏ u : Fin k, ((α u).factorial : ℂ))⁻¹ *
            gaussExp k (fun Z => ∏ u : Fin k, (S.mulVec (fun j => (Z j : ℂ)) u) ^ (α u))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
    _ = (∏ u : Fin k, ((α u).factorial : ℂ)) * P_Sig.coeff α_fs := by rw [hcoeff_eq]

/-- **Monomial Cut-Interpolation Derivative Identity**:
    for `Sig(s) = interpCov C s A` and any monomial `∏ u, (x u)^(α u)`, the function
    `s ↦ complexGaussExp (interpCov C s A) _ (fun x => ∏ u, (x u)^(α u))` has derivative
    `∑ a ∈ C, ∑ b ∈ Cᶜ, A a b * (α a) * (α b) * E_{Sig(s)}[∏ u, (x u)^((α - e_a - e_b) u)]`! -/
lemma hasDerivAt_complexGaussExp_interpCov_monomial {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : Aᵀ = A) (C : Finset (Fin k))
    (α : Fin k → ℕ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
        (fun x => ∏ u : Fin k, (x u) ^ (α u)))
      (∑ a ∈ C, ∑ b ∈ Cᶜ, A a b * (α a : ℂ) * (α b : ℂ) *
        complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
          (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)))) s := by
  let Q0 : MvPolynomial (Fin k) ℂ :=
    (1 / 2 : ℂ) • ∑ u : Fin k, ∑ v : Fin k, MvPolynomial.C (blockPinch C A u v) * MvPolynomial.X u * MvPolynomial.X v
  let Q1 : MvPolynomial (Fin k) ℂ :=
    ∑ a ∈ C, ∑ b ∈ Cᶜ, MvPolynomial.C (A a b) * MvPolynomial.X a * MvPolynomial.X b
  have hQ_eq : ∀ t : ℝ,
      ((1 / 2 : ℂ) • ∑ u : Fin k, ∑ v : Fin k,
        MvPolynomial.C (interpCov C t A u v) * MvPolynomial.X u * MvPolynomial.X v) =
      Q0 + ((t : ℂ) • Q1) := by
    intro t
    set tc : ℂ := (t : ℂ)
    have hsplit : (∑ u : Fin k, ∑ v : Fin k,
        MvPolynomial.C (interpCov C t A u v) * MvPolynomial.X u * MvPolynomial.X v) =
      (∑ u : Fin k, ∑ v : Fin k,
        MvPolynomial.C (blockPinch C A u v) * MvPolynomial.X u * MvPolynomial.X v) +
      (2 * tc) • Q1 := by
      have hterm : ∀ u v : Fin k,
          MvPolynomial.C (interpCov C t A u v) * MvPolynomial.X u * MvPolynomial.X v =
          MvPolynomial.C (blockPinch C A u v) * MvPolynomial.X u * MvPolynomial.X v +
          MvPolynomial.C (tc * (A u v - blockPinch C A u v)) * MvPolynomial.X u * MvPolynomial.X v := by
        intro u v
        have hent : interpCov C t A u v = blockPinch C A u v + tc * (A u v - blockPinch C A u v) := by
          simp [interpCov, tc]; ring
        rw [hent, map_add]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      have hdiff : ∀ u v : Fin k, A u v - blockPinch C A u v =
          if (u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C) then A u v else 0 := fun u v => by
        by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp [blockPinch, hu, hv]
      have hC_split : ∀ f : Fin k → MvPolynomial (Fin k) ℂ,
          ∑ u : Fin k, f u = (∑ u ∈ C, f u) + ∑ u ∈ Cᶜ, f u := fun f => (Finset.sum_add_sum_compl C f).symm
      rw [hC_split]
      have h1 : ∑ u ∈ C, ∑ v : Fin k, MvPolynomial.C (tc * (A u v - blockPinch C A u v)) *
            MvPolynomial.X u * MvPolynomial.X v = tc • Q1 := by
        dsimp [Q1]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hC_split, Finset.smul_sum]
        have hzero : ∑ v ∈ C, MvPolynomial.C (tc * (A u v - blockPinch C A u v)) *
            MvPolynomial.X u * MvPolynomial.X v = 0 :=
          Finset.sum_eq_zero fun v hv => by simp [hdiff, hu, hv]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvn : v ∉ C := Finset.mem_compl.mp hv
        have hor : (u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C) := Or.inl ⟨hu, hvn⟩
        rw [hdiff]; simp only [hor, ↓reduceIte]
        rw [map_mul, MvPolynomial.smul_eq_C_mul]; ring
      have h2 : ∑ u ∈ Cᶜ, ∑ v : Fin k, MvPolynomial.C (tc * (A u v - blockPinch C A u v)) *
            MvPolynomial.X u * MvPolynomial.X v = tc • Q1 := by
        dsimp [Q1]; rw [Finset.smul_sum]
        have hswap : ∑ u ∈ Cᶜ, ∑ v : Fin k, MvPolynomial.C (tc * (A u v - blockPinch C A u v)) *
            MvPolynomial.X u * MvPolynomial.X v =
          ∑ u ∈ Cᶜ, ∑ v ∈ C, MvPolynomial.C (tc * A u v) * MvPolynomial.X u * MvPolynomial.X v := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hun : u ∉ C := Finset.mem_compl.mp hu
          rw [hC_split]
          have hzero : ∑ v ∈ Cᶜ, MvPolynomial.C (tc * (A u v - blockPinch C A u v)) *
              MvPolynomial.X u * MvPolynomial.X v = 0 :=
            Finset.sum_eq_zero fun v hv => by simp [hdiff, hun, Finset.mem_compl.mp hv]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun v hv => by
            have hor : (u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C) := Or.inr ⟨hun, hv⟩
            rw [hdiff]; simp only [hor, ↓reduceIte]
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hsym : A b a = A a b := congr_fun (congr_fun hA a) b
        rw [hsym, map_mul, MvPolynomial.smul_eq_C_mul]; ring
      rw [h1, h2, ← add_smul]; congr 1; ring
    rw [hsplit, smul_add, smul_smul]; dsimp [Q0]; congr 1
    have hcoeff : (1 / 2 : ℂ) * (2 * tc) = tc := by ring
    rw [hcoeff]
  -- Rewrite LHS using complexGaussExp_monomial_eq_wickPoly!
  set n := ∑ u : Fin k, α u
  let α_fs : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hLHS_rew : ∀ t : ℝ,
      complexGaussExp (interpCov C t A) (interpCov_symm C t hA) (fun x => ∏ u : Fin k, (x u) ^ (α u)) =
      (∏ u : Fin k, ((α u).factorial : ℂ)) *
        (if Even n then (((n / 2).factorial : ℂ)⁻¹) * ((Q0 + (t : ℂ) • Q1) ^ (n / 2)).coeff α_fs else 0) := by
    intro t
    have h1 := complexGaussExp_monomial_eq_wickPoly (interpCov C t A) (interpCov_symm C t hA) α
    dsimp only at h1
    rw [h1, hQ_eq t]
    congr 1; split_ifs
    · rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]
    · simp
  -- Differentiate t ↦ ((Q0 + t • Q1)^m).coeff d for any m : ℕ and d : Fin k →₀ ℕ!
  have hpow_deriv : ∀ (m : ℕ) (d : Fin k →₀ ℕ),
      HasDerivAt (fun t : ℝ => ((Q0 + (t : ℂ) • Q1) ^ m).coeff d)
        (if m = 0 then 0 else (m : ℂ) * (Q1 * (Q0 + (s : ℂ) • Q1) ^ (m - 1)).coeff d) s := by
    intro m d
    -- Expand (Q0 + t • Q1)^m = ∑ j ≤ m, C(m, j) * t^j * (Q1^j * Q0^(m - j)).coeff d!
    have hexp : ∀ t : ℝ, ((Q0 + (t : ℂ) • Q1) ^ m).coeff d =
        ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (Q0 ^ (m - j) * Q1 ^ j).coeff d) * (t : ℂ) ^ j := by
      intro t
      rw [add_comm, add_pow, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_pow, mul_comm ((t : ℂ) ^ j • Q1 ^ j), mul_smul_comm, smul_mul_assoc,
        MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, ← map_natCast MvPolynomial.C,
        mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul]
      ring
    have hderiv_sum : HasDerivAt
        (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (Q0 ^ (m - j) * Q1 ^ j).coeff d) * (t : ℂ) ^ j)
        (∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (Q0 ^ (m - j) * Q1 ^ j).coeff d) *
          ((j : ℂ) * (s : ℂ) ^ (j - 1))) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ j) ((j : ℂ) * (s : ℂ) ^ (j - 1)) s := by
        simpa using (hasDerivAt_pow j (s : ℂ)).comp_ofReal
      exact hp.const_mul _
    rw [show (fun t : ℝ => ((Q0 + (t : ℂ) • Q1) ^ m).coeff d) = _ from funext hexp]
    convert hderiv_sum using 1
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hexp2 : (Q1 * (Q0 + (s : ℂ) • Q1) ^ m).coeff d =
          ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (Q0 ^ (m - j) * Q1 ^ (j + 1)).coeff d) * (s : ℂ) ^ j := by
        rw [add_comm, add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_pow, MvPolynomial.smul_eq_C_mul, ← map_natCast MvPolynomial.C]
        have hcomm : Q1 * (MvPolynomial.C ((s : ℂ) ^ j) * Q1 ^ j * Q0 ^ (m - j) * MvPolynomial.C (m.choose j : ℂ)) =
            MvPolynomial.C ((m.choose j : ℂ) * (s : ℂ) ^ j) * (Q0 ^ (m - j) * Q1 ^ (j + 1)) := by
          rw [pow_succ, map_mul]; ring
        rw [hcomm, MvPolynomial.coeff_C_mul]; ring
      rw [hexp2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.add_sub_cancel]
      have hch : ((m + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (m.choose j : ℂ) := by
        have hnat' : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j :=
          (Nat.add_one_mul_choose_eq m j).symm
        exact_mod_cast hnat'
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]
      symm
      calc ((m + 1).choose (j + 1) : ℂ) * (Q0 ^ (m - j) * Q1 ^ (j + 1)).coeff d *
            (((j + 1 : ℕ) : ℂ) * (s : ℂ) ^ j)
          = (((m + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ)) *
            (Q0 ^ (m - j) * Q1 ^ (j + 1)).coeff d * (s : ℂ) ^ j := by ring
        _ = ((m + 1 : ℕ) : ℂ) * ((m.choose j : ℂ) * (Q0 ^ (m - j) * Q1 ^ (j + 1)).coeff d * (s : ℂ) ^ j) := by
            rw [hch]; ring
  rw [show (fun t : ℝ => complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
      (fun x => ∏ u : Fin k, (x u) ^ (α u))) = _ from funext hLHS_rew]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    have hd := ((hpow_deriv (n / 2) α_fs).const_mul (((n / 2).factorial : ℂ)⁻¹)).const_mul
      (∏ u : Fin k, ((α u).factorial : ℂ))
    convert hd using 1
    -- Show RHS = (∏ (α u)!) * (1/(n/2)!) * (if n/2 = 0 then 0 else (n/2) * (Q1 * (Q0 + s•Q1)^(n/2 - 1)).coeff α_fs)!
    by_cases hn0 : n / 2 = 0
    · have hn_eq : n = 0 := by obtain ⟨m, hm⟩ := hev; omega
      have hα0 : ∀ u : Fin k, α u = 0 := fun u => by
        have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      simp only [hn0, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hα0 a]
    · simp only [hn0, ↓reduceIte]
      have hα_apply : ∀ (f : Fin k → ℕ) (u : Fin k), (Finsupp.equivFunOnFinite.symm f) u = f u := fun _ _ => rfl
      -- Expand (Q1 * R).coeff α_fs = ∑ a ∈ C, ∑ b ∈ Cᶜ, A a b * (if α a ≥ 1 ∧ α b ≥ 1 then R.coeff (α - e_a - e_b) else 0)!
      set R : MvPolynomial (Fin k) ℂ := (Q0 + (s : ℂ) • Q1) ^ (n / 2 - 1)
      have hQ1R : (Q1 * R).coeff α_fs =
          ∑ a ∈ C, ∑ b ∈ Cᶜ, A a b *
            if 1 ≤ α a ∧ 1 ≤ α b then R.coeff (α_fs - Finsupp.single a 1 - Finsupp.single b 1) else 0 := by
        dsimp [Q1]; rw [Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hab : a ≠ b := fun h => (Finset.mem_compl.mp hb) (h ▸ ha)
        have hmon : MvPolynomial.C (A a b) * MvPolynomial.X a * MvPolynomial.X b * R =
            MvPolynomial.C (A a b) * (MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : ℂ) * R) := by
          have hXX : (MvPolynomial.X a : MvPolynomial (Fin k) ℂ) * MvPolynomial.X b =
              MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : ℂ) := by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          rw [← hXX]; ring
        rw [hmon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul', one_mul]
        have hle_iff : Finsupp.single a 1 + Finsupp.single b 1 ≤ α_fs ↔ 1 ≤ α a ∧ 1 ≤ α b := by
          constructor
          · intro h
            have h1 := h a; have h2 := h b
            rw [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, add_zero, hα_apply] at h1
            rw [add_apply, Finsupp.single_eq_of_ne hab.symm, Finsupp.single_eq_same, zero_add, hα_apply] at h2
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩ u
            rw [add_apply, hα_apply]
            by_cases hua : a = u
            · subst hua; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, add_zero]; exact h1
            · by_cases hub : b = u
              · subst hub; rw [Finsupp.single_eq_of_ne (Ne.symm hua), Finsupp.single_eq_same, zero_add]; exact h2
              · rw [Finsupp.single_eq_of_ne (Ne.symm hua), Finsupp.single_eq_of_ne (Ne.symm hub), add_zero]; exact Nat.zero_le _
        have htsub : α_fs - (Finsupp.single a 1 + Finsupp.single b 1) =
            α_fs - Finsupp.single a 1 - Finsupp.single b 1 := by
          ext u; simp [Nat.sub_add_eq]
        rw [htsub]
        by_cases h1 : 1 ≤ α a ∧ 1 ≤ α b
        · simp only [h1, hle_iff.mpr h1, and_self, ↓reduceIte]
        · have h1' : ¬ (Finsupp.single a 1 + Finsupp.single b 1 ≤ α_fs) := mt hle_iff.mp h1
          simp only [h1, h1', ↓reduceIte]
      rw [hQ1R]
      have hfac_simp : (((n / 2).factorial : ℂ)⁻¹) * ((n / 2 : ℕ) : ℂ) = (((n / 2 - 1).factorial : ℂ)⁻¹) := by
        have hpos : 1 ≤ n / 2 := Nat.pos_of_ne_zero hn0
        have h1 : (n / 2).factorial = (n / 2) * (n / 2 - 1).factorial := by
          cases hm : n / 2 with
          | zero => omega
          | succ m => simp [Nat.factorial_succ]
        have hne1 : ((n / 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hne2 : (((n / 2 - 1).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [h1, Nat.cast_mul, mul_inv]; field_simp [hne1, hne2]
      rw [← mul_assoc, mul_assoc (∏ u : Fin k, ((α u).factorial : ℂ)), ← mul_assoc (((n / 2).factorial : ℂ)⁻¹),
        hfac_simp, Finset.mul_sum, Finset.mul_sum]
      symm
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := fun h => (Finset.mem_compl.mp hb) (h ▸ ha)
      by_cases hpos : 1 ≤ α a ∧ 1 ≤ α b
      · simp only [hpos]
        let α' : Fin k → ℕ := fun u => α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)
        have hα'_fs : Finsupp.equivFunOnFinite.symm α' = α_fs - Finsupp.single a 1 - Finsupp.single b 1 := by
          ext u
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, hα_apply, hα_apply]
          dsimp only [α']
          by_cases hua : u = a
          · subst hua; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab]; simp [hab]
          · by_cases hub : u = b
            · subst hub; rw [Finsupp.single_eq_of_ne hua, Finsupp.single_eq_same]; simp [hua]
            · rw [Finsupp.single_eq_of_ne hua, Finsupp.single_eq_of_ne hub]; simp [hua, hub]
        have hsum_α' : ∑ u : Fin k, α' u = n - 2 := by
          have h1 : ∑ u : Fin k, (α' u + (if u = a then 1 else 0) + (if u = b then 1 else 0)) = ∑ u : Fin k, α u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [α']
            by_cases hua : u = a
            · subst hua; simp [hab]; omega
            · by_cases hub : u = b
              · subst hub; simp [hua]; omega
              · simp [hua, hub]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
          omega
        have hev' : Even (∑ u : Fin k, α' u) := by
          rw [hsum_α']; obtain ⟨m, hm⟩ := hev; refine ⟨m - 1, ?_⟩; omega
        have hdiv' : (∑ u : Fin k, α' u) / 2 = n / 2 - 1 := by rw [hsum_α']; omega
        have hwick := complexGaussExp_monomial_eq_wickPoly (interpCov C s A) (interpCov_symm C s hA) α'
        dsimp only at hwick
        rw [hwick]; simp only [hev', ↓reduceIte]
        rw [hdiv', hQ_eq s, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, hα'_fs]
        -- Relate ∏ (α u)! = (α a) * (α b) * ∏ (α' u)!
        have hfac_prod : (∏ u : Fin k, ((α u).factorial : ℂ)) =
            (α a : ℂ) * (α b : ℂ) * ∏ u : Fin k, ((α' u).factorial : ℂ) := by
          have hratio : ∀ u : Fin k, ((α u).factorial : ℂ) =
              (if u = a then (α a : ℂ) else 1) * (if u = b then (α b : ℂ) else 1) * ((α' u).factorial : ℂ) := by
            intro u; dsimp [α']
            by_cases hua : u = a
            · subst hua; simp only [↓reduceIte, hab, mul_one, tsub_zero]
              cases h0 : α u with
              | zero => omega
              | succ m => simp [Nat.factorial_succ]
            · by_cases hub : u = b
              · subst hub; simp only [hua, ↓reduceIte, one_mul, tsub_zero]
                cases h0 : α u with
                | zero => omega
                | succ m => simp [Nat.factorial_succ]
              · simp [hua, hub]
          calc ∏ u : Fin k, ((α u).factorial : ℂ)
              = ∏ u : Fin k, ((if u = a then (α a : ℂ) else 1) *
                  (if u = b then (α b : ℂ) else 1) * ((α' u).factorial : ℂ)) :=
                Finset.prod_congr rfl fun u _ => hratio u
            _ = (∏ u : Fin k, if u = a then (α a : ℂ) else 1) *
                (∏ u : Fin k, if u = b then (α b : ℂ) else 1) *
                (∏ u : Fin k, ((α' u).factorial : ℂ)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            _ = (α a : ℂ) * (α b : ℂ) * ∏ u : Fin k, ((α' u).factorial : ℂ) := by
                simp [Finset.prod_ite_eq']
        rw [hfac_prod]; dsimp [R]; ring
      · simp only [hpos, ↓reduceIte, mul_zero]
        have h0 : α a = 0 ∨ α b = 0 := by omega
        rcases h0 with h | h <;> simp [h]
  · simp only [hev, ↓reduceIte, mul_zero]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 s := hasDerivAt_const s 0
    convert h0 using 1
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have hab : a ≠ b := fun h => (Finset.mem_compl.mp hb) (h ▸ ha)
    by_cases hpos : 1 ≤ α a ∧ 1 ≤ α b
    · let α' : Fin k → ℕ := fun u => α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)
      have hsum_α' : ∑ u : Fin k, α' u = n - 2 := by
        have h1 : ∑ u : Fin k, (α' u + (if u = a then 1 else 0) + (if u = b then 1 else 0)) = ∑ u : Fin k, α u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp [α']
          by_cases hua : u = a
          · subst hua; simp [hab]; omega
          · by_cases hub : u = b
            · subst hub; simp [hua]; omega
            · simp [hua, hub]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
        omega
      have hnot_ev' : ¬ Even (∑ u : Fin k, α' u) := by
        rw [hsum_α']; intro ⟨m, hm⟩
        have hge2 : 2 ≤ n := by
          have h1 : α a + α b ≤ n := by
            have := Finset.sum_le_sum_of_subset (s := ({a, b} : Finset (Fin k))) (t := Finset.univ) (f := α) (Finset.subset_univ _)
            rw [Finset.sum_pair hab] at this; exact this
          omega
        exact hev ⟨m + 1, by omega⟩
      have hwick := complexGaussExp_monomial_eq_wickPoly (interpCov C s A) (interpCov_symm C s hA) α'
      dsimp only at hwick
      rw [hwick]; simp [hnot_ev']
    · have h0 : α a = 0 ∨ α b = 0 := by omega
      rcases h0 with h | h <;> simp [h]

/-- **Complex Gaussian Cut-Interpolation IBP Formula**:
    for symmetric `A` with `cMatOpNorm A ≤ d`, `0 < d`, `0 < c_f`, `c_f * d ≤ 1 / 24`,
    and entire functions `h : Fin k → ℂ → ℂ` with `‖h a z‖ ≤ K a * exp(c_f * ‖z‖²)`:
    `E_A[∏_{u ∈ U} h_u(x_u)] - E_{blockPinch C A}[∏_{u ∈ U} h_u(x_u)]`
    `= ∫_{0}^{1} ∑_{a ∈ U ∩ C} ∑_{b ∈ U \ C} A_{ab} * E_{interpCov C s A}[h'_a(x_a) h'_b(x_b) ∏_{u ∈ (U.erase a).erase b} h_u(x_u)] ds`. -/
theorem complexGaussExp_interp_ibp {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : Aᵀ = A)
    (C U : Finset (Fin k)) {d c_f : ℝ} (hd_pos : 0 < d) (hcf : 0 < c_f) (hcfd : c_f * d ≤ 1 / 24)
    (hA_op : cMatOpNorm A ≤ d)
    (h : Fin k → ℂ → ℂ) (hh_diff : ∀ a : Fin k, Differentiable ℂ (h a))
    (K : Fin k → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hh_bd : ∀ (a : Fin k) (w : ℂ), ‖h a w‖ ≤ K a * Real.exp (c_f * ‖w‖ ^ 2)) :
    complexGaussExp A hA (fun x => ∏ u ∈ U, h u (x u)) -
      complexGaussExp (blockPinch C A) (blockPinch_symm C hA) (fun x => ∏ u ∈ U, h u (x u)) =
    ∫ s in (0 : ℝ)..1,
      ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
        complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
          (fun x => deriv (h a) (x a) * deriv (h b) (x b) * ∏ u ∈ (U.erase a).erase b, h u (x u)) := by
  -- Define N-th Taylor partial sums hN N a w = ∑_{m < N} c_{a,m} * w^m
  let c_tay : Fin k → ℕ → ℂ := fun a m => iteratedDeriv m (h a) 0 / (m.factorial : ℂ)
  let hN : ℕ → Fin k → ℂ → ℂ := fun N a w => ∑ m ∈ Finset.range N, c_tay a m * w ^ m
  let hN' : ℕ → Fin k → ℂ → ℂ := fun N a w => ∑ m ∈ Finset.range N, (m : ℂ) * c_tay a m * w ^ (m - 1)
  -- Step 1: Exact finite-polynomial IBP identity for hN N (via FTC on monomials!).
  have hIBP_N : ∀ N : ℕ,
      complexGaussExp A hA (fun x => ∏ u ∈ U, hN N u (x u)) -
        complexGaussExp (blockPinch C A) (blockPinch_symm C hA) (fun x => ∏ u ∈ U, hN N u (x u)) =
      ∫ s in (0 : ℝ)..1,
        ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
          complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
            (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u)) := by
    intro N
    -- Expand ∏ u ∈ U, hN N u (x u) as a finite sum over α : Fin k → ℕ with α u < N (u ∈ U), α u = 0 (u ∉ U)!
    let idxSet : Finset (Fin k → ℕ) :=
      Fintype.piFinset fun u => if u ∈ U then Finset.range N else {0}
    let coef : (Fin k → ℕ) → ℂ := fun α => ∏ u ∈ U, c_tay u (α u)
    have hprod_expand : ∀ x : Fin k → ℂ,
        (∏ u ∈ U, hN N u (x u)) = ∑ α ∈ idxSet, coef α * ∏ u : Fin k, (x u) ^ (α u) := by
      intro x
      have h1 : (∏ u ∈ U, hN N u (x u)) =
          ∏ u : Fin k, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
            (if u ∈ U then c_tay u m else 1) * (x u) ^ m := by
        rw [← Finset.prod_mul_prod_compl U]
        have hcompl : ∏ u ∈ Uᶜ, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
            (if u ∈ U then c_tay u m else 1) * (x u) ^ m = 1 :=
          Finset.prod_eq_one fun u hu => by simp [Finset.mem_compl.mp hu]
        rw [hcompl, mul_one]
        refine Finset.prod_congr rfl fun u hu => by simp [hN, hu]
      have hpi := Finset.prod_univ_sum (t := fun u : Fin k => if u ∈ U then Finset.range N else {0})
        (f := fun u m => (if u ∈ U then c_tay u m else 1) * (x u) ^ m)
      rw [← h1] at hpi
      rw [hpi]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1; dsimp [coef]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext u; simp
    have hderiv_expand : ∀ (a b : Fin k), a ∈ U ∩ C → b ∈ U \ C → ∀ x : Fin k → ℂ,
        hN' N a (x a) * hN' N b (x b) * (∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
        ∑ α ∈ idxSet, coef α * ((α a : ℂ) * (α b : ℂ) *
          ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0))) := by
      intro a b ha hb x
      have haU : a ∈ U := (Finset.mem_inter.mp ha).1
      have haC : a ∈ C := (Finset.mem_inter.mp ha).2
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hbC : b ∉ C := (Finset.mem_sdiff.mp hb).2
      have hab : a ≠ b := fun h => hbC (h ▸ haC)
      have h1 : hN' N a (x a) * hN' N b (x b) * (∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
          ∏ u : Fin k, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
            (if u ∈ U then c_tay u m else 1) *
            (if u = a then (m : ℂ) else 1) *
            (if u = b then (m : ℂ) else 1) *
            (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
        have hsplit : (∏ u : Fin k, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
            (if u ∈ U then c_tay u m else 1) * (if u = a then (m : ℂ) else 1) *
            (if u = b then (m : ℂ) else 1) *
            (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0))) =
          ∏ u ∈ U, ∑ m ∈ Finset.range N, c_tay u m * (if u = a then (m : ℂ) else 1) *
            (if u = b then (m : ℂ) else 1) *
            (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
          rw [← Finset.prod_mul_prod_compl U]
          have hcompl : ∏ u ∈ Uᶜ, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
              (if u ∈ U then c_tay u m else 1) * (if u = a then (m : ℂ) else 1) *
              (if u = b then (m : ℂ) else 1) *
              (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0)) = 1 :=
            Finset.prod_eq_one fun u hu => by
              have huU : u ∉ U := Finset.mem_compl.mp hu
              have hua : u ≠ a := fun h => huU (h ▸ haU)
              have hub : u ≠ b := fun h => huU (h ▸ hbU)
              simp [huU, hua, hub]
          rw [hcompl, mul_one]
          refine Finset.prod_congr rfl fun u hu => by simp [hu]
        rw [hsplit, ← Finset.mul_prod_erase U _ haU,
          ← Finset.mul_prod_erase (U.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, hbU⟩), ← mul_assoc]
        congr 1
        · congr 1
          · dsimp [hN']; refine Finset.sum_congr rfl fun m _ => by simp only [↓reduceIte, hab, mul_one, tsub_zero]; ring
          · dsimp [hN']; refine Finset.sum_congr rfl fun m _ => by simp only [↓reduceIte, hab.symm, mul_one, tsub_zero]; ring
        · refine Finset.prod_congr rfl fun u hu => ?_
          have hub : u ≠ b := (Finset.mem_erase.mp hu).1
          have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          dsimp [hN]; refine Finset.sum_congr rfl fun m _ => by simp [hua, hub]
      rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hcoef : (∏ u : Fin k, if u ∈ U then c_tay u (α u) else 1) = coef α := by
        dsimp [coef]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ fun _ _ => rfl; ext u; simp
      rw [hcoef, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    -- Linearity of complexGaussExp on finite sums of monomials!
    have hmon_int : ∀ (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig) (β : Fin k → ℕ),
        Integrable (fun Z : Fin k → ℝ =>
          (∏ u : Fin k, ((exists_takagi_factor Sig hSig).choose.mulVec (fun j => (Z j : ℂ)) u) ^ (β u)) *
            (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) volume := by
      intro Sig hSig β
      let S := (exists_takagi_factor Sig hSig).choose
      have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ u : Fin k, (S.mulVec (fun j => (Z j : ℂ)) u) ^ (β u)) *
            (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      set m_tot := ∑ u : Fin k, β u
      let M_s : ℝ := cMatOpNorm S + 1
      have hMs : 0 < M_s := by dsimp [M_s]; linarith [cMatOpNorm_nonneg S]
      refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 2) (L := M_s)
          (by norm_num)).const_mul (m_tot.factorial : ℝ)) hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun Z => ?_)
      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hcoord : ∀ u : Fin k, ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ≤
          M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2) := fun u => by
        have h1 : ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ≤ cVecNorm (S.mulVec (fun j => (Z j : ℂ))) := by
          unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun v => ‖S.mulVec (fun j => (Z j : ℂ)) v‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
        have h2 := h1.trans (cVecNorm_mulVec_le S (fun j => (Z j : ℂ)))
        have hZ : cVecNorm (fun j : Fin k => (Z j : ℂ)) = Real.sqrt (∑ j : Fin k, (Z j) ^ 2) := by
          simp [cVecNorm, cVecNormSq]
        rw [hZ] at h2; dsimp [M_s]; nlinarith [Real.sqrt_nonneg (∑ j : Fin k, (Z j) ^ 2)]
      have hprod : ∏ u : Fin k, ‖(S.mulVec (fun j => (Z j : ℂ)) u) ^ (β u)‖ ≤
          (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) ^ m_tot := by
        calc ∏ u : Fin k, ‖(S.mulVec (fun j => (Z j : ℂ)) u) ^ (β u)‖
            ≤ ∏ u : Fin k, (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) ^ (β u) := by
              gcongr with u _; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hcoord u) _
          _ = (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) ^ m_tot := by rw [Finset.prod_pow_eq_pow_sum]
      have hexp := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m_tot))).mp
        (Real.pow_div_factorial_le_exp (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2))
          (mul_nonneg hMs.le (Real.sqrt_nonneg _)) m_tot)
      rw [mul_comm (Real.exp _)] at hexp
      calc _ ≤ ((m_tot.factorial : ℝ) * Real.exp (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2))) *
            Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) := mul_le_mul_of_nonneg_right (hprod.trans hexp) (Real.exp_pos _).le
        _ = (m_tot.factorial : ℝ) * Real.exp (-(1 / 2 : ℝ) * (∑ j : Fin k, (Z j) ^ 2) + M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hL_sum : ∀ t : ℝ,
        complexGaussExp (interpCov C t A) (interpCov_symm C t hA) (fun x => ∏ u ∈ U, hN N u (x u)) =
        ∑ α ∈ idxSet, coef α * complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
          (fun x => ∏ u : Fin k, (x u) ^ (α u)) := by
      intro t
      unfold complexGaussExp gaussExp
      simp_rw [hprod_expand, Finset.sum_mul, mul_assoc]
      rw [MeasureTheory.integral_finsetSum _ fun α _ => (hmon_int _ (interpCov_symm C t hA) α).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by rw [MeasureTheory.integral_const_mul]; ring
    have hR_sum : ∀ t : ℝ,
        (∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
          complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
            (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))) =
        ∑ α ∈ idxSet, coef α * (∑ a ∈ C, ∑ b ∈ Cᶜ, A a b * (α a : ℂ) * (α b : ℂ) *
          complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
            (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)))) := by
      intro t
      have hinner : ∀ a ∈ U ∩ C, ∀ b ∈ U \ C,
          complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
            (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
          ∑ α ∈ idxSet, coef α * ((α a : ℂ) * (α b : ℂ) *
            complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
              (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)))) := by
        intro a ha b hb
        unfold complexGaussExp gaussExp
        simp_rw [hderiv_expand a b ha hb, Finset.sum_mul, mul_assoc]
        rw [MeasureTheory.integral_finsetSum _ fun α _ =>
          ((hmon_int _ (interpCov_symm C t hA) _).const_mul _).const_mul _ |>.const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]; ring
      calc ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
              complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
                (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))
          = ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, ∑ α ∈ idxSet,
              coef α * (A a b * (α a : ℂ) * (α b : ℂ) *
                complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
                  (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)))) := by
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
            rw [hinner a ha b hb, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ α ∈ idxSet, coef α * (∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b * (α a : ℂ) * (α b : ℂ) *
              complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
                (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)))) := by
            rw [Finset.sum_comm]
            trans ∑ a ∈ U ∩ C, ∑ α ∈ idxSet, ∑ b ∈ U \ C,
                coef α * (A a b * (α a : ℂ) * (α b : ℂ) *
                  complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
                    (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0))))
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = ∑ α ∈ idxSet, coef α * (∑ a ∈ C, ∑ b ∈ Cᶜ, A a b * (α a : ℂ) * (α b : ℂ) *
              complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
                (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)))) := by
            refine Finset.sum_congr rfl fun α hα => ?_
            have hα0 : ∀ u, u ∉ U → α u = 0 := fun u hu => by
              have hmem := Fintype.mem_piFinset.mp hα u
              simp [hu] at hmem; exact hmem
            congr 1
            have hsub1 : U ∩ C ⊆ C := Finset.inter_subset_right
            have hsub2 : U \ C ⊆ Cᶜ := fun b hb => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hb).2
            rw [Finset.sum_subset hsub1 fun a haC han => by
              have haU : a ∉ U := fun h => han (Finset.mem_inter.mpr ⟨h, haC⟩)
              exact Finset.sum_eq_zero fun b _ => by simp [hα0 a haU]]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact Finset.sum_subset hsub2 fun b hbC hbn => by
              have hbU : b ∉ U := fun h => hbn (Finset.mem_sdiff.mpr ⟨h, Finset.mem_compl.mp hbC⟩)
              simp [hα0 b hbU]
    -- Apply FTC on [0, 1] to the finite sum of smooth polynomials!
    have hderiv_all : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun s : ℝ => complexGaussExp (interpCov C s A) (interpCov_symm C s hA) (fun x => ∏ u ∈ U, hN N u (x u)))
          (∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
            complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
              (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))) t := by
      intro t _
      rw [show (fun s : ℝ => complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
            (fun x => ∏ u ∈ U, hN N u (x u))) = _ from funext hL_sum, hR_sum t]
      exact HasDerivAt.fun_sum fun α _ =>
        (hasDerivAt_complexGaussExp_interpCov_monomial A hA C α t).const_mul (coef α)
    have hcont_rhs : Continuous (fun t : ℝ =>
        ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
          complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
            (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))) := by
      rw [show (fun t : ℝ => ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
          complexGaussExp (interpCov C t A) (interpCov_symm C t hA)
            (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))) = _ from funext hR_sum]
      have hcm : ∀ β : Fin k → ℕ, Continuous (fun t : ℝ =>
          complexGaussExp (interpCov C t A) (interpCov_symm C t hA) (fun x => ∏ u : Fin k, (x u) ^ (β u))) :=
        fun β => continuous_iff_continuousAt.mpr fun t =>
          (hasDerivAt_complexGaussExp_interpCov_monomial A hA C β t).continuousAt
      fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all (hcont_rhs.intervalIntegrable 0 1)
    have h1_eq : interpCov C 1 A = A := by ext u v; simp [interpCov]
    have h0_eq : interpCov C 0 A = blockPinch C A := by ext u v; simp [interpCov]
    have hc1 : complexGaussExp (interpCov C 1 A) (interpCov_symm C 1 hA) (fun x => ∏ u ∈ U, hN N u (x u)) =
        complexGaussExp A hA (fun x => ∏ u ∈ U, hN N u (x u)) := by
      have h1 : ∀ (M₁ M₂ : Matrix (Fin k) (Fin k) ℂ) (h₁ : M₁ᵀ = M₁) (h₂ : M₂ᵀ = M₂),
          M₁ = M₂ → complexGaussExp M₁ h₁ (fun x => ∏ u ∈ U, hN N u (x u)) =
            complexGaussExp M₂ h₂ (fun x => ∏ u ∈ U, hN N u (x u)) := by
        rintro M _ h₁ h₂ rfl; rfl
      exact h1 _ _ _ _ h1_eq
    have hc0 : complexGaussExp (interpCov C 0 A) (interpCov_symm C 0 hA) (fun x => ∏ u ∈ U, hN N u (x u)) =
        complexGaussExp (blockPinch C A) (blockPinch_symm C hA) (fun x => ∏ u ∈ U, hN N u (x u)) := by
      have h1 : ∀ (M₁ M₂ : Matrix (Fin k) (Fin k) ℂ) (h₁ : M₁ᵀ = M₁) (h₂ : M₂ᵀ = M₂),
          M₁ = M₂ → complexGaussExp M₁ h₁ (fun x => ∏ u ∈ U, hN N u (x u)) =
            complexGaussExp M₂ h₂ (fun x => ∏ u ∈ U, hN N u (x u)) := by
        rintro M _ h₁ h₂ rfl; rfl
      exact h1 _ _ _ _ h0_eq
    rw [← hc1, ← hc0, ← hFTC]
  -- Step 2: Uniform sub-Gaussian bounds on hN N a and hN' N a, and pointwise convergence as N → ∞!
  have hhN_bd : ∀ (N : ℕ) (a : Fin k) (w : ℂ),
      ‖hN N a w‖ ≤ (4 * K a) * Real.exp (2 * c_f * ‖w‖ ^ 2) := fun N a w =>
    (norm_sum_le _ _).trans ((entire_subgaussian_taylor_bound (h a) (hh_diff a) (hK a) hcf (hh_bd a)).2 N w)
  have hhN_lim : ∀ (a : Fin k) (w : ℂ), Filter.Tendsto (fun N : ℕ => hN N a w) Filter.atTop (nhds (h a w)) :=
    fun a w => ((entire_subgaussian_taylor_bound (h a) (hh_diff a) (hK a) hcf (hh_bd a)).1 w).tendsto_sum_nat
  have hderiv_diff : ∀ a : Fin k, Differentiable ℂ (deriv (h a)) := fun a =>
    differentiableOn_univ.mp ((hh_diff a).differentiableOn.deriv isOpen_univ)
  have hderiv_bd : ∀ (a : Fin k) (w : ℂ),
      ‖deriv (h a) w‖ ≤ (K a * Real.exp (2 * c_f)) * Real.exp (2 * c_f * ‖w‖ ^ 2) := fun a w =>
    entire_subgaussian_deriv_bound (h a) (hh_diff a) (hK a) hcf.le (hh_bd a) w
  have hhN'_eq : ∀ (N : ℕ) (a : Fin k) (w : ℂ),
      hN' N a w = ∑ m ∈ Finset.range (N - 1), (iteratedDeriv m (deriv (h a)) 0 / (m.factorial : ℂ)) * w ^ m := by
    intro N a w
    cases N with
    | zero => simp [hN']
    | succ N =>
      simp only [Nat.add_sub_cancel]
      dsimp [hN']
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Nat.add_sub_cancel, c_tay, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
      have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm_ne, hmf_ne]
  have hhN'_bd : ∀ (N : ℕ) (a : Fin k) (w : ℂ),
      ‖hN' N a w‖ ≤ (4 * (K a * Real.exp (2 * c_f))) * Real.exp (4 * c_f * ‖w‖ ^ 2) := by
    intro N a w
    rw [hhN'_eq]
    have h2 := (entire_subgaussian_taylor_bound (deriv (h a)) (hderiv_diff a)
      (mul_nonneg (hK a) (Real.exp_pos _).le) (by linarith) (hderiv_bd a)).2 (N - 1) w
    calc ‖∑ m ∈ Finset.range (N - 1), (iteratedDeriv m (deriv (h a)) 0 / (m.factorial : ℂ)) * w ^ m‖
        ≤ ∑ m ∈ Finset.range (N - 1), ‖(iteratedDeriv m (deriv (h a)) 0 / (m.factorial : ℂ)) * w ^ m‖ :=
          norm_sum_le _ _
      _ ≤ 4 * (K a * Real.exp (2 * c_f)) * Real.exp (2 * (2 * c_f) * ‖w‖ ^ 2) := h2
      _ = 4 * (K a * Real.exp (2 * c_f)) * Real.exp (4 * c_f * ‖w‖ ^ 2) := by ring_nf
  have hhN'_lim : ∀ (a : Fin k) (w : ℂ),
      Filter.Tendsto (fun N : ℕ => hN' N a w) Filter.atTop (nhds (deriv (h a) w)) := by
    intro a w
    have h1 := ((entire_subgaussian_taylor_bound (deriv (h a)) (hderiv_diff a)
      (mul_nonneg (hK a) (Real.exp_pos _).le) (by linarith) (hderiv_bd a)).1 w).tendsto_sum_nat
    have hsub : Filter.Tendsto (fun N : ℕ => N - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun N hN => by omega⟩
    have h2 := h1.comp hsub
    exact h2.congr fun N => (hhN'_eq N a w).symm
  -- Helper: pointwise convergence of complexGaussExp Sig for any Sig with cMatOpNorm Sig ≤ d!
  have hlim_prod : ∀ (Sig : Matrix (Fin k) (Fin k) ℂ) (hSig : Sigᵀ = Sig) (hSig_op : cMatOpNorm Sig ≤ d)
      (fN : ℕ → Fin k → ℂ → ℂ) (f : Fin k → ℂ → ℂ) (M : Fin k → ℝ),
      (∀ u, 0 ≤ M u) →
      (∀ N u, Continuous (fN N u)) →
      (∀ N u w, ‖fN N u w‖ ≤ M u * Real.exp (4 * c_f * ‖w‖ ^ 2)) →
      (∀ u w, Filter.Tendsto (fun N => fN N u w) Filter.atTop (nhds (f u w))) →
      Filter.Tendsto
        (fun N => complexGaussExp Sig hSig (fun x => ∏ u ∈ U, fN N u (x u)))
        Filter.atTop (nhds (complexGaussExp Sig hSig (fun x => ∏ u ∈ U, f u (x u)))) := by
    intro Sig hSig hSig_op fN f M hM hfN_cont hfN_bd hfN_lim
    let S := (exists_takagi_factor Sig hSig).choose
    have ⟨_, hS_op⟩ := takagiFactor_spec Sig hSig
    unfold complexGaussExp gaussExp
    refine Filter.Tendsto.const_mul _ ?_
    let g_dom : (Fin k → ℝ) → ℝ := fun Z =>
      (∏ u ∈ U, M u) * Real.exp (-(1 / 3 : ℝ) * ∑ j : Fin k, (Z j) ^ 2)
    have hg_int : Integrable g_dom volume := by
      have h1 := (integrable_exp_neg_quad_add_lin (k := k) (c := 1 / 3) (L := 0) (by norm_num)).const_mul (∏ u ∈ U, M u)
      refine h1.congr (Filter.Eventually.of_forall fun Z => by simp [g_dom])
    refine MeasureTheory.tendsto_integral_of_dominated_convergence g_dom (fun N => ?_) hg_int
      (fun N => Filter.Eventually.of_forall fun Z => ?_) (Filter.Eventually.of_forall fun Z => ?_)
    · have hcont : Continuous (fun Z : Fin k → ℝ =>
          (∏ u ∈ U, fN N u (S.mulVec (fun j => (Z j : ℂ)) u)) *
            (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) := by
        have hScont : ∀ u : Fin k, Continuous (fun Z : Fin k → ℝ => S.mulVec (fun j => (Z j : ℂ)) u) :=
          fun u => by simp only [Matrix.mulVec, dotProduct]; fun_prop
        have hfcont : ∀ u : Fin k, Continuous (fun Z : Fin k → ℝ => fN N u (S.mulVec (fun j => (Z j : ℂ)) u)) :=
          fun u => (hfN_cont N u).comp (hScont u)
        fun_prop
      exact hcont.aestronglyMeasurable
    · rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hprod_le : ∏ u ∈ U, ‖fN N u (S.mulVec (fun j => (Z j : ℂ)) u)‖ ≤
          (∏ u ∈ U, M u) * Real.exp (4 * c_f * (d * ∑ j : Fin k, (Z j) ^ 2)) := by
        calc ∏ u ∈ U, ‖fN N u (S.mulVec (fun j => (Z j : ℂ)) u)‖
            ≤ ∏ u ∈ U, (M u * Real.exp (4 * c_f * ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ^ 2)) := by
              gcongr with u _; exact hfN_bd N u _
          _ = (∏ u ∈ U, M u) * Real.exp (4 * c_f * ∑ u ∈ U, ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ^ 2) := by
              rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
          _ ≤ (∏ u ∈ U, M u) * Real.exp (4 * c_f * (d * ∑ j : Fin k, (Z j) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
                (Finset.prod_nonneg fun u _ => hM u)
              have hsub : ∑ u ∈ U, ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ^ 2 ≤
                  cVecNormSq (S.mulVec (fun j => (Z j : ℂ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => sq_nonneg _
              have hS1 := cVecNormSq_mulVec_le S (fun j => (Z j : ℂ))
              have hZ : cVecNormSq (fun j : Fin k => (Z j : ℂ)) = ∑ j : Fin k, (Z j) ^ 2 := by simp [cVecNormSq]
              rw [hZ, hS_op] at hS1
              exact hsub.trans (hS1.trans (mul_le_mul_of_nonneg_right hSig_op (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      calc _ ≤ ((∏ u ∈ U, M u) * Real.exp (4 * c_f * (d * ∑ j : Fin k, (Z j) ^ 2))) *
            Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) := mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
        _ = (∏ u ∈ U, M u) * Real.exp ((4 * c_f * d - 1 / 2) * ∑ j : Fin k, (Z j) ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ g_dom Z := by
            dsimp [g_dom]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun u _ => hM u)
            nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (Z j)]
    · have hprod_lim : ∀ (s : Finset (Fin k)),
          Filter.Tendsto (fun N : ℕ => ∏ u ∈ s, fN N u (S.mulVec (fun j => (Z j : ℂ)) u))
            Filter.atTop (nhds (∏ u ∈ s, f u (S.mulVec (fun j => (Z j : ℂ)) u))) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert u t hu ih =>
          simp only [Finset.prod_insert hu]
          exact (hfN_lim u _).mul ih
      exact (hprod_lim U).mul_const _
  -- Step 3: Take N → ∞ in hIBP_N!
  have hLHS_lim : Filter.Tendsto (fun N : ℕ =>
      complexGaussExp A hA (fun x => ∏ u ∈ U, hN N u (x u)) -
        complexGaussExp (blockPinch C A) (blockPinch_symm C hA) (fun x => ∏ u ∈ U, hN N u (x u)))
      Filter.atTop (nhds (complexGaussExp A hA (fun x => ∏ u ∈ U, h u (x u)) -
        complexGaussExp (blockPinch C A) (blockPinch_symm C hA) (fun x => ∏ u ∈ U, h u (x u)))) := by
    have hcontN : ∀ N u, Continuous (hN N u) := fun N u => by dsimp [hN]; fun_prop
    have hbd4 : ∀ N u w, ‖hN N u w‖ ≤ (4 * K u) * Real.exp (4 * c_f * ‖w‖ ^ 2) := fun N u w =>
      (hhN_bd N u w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])) (by linarith [hK u]))
    exact (hlim_prod A hA hA_op hN h (fun u => 4 * K u) (fun u => by linarith [hK u]) hcontN hbd4 hhN_lim).sub
      (hlim_prod (blockPinch C A) (blockPinch_symm C hA) ((cMatOpNorm_blockPinch_le C A).trans hA_op)
        hN h (fun u => 4 * K u) (fun u => by linarith [hK u]) hcontN hbd4 hhN_lim)
  -- For the RHS integral, use intervalIntegral.tendsto_integral_filter_of_dominated_convergence with constant bound!
  let F_N : ℕ → ℝ → ℂ := fun N s =>
    ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
      complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
        (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))
  let F_lim : ℝ → ℂ := fun s =>
    ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, A a b *
      complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
        (fun x => deriv (h a) (x a) * deriv (h b) (x b) * ∏ u ∈ (U.erase a).erase b, h u (x u))
  have hFN_cont : ∀ N : ℕ, Continuous (F_N N) := fun N => by
    have hcm : ∀ β : Fin k → ℕ, Continuous (fun s : ℝ =>
        complexGaussExp (interpCov C s A) (interpCov_symm C s hA) (fun x => ∏ u : Fin k, (x u) ^ (β u))) :=
      fun β => continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_complexGaussExp_interpCov_monomial A hA C β s).continuousAt
    have hterm_cont : ∀ a ∈ U ∩ C, ∀ b ∈ U \ C, Continuous (fun s : ℝ =>
        complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
          (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))) := by
      intro a ha b hb
      have haU : a ∈ U := (Finset.mem_inter.mp ha).1
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ (Finset.mem_inter.mp ha).2)
      let idxSet : Finset (Fin k → ℕ) := Fintype.piFinset fun u => if u ∈ U then Finset.range N else {0}
      let coef : (Fin k → ℕ) → ℂ := fun α => ∏ u ∈ U, c_tay u (α u)
      have hexp_s : ∀ s : ℝ,
          complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
            (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
          ∑ α ∈ idxSet, coef α * ((α a : ℂ) * (α b : ℂ) *
            complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
              (fun x => ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)))) := by
        intro s
        have h1 : ∀ x : Fin k → ℂ,
            hN' N a (x a) * hN' N b (x b) * (∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
            ∑ α ∈ idxSet, coef α * ((α a : ℂ) * (α b : ℂ) *
              ∏ u : Fin k, (x u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0))) := by
          intro x
          have h1' : hN' N a (x a) * hN' N b (x b) * (∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
              ∏ u : Fin k, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
                (if u ∈ U then c_tay u m else 1) * (if u = a then (m : ℂ) else 1) *
                (if u = b then (m : ℂ) else 1) *
                (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
            have hsplit : (∏ u : Fin k, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
                (if u ∈ U then c_tay u m else 1) * (if u = a then (m : ℂ) else 1) *
                (if u = b then (m : ℂ) else 1) *
                (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0))) =
              ∏ u ∈ U, ∑ m ∈ Finset.range N, c_tay u m * (if u = a then (m : ℂ) else 1) *
                (if u = b then (m : ℂ) else 1) *
                (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
              rw [← Finset.prod_mul_prod_compl U]
              have hcompl : ∏ u ∈ Uᶜ, ∑ m ∈ (if u ∈ U then Finset.range N else {0}),
                  (if u ∈ U then c_tay u m else 1) * (if u = a then (m : ℂ) else 1) *
                  (if u = b then (m : ℂ) else 1) *
                  (x u) ^ (m - (if u = a then 1 else 0) - (if u = b then 1 else 0)) = 1 :=
                Finset.prod_eq_one fun u hu => by
                  have huU : u ∉ U := Finset.mem_compl.mp hu
                  simp [huU, show u ≠ a from fun h => huU (h ▸ haU), show u ≠ b from fun h => huU (h ▸ hbU)]
              rw [hcompl, mul_one]; refine Finset.prod_congr rfl fun u hu => by simp [hu]
            rw [hsplit, ← Finset.mul_prod_erase U _ haU,
              ← Finset.mul_prod_erase (U.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, hbU⟩), ← mul_assoc]
            congr 1
            · congr 1
              · dsimp [hN']; refine Finset.sum_congr rfl fun m _ => by simp only [↓reduceIte, hab, mul_one, tsub_zero]; ring
              · dsimp [hN']; refine Finset.sum_congr rfl fun m _ => by simp only [↓reduceIte, hab.symm, mul_one, tsub_zero]; ring
            · refine Finset.prod_congr rfl fun u hu => ?_
              have hub : u ≠ b := (Finset.mem_erase.mp hu).1
              have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
              dsimp [hN]; refine Finset.sum_congr rfl fun m _ => by simp [hua, hub]
          rw [h1', Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          have hcoef : (∏ u : Fin k, if u ∈ U then c_tay u (α u) else 1) = coef α := by
            dsimp [coef]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
            refine Finset.prod_congr ?_ fun _ _ => rfl; ext u; simp
          rw [hcoef, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring
        unfold complexGaussExp gaussExp
        simp_rw [h1, Finset.sum_mul, mul_assoc]
        have hmi : ∀ α ∈ idxSet, Integrable (fun Z : Fin k → ℝ =>
            (∏ u : Fin k, ((exists_takagi_factor (interpCov C s A) (interpCov_symm C s hA)).choose.mulVec
              (fun j => (Z j : ℂ)) u) ^ (α u - (if u = a then 1 else 0) - (if u = b then 1 else 0))) *
              (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) volume := fun α _ => by
          let S := (exists_takagi_factor (interpCov C s A) (interpCov_symm C s hA)).choose
          set β : Fin k → ℕ := fun u => α u - (if u = a then 1 else 0) - (if u = b then 1 else 0)
          set m_tot := ∑ u : Fin k, β u
          let M_s : ℝ := cMatOpNorm S + 1
          have hMs : 0 < M_s := by dsimp [M_s]; linarith [cMatOpNorm_nonneg S]
          have hcont : Continuous (fun Z : Fin k → ℝ =>
              (∏ u : Fin k, (S.mulVec (fun j => (Z j : ℂ)) u) ^ (β u)) *
                (Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) : ℂ)) := by
            simp only [Matrix.mulVec, dotProduct]; fun_prop
          refine Integrable.mono' ((integrable_exp_neg_quad_add_lin (c := 1 / 2) (L := M_s)
              (by norm_num)).const_mul (m_tot.factorial : ℝ)) hcont.aestronglyMeasurable
              (Filter.Eventually.of_forall fun Z => ?_)
          rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hcoord : ∀ u : Fin k, ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ≤ M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2) := fun u => by
            have h1 : ‖S.mulVec (fun j => (Z j : ℂ)) u‖ ≤ cVecNorm (S.mulVec (fun j => (Z j : ℂ))) := by
              unfold cVecNorm cVecNormSq; rw [← Real.sqrt_sq (norm_nonneg _)]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun v => ‖S.mulVec (fun j => (Z j : ℂ)) v‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
            have h2 := h1.trans (cVecNorm_mulVec_le S (fun j => (Z j : ℂ)))
            have hZ : cVecNorm (fun j : Fin k => (Z j : ℂ)) = Real.sqrt (∑ j : Fin k, (Z j) ^ 2) := by
              simp [cVecNorm, cVecNormSq]
            rw [hZ] at h2; dsimp [M_s]; nlinarith [Real.sqrt_nonneg (∑ j : Fin k, (Z j) ^ 2)]
          have hprod : ∏ u : Fin k, ‖(S.mulVec (fun j => (Z j : ℂ)) u) ^ (β u)‖ ≤
              (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) ^ m_tot := by
            calc _ ≤ ∏ u : Fin k, (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2)) ^ (β u) := by
                  gcongr with u _; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hcoord u) _
              _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
          have hexp := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m_tot))).mp
            (Real.pow_div_factorial_le_exp (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2))
              (mul_nonneg hMs.le (Real.sqrt_nonneg _)) m_tot)
          rw [mul_comm (Real.exp _)] at hexp
          calc _ ≤ ((m_tot.factorial : ℝ) * Real.exp (M_s * Real.sqrt (∑ j : Fin k, (Z j) ^ 2))) *
                Real.exp (-(∑ j : Fin k, (Z j) ^ 2) / 2) := mul_le_mul_of_nonneg_right (hprod.trans hexp) (Real.exp_pos _).le
            _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [MeasureTheory.integral_finsetSum _ fun α hα => (((hmi α hα).const_mul _).const_mul _).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
      rw [show (fun s : ℝ => complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
        (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u))) = _ from funext hexp_s]
      fun_prop
    dsimp only [F_N]
    have hsum_cont : ∀ (s₁ : Finset (Fin k)) (g : Fin k → ℝ → ℂ),
        (∀ a ∈ s₁, Continuous (g a)) → Continuous (fun s => ∑ a ∈ s₁, g a s) := fun s₁ g hg => by
      induction s₁ using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert x t hx ih =>
        simp only [Finset.sum_insert hx]
        exact (hg x (Finset.mem_insert_self _ _)).add (ih fun a ha => hg a (Finset.mem_insert_of_mem ha))
    exact hsum_cont _ _ fun a ha => hsum_cont _ _ fun b hb => continuous_const.mul (hterm_cont a ha b hb)
  -- Uniform constant bound on ‖F_N N s‖ for s ∈ [0, 1] using complexGaussExp_sub_norm_le!
  let M_uni : Fin k → ℝ := fun u => 4 * K u * Real.exp (2 * c_f)
  have hM_uni_nn : ∀ u, 0 ≤ M_uni u := fun u => by dsimp [M_uni]; have := hK u; positivity
  let I_dom : ℝ := (2 * Real.pi : ℝ)⁻¹ *
    ∫ p : ℝ × ℝ, Real.exp (4 * c_f * (3 * d / 2) * (p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
  let B_uni : ℝ := ∑ a ∈ U ∩ C, ∑ b ∈ U \ C, ‖A a b‖ * ((3 : ℝ) ^ U.card * ∏ u ∈ U, (M_uni u * I_dom))
  have hFN_bd : ∀ N : ℕ, ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖F_N N s‖ ≤ B_uni := by
    intro N s hs
    have hs0 : 0 ≤ s := by
      have h1 : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      exact h1.1.le
    have hs1 : s ≤ 1 := by
      have h1 : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      exact h1.2
    have hSig_op : cMatOpNorm (interpCov C s A) ≤ d := (cMatOpNorm_interpCov_le C hs0 hs1 A).trans hA_op
    dsimp [F_N, B_uni]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_))
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have haU : a ∈ U := (Finset.mem_inter.mp ha).1
    have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
    have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ (Finset.mem_inter.mp ha).2)
    let g_ab : Fin k → ℂ → ℂ := fun u w => if u = a ∨ u = b then hN' N u w else hN N u w
    have hg_prod : (fun x : Fin k → ℂ => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
        fun x => ∏ u ∈ U, g_ab u (x u) := funext fun x => by
      rw [← Finset.mul_prod_erase U _ haU,
        ← Finset.mul_prod_erase (U.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, hbU⟩), ← mul_assoc]
      congr 1
      · simp [g_ab]
      · refine Finset.prod_congr rfl fun u hu => ?_
        have hub : u ≠ b := (Finset.mem_erase.mp hu).1
        have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        simp [g_ab, hua, hub]
    rw [hg_prod]
    have hg_anal : ∀ u : Fin k, AnalyticOnNhd ℂ (g_ab u) Set.univ := fun u => by
      have hd : Differentiable ℂ (g_ab u) := by
        dsimp [g_ab]; split_ifs
        · dsimp [hN']; fun_prop
        · dsimp [hN]; fun_prop
      exact hd.differentiableOn.analyticOnNhd isOpen_univ
    have hg_bd : ∀ u w, ‖g_ab u w‖ ≤ M_uni u * Real.exp (4 * c_f * ‖w‖ ^ 2) := fun u w => by
      dsimp [g_ab, M_uni]; split_ifs
      · simpa [mul_assoc] using hhN'_bd N u w
      · calc ‖hN N u w‖ ≤ 4 * K u * Real.exp (2 * c_f * ‖w‖ ^ 2) := hhN_bd N u w
          _ ≤ (4 * K u * Real.exp (2 * c_f)) * Real.exp (4 * c_f * ‖w‖ ^ 2) := by
              have h1 : 1 ≤ Real.exp (2 * c_f) := Real.one_le_exp (by positivity)
              have h2 : Real.exp (2 * c_f * ‖w‖ ^ 2) ≤ Real.exp (4 * c_f * ‖w‖ ^ 2) :=
                Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])
              have h3 : 4 * K u ≤ 4 * K u * Real.exp (2 * c_f) :=
                le_mul_of_one_le_right (by linarith [hK u]) h1
              exact mul_le_mul h3 h2 (Real.exp_pos _).le (by have := hK u; positivity)
    have hsub := complexGaussExp_sub_norm_le (interpCov C s A) (interpCov_symm C s hA) U
      hd_pos (by positivity) (by linarith) hSig_op g_ab hg_anal M_uni hM_uni_nn hg_bd
    refine hsub.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Bound each 2D Gaussian integral by M_uni u * I_dom!
    have hI_int : Integrable (fun p : ℝ × ℝ =>
        Real.exp (4 * c_f * (3 * d / 2) * (p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) volume := by
      have hrew : (fun p : ℝ × ℝ =>
          Real.exp (4 * c_f * (3 * d / 2) * (p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
        fun p => Real.exp (-(1 / 2 - 6 * c_f * d) * p.1 ^ 2) * Real.exp (-(1 / 2 - 6 * c_f * d) * p.2 ^ 2) :=
        funext fun p => by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hrew]
      exact (integrable_exp_neg_mul_sq (by linarith)).mul_prod (integrable_exp_neg_mul_sq (by linarith))
    have hprod_gen : ∀ (s₁ : Finset (Fin k)) (f₁ g₁ : Fin k → ℝ),
        (∀ u ∈ s₁, 0 ≤ f₁ u) → (∀ u ∈ s₁, f₁ u ≤ g₁ u) → ∏ u ∈ s₁, f₁ u ≤ ∏ u ∈ s₁, g₁ u := fun s₁ f₁ g₁ h0 hle => by
      induction s₁ using Finset.induction_on with
      | empty => simp
      | insert u t hu ih =>
        rw [Finset.prod_insert hu, Finset.prod_insert hu]
        exact mul_le_mul (hle u (Finset.mem_insert_self _ _))
          (ih (fun v hv => h0 v (Finset.mem_insert_of_mem hv)) (fun v hv => hle v (Finset.mem_insert_of_mem hv)))
          (Finset.prod_nonneg fun v hv => h0 v (Finset.mem_insert_of_mem hv))
          (le_trans (h0 u (Finset.mem_insert_self _ _)) (hle u (Finset.mem_insert_self _ _)))
    refine hprod_gen U _ _ (fun u _ => mul_nonneg (by positivity)
      (MeasureTheory.integral_nonneg fun p => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) (fun u _ => ?_)
    have hsc_nn : 0 ≤ Real.sqrt (3 * d / 2) := Real.sqrt_nonneg _
    have hsc_sq : Real.sqrt (3 * d / 2) ^ 2 = 3 * d / 2 := Real.sq_sqrt (by positivity)
    have hpt_u : ∀ p : ℝ × ℝ,
        ‖g_ab u (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) ≤
        M_uni u * (Real.exp (4 * c_f * (3 * d / 2) * (p.1 ^ 2 + p.2 ^ 2)) *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := fun p => by
      have h1 := hg_bd u (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))
      have hnorm_sq : ‖((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2 =
          (3 * d / 2) * (p.1 ^ 2 + p.2 ^ 2) := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hsc_nn, hsc_sq,
          Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [hnorm_sq] at h1
      calc _ ≤ (M_uni u * Real.exp (4 * c_f * ((3 * d / 2) * (p.1 ^ 2 + p.2 ^ 2)))) *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := by ring
    have hint_u : Integrable (fun p : ℝ × ℝ =>
        ‖g_ab u (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) volume := by
      have hcont : Continuous (fun p : ℝ × ℝ =>
          ‖g_ab u (((Real.sqrt (3 * d / 2) : ℝ) : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
        have hgc : Continuous (g_ab u) := continuousOn_univ.mp (hg_anal u).continuousOn
        fun_prop
      exact (hI_int.const_mul (M_uni u)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]; exact hpt_u p)
    have hmono := MeasureTheory.integral_mono hint_u (hI_int.const_mul (M_uni u)) hpt_u
    rw [MeasureTheory.integral_const_mul] at hmono
    calc (2 * Real.pi : ℝ)⁻¹ * ∫ p, _ ≤ (2 * Real.pi : ℝ)⁻¹ * (M_uni u * ∫ p, _) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = M_uni u * I_dom := by dsimp [I_dom]; ring
  have hFN_lim : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      Filter.Tendsto (fun N : ℕ => F_N N s) Filter.atTop (nhds (F_lim s)) := by
    intro s hs
    have hs0 : 0 ≤ s := (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs : s ∈ Set.Ioc (0 : ℝ) 1).1.le
    have hs1 : s ≤ 1 := (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs : s ∈ Set.Ioc (0 : ℝ) 1).2
    have hSig_op : cMatOpNorm (interpCov C s A) ≤ d := (cMatOpNorm_interpCov_le C hs0 hs1 A).trans hA_op
    have hterm_lim : ∀ a ∈ U ∩ C, ∀ b ∈ U \ C, Filter.Tendsto (fun N : ℕ =>
        A a b * complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
          (fun x => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u)))
        Filter.atTop (nhds (A a b * complexGaussExp (interpCov C s A) (interpCov_symm C s hA)
          (fun x => deriv (h a) (x a) * deriv (h b) (x b) * ∏ u ∈ (U.erase a).erase b, h u (x u)))) := by
      intro a ha b hb
      refine Filter.Tendsto.const_mul _ ?_
      have haU : a ∈ U := (Finset.mem_inter.mp ha).1
      have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
      have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ (Finset.mem_inter.mp ha).2)
      let fN_ab : ℕ → Fin k → ℂ → ℂ := fun N u w => if u = a ∨ u = b then hN' N u w else hN N u w
      let f_ab : Fin k → ℂ → ℂ := fun u w => if u = a ∨ u = b then deriv (h u) w else h u w
      have hrewN : ∀ N : ℕ,
          (fun x : Fin k → ℂ => hN' N a (x a) * hN' N b (x b) * ∏ u ∈ (U.erase a).erase b, hN N u (x u)) =
          fun x => ∏ u ∈ U, fN_ab N u (x u) := fun N => funext fun x => by
        rw [← Finset.mul_prod_erase U _ haU,
          ← Finset.mul_prod_erase (U.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, hbU⟩), ← mul_assoc]
        congr 1
        · simp [fN_ab]
        · refine Finset.prod_congr rfl fun u hu => by
            simp [fN_ab, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1]
      have hrewF : (fun x : Fin k → ℂ => deriv (h a) (x a) * deriv (h b) (x b) * ∏ u ∈ (U.erase a).erase b, h u (x u)) =
          fun x => ∏ u ∈ U, f_ab u (x u) := funext fun x => by
        rw [← Finset.mul_prod_erase U _ haU,
          ← Finset.mul_prod_erase (U.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, hbU⟩), ← mul_assoc]
        congr 1
        · simp [f_ab]
        · refine Finset.prod_congr rfl fun u hu => by
            simp [f_ab, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1]
      simp_rw [hrewN, hrewF]
      refine hlim_prod (interpCov C s A) (interpCov_symm C s hA) hSig_op fN_ab f_ab M_uni hM_uni_nn
        (fun N u => by dsimp [fN_ab]; split_ifs <;> [dsimp [hN']; dsimp [hN]] <;> fun_prop)
        (fun N u w => by
          dsimp [fN_ab, M_uni]; split_ifs
          · simpa [mul_assoc] using hhN'_bd N u w
          · calc ‖hN N u w‖ ≤ 4 * K u * Real.exp (2 * c_f * ‖w‖ ^ 2) := hhN_bd N u w
              _ ≤ (4 * K u * Real.exp (2 * c_f)) * Real.exp (4 * c_f * ‖w‖ ^ 2) := by
                  have h1 : 1 ≤ Real.exp (2 * c_f) := Real.one_le_exp (by positivity)
                  have h2 : Real.exp (2 * c_f * ‖w‖ ^ 2) ≤ Real.exp (4 * c_f * ‖w‖ ^ 2) :=
                    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])
                  have h3 : 4 * K u ≤ 4 * K u * Real.exp (2 * c_f) :=
                    le_mul_of_one_le_right (by linarith [hK u]) h1
                  exact mul_le_mul h3 h2 (Real.exp_pos _).le (by have := hK u; positivity))
        (fun u w => by dsimp [fN_ab, f_ab]; split_ifs <;> [exact hhN'_lim u w; exact hhN_lim u w])
    dsimp only [F_N, F_lim]
    have hsum_lim : ∀ (s₁ : Finset (Fin k)) (fN' : ℕ → Fin k → ℂ) (f' : Fin k → ℂ),
        (∀ a ∈ s₁, Filter.Tendsto (fun N => fN' N a) Filter.atTop (nhds (f' a))) →
        Filter.Tendsto (fun N => ∑ a ∈ s₁, fN' N a) Filter.atTop (nhds (∑ a ∈ s₁, f' a)) := fun s₁ fN' f' hlim => by
      induction s₁ using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
        simp only [Finset.sum_insert hx]
        exact (hlim x (Finset.mem_insert_self _ _)).add (ih fun a ha => hlim a (Finset.mem_insert_of_mem ha))
    exact hsum_lim _ _ _ fun a ha => hsum_lim _ _ _ fun b hb => hterm_lim a ha b hb
  have hRHS_lim : Filter.Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..1, F_N N s)
      Filter.atTop (nhds (∫ s in (0 : ℝ)..1, F_lim s)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B_uni)
      (Filter.Eventually.of_forall fun N => (hFN_cont N).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun s hs => hFN_bd N s hs)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun s hs => hFN_lim s hs)
  have hRHS_lim' : Filter.Tendsto (fun N : ℕ =>
      complexGaussExp A hA (fun x => ∏ u ∈ U, hN N u (x u)) -
        complexGaussExp (blockPinch C A) (blockPinch_symm C hA) (fun x => ∏ u ∈ U, hN N u (x u)))
      Filter.atTop (nhds (∫ s in (0 : ℝ)..1, F_lim s)) :=
    hRHS_lim.congr fun N => (hIBP_N N).symm
  exact tendsto_nhds_unique hLHS_lim hRHS_lim'

end StsE2E
