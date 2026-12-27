module

public import StsE2E.ReserveChoice

/-!
# Conditional asymptotic reductions

The three section estimates in this file remain proof obligations. They are
internal to the paper and are separate from the dense decomposition theorem.
The conclusions here are reductions, not unconditional enumeration theorems.
-/

@[expose] public section
namespace StsE2E
open Real Filter
noncomputable section

def BudgetParams.bounded (p : BudgetParams) (B : ℚ) : Prop :=
    (p.reserveExp ≤ B ∧ p.denseExp ≤ B ∧ p.sparseHExp ≤ B ∧ p.sparsePExp ≤ B ∧
     p.endPinExp ≤ B ∧ p.midPin1Exp ≤ B ∧ p.midPin2Exp ≤ B ∧ p.midPin3Exp ≤ B ∧
     p.twoGroupExp ≤ B ∧ p.midMatch1Exp ≤ B ∧ p.midMatch2Exp ≤ B ∧
     p.peelLowerExp ≤ B ∧ p.factorChargeExp ≤ B)

def BudgetParams.allowed (p : BudgetParams) : Prop :=
    ((1 / 3 : ℚ) < p.α ∧ p.α ≤ 12 / 25 ∧ 0 < p.σ ∧ p.σ < p.α ∧
     0 < p.δ ∧ p.δ < 2 * p.α / 3 ∧ 0 < p.ξ ∧ p.ξ < p.α / 2 ∧
     0 < p.β ∧ p.β < 1 / 2 ∧ p.α + p.β < 1 ∧
     p.α + p.ξ < 1 ∧ 3 * p.α / 2 + p.ξ < 1)

def BudgetParams.cycleSlack (p : BudgetParams) (g : ℚ) : Prop :=
    (p.twoGroupExp ≤ 2 * p.α - g ∧ p.midMatch1Exp ≤ 2 * p.α - g ∧
     p.midMatch2Exp ≤ 2 * p.α - g ∧ p.peelLowerExp ≤ 2 * p.α - g ∧
     p.factorChargeExp ≤ 2 * p.α - g)

/-- Open mathematical inputs from Sections 5, 6 and 8, expressed using the
native telescopes. The same polylogarithm can dominate all three errors. -/
def SectionEstimates (p : BudgetParams) : Prop :=
  ∃ (k n₀ : ℕ) (C : ℝ), 1 ≤ k ∧ 0 < C ∧
    ∀ n ≥ n₀, ∀ r : ReserveSplit, r.n = n →
    (r.H : ℝ) ≤ (n : ℝ) ^ (p.α : ℝ) → (n : ℝ) ^ (p.α : ℝ) < (r.H : ℝ) + 6 →
    let T := fun a : ℚ => (n : ℝ) ^ (a : ℝ)
    let W := C * (log n) ^ k
    |levelDeviation r| ≤ W * (T p.denseExp + T p.sparseHExp + T p.sparsePExp) ∧
    |pinDeviation r| ≤ W * (T p.endPinExp + T p.midPin1Exp + T p.midPin2Exp + T p.midPin3Exp) ∧
    |completionDeviation r| ≤ W * (T p.reserveExp + T p.twoGroupExp + T p.midMatch1Exp +
      T p.midMatch2Exp + T p.peelLowerExp + T p.factorChargeExp)

def EnumerationRate (t : ℝ) : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀, IsAdmissible n →
    0 < stsCard n ∧
    |log (stsCard n) - ((n : ℝ) * (n - 1 : ℝ) / 6 * (log n - 2) +
      (1 / 12 + log 2 / 2) * n)| ≤ C * (n : ℝ) ^ t

theorem enumeration_rate_of_estimates (hBKLO : DenseTriangleDecompProp)
    {p : BudgetParams} {B : ℚ} {t : ℝ} (allowed : p.allowed) (budget : p.bounded B)
    (hgap : (B : ℝ) < t) (inputs : SectionEstimates p) : EnumerationRate t := by
  obtain ⟨k,n₀,C,hk,hc,est⟩ := inputs
  obtain ⟨n₁,hpos⟩ := stsCard_eventually_pos hBKLO
  have ha : 1 / 3 < (p.α : ℝ) := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr allowed.1
    push_cast at hc
    exact hc
  have hb : (p.α : ℝ) < 1 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr allowed.2.1
    push_cast at hc
    linarith
  obtain ⟨n₂,hsplit⟩ := choose_reserve ha hb
  have hlog := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hgap)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨R,hR⟩ := eventually_atTop.mp hlog
  refine ⟨32 + 13 * C, max (max (max n₀ n₁) n₂) (Nat.ceil (max R (exp 1))), by positivity, ?_⟩
  intro n hn ha
  have hh : max R (exp 1) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hne : 1 ≤ (n : ℝ) := (one_le_exp_iff.mpr (by norm_num)).trans ((le_max_right _ _).trans hh)
  have hnl : 1 ≤ log n := (le_log_iff_exp_le (by linarith)).mpr ((le_max_right _ _).trans hh)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog' : (log n) ^ k ≤ (n : ℝ) ^ (t - B) := by
    have h := hR n ((le_max_left _ _).trans hh)
    rw [one_mul, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), rpow_natCast] at h
    exact h
  refine ⟨hpos n (by omega) ha, ?_⟩
  obtain ⟨r,hr,hlo,hhi,hh2,hn2,hu⟩ := hsplit n (by omega) ha
  obtain ⟨hlev,hpin,hcomp⟩ := est n (by omega) r hr hlo hhi
  let T := fun a : ℚ => (n : ℝ) ^ (a : ℝ)
  let W := C * (log n) ^ k
  have hsize : (r.H : ℝ) ^ 2 ≤ T p.reserveExp := by
    refine (pow_le_pow_left₀ (by positivity) hlo 2).trans (le_of_eq ?_)
    unfold T BudgetParams.reserveExp
    rw [← rpow_mul_natCast hn0.le]
    push_cast
    rw [mul_comm]
  have hw : 0 ≤ W := by unfold W; positivity
  have hmono {a : ℚ} (h : a ≤ B) : T a ≤ T B :=
    rpow_le_rpow_of_exponent_le hne (by exact_mod_cast h)
  rcases budget with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  have hA : |levelDeviation r| ≤ W * (3 * T B) :=
    hlev.trans (mul_le_mul_of_nonneg_left (by linarith only [hmono h2,hmono h3,hmono h4]) hw)
  have hP : |pinDeviation r| ≤ W * (4 * T B) :=
    hpin.trans (mul_le_mul_of_nonneg_left (by linarith only [hmono h5,hmono h6,hmono h7,hmono h8]) hw)
  have hC : |completionDeviation r| ≤ W * (6 * T B) :=
    hcomp.trans (mul_le_mul_of_nonneg_left (by
      linarith only [hmono h1,hmono h9,hmono h10,hmono h11,hmono h12,hmono h13]) hw)
  have hl : 1 + log n ≤ 2 * log n ^ k := by
    have hpow := pow_le_pow_right₀ hnl hk
    rw [pow_one] at hpow
    linarith
  have hD : 16 * (r.H : ℝ) ^ 2 * (1 + log n) ≤ 16 * T B * (2 * log n ^ k) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hsize.trans (hmono h1)) (by norm_num))
      hl (by positivity) (by unfold T; positivity)
  have hmain := enumeration_bound r hh2 hn2 hu
  rw [hr] at hmain
  refine hmain.trans ?_
  calc
    _ ≤ (32 + 13 * C) * (T B * log n ^ k) := by
      unfold W at hA hP hC
      linarith only [hA,hP,hC,hD]
    _ ≤ (32 + 13 * C) * (T B * (n : ℝ) ^ (t - B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog' (by unfold T; positivity)) (by positivity)
    _ = _ := by unfold T; rw [← rpow_add hn0, add_sub_cancel]

theorem exact_linear_of_section_estimates (hBKLO : DenseTriangleDecompProp)
    (inputs : ∀ p : BudgetParams, p.allowed → ∀ g : ℚ, 0 < g → p.cycleSlack g → SectionEstimates p)
    (ε : ℝ) (hε : 0 < ε) : EnumerationRate (6 / 7 + ε) := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (0 : ℝ) < min ε (1 / 100) by positivity)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have hq1 : q ≤ 1 / 100 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact (lt_min_iff.mp hq').2.le
  obtain ⟨hb,hc,ha⟩ := lp_optimum_6_7_witness q hq0 hq1
  refine enumeration_rate_of_estimates (p := lpFamilyParams q) (B := 6 / 7 + 2 * q / 3)
    hBKLO ha hb ?_ (inputs _ ha (23 * q / 30) (by positivity) hc)
  push_cast
  linarith [(lt_min_iff.mp hq').1]

theorem explicit_43_50_of_section_estimates (hBKLO : DenseTriangleDecompProp)
    (inputs : SectionEstimates concrete4350Params) : EnumerationRate (43 / 50) :=
  enumeration_rate_of_estimates (B := 859 / 1000) hBKLO concrete_43_50_budget_certified.2.2.2
    concrete_43_50_budget_certified.1
    (by norm_num) inputs

end
end StsE2E
