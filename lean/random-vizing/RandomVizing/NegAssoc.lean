module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Finite Analytic / Probabilistic Core for Lemmas 2.1 and 2.3

Formalizes the finite core behind the real-tilt transfer and sharp pair lemmas:
1. **3-Line Negative Association Theorem (`negAssoc_bernoulli_nonzero`):**
   Independent Bernoulli coins conditioned on not all failing are negatively associated:
   for any disjoint coordinate blocks `A, B` and any nondecreasing functions `f, g`
   depending only on `A` and `B` respectively,
   `E[f * g | x ≠ 0] ≤ E[f | x ≠ 0] * E[g | x ≠ 0]`.
2. **Lemma 1(a) Characteristic-Function Modulus Bound (`cf_modulus_sq_le_exp`):**
   `((1 - p) + p * cos φ)^2 + (p * sin φ)^2 ≤ exp(-2 * p * (1 - p) * (1 - cos φ))`.
3. **Lemma 2(a) & 2(b) Exact Algebraic Pair Inequalities:**
   - `lemma2_outside_bound`: `1 - 2z + z q^u ≤ (1 - z)^2 * exp((z^2 / (1 - z)^2) * (q^{-r} - 1))`
   - `lemma2_inside_identity`: `1 - p / (1 - z) = q * (1 - z * p / (q * (1 - z)))`
   - `lemma2_inside_factor`: `1 - q^r * (1 - p / (1 - z))^u ≤ (1 - z) * exp(u * z^2 * p / (q * (1 - z)^2))`
   - `lemma2b_outside_bound`: `1 - 2z + z q^u ≤ (1 - z) * (1 - z * (1 - q^u))`
-/

@[expose] public section

namespace RandomVizing

open Finset

/-! ### Part 1: 3-Line Negative Association for Conditioned Nonzero Bernoulli Coins -/

section NegAssoc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product Bernoulli weight of a Boolean configuration `x : ι → Bool`. -/
def bernWeight (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p i else 1 - p i

/-- The all-zero configuration `0 : ι → Bool`. -/
def allFalse : ι → Bool := fun _ => false

/-- Pointwise coordinate order on `ι → Bool`: `x ≤ y` iff `x i = true → y i = true`. -/
def BoolLe (x y : ι → Bool) : Prop :=
  ∀ i : ι, x i = true → y i = true

/-- `f` is nondecreasing with respect to coordinatewise Boolean order. -/
def IsMonotoneBool (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, BoolLe x y → f x ≤ f y

/-- `f` depends only on coordinates in `S : Finset ι`. -/
def DependsOnlyOn (S : Finset ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ S, x i = y i) → f x = f y

omit [DecidableEq ι] in
lemma bernWeight_nonneg {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (x : ι → Bool) : 0 ≤ bernWeight p x := by
  unfold bernWeight
  apply Finset.prod_nonneg
  intro i _
  cases x i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp1 i]
  · simp only [↓reduceIte]; exact hp0 i

omit [DecidableEq ι] in
lemma bernWeight_allFalse (p : ι → ℝ) :
    bernWeight p allFalse = ∏ i : ι, (1 - p i) := by
  simp [bernWeight, allFalse]

lemma sum_bernWeight_eq_one (p : ι → ℝ) :
    ∑ x : ι → Bool, bernWeight p x = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then p i else 1 - p i)]
  apply Finset.prod_eq_one
  intro i _
  simp

/-- Independence factorization for functions depending on disjoint coordinate sets `A, B`. -/
lemma sum_bernWeight_mul_disjoint (p : ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B)
    {f g : (ι → Bool) → ℝ} (hf : DependsOnlyOn A f) (hg : DependsOnlyOn B g) :
    (∑ x : ι → Bool, bernWeight p x * (f x * g x)) =
      (∑ x : ι → Bool, bernWeight p x * f x) * (∑ x : ι → Bool, bernWeight p x * g x) := by
  -- Evaluate by splitting each configuration along A vs Aᶜ
  let w : ι → Bool → ℝ := fun i b => if b then p i else 1 - p i
  let splitEquiv : (ι → Bool) ≃ ((i : {i // i ∈ A}) → Bool) × ((i : {i // i ∉ A}) → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun pq i => if h : i ∈ A then pq.1 ⟨i, h⟩ else pq.2 ⟨i, h⟩
      left_inv := fun x => by funext i; by_cases h : i ∈ A <;> simp [h]
      right_inv := fun ⟨p1, p2⟩ => by
        ext i
        · simp [i.2]
        · simp [i.2] }
  let fA : ((i : {i // i ∈ A}) → Bool) → ℝ :=
    fun xA => f (fun i => if h : i ∈ A then xA ⟨i, h⟩ else false)
  let gAc : ((i : {i // i ∉ A}) → Bool) → ℝ :=
    fun xAc => g (fun i => if h : i ∈ A then false else xAc ⟨i, h⟩)
  let wA : ((i : {i // i ∈ A}) → Bool) → ℝ := fun xA => ∏ i : {i // i ∈ A}, w i.1 (xA i)
  let wAc : ((i : {i // i ∉ A}) → Bool) → ℝ := fun xAc => ∏ i : {i // i ∉ A}, w i.1 (xAc i)
  have hw_split : ∀ x : ι → Bool,
      bernWeight p x = wA (splitEquiv x).1 * wAc (splitEquiv x).2 := by
    intro x
    unfold bernWeight wA wAc w splitEquiv
    have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι => i ∈ A)
      (fun i => if x i then p i else 1 - p i)).symm
    rw [hpart]
    congr 1
    · exact Finset.prod_subtype (Finset.univ.filter (fun i : ι => i ∈ A))
        (by intro i; simp) (fun i => if x i then p i else 1 - p i)
    · exact Finset.prod_subtype (Finset.univ.filter (fun i : ι => i ∉ A))
        (by intro i; simp) (fun i => if x i then p i else 1 - p i)
  have hf_eq : ∀ x : ι → Bool, f x = fA (splitEquiv x).1 := fun x => by
    apply hf
    intro i hi
    simp [splitEquiv, hi]
  have hg_eq : ∀ x : ι → Bool, g x = gAc (splitEquiv x).2 := fun x => by
    apply hg
    intro i hi
    have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
    simp [splitEquiv, hiA]
  have hsum_wA : ∑ xA, wA xA = 1 := by
    unfold wA w
    rw [← Fintype.prod_sum (fun (i : {i // i ∈ A}) (b : Bool) => if b then p i.1 else 1 - p i.1)]
    apply Finset.prod_eq_one; intro i _; simp
  have hsum_wAc : ∑ xAc, wAc xAc = 1 := by
    unfold wAc w
    rw [← Fintype.prod_sum (fun (i : {i // i ∉ A}) (b : Bool) => if b then p i.1 else 1 - p i.1)]
    apply Finset.prod_eq_one; intro i _; simp
  have hL : (∑ x : ι → Bool, bernWeight p x * (f x * g x)) =
      (∑ xA, wA xA * fA xA) * (∑ xAc, wAc xAc * gAc xAc) := by
    have hrew : (∑ x : ι → Bool, bernWeight p x * (f x * g x)) =
        ∑ x : ι → Bool, (wA (splitEquiv x).1 * fA (splitEquiv x).1) *
          (wAc (splitEquiv x).2 * gAc (splitEquiv x).2) := by
      apply Finset.sum_congr rfl; intro x _; rw [hw_split x, hf_eq x, hg_eq x]; ring
    rw [hrew, Equiv.sum_comp splitEquiv (fun pq => (wA pq.1 * fA pq.1) * (wAc pq.2 * gAc pq.2))]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro xA _; rw [Finset.mul_sum]
  have hR1 : (∑ x : ι → Bool, bernWeight p x * f x) = ∑ xA, wA xA * fA xA := by
    have hrew : (∑ x : ι → Bool, bernWeight p x * f x) =
        ∑ x : ι → Bool, (wA (splitEquiv x).1 * fA (splitEquiv x).1) * wAc (splitEquiv x).2 := by
      apply Finset.sum_congr rfl; intro x _; rw [hw_split x, hf_eq x]; ring
    rw [hrew, Equiv.sum_comp splitEquiv (fun pq => (wA pq.1 * fA pq.1) * wAc pq.2)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsum_wAc, mul_one]
  have hR2 : (∑ x : ι → Bool, bernWeight p x * g x) = ∑ xAc, wAc xAc * gAc xAc := by
    have hrew : (∑ x : ι → Bool, bernWeight p x * g x) =
        ∑ x : ι → Bool, wA (splitEquiv x).1 * (wAc (splitEquiv x).2 * gAc (splitEquiv x).2) := by
      apply Finset.sum_congr rfl; intro x _; rw [hw_split x, hg_eq x]; ring
    rw [hrew, Equiv.sum_comp splitEquiv (fun pq => wA pq.1 * (wAc pq.2 * gAc pq.2))]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_wA, one_mul]
  rw [hL, hR1, hR2]

/-- **3-Line Negative Association Theorem (Lemma 2.3):**
For independent Bernoulli(`p_i`) coins conditioned on not all failing (`x ≠ allFalse`),
any two nondecreasing functions `f, g` depending on disjoint coordinate sets `A, B`
satisfy `E[f * g | x ≠ 0] ≤ E[f | x ≠ 0] * E[g | x ≠ 0]`. -/
theorem negAssoc_bernoulli_nonzero (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hP0_lt : ∏ i : ι, (1 - p i) < 1)
    {A B : Finset ι} (hAB : Disjoint A B)
    {f g : (ι → Bool) → ℝ}
    (hf_mono : IsMonotoneBool f) (hg_mono : IsMonotoneBool g)
    (hf_dep : DependsOnlyOn A f) (hg_dep : DependsOnlyOn B g) :
    let q0 : ℝ := 1 - ∏ i : ι, (1 - p i)
    (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * (f x * g x) else 0) ≤
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * f x else 0) *
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * g x else 0) := by
  intro q0
  have hP0_nn : 0 ≤ ∏ i : ι, (1 - p i) := Finset.prod_nonneg fun i _ => by linarith [hp1 i]
  have hq0_pos : 0 < q0 := by dsimp only [q0]; linarith
  have hq0_le1 : q0 ≤ 1 := by dsimp only [q0]; linarith
  -- Conditional probability sums to 1
  have hcond_sum : (∑ x : ι → Bool, if x ≠ allFalse then bernWeight p x / q0 else 0) = 1 := by
    have hsplit : (∑ x : ι → Bool, if x ≠ allFalse then bernWeight p x else 0) +
        bernWeight p allFalse = ∑ x : ι → Bool, bernWeight p x := by
      have h0 : bernWeight p allFalse =
          ∑ x : ι → Bool, if x = allFalse then bernWeight p x else 0 := by simp
      rw [h0, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _; by_cases hx : x = allFalse <;> simp [hx]
    rw [bernWeight_allFalse, sum_bernWeight_eq_one] at hsplit
    have hnum : (∑ x : ι → Bool, if x ≠ allFalse then bernWeight p x else 0) = q0 := by
      dsimp only [q0]; linarith
    have hdiv : (∑ x : ι → Bool, if x ≠ allFalse then bernWeight p x / q0 else 0) =
        (∑ x : ι → Bool, if x ≠ allFalse then bernWeight p x else 0) / q0 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _; split_ifs <;> simp
    rw [hdiv, hnum, div_self hq0_pos.ne']
  -- Normalize f̃ = f - f(0) ≥ 0 and g̃ = g - g(0) ≥ 0
  let c : ℝ := f allFalse
  let d : ℝ := g allFalse
  let f' : (ι → Bool) → ℝ := fun x => f x - c
  let g' : (ι → Bool) → ℝ := fun x => g x - d
  have hf'_0 : f' allFalse = 0 := sub_self c
  have hg'_0 : g' allFalse = 0 := sub_self d
  have hf'_nn : ∀ x, 0 ≤ f' x := fun x => by
    dsimp only [f', c]; linarith [hf_mono allFalse x (fun i hi => by simp [allFalse] at hi)]
  have hg'_nn : ∀ x, 0 ≤ g' x := fun x => by
    dsimp only [g', d]; linarith [hg_mono allFalse x (fun i hi => by simp [allFalse] at hi)]
  have hf'_dep : DependsOnlyOn A f' := fun x y hxy => by dsimp only [f']; rw [hf_dep x y hxy]
  have hg'_dep : DependsOnlyOn B g' := fun x y hxy => by dsimp only [g']; rw [hg_dep x y hxy]
  -- Conditional expectation of h vanishes at allFalse ⇒ equals unconditional / q0
  have hcond_eq : ∀ h : (ι → Bool) → ℝ, h allFalse = 0 →
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * h x else 0) =
        (∑ x : ι → Bool, bernWeight p x * h x) / q0 := by
    intro h h0
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = allFalse
    · subst hx; simp [h0]
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]; ring
  -- Core 3-line inequality for normalized f', g': E[f'g' | ≠0] = Ef' Eg' / q0 ≤ Ef' Eg' / q0²
  have hEf'_nn : 0 ≤ ∑ x : ι → Bool, bernWeight p x * f' x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernWeight_nonneg hp0 hp1 x) (hf'_nn x)
  have hEg'_nn : 0 ≤ ∑ x : ι → Bool, bernWeight p x * g' x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernWeight_nonneg hp0 hp1 x) (hg'_nn x)
  have hcore :
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * (f' x * g' x) else 0) ≤
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * f' x else 0) *
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * g' x else 0) := by
    rw [hcond_eq (fun x => f' x * g' x) (by simp [hf'_0]),
        hcond_eq f' hf'_0, hcond_eq g' hg'_0,
        sum_bernWeight_mul_disjoint p hAB hf'_dep hg'_dep]
    have hprod_nn : 0 ≤ (∑ x, bernWeight p x * f' x) * (∑ x, bernWeight p x * g' x) :=
      mul_nonneg hEf'_nn hEg'_nn
    have hq0_sq : q0 * q0 ≤ q0 := by nlinarith
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left hprod_nn (mul_pos hq0_pos hq0_pos) hq0_sq
  -- Shift invariance of covariance: f = f' + c, g = g' + d
  have hshift_f :
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * f x else 0) =
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * f' x else 0) + c := by
    have h1 : ∀ x : ι → Bool,
        (if x ≠ allFalse then (bernWeight p x / q0) * f x else 0) =
        (if x ≠ allFalse then (bernWeight p x / q0) * f' x else 0) +
        c * (if x ≠ allFalse then bernWeight p x / q0 else 0) := by
      intro x; split_ifs <;> [dsimp only [f']; skip] <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcond_sum, mul_one]
  have hshift_g :
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * g x else 0) =
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * g' x else 0) + d := by
    have h1 : ∀ x : ι → Bool,
        (if x ≠ allFalse then (bernWeight p x / q0) * g x else 0) =
        (if x ≠ allFalse then (bernWeight p x / q0) * g' x else 0) +
        d * (if x ≠ allFalse then bernWeight p x / q0 else 0) := by
      intro x; split_ifs <;> [dsimp only [g']; skip] <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcond_sum, mul_one]
  have hshift_fg :
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * (f x * g x) else 0) =
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * (f' x * g' x) else 0) +
      d * (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * f' x else 0) +
      c * (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * g' x else 0) +
      c * d := by
    have h1 : ∀ x : ι → Bool,
        (if x ≠ allFalse then (bernWeight p x / q0) * (f x * g x) else 0) =
        (if x ≠ allFalse then (bernWeight p x / q0) * (f' x * g' x) else 0) +
        d * (if x ≠ allFalse then (bernWeight p x / q0) * f' x else 0) +
        c * (if x ≠ allFalse then (bernWeight p x / q0) * g' x else 0) +
        (c * d) * (if x ≠ allFalse then bernWeight p x / q0 else 0) := by
      intro x; split_ifs <;> [dsimp only [f', g']; skip] <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcond_sum, mul_one]
  rw [hshift_fg, hshift_f, hshift_g]
  linarith

end NegAssoc

/-! ### Part 2: Exact Analytic Inequalities for Lemmas 2.1(a) and 2.3(a),(b) -/

/-- **Lemma 1(a) Characteristic-Function Modulus Bound:**
`|1 - p + p e^{iφ}|^2 = 1 - 2 p(1-p)(1 - cos φ) ≤ exp(-2 p(1-p)(1 - cos φ))`. -/
theorem cf_modulus_sq_le_exp (p φ : ℝ) :
    ((1 - p) + p * Real.cos φ) ^ 2 + (p * Real.sin φ) ^ 2 ≤
      Real.exp (-2 * p * (1 - p) * (1 - Real.cos φ)) := by
  have hid : ((1 - p) + p * Real.cos φ) ^ 2 + (p * Real.sin φ) ^ 2 =
      1 - 2 * p * (1 - p) * (1 - Real.cos φ) := by
    have hsc := Real.sin_sq_add_cos_sq φ
    linear_combination p ^ 2 * hsc
  rw [hid]
  have := Real.add_one_le_exp (-2 * p * (1 - p) * (1 - Real.cos φ))
  linarith

/-- **Lemma 2(a) Outside Vertex Bound:**
For `0 < q < 1`, `r < t`, `u = t - r`, and `z = q^t`:
`1 - 2z + z q^u ≤ (1 - z)^2 * exp((z^2 / (1 - z)^2) * (q^{-r} - 1))`. -/
theorem lemma2_outside_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t r : ℕ} (hr : r < t) :
    let z : ℝ := q ^ t
    let u : ℕ := t - r
    1 - 2 * z + z * q ^ u ≤
      (1 - z) ^ 2 * Real.exp ((z ^ 2 / (1 - z) ^ 2) * ((q ^ r)⁻¹ - 1)) := by
  intro z u
  have hz_lt1 : z < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h1mz_pos : 0 < 1 - z := by linarith
  have hzq : z * q ^ u = z ^ 2 * (q ^ r)⁻¹ := by
    have htr : u + r = t := Nat.sub_add_cancel (le_of_lt hr)
    have hqr_ne : q ^ r ≠ 0 := pow_ne_zero r hq0.ne'
    have hmul : (z * q ^ u) * q ^ r = z ^ 2 := by
      dsimp only [z]
      calc q ^ t * q ^ u * q ^ r
          = q ^ t * (q ^ u * q ^ r) := by ring
        _ = q ^ t * q ^ (u + r) := by rw [← pow_add]
        _ = q ^ t * q ^ t := by rw [htr]
        _ = (q ^ t) ^ 2 := by ring
    field_simp [hqr_ne]
    linarith
  have hexact : 1 - 2 * z + z * q ^ u =
      (1 - z) ^ 2 * (1 + (z ^ 2 / (1 - z) ^ 2) * ((q ^ r)⁻¹ - 1)) := by
    rw [hzq]
    field_simp [h1mz_pos.ne']
    ring
  rw [hexact]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have := Real.add_one_le_exp ((z ^ 2 / (1 - z) ^ 2) * ((q ^ r)⁻¹ - 1))
  linarith

/-- **Lemma 2(a) Inside Exact Algebraic Identity:**
`1 - p / (1 - z) = q * (1 - z * p / (q * (1 - z)))` whenever `p + q = 1`, `q ≠ 0`, `z ≠ 1`. -/
theorem lemma2_inside_identity {p q z : ℝ} (hpq : p + q = 1) (hq : q ≠ 0) (hz : 1 - z ≠ 0) :
    1 - p / (1 - z) = q * (1 - z * p / (q * (1 - z))) := by
  have hp : p = 1 - q := by linarith
  rw [hp]
  field_simp [hq, hz]
  ring

/-- **Lemma 2(a) Inside Conditional Domination Bound (Unconditional!):**
For `p + q = 1`, `0 < q < 1`, `r < t`, `u = t - r`, and `z = q^t`:
since `z = q^t ≤ q` automatically gives `z * p / (q * (1 - z)) ≤ 1`, Bernoulli's inequality yields
`1 - q^r * (1 - p / (1 - z))^u ≤ (1 - z) * exp(u * z^2 * p / (q * (1 - z)^2))`. -/
theorem lemma2_inside_factor {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : p + q = 1) {t r : ℕ} (hrt : r < t) :
    let z : ℝ := q ^ t
    let u : ℕ := t - r
    1 - q ^ r * (1 - p / (1 - z)) ^ u ≤
      (1 - z) * Real.exp ((u : ℝ) * z ^ 2 * p / (q * (1 - z) ^ 2)) := by
  intro z u
  have ht_pos : 1 ≤ t := by omega
  have hz_lt1 : z < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hz_le_q : z ≤ q := by
    dsimp only [z]
    calc q ^ t ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le ht_pos
      _ = q := pow_one q
  have h1mz_pos : 0 < 1 - z := by linarith
  have hα_nn : 0 ≤ z * p / (q * (1 - z)) :=
    div_nonneg (mul_nonneg (pow_nonneg hq0.le t) hp0) (mul_pos hq0 h1mz_pos).le
  have hα_le1 : z * p / (q * (1 - z)) ≤ 1 := by
    rw [div_le_one (mul_pos hq0 h1mz_pos)]
    nlinarith
  have hbern : 1 - (u : ℝ) * (z * p / (q * (1 - z))) ≤ (1 - z * p / (q * (1 - z))) ^ u := by
    induction u with
    | zero => simp
    | succ k ih =>
      push_cast
      have hnn : 0 ≤ 1 - z * p / (q * (1 - z)) := by linarith
      have hstep := mul_le_mul_of_nonneg_right ih hnn
      rw [pow_succ]
      have hsq : 0 ≤ (k : ℝ) * (z * p / (q * (1 - z))) * (z * p / (q * (1 - z))) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hα_nn) hα_nn
      nlinarith
  have hstep1 : z * (1 - (u : ℝ) * (z * p / (q * (1 - z)))) ≤
      q ^ r * (1 - p / (1 - z)) ^ u := by
    rw [lemma2_inside_identity hpq hq0.ne' h1mz_pos.ne', mul_pow]
    have hqru : q ^ r * q ^ u = z := by
      dsimp only [z, u]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt hrt)]
    calc z * (1 - (u : ℝ) * (z * p / (q * (1 - z))))
        ≤ z * (1 - z * p / (q * (1 - z))) ^ u :=
          mul_le_mul_of_nonneg_left hbern (pow_nonneg hq0.le t)
      _ = q ^ r * (q ^ u * (1 - z * p / (q * (1 - z))) ^ u) := by rw [← mul_assoc, hqru]
  have hstep2 : 1 - q ^ r * (1 - p / (1 - z)) ^ u ≤
      (1 - z) * (1 + (u : ℝ) * z ^ 2 * p / (q * (1 - z) ^ 2)) := by
    have hrhs : (1 - z) * (1 + (u : ℝ) * z ^ 2 * p / (q * (1 - z) ^ 2)) =
        1 - z * (1 - (u : ℝ) * (z * p / (q * (1 - z)))) := by
      field_simp [hq0.ne', h1mz_pos.ne']
      ring
    linarith
  calc 1 - q ^ r * (1 - p / (1 - z)) ^ u
      ≤ (1 - z) * (1 + (u : ℝ) * z ^ 2 * p / (q * (1 - z) ^ 2)) := hstep2
    _ ≤ (1 - z) * Real.exp ((u : ℝ) * z ^ 2 * p / (q * (1 - z) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ h1mz_pos.le
        have := Real.add_one_le_exp ((u : ℝ) * z ^ 2 * p / (q * (1 - z) ^ 2))
        linarith

/-- **Lemma 2(b) Exact Outside Inequality:**
`1 - 2z + z q^u ≤ (1 - z) * (1 - z * (1 - q^u))` with exact slack `z^2 * (1 - q^u) ≥ 0`. -/
theorem lemma2b_outside_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t u : ℕ) :
    let z : ℝ := q ^ t
    1 - 2 * z + z * q ^ u ≤ (1 - z) * (1 - z * (1 - q ^ u)) := by
  intro z
  have hqu_le1 : q ^ u ≤ 1 := pow_le_one₀ hq0 hq1
  have hslack : 0 ≤ z ^ 2 * (1 - q ^ u) := mul_nonneg (sq_nonneg z) (by linarith)
  nlinarith

end RandomVizing
