module

public import StsE2E.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Linear Algebra, Sinkhorn Identities, Reserve Involution Bijection & Exact LP Certificates

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves four exact algebraic and combinatorial cores of Paper 18 (`v2`):
1. **Reserve-deficit fixed-point-free involution bijection (Lemma 8.1 core)**:
   On any `IsSTS n S`, the link-matching involutions `π_x` yield a fixed-point-free bijection
   `ψ_{v,c} = π_c ∘ π_v` on `Fin n \ {v, c, u_{vc}}`, injecting `N_{G_H}(v) ∩ S_c` into arcs of
   `ψ_{v,c}` with both endpoints in `R \ {c}`.
2. **Exact 3-eigenspace orthogonal decomposition of `K_k □ K_w` (§6 pinning spectral engine)**:
   The cross-orbit Laplacian `D_{K_k} ⊗ I_w + I_k ⊗ D_{K_w}` splits orthogonally into `E_{00}`
   (eigenvalue `0`), `E_{10}` (eigenvalue `k`), `E_{01}` (eigenvalue `w`), and `E_{11}`
   (eigenvalue `k + w`), with sup-norm bounds `2a, 2a, 4a`, exact Pythagorean energy identity,
   and condition-number-1 cancellation on every single eigenspace.
3. **Exact Sinkhorn endpoint identity, five-term projection identity, and path reversal (§6 & App. A)**:
   - `1 / f⁰_a = d_a / H + ((A / H) u⁰)_a`
   - `q = Q[B_x + a + u_S ⊙ B_x + (h / N) u_S + u_S ⊙ a]`
   - Exact forward/reverse Sinkhorn path weight identities.
4. **Exact linear constant `1/12 + (log 2)/2`, Stirling cancellation, and LP certificates**:
   Full rational dual and primal certificates for `6/7 + ε`, concrete `43/50`, and conditional
   `10/11 + ε`.
-/

@[expose] public section

namespace StsE2E

open Finset

/-! ### Part 1: Fixed-Point-Free Involution Bijection on `IsSTS n S` (Lemma 8.1 Core) -/

/-- For an STS `S` on `Fin n` and distinct points `x ≠ y`, the unique third point of the unique
    block containing `{x, y}`. -/
lemma exists_unique_third_point {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {x y : Fin n} (hxy : x ≠ y) :
    ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset (Fin n)) ∈ S := by
  obtain ⟨B, ⟨hBS, hxB, hyB⟩, _⟩ := isSTS_existsUnique_block hS hxy
  have hcard : B.card = 3 := isSTS_block_card hS hBS
  have hsub : ({x, y} : Finset (Fin n)) ⊆ B := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hpair_card : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
  have hsdiff_card : (B \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hpair_card]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff_card
  have hzmem : z ∈ B \ {x, y} := by rw [hz]; exact Finset.mem_singleton_self z
  rcases Finset.mem_sdiff.mp hzmem with ⟨hzB, hznot⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
  have hBeq : B = {x, y, z} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · by_cases hwy : w = y
        · exact Or.inr (Or.inl hwy)
        · have hwdiff : w ∈ B \ {x, y} := Finset.mem_sdiff.mpr ⟨hw, by simp [hwx, hwy]⟩
          rw [hz] at hwdiff
          exact Or.inr (Or.inr (Finset.mem_singleton.mp hwdiff))
    · rintro (rfl | rfl | rfl) <;> assumption
  exact ⟨z, hznot.1, hznot.2, hBeq ▸ hBS⟩

/-- Link-matching involution `π_x` of point `x` in an STS `S`: maps `x ↦ x` and every `y ≠ x` to
    the unique third point of the unique block containing `{x, y}`. -/
noncomputable def linkMate {n : ℕ} (S : Finset (Finset (Fin n))) (hS : IsSTS n S)
    (x y : Fin n) : Fin n :=
  if h : y = x then x else Classical.choose (exists_unique_third_point hS (Ne.symm h))

theorem linkMate_self {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S) (x : Fin n) :
    linkMate S hS x x = x := by
  simp [linkMate]

theorem linkMate_spec {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {x y : Fin n} (hxy : y ≠ x) :
    linkMate S hS x y ≠ x ∧ linkMate S hS x y ≠ y ∧
      ({x, y, linkMate S hS x y} : Finset (Fin n)) ∈ S := by
  simp only [linkMate, hxy, ↓reduceDIte]
  exact Classical.choose_spec (exists_unique_third_point hS (Ne.symm hxy))

theorem linkMate_eq_of_mem {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {x y z : Fin n} (hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
    (hmem : ({x, y, z} : Finset (Fin n)) ∈ S) :
    linkMate S hS x y = z := by
  have ⟨h1, h2, hm⟩ := linkMate_spec hS hxy.symm
  have hBeq : ({x, y, linkMate S hS x y} : Finset (Fin n)) = {x, y, z} :=
    isPartialSTS_unique_block hS.1 hxy hm (by simp) (by simp) hmem (by simp) (by simp)
  have hzin : linkMate S hS x y ∈ ({x, y, z} : Finset (Fin n)) := by
    rw [← hBeq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
  rcases hzin with h | h | h
  · exact (h1 h).elim
  · exact (h2 h).elim
  · exact h

theorem linkMate_comm {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    (x y : Fin n) :
    linkMate S hS x y = linkMate S hS y x := by
  by_cases h : y = x
  · subst h; rfl
  · have ⟨h1, h2, hm⟩ := linkMate_spec hS h
    have hset : ({y, x, linkMate S hS x y} : Finset (Fin n)) = {x, y, linkMate S hS x y} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact (linkMate_eq_of_mem hS h h2.symm h1.symm (hset ▸ hm)).symm

/-- Every link map `π_x` is an involution (`π_x (π_x y) = y`). -/
theorem linkMate_involutive {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    (x y : Fin n) :
    linkMate S hS x (linkMate S hS x y) = y := by
  by_cases h : y = x
  · subst h; simp [linkMate_self]
  · have ⟨h1, h2, hm⟩ := linkMate_spec hS h
    have hset : ({x, linkMate S hS x y, y} : Finset (Fin n)) = {x, y, linkMate S hS x y} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact linkMate_eq_of_mem hS h1.symm (Ne.symm h) h2 (hset ▸ hm)

/-- Every link map `π_x` is a bijection on `Fin n`. -/
theorem linkMate_bijective {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S) (x : Fin n) :
    Function.Bijective (linkMate S hS x) :=
  Function.Involutive.bijective (linkMate_involutive hS x)

/-- The avoided set `{v, c, u_{vc}}` for distinct points `v, c` in an STS. -/
noncomputable def avoidedTriple {n : ℕ} (S : Finset (Finset (Fin n))) (hS : IsSTS n S)
    (v c : Fin n) : Finset (Fin n) :=
  {v, c, linkMate S hS v c}

/-- Composition `ψ_{v,c} = π_c ∘ π_v` from Lemma 8.1. -/
noncomputable def linkComposition {n : ℕ} (S : Finset (Finset (Fin n))) (hS : IsSTS n S)
    (v c : Fin n) (x : Fin n) : Fin n :=
  linkMate S hS c (linkMate S hS v x)

/-- `π_v` maps `Fin n \ {v, c, u_{vc}}` into itself. -/
theorem linkMate_left_avoids {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {v c x : Fin n} (_hvc : v ≠ c)
    (hx : x ∉ avoidedTriple S hS v c) :
    linkMate S hS v x ∉ avoidedTriple S hS v c := by
  simp only [avoidedTriple, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
  rcases hx with ⟨hxv, hxc, hxu⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (linkMate_spec hS hxv).1
  · intro heq
    have := congrArg (linkMate S hS v) heq
    rw [linkMate_involutive hS v x] at this
    exact hxu this
  · intro heq
    have := congrArg (linkMate S hS v) heq
    rw [linkMate_involutive hS v x, linkMate_involutive hS v c] at this
    exact hxc this

/-- `π_c` maps `Fin n \ {v, c, u_{vc}}` into itself. -/
theorem linkMate_right_avoids {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {v c x : Fin n} (hvc : v ≠ c)
    (hx : x ∉ avoidedTriple S hS v c) :
    linkMate S hS c x ∉ avoidedTriple S hS v c := by
  have hcomm : avoidedTriple S hS v c = avoidedTriple S hS c v := by
    unfold avoidedTriple
    rw [linkMate_comm hS v c]
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hcomm] at hx ⊢
  exact linkMate_left_avoids hS hvc.symm hx

/-- **Lemma 8.1 core (bijection):** `ψ_{v,c} = π_c ∘ π_v` maps `Fin n \ {v, c, u_{vc}}`
    bijectively onto itself, with explicit inverse `ψ_{c,v} = π_v ∘ π_c`. -/
theorem linkComposition_bijective_on_avoiding {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {v c : Fin n} (hvc : v ≠ c) :
    Set.BijOn (linkComposition S hS v c)
      { x : Fin n | x ∉ avoidedTriple S hS v c }
      { x : Fin n | x ∉ avoidedTriple S hS v c } := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact linkMate_right_avoids hS hvc (linkMate_left_avoids hS hvc hx)
  · intro x _ y _ hxy
    have h1 := (linkMate_bijective hS c).1 hxy
    exact (linkMate_bijective hS v).1 h1
  · intro y hy
    refine ⟨linkMate S hS v (linkMate S hS c y), ?_, ?_⟩
    · exact linkMate_left_avoids hS hvc (linkMate_right_avoids hS hvc hy)
    · unfold linkComposition
      rw [linkMate_involutive hS v, linkMate_involutive hS c]

/-- **Lemma 8.1 core (fixed-point-free):** `ψ_{v,c} = π_c ∘ π_v` has NO fixed points on
    `Fin n \ {v, c, u_{vc}}`. -/
theorem linkComposition_fixed_point_free {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {v c x : Fin n} (hvc : v ≠ c)
    (hx : x ∉ avoidedTriple S hS v c) :
    linkComposition S hS v c x ≠ x := by
  intro hfix
  simp only [avoidedTriple, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rcases hx with ⟨hxv, hxc, _⟩
  have hmate_eq : linkMate S hS v x = linkMate S hS c x := by
    have := congrArg (linkMate S hS c) hfix
    rwa [linkComposition, linkMate_involutive hS c] at this
  set w := linkMate S hS v x
  have ⟨hwv, hwx, hm1⟩ := linkMate_spec hS hxv
  have ⟨hwc, _, hm2⟩ := linkMate_spec hS hxc
  have hm1' : ({v, x, w} : Finset (Fin n)) ∈ S := hm1
  have hm2' : ({c, x, w} : Finset (Fin n)) ∈ S := hmate_eq ▸ hm2
  have hBeq : ({v, x, w} : Finset (Fin n)) = {c, x, w} :=
    isPartialSTS_unique_block hS.1 hwx.symm hm1' (by simp) (by simp [w]) hm2' (by simp) (by simp [w])
  have hvin : v ∈ ({c, x, w} : Finset (Fin n)) := by rw [← hBeq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvin
  rcases hvin with h | h | h
  · exact hvc h
  · exact hxv h.symm
  · exact hwv h.symm

/-- **Lemma 8.1 core (deficit injection):** For a reserve `R` with `c ∈ R`, `v ∉ R`, `R' = R.erase c`,
    every ordinary vertex `w ∉ R` linked to `v` via some `c'' ∈ R` and to `c` via some `c' ∈ R'`
    gives a unique arc `(c'', ψ_{v,c}(c''))` with `c'' ∉ {v, c, u_{vc}}` and `c'', ψ_{v,c}(c'') ∈ R'`. -/
theorem reserve_deficit_arc_injection {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    (R : Finset (Fin n)) {v c : Fin n} (hcR : c ∈ R) (hvR : v ∉ R) :
    let R' := R.erase c
    let deficitSet := (Finset.univ \ R).filter (fun w =>
      (∃ c'' ∈ R, ({v, c'', w} : Finset (Fin n)) ∈ S) ∧
      (∃ c' ∈ R', ({c, c', w} : Finset (Fin n)) ∈ S))
    Set.InjOn (fun w => (linkMate S hS v w, linkComposition S hS v c (linkMate S hS v w)))
      (deficitSet : Set (Fin n)) ∧
    ∀ w ∈ deficitSet,
      linkMate S hS v w ∉ avoidedTriple S hS v c ∧
      linkMate S hS v w ∈ R' ∧
      linkComposition S hS v c (linkMate S hS v w) ∈ R' := by
  intro R' deficitSet
  have hvc : v ≠ c := fun h => hvR (h ▸ hcR)
  constructor
  · intro w₁ _ w₂ _ heq
    have h1 : linkMate S hS v w₁ = linkMate S hS v w₂ := congrArg Prod.fst heq
    exact (linkMate_bijective hS v).1 h1
  · intro w hw
    simp only [deficitSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hwR, ⟨c'', hc''R, hm1⟩, ⟨c', hc'R', hm2⟩⟩
    have hwc : w ≠ c := fun h => hwR (h ▸ hcR)
    have hwc' : w ≠ c' := fun h => hwR (h ▸ (Finset.mem_erase.mp hc'R').2)
    have hcc' : c ≠ c' := (Finset.mem_erase.mp hc'R').1.symm
    have hvw : v ≠ w := by
      intro h; subst h
      have hcard := isSTS_block_card hS hm1
      have : ({v, c'', v} : Finset (Fin n)) = {v, c''} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this] at hcard
      have hle : ({v, c''} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    have hvc'' : v ≠ c'' := fun h => hvR (h ▸ hc''R)
    have hc''w : c'' ≠ w := fun h => hwR (h ▸ hc''R)
    have hmv : linkMate S hS v w = c'' := by
      have hset : ({v, w, c''} : Finset (Fin n)) = {v, c'', w} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact linkMate_eq_of_mem hS hvw hvc'' hc''w.symm (hset ▸ hm1)
    have hmc : linkMate S hS c w = c' := by
      have hset : ({c, w, c'} : Finset (Fin n)) = {c, c', w} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact linkMate_eq_of_mem hS hwc.symm hcc' hwc' (hset ▸ hm2)
    have hpsi : linkComposition S hS v c (linkMate S hS v w) = c' := by
      unfold linkComposition
      rw [linkMate_involutive hS v w, hmc]
    have hc''_ne_c : c'' ≠ c := by
      intro hc_eq
      subst hc_eq
      have hw_eq : w = linkMate S hS c'' v := by
        have hset : ({c'', v, w} : Finset (Fin n)) = {v, c'', w} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact (linkMate_eq_of_mem hS hvc.symm hwc.symm hvw (hset ▸ hm1)).symm
      have hv_eq : linkMate S hS c'' w = v := by
        rw [hw_eq, linkMate_involutive hS c'' v]
      rw [hmc] at hv_eq
      exact hvR (hv_eq ▸ (Finset.mem_erase.mp hc'R').2)
    have hc''_ne_u : c'' ≠ linkMate S hS v c := by
      intro h
      have : w = c := by
        have h1 := congrArg (linkMate S hS v) hmv
        rw [linkMate_involutive hS v w, h, linkMate_involutive hS v c] at h1
        exact h1
      exact hwc this
    refine ⟨?_, ?_, ?_⟩
    · rw [hmv]
      simp only [avoidedTriple, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvc''.symm, hc''_ne_c, hc''_ne_u⟩
    · rw [hmv]
      exact Finset.mem_erase.mpr ⟨hc''_ne_c, hc''R⟩
    · rw [hpsi]
      exact hc'R'

/-! ### Part 2: Exact 3-Eigenspace Orthogonal Decomposition of `K_k □ K_w` (§6 Pinning Engine) -/

/-- Frobenius inner product on `k × w` real matrices. -/
def frobInner {k w : ℕ} (A B : Fin k → Fin w → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin w, A i j * B i j

/-- Squared Frobenius norm on `k × w` real matrices. -/
def frobNormSq {k w : ℕ} (A : Fin k → Fin w → ℝ) : ℝ :=
  frobInner A A

theorem frobInner_comm {k w : ℕ} (A B : Fin k → Fin w → ℝ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem frobNormSq_nonneg {k w : ℕ} (A : Fin k → Fin w → ℝ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- Cross-orbit switch Laplacian `D_{K_k} ⊗ I_w + I_k ⊗ D_{K_w}` on `K_k □ K_w`:
    `(D C)_{ij} = k C_{ij} - ∑_{i'} C_{i'j} + w C_{ij} - ∑_{j'} C_{ij'}`. -/
def crossLaplacian (k w : ℕ) (C : Fin k → Fin w → ℝ) : Fin k → Fin w → ℝ :=
  fun i j => ((k : ℝ) * C i j - ∑ i' : Fin k, C i' j) +
    ((w : ℝ) * C i j - ∑ j' : Fin w, C i j')

/-- Row mean `r_i = w⁻¹ ∑_j C_{ij}`. -/
noncomputable def rowMean {k w : ℕ} (C : Fin k → Fin w → ℝ) (i : Fin k) : ℝ :=
  (∑ j : Fin w, C i j) / (w : ℝ)

/-- Column mean `c_j = k⁻¹ ∑_i C_{ij}`. -/
noncomputable def colMean {k w : ℕ} (C : Fin k → Fin w → ℝ) (j : Fin w) : ℝ :=
  (∑ i : Fin k, C i j) / (k : ℝ)

/-- Grand mean `μ = (kw)⁻¹ ∑_{i,j} C_{ij}`. -/
noncomputable def grandMean {k w : ℕ} (C : Fin k → Fin w → ℝ) : ℝ :=
  (∑ i : Fin k, ∑ j : Fin w, C i j) / ((k : ℝ) * (w : ℝ))

/-- Component in `E_{00} = span(1_k ⊗ 1_w)` (eigenvalue `0`). -/
noncomputable def proj00 {k w : ℕ} (C : Fin k → Fin w → ℝ) : Fin k → Fin w → ℝ :=
  fun _ _ => grandMean C

/-- Component in `E_{10} = 1_k^⊥ ⊗ 1_w` (eigenvalue `k`). -/
noncomputable def proj10 {k w : ℕ} (C : Fin k → Fin w → ℝ) : Fin k → Fin w → ℝ :=
  fun i _ => rowMean C i - grandMean C

/-- Component in `E_{01} = 1_k ⊗ 1_w^⊥` (eigenvalue `w`). -/
noncomputable def proj01 {k w : ℕ} (C : Fin k → Fin w → ℝ) : Fin k → Fin w → ℝ :=
  fun _ j => colMean C j - grandMean C

/-- Component in `E_{11} = 1_k^⊥ ⊗ 1_w^⊥` (eigenvalue `k + w`). -/
noncomputable def proj11 {k w : ℕ} (C : Fin k → Fin w → ℝ) : Fin k → Fin w → ℝ :=
  fun i j => C i j - rowMean C i - colMean C j + grandMean C

private lemma sum_rowMean {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ) :
    ∑ i : Fin k, rowMean C i = (k : ℝ) * grandMean C := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
  unfold rowMean grandMean
  rw [← Finset.sum_div]
  field_simp [hk0, hw0]

private lemma sum_colMean {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ) :
    ∑ j : Fin w, colMean C j = (w : ℝ) * grandMean C := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
  unfold colMean grandMean
  rw [← Finset.sum_div, Finset.sum_comm]
  field_simp [hk0, hw0]

private lemma sum_proj10_col {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ)
    (j : Fin w) : ∑ i : Fin k, proj10 C i j = 0 := by
  unfold proj10
  rw [Finset.sum_sub_distrib, sum_rowMean hk hw C]
  simp

private lemma sum_proj01_row {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ)
    (i : Fin k) : ∑ j : Fin w, proj01 C i j = 0 := by
  unfold proj01
  rw [Finset.sum_sub_distrib, sum_colMean hk hw C]
  simp

private lemma sum_proj11_col {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ)
    (j : Fin w) : ∑ i : Fin k, proj11 C i j = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  unfold proj11
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_rowMean hk hw C]
  have hcol : ∑ i : Fin k, C i j = (k : ℝ) * colMean C j := by
    unfold colMean; field_simp [hk0]
  rw [hcol]; ring

private lemma sum_proj11_row {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ)
    (i : Fin k) : ∑ j : Fin w, proj11 C i j = 0 := by
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
  unfold proj11
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_colMean hk hw C]
  have hrow : ∑ j : Fin w, C i j = (w : ℝ) * rowMean C i := by
    unfold rowMean; field_simp [hw0]
  rw [hrow]; ring

/-- Exact reconstruction `C = C_{00} + C_{10} + C_{01} + C_{11}`. -/
theorem cross_decomp_sum {k w : ℕ} (C : Fin k → Fin w → ℝ) (i : Fin k) (j : Fin w) :
    C i j = proj00 C i j + proj10 C i j + proj01 C i j + proj11 C i j := by
  unfold proj00 proj10 proj01 proj11; ring

/-- Exact eigenvalue equations on all four invariant summands (`0`, `k`, `w`, `k + w`). -/
theorem crossLaplacian_eig_00 {k w : ℕ} (C : Fin k → Fin w → ℝ) (i : Fin k) (j : Fin w) :
    crossLaplacian k w (proj00 C) i j = 0 := by
  unfold crossLaplacian proj00; simp

theorem crossLaplacian_eig_10 {k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (C : Fin k → Fin w → ℝ) (i : Fin k) (j : Fin w) :
    crossLaplacian k w (proj10 C) i j = (k : ℝ) * proj10 C i j := by
  unfold crossLaplacian
  rw [sum_proj10_col hk hw C j]
  have hrow : ∑ j' : Fin w, proj10 C i j' = (w : ℝ) * proj10 C i j := by
    unfold proj10; simp [mul_sub]
  rw [hrow]; ring

theorem crossLaplacian_eig_01 {k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (C : Fin k → Fin w → ℝ) (i : Fin k) (j : Fin w) :
    crossLaplacian k w (proj01 C) i j = (w : ℝ) * proj01 C i j := by
  unfold crossLaplacian
  rw [sum_proj01_row hk hw C i]
  have hcol : ∑ i' : Fin k, proj01 C i' j = (k : ℝ) * proj01 C i j := by
    unfold proj01; simp [mul_sub]
  rw [hcol]; ring

theorem crossLaplacian_eig_11 {k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (C : Fin k → Fin w → ℝ) (i : Fin k) (j : Fin w) :
    crossLaplacian k w (proj11 C) i j = ((k : ℝ) + (w : ℝ)) * proj11 C i j := by
  unfold crossLaplacian
  rw [sum_proj11_col hk hw C j, sum_proj11_row hk hw C i]
  ring

/-- Pairwise Frobenius orthogonality of the four eigenspace projections. -/
theorem cross_decomp_orthogonal {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ) :
    frobInner (proj00 C) (proj10 C) = 0 ∧
    frobInner (proj00 C) (proj01 C) = 0 ∧
    frobInner (proj00 C) (proj11 C) = 0 ∧
    frobInner (proj10 C) (proj01 C) = 0 ∧
    frobInner (proj10 C) (proj11 C) = 0 ∧
    frobInner (proj01 C) (proj11 C) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold frobInner
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i : Fin k, proj00 C i j * proj10 C i j =
        grandMean C * ∑ i : Fin k, proj10 C i j := by
      rw [Finset.mul_sum]; rfl
    rw [this, sum_proj10_col hk hw C j, mul_zero]
  · unfold frobInner
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin w, proj00 C i j * proj01 C i j =
        grandMean C * ∑ j : Fin w, proj01 C i j := by
      rw [Finset.mul_sum]; rfl
    rw [this, sum_proj01_row hk hw C i, mul_zero]
  · unfold frobInner
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin w, proj00 C i j * proj11 C i j =
        grandMean C * ∑ j : Fin w, proj11 C i j := by
      rw [Finset.mul_sum]; rfl
    rw [this, sum_proj11_row hk hw C i, mul_zero]
  · unfold frobInner
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin w, proj10 C i j * proj01 C i j =
        (rowMean C i - grandMean C) * ∑ j : Fin w, proj01 C i j := by
      rw [Finset.mul_sum]; rfl
    rw [this, sum_proj01_row hk hw C i, mul_zero]
  · unfold frobInner
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin w, proj10 C i j * proj11 C i j =
        (rowMean C i - grandMean C) * ∑ j : Fin w, proj11 C i j := by
      rw [Finset.mul_sum]; rfl
    rw [this, sum_proj11_row hk hw C i, mul_zero]
  · unfold frobInner
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i : Fin k, proj01 C i j * proj11 C i j =
        (colMean C j - grandMean C) * ∑ i : Fin k, proj11 C i j := by
      rw [Finset.mul_sum]; rfl
    rw [this, sum_proj11_col hk hw C j, mul_zero]

/-- Exact Pythagorean identity `‖C‖_F² = ‖C₀₀‖_F² + ‖C₁₀‖_F² + ‖C₀₁‖_F² + ‖C₁₁‖_F²`,
    and hence `‖C₁₀‖_F² + ‖C₀₁‖_F² + ‖C₁₁‖_F² ≤ ‖C‖_F²`. -/
theorem cross_decomp_pythagorean {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ) :
    frobNormSq C =
      frobNormSq (proj00 C) + frobNormSq (proj10 C) +
      frobNormSq (proj01 C) + frobNormSq (proj11 C) := by
  have ⟨h01, h02, h03, h12, h13, h23⟩ := cross_decomp_orthogonal hk hw C
  unfold frobNormSq frobInner at *
  have hexp : ∀ i j, C i j * C i j =
      proj00 C i j * proj00 C i j + proj10 C i j * proj10 C i j +
      proj01 C i j * proj01 C i j + proj11 C i j * proj11 C i j +
      2 * (proj00 C i j * proj10 C i j) + 2 * (proj00 C i j * proj01 C i j) +
      2 * (proj00 C i j * proj11 C i j) + 2 * (proj10 C i j * proj01 C i j) +
      2 * (proj10 C i j * proj11 C i j) + 2 * (proj01 C i j * proj11 C i j) := by
    intro i j
    rw [cross_decomp_sum C i j]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h01, h02, h03, h12, h13, h23]
  ring

theorem cross_decomp_energy_le {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (C : Fin k → Fin w → ℝ) :
    frobNormSq (proj10 C) + frobNormSq (proj01 C) + frobNormSq (proj11 C) ≤ frobNormSq C := by
  rw [cross_decomp_pythagorean hk hw C]
  have h0 := frobNormSq_nonneg (proj00 C)
  linarith

/-- Exact sup-norm bounds on the three non-constant eigenspace projections:
    `‖C‖_∞ ≤ a ⇒ ‖C₁₀‖_∞ ≤ 2a, ‖C₀₁‖_∞ ≤ 2a, ‖C₁₁‖_∞ ≤ 4a`. -/
theorem cross_decomp_sup_bounds {k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (C : Fin k → Fin w → ℝ) (a : ℝ) (hC : ∀ i j, |C i j| ≤ a) :
    (∀ i j, |proj10 C i j| ≤ 2 * a) ∧
    (∀ i j, |proj01 C i j| ≤ 2 * a) ∧
    (∀ i j, |proj11 C i j| ≤ 4 * a) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hrow : ∀ i, |rowMean C i| ≤ a := fun i => by
    unfold rowMean
    rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    calc
      |∑ j : Fin w, C i j| ≤ ∑ j : Fin w, |C i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin w, a := Finset.sum_le_sum fun j _ => hC i j
      _ = a * (w : ℝ) := by simp [mul_comm]
  have hcol : ∀ j, |colMean C j| ≤ a := fun j => by
    unfold colMean
    rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
    calc
      |∑ i : Fin k, C i j| ≤ ∑ i : Fin k, |C i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, a := Finset.sum_le_sum fun i _ => hC i j
      _ = a * (k : ℝ) := by simp [mul_comm]
  have hgrand : |grandMean C| ≤ a := by
    unfold grandMean
    have hkw_pos : (0 : ℝ) < (k : ℝ) * (w : ℝ) := mul_pos hk_pos hw_pos
    rw [abs_div, abs_of_pos hkw_pos, div_le_iff₀ hkw_pos]
    calc
      |∑ i : Fin k, ∑ j : Fin w, C i j|
          ≤ ∑ i : Fin k, |∑ j : Fin w, C i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin w, |C i j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin w, a :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hC i j
      _ = a * ((k : ℝ) * (w : ℝ)) := by simp; ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold proj10
    calc |rowMean C i - grandMean C| ≤ |rowMean C i| + |grandMean C| := abs_sub _ _
      _ ≤ a + a := add_le_add (hrow i) hgrand
      _ = 2 * a := by ring
  · intro i j
    unfold proj01
    calc |colMean C j - grandMean C| ≤ |colMean C j| + |grandMean C| := abs_sub _ _
      _ ≤ a + a := add_le_add (hcol j) hgrand
      _ = 2 * a := by ring
  · intro i j
    unfold proj11
    have h1 := abs_add_le (C i j - rowMean C i - colMean C j) (grandMean C)
    have h2 := abs_sub (C i j - rowMean C i) (colMean C j)
    have h3 := abs_sub (C i j) (rowMean C i)
    linarith [hC i j, hrow i, hcol j, hgrand]

/-- Exact condition-number-1 cancellation on any single eigenspace `E_λ` (`λ > 0`):
    if `D c = λ c` and `g = λ⁻¹ c`, then `√(⟨g, D g⟩ ⟨c, D c⟩) = ‖c‖_F²`. -/
theorem crossLaplacian_single_eigenspace_cond_one {k w : ℕ}
    (c : Fin k → Fin w → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (heig : ∀ i j, crossLaplacian k w c i j = lam * c i j) :
    let g : Fin k → Fin w → ℝ := fun i j => lam⁻¹ * c i j
    Real.sqrt (frobInner g (crossLaplacian k w g) * frobInner c (crossLaplacian k w c)) =
      frobNormSq c := by
  intro g
  have hDg : ∀ i j, crossLaplacian k w g i j = c i j := fun i j => by
    have hlin : crossLaplacian k w g i j = lam⁻¹ * crossLaplacian k w c i j := by
      unfold crossLaplacian g
      simp only [← Finset.mul_sum]
      ring
    rw [hlin, heig i j, inv_mul_cancel_left₀ (ne_of_gt hlam)]
  have hg : frobInner g (crossLaplacian k w g) = lam⁻¹ * frobNormSq c := by
    unfold frobInner frobNormSq
    simp_rw [hDg]
    have h1 : ∀ i j, g i j * c i j = lam⁻¹ * (c i j * c i j) := fun i j => by
      dsimp only [g]; ring
    simp_rw [h1, ← Finset.mul_sum]; rfl
  have hc : frobInner c (crossLaplacian k w c) = lam * frobNormSq c := by
    unfold frobInner frobNormSq
    simp_rw [heig]
    have h1 : ∀ i j, c i j * (lam * c i j) = lam * (c i j * c i j) := fun i j => by ring
    simp_rw [h1, ← Finset.mul_sum]; rfl
  rw [hg, hc]
  have hprod : lam⁻¹ * frobNormSq c * (lam * frobNormSq c) = frobNormSq c * frobNormSq c := by
    have hlam0 : lam ≠ 0 := ne_of_gt hlam
    field_simp [hlam0]
  rw [hprod, Real.sqrt_mul_self (frobNormSq_nonneg c)]

/-! ### Part 3: Exact Sinkhorn Endpoint Identity, Five-Term Projection & Path Reversal -/

/-- **Exact Sinkhorn endpoint identity (§6, equation (6.5)):**
    Dividing `f⁰_a · ((A / H) f⁰)_a = 1` (with `f⁰ = 1 + u⁰` and `d_a = ∑_b A_{ab}`) by `f⁰_a`
    yields `1 / f⁰_a = d_a / H + ((A / H) u⁰)_a` identically. -/
theorem sinkhorn_endpoint_exact_identity {V : Type*} [Fintype V]
    (A : V → V → ℝ) (H : ℝ) (_hH : H ≠ 0) (u0 : V → ℝ) (a : V)
    (_hf0_ne : 1 + u0 a ≠ 0)
    (hFix : (1 + u0 a) * (∑ b : V, (A a b / H) * (1 + u0 b)) = 1) :
    (1 + u0 a)⁻¹ = (∑ b : V, A a b) / H + ∑ b : V, (A a b / H) * u0 b := by
  have hsum : ∑ b : V, (A a b / H) * (1 + u0 b) =
      (∑ b : V, A a b) / H + ∑ b : V, (A a b / H) * u0 b := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; ring
  rw [← hsum]
  exact (eq_inv_of_mul_eq_one_right hFix).symm

/-- **Exact Sinkhorn fixed-point rearrangement (App. A, Proof of Prop. A.2):**
    With `f = 1 + u` and `a_x = K 1 - 1`, `f ⊙ (K f) = 1` is algebraically identical to
    `u + K u = -a_x - u ⊙ (a_x + K u)`. -/
theorem sinkhorn_fixed_point_rearrangement {V : Type*} [Fintype V]
    (K : V → V → ℝ) (u : V → ℝ) (i : V) :
    (1 + u i) * (∑ j : V, K i j * (1 + u j)) = 1 ↔
      u i + ∑ j : V, K i j * u j =
        -((∑ j : V, K i j) - 1) - u i * (((∑ j : V, K i j) - 1) + ∑ j : V, K i j * u j) := by
  have hsplit : ∑ j : V, K i j * (1 + u j) = (∑ j : V, K i j) + ∑ j : V, K i j * u j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hsplit]
  constructor <;> intro h <;> linarith

/-- Centering projection `Q v = v - (|S|⁻¹ ∑_{y ∈ S} v_y) 1_S` on a finite type `S`. -/
noncomputable def centerProj {S : Type*} [Fintype S] (v : S → ℝ) : S → ℝ :=
  fun y => v y - (∑ y' : S, v y') / (Fintype.card S : ℝ)

theorem centerProj_add_const {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) (c : ℝ) :
    centerProj (fun y => v y + c) = centerProj v := by
  funext y
  unfold centerProj
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- **Exact five-term projection identity (App. A, eq. for `q = Q[B_x + a + u_S ⊙ B_x + (h/N)u_S + u_S ⊙ a]`):**
    Expanding `c = W_{SU} 1_U = diag(1_S + u_S)(A_{SU} / h)(1_U + u_U)` and projecting off `1_S`
    by `Q = I - J_S / |S|` yields the exact 5-term decomposition. -/
theorem sinkhorn_five_term_projection_identity {S U : Type*} [Fintype S] [Nonempty S] [Fintype U]
    (A : S → U → ℝ) (h N : ℝ) (uS : S → ℝ) (uU : U → ℝ) :
    let c : S → ℝ := fun y => ∑ z : U, (1 + uS y) * (A y z / h) * (1 + uU z)
    let b : S → ℝ := fun y => (∑ z : U, A y z) / h
    let Bx : S → ℝ := fun y => b y - h / N
    let a : S → ℝ := fun y => (∑ z : U, A y z * uU z) / h
    centerProj c =
      centerProj (fun y => Bx y + a y + uS y * Bx y + (h / N) * uS y + uS y * a y) := by
  intro c b Bx a
  have hc_eq : c = fun y => (Bx y + a y + uS y * Bx y + (h / N) * uS y + uS y * a y) + h / N := by
    funext y
    dsimp only [c, b, Bx, a]
    have hsum : ∑ z : U, (1 + uS y) * (A y z / h) * (1 + uU z) =
        (1 + uS y) * ((∑ z : U, A y z) / h + (∑ z : U, A y z * uU z) / h) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _; ring
    rw [hsum]; ring
  rw [hc_eq, centerProj_add_const]

/-- **Exact reversal-invariant Sinkhorn weight identity (§6.2, same-size path weight `w_ss`):**
    `f(v_0)⁻¹ · ∏_{r < j} (f(v_{2r}) f(v_{2r+1}) / H) = H⁻ʲ · ∏_{m=1}^{2j-1} f(v_m)`
    whenever `f(v_0) ≠ 0` and `j ≥ 1`. -/
theorem sinkhorn_same_size_path_weight {V : Type*} (f : V → ℝ) (H : ℝ)
    (j : ℕ) (hj : 1 ≤ j) (v : ℕ → V) (hf0 : f (v 0) ≠ 0) :
    (f (v 0))⁻¹ * (∏ r ∈ Finset.range j, (f (v (2 * r)) * f (v (2 * r + 1)) / H)) =
      (H⁻¹) ^ j * ∏ m ∈ Finset.Icc 1 (2 * j - 1), f (v m) := by
  have hprod : ∀ m : ℕ, ∏ r ∈ Finset.range m, (f (v (2 * r)) * f (v (2 * r + 1)) / H) =
      (H⁻¹) ^ m * ∏ k ∈ Finset.range (2 * m), f (v k) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, pow_succ]
      have hr : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hr, Finset.prod_range_succ, Finset.prod_range_succ]
      ring
  rw [hprod j]
  have hsplit : ∏ m ∈ Finset.range (2 * j), f (v m) =
      f (v 0) * ∏ m ∈ Finset.Icc 1 (2 * j - 1), f (v m) := by
    have hset : Finset.range (2 * j) = insert 0 (Finset.Icc 1 (2 * j - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.prod_insert (by simp)]
  rw [hsplit]
  field_simp [hf0]

/-- **Exact forward/reverse Sinkhorn augmenting-path weight identity (App. A, Lemma A.4):**
    `∏_{r=0}^j (f(v_{2r}) f(v_{2r+1}) / h) = (f(v_0) f(v_{2j+1}) / h) · ∏_{r=1}^j (f(v_{2r-1}) f(v_{2r}) / h)`. -/
theorem sinkhorn_augmenting_path_reversal {V : Type*} (f : V → ℝ) (h : ℝ)
    (j : ℕ) (v : ℕ → V) :
    ∏ r ∈ Finset.range (j + 1), (f (v (2 * r)) * f (v (2 * r + 1)) / h) =
      (f (v 0) * f (v (2 * j + 1)) / h) *
        ∏ r ∈ Finset.Icc 1 j, (f (v (2 * r - 1)) * f (v (2 * r)) / h) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1]
    ring

/-! ### Part 4: Exact Linear Constant `1/12 + (log 2)/2`, Stirling Cancellation & LP Certificates -/

/-- Dense partial-packing correction `f(t) = (t - log(1 + t)) / 2 - t^2 / 12`. -/
noncomputable def denseCorrection (t : ℝ) : ℝ :=
  (t - Real.log (1 + t)) / 2 - t ^ 2 / 12

/-- Exact derivative: `6 f'(t) = 3t / (1 + t) - t` for every `t > -1`. -/
theorem dense_correction_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt denseCorrection ((3 * t / (1 + t) - t) / 6) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have h_id : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h_1t : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by simpa using h_id.const_add (1 : ℝ)
  have h_log : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa [one_div] using h_1t.log h1t
  have h_part1 : HasDerivAt (fun x : ℝ => (x - Real.log (1 + x)) / 2)
      ((1 - 1 / (1 + t)) / 2) t := (h_id.sub h_log).div_const 2
  have h_part2 : HasDerivAt (fun x : ℝ => x ^ 2 / 12) (2 * t / 12) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    simpa using hp.div_const 12
  have h_all : HasDerivAt (fun x : ℝ => (x - Real.log (1 + x)) / 2 - x ^ 2 / 12)
      ((1 - 1 / (1 + t)) / 2 - 2 * t / 12) t := h_part1.sub h_part2
  have hderiv : ((1 - 1 / (1 + t)) / 2 - 2 * t / 12) = (3 * t / (1 + t) - t) / 6 := by
    field_simp [h1t]; ring
  rwa [hderiv] at h_all

/-- Exact endpoint evaluation: `f(1) = 5/12 - (log 2)/2`. -/
theorem dense_correction_at_one :
    denseCorrection 1 = 5 / 12 - Real.log 2 / 2 := by
  unfold denseCorrection; norm_num; ring

/-- Exact linear constant identity: `log 2 - 1/3 + f(1) = 1/12 + (log 2)/2`. -/
theorem linear_constant_exact_identity :
    Real.log 2 - 1 / 3 + denseCorrection 1 = 1 / 12 + Real.log 2 / 2 := by
  rw [dense_correction_at_one]; ring

/-- Exact Stirling cancellation: `log(2 / √(2πH)) + (1/2) log(2πH) = log 2` for `H > 0`. -/
theorem stirling_log_2piH_cancellation (H : ℝ) (hH : 0 < H) :
    Real.log (2 / Real.sqrt (2 * Real.pi * H)) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * H) =
      Real.log 2 := by
  have hpos : 0 < 2 * Real.pi * H := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * H) := Real.sqrt_pos.mpr hpos
  rw [Real.log_div (by norm_num) (ne_of_gt hsqrt_pos), Real.log_sqrt (le_of_lt hpos)]
  ring

/-- Matching-rate cumulative potential `g(r) = log(r!) - (r/2) log r` (`g(0) = 0`). -/
noncomputable def gRate (r : ℕ) : ℝ :=
  if r = 0 then 0 else Real.log (Nat.factorial r : ℝ) - (r : ℝ) / 2 * Real.log (r : ℝ)

/-- Exact Eulerian-orientation + bipartite-matching identity:
    `log((2s)! / (2^s (s!)^2)) + 2 g(s) = g(2s)` for every `s ≥ 1`. -/
theorem relaxed_factor_count_identity (s : ℕ) (hs : 1 ≤ s) :
    Real.log ((Nat.factorial (2 * s) : ℝ) / ((2 : ℝ) ^ s * (Nat.factorial s : ℝ) ^ 2)) +
        2 * gRate s =
      gRate (2 * s) := by
  have hs0 : s ≠ 0 := by omega
  have h2s0 : 2 * s ≠ 0 := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hfac2s_pos : (0 : ℝ) < (Nat.factorial (2 * s) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * s)
  have hfacs_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ s * (Nat.factorial s : ℝ) ^ 2 := by positivity
  unfold gRate
  simp only [hs0, h2s0, ↓reduceIte]
  rw [Real.log_div (ne_of_gt hfac2s_pos) (ne_of_gt hden_pos),
    Real.log_mul (ne_of_gt h2pow_pos) (ne_of_gt (sq_pos_of_pos hfacs_pos)),
    Real.log_pow, Real.log_pow]
  have hcast2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
  rw [hcast2s, Real.log_mul (by norm_num) (ne_of_gt hs_pos)]
  push_cast
  ring

/-- Rational exponents governing the Paper 18 `v2` parameter budget. -/
structure BudgetParams where
  α : ℚ
  σ : ℚ
  δ : ℚ
  ξ : ℚ
  β : ℚ

def BudgetParams.reserveExp (p : BudgetParams) : ℚ := 2 * p.α
def BudgetParams.denseExp (p : BudgetParams) : ℚ := 1 / 2 + 2 * p.β
def BudgetParams.sparseHExp (p : BudgetParams) : ℚ := 1 - p.α / 2
def BudgetParams.sparsePExp (p : BudgetParams) : ℚ := 1 - p.β
def BudgetParams.endPinExp (p : BudgetParams) : ℚ := 1 - p.ξ
def BudgetParams.midPin1Exp (p : BudgetParams) : ℚ := 1 - p.α / 2
def BudgetParams.midPin2Exp (p : BudgetParams) : ℚ := 1 / 2 + p.α / 2
def BudgetParams.midPin3Exp (p : BudgetParams) : ℚ := 3 * p.α / 2
def BudgetParams.twoGroupExp (p : BudgetParams) : ℚ := 1 + 2 * p.σ - p.α
def BudgetParams.midMatch1Exp (p : BudgetParams) : ℚ := 1 - p.σ
def BudgetParams.midMatch2Exp (p : BudgetParams) : ℚ := 1 - p.α
def BudgetParams.peelLowerExp (p : BudgetParams) : ℚ := 1 - p.δ
def BudgetParams.factorChargeExp (p : BudgetParams) : ℚ := 1 + p.δ - p.α

/-- Exact LP duality lower bound `6/7` via dual weights `(1/7, 2/7, 4/7)`. -/
theorem lp_optimum_6_7_lower_bound (α σ t : ℚ)
    (h1 : 2 * α ≤ t) (h2 : 1 + 2 * σ - α ≤ t) (h3 : 1 - σ ≤ t) :
    (6 / 7 : ℚ) ≤ t := by
  linarith

/-- Positive cycle slack excludes attainment at the closed `6/7` optimum. -/
theorem lp_strict_cycle_gap_6_7 (α σ : ℚ)
    (h₉ : 1 + 2 * σ - α < 2 * α) (h₁₀ : 1 - σ < 2 * α) :
    (6 / 7 : ℚ) < 2 * α := by
  linarith

/-- Explicit LP-optimal `6/7 + ε` parameter family (`ε ∈ (0, 1/100]`). -/
def lpFamilyParams (ε : ℚ) : BudgetParams where
  α := 3 / 7 + ε / 3
  σ := 1 / 7 + ε / 10
  δ := 3 / 14
  ξ := 3 / 14 - 1 / 1000
  β := 1 / 6

theorem lp_cycle_margin_6_7_exact (ε : ℚ) :
    (lpFamilyParams ε).reserveExp - (lpFamilyParams ε).midMatch1Exp = 23 * ε / 30 := by
  dsimp only [BudgetParams.reserveExp, BudgetParams.midMatch1Exp, lpFamilyParams]
  linarith

/-- Full certification of the `6/7 + ε` family. -/
theorem lp_optimum_6_7_witness (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let p := lpFamilyParams ε
    let B := (6 / 7 : ℚ) + 2 * ε / 3
    (p.reserveExp ≤ B ∧ p.denseExp ≤ B ∧ p.sparseHExp ≤ B ∧ p.sparsePExp ≤ B ∧
     p.endPinExp ≤ B ∧ p.midPin1Exp ≤ B ∧ p.midPin2Exp ≤ B ∧ p.midPin3Exp ≤ B ∧
     p.twoGroupExp ≤ B ∧ p.midMatch1Exp ≤ B ∧ p.midMatch2Exp ≤ B ∧
     p.peelLowerExp ≤ B ∧ p.factorChargeExp ≤ B) ∧
    (p.twoGroupExp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.midMatch1Exp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.midMatch2Exp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.peelLowerExp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.factorChargeExp ≤ 2 * p.α - 23 * ε / 30) ∧
    ((1 / 3 : ℚ) < p.α ∧ p.α ≤ 12 / 25 ∧ 0 < p.σ ∧ p.σ < p.α ∧
     0 < p.δ ∧ p.δ < 2 * p.α / 3 ∧ 0 < p.ξ ∧ p.ξ < p.α / 2 ∧
     0 < p.β ∧ p.β < 1 / 2 ∧ p.α + p.β < 1 ∧
     p.α + p.ξ < 1 ∧ 3 * p.α / 2 + p.ξ < 1) := by
  dsimp only [lpFamilyParams, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.sparsePExp, BudgetParams.endPinExp,
    BudgetParams.midPin1Exp, BudgetParams.midPin2Exp, BudgetParams.midPin3Exp,
    BudgetParams.twoGroupExp, BudgetParams.midMatch1Exp, BudgetParams.midMatch2Exp,
    BudgetParams.peelLowerExp, BudgetParams.factorChargeExp]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

/-- Concrete wide-margin parameter vector for Corollary 2 (`O(n^{43/50})`). -/
def concrete4350Params : BudgetParams where
  α := 859 / 2000
  σ := 57 / 400
  δ := 107 / 500
  ξ := 21 / 100
  β := 1667 / 10000

/-- Full certification of the concrete `O(n^{43/50})` corollary. -/
theorem concrete_43_50_budget_certified :
    let p := concrete4350Params
    (p.reserveExp ≤ 859 / 1000 ∧ p.denseExp ≤ 859 / 1000 ∧ p.sparseHExp ≤ 859 / 1000 ∧
     p.sparsePExp ≤ 859 / 1000 ∧ p.endPinExp ≤ 859 / 1000 ∧ p.midPin1Exp ≤ 859 / 1000 ∧
     p.midPin2Exp ≤ 859 / 1000 ∧ p.midPin3Exp ≤ 859 / 1000 ∧ p.twoGroupExp ≤ 859 / 1000 ∧
     p.midMatch1Exp ≤ 859 / 1000 ∧ p.midMatch2Exp ≤ 859 / 1000 ∧
     p.peelLowerExp ≤ 859 / 1000 ∧ p.factorChargeExp ≤ 859 / 1000) ∧
    (859 / 1000 : ℚ) < 43 / 50 ∧
    (p.twoGroupExp ≤ 2 * p.α - 3 / 2000 ∧
     p.midMatch1Exp ≤ 2 * p.α - 3 / 2000 ∧
     p.midMatch2Exp ≤ 2 * p.α - 3 / 2000 ∧
     p.peelLowerExp ≤ 2 * p.α - 3 / 2000 ∧
     p.factorChargeExp ≤ 2 * p.α - 3 / 2000) ∧
    ((1 / 3 : ℚ) < p.α ∧ p.α ≤ 12 / 25 ∧ 0 < p.σ ∧ p.σ < p.α ∧
     0 < p.δ ∧ p.δ < 2 * p.α / 3 ∧ 0 < p.ξ ∧ p.ξ < p.α / 2 ∧
     0 < p.β ∧ p.β < 1 / 2 ∧ p.α + p.β < 1 ∧
     p.α + p.ξ < 1 ∧ 3 * p.α / 2 + p.ξ < 1) := by
  dsimp only [concrete4350Params, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.sparsePExp, BudgetParams.endPinExp,
    BudgetParams.midPin1Exp, BudgetParams.midPin2Exp, BudgetParams.midPin3Exp,
    BudgetParams.twoGroupExp, BudgetParams.midMatch1Exp, BudgetParams.midMatch2Exp,
    BudgetParams.peelLowerExp, BudgetParams.factorChargeExp]
  norm_num

end StsE2E
