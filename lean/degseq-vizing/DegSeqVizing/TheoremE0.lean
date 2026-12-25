module

public import DegSeqVizing.CFR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pin-Free CFR Criterion (`Theorem E₀`, Theorem 4.2)

Proves the complete, end-to-end **Theorem E₀** with exact finite Bernoulli product measure:
for any finite graph `H`, real `ρ ∈ (0, 1/40]`, and `b ≥ max_v (d_H(v) + 2)` with `γ(H) ≥ 2`
satisfying `(A2)` and `(A4)`–`(A9)`, the explicit CFR mixture of uniform singletons (weight `α`)
and the independent Bernoulli(`κ = ρ / (2γ)`) random subset `S₀` (replacing `∅` with `V(H)`,
weight `1 - α`) satisfies `E[p(T; S)] ≤ 2 |T| / γ(H)` for every `T` with `|T| < γ(H)`,
and hence proves exact Vizing's inequality `γ(G) * γ(H) ≤ γ(G □ H)` for **every** finite graph `G`.
-/

@[expose] public section

namespace DegSeqVizing

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### Finite Bernoulli Product Measure on `Finset W` -/

/-- Bernoulli(`κ`) product probability of a subset `A` within a ground finset `B`. -/
def prodProbOn (B : Finset W) (κ : ℝ) (A : Finset W) : ℝ :=
  κ ^ A.card * (1 - κ) ^ (B.card - A.card)

/-- Full Bernoulli(`κ`) product probability of `A : Finset W` on `Finset.univ`. -/
def prodProb (κ : ℝ) (A : Finset W) : ℝ :=
  prodProbOn Finset.univ κ A

omit [DecidableEq W] in
lemma prodProb_nonneg {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (A : Finset W) :
    0 ≤ prodProb κ A := by
  unfold prodProb prodProbOn
  exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

omit [Fintype W] in
lemma sum_prodProbOn_powerset (B : Finset W) (κ : ℝ) :
    ∑ A ∈ B.powerset, prodProbOn B κ A = 1 := by
  induction B using Finset.induction_on with
  | empty =>
    simp [prodProbOn]
  | @insert x B hx ih =>
    have hpow : (insert x B).powerset = B.powerset ∪ B.powerset.image (insert x) := by
      ext A
      simp only [mem_powerset, mem_union, mem_image]
      constructor
      · intro hA
        by_cases hxA : x ∈ A
        · right
          refine ⟨A.erase x, ?_, Finset.insert_erase hxA⟩
          intro y hy
          have hmem := hA (Finset.mem_of_mem_erase hy)
          rcases mem_insert.mp hmem with hyx | hyB
          · subst hyx
            exact absurd hy (Finset.notMem_erase y A)
          · exact hyB
        · left
          intro y hy
          have hmem := hA hy
          rcases mem_insert.mp hmem with rfl | hyB
          · exact absurd hy hxA
          · exact hyB
      · rintro (hA | ⟨A', hA', rfl⟩)
        · exact hA.trans (Finset.subset_insert x B)
        · exact Finset.insert_subset_insert x hA'
    have hdisj : Disjoint B.powerset (B.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases mem_image.mp hA2 with ⟨A', _, rfl⟩
      exact hx (mem_powerset.mp hA1 (mem_insert_self x A'))
    have hinj : Set.InjOn (insert x) (B.powerset : Set (Finset W)) := by
      intro A1 hA1 A2 hA2 heq
      have hx1 : x ∉ A1 := fun h => hx (mem_powerset.mp hA1 h)
      have hx2 : x ∉ A2 := fun h => hx (mem_powerset.mp hA2 h)
      have h1 := congrArg (fun S => S.erase x) heq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∑ A ∈ B.powerset, prodProbOn (insert x B) κ A =
        (1 - κ) * ∑ A ∈ B.powerset, prodProbOn B κ A := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      have hle : A.card ≤ B.card := card_le_card (mem_powerset.mp hA)
      unfold prodProbOn
      rw [card_insert_of_notMem hx, Nat.succ_sub hle, pow_succ]
      ring
    have h2 : ∑ A ∈ B.powerset, prodProbOn (insert x B) κ (insert x A) =
        κ * ∑ A ∈ B.powerset, prodProbOn B κ A := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      have hxA : x ∉ A := fun h => hx (mem_powerset.mp hA h)
      unfold prodProbOn
      rw [card_insert_of_notMem hx, card_insert_of_notMem hxA, Nat.add_sub_add_right, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

lemma sum_prodProb_eq_one (κ : ℝ) : ∑ A : Finset W, prodProb κ A = 1 := by
  have huniv : (Finset.univ : Finset (Finset W)) = (Finset.univ : Finset W).powerset := by
    ext A; simp
  change ∑ A ∈ (Finset.univ : Finset (Finset W)), prodProbOn Finset.univ κ A = 1
  rw [huniv]
  exact sum_prodProbOn_powerset Finset.univ κ

lemma sum_prodProb_disjoint (κ : ℝ) (S : Finset W) :
    (∑ A : Finset W, if Disjoint A S then prodProb κ A else 0) = (1 - κ) ^ S.card := by
  have hfilt : (Finset.univ.filter (fun A : Finset W => Disjoint A S)) =
      (Finset.univ \ S).powerset := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_powerset, Finset.subset_iff, mem_sdiff,
      Finset.disjoint_left]
  rw [← Finset.sum_filter, hfilt]
  have hcard_univ : (Finset.univ : Finset W).card = (Finset.univ \ S).card + S.card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) S
    rw [Finset.univ_inter] at h
    exact h.symm
  have hterm : ∑ A ∈ (Finset.univ \ S).powerset, prodProb κ A =
      (1 - κ) ^ S.card * ∑ A ∈ (Finset.univ \ S).powerset, prodProbOn (Finset.univ \ S) κ A := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hA
    have hle : A.card ≤ (Finset.univ \ S).card := card_le_card (mem_powerset.mp hA)
    unfold prodProb prodProbOn
    have hexp : (Finset.univ : Finset W).card - A.card =
        ((Finset.univ \ S).card - A.card) + S.card := by omega
    rw [hexp, pow_add]
    ring
  rw [hterm, sum_prodProbOn_powerset, mul_one]

lemma sum_prodProb_mem (κ : ℝ) (u : W) :
    (∑ A : Finset W, if u ∈ A then prodProb κ A else 0) = κ := by
  have hsplit : (∑ A : Finset W, if u ∈ A then prodProb κ A else 0) +
      (∑ A : Finset W, if Disjoint A {u} then prodProb κ A else 0) =
      ∑ A : Finset W, prodProb κ A := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hu : u ∈ A <;> simp [hu]
  rw [sum_prodProb_disjoint, sum_prodProb_eq_one, card_singleton, pow_one] at hsplit
  linarith

lemma sum_prodProb_hit_le {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (T : Finset W) :
    (∑ A : Finset W, if ¬ Disjoint A T then prodProb κ A else 0) ≤ (T.card : ℝ) * κ := by
  have hpt : ∀ A : Finset W,
      (if ¬ Disjoint A T then prodProb κ A else 0) ≤
      ∑ u ∈ T, if u ∈ A then prodProb κ A else 0 := by
    intro A
    by_cases hnd : Disjoint A T
    · simp only [hnd, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun u _ => by
        by_cases hu : u ∈ A <;> simp [hu, prodProb_nonneg h0 h1 A]
    · simp only [hnd, not_false_eq_true, ↓reduceIte]
      obtain ⟨u, huA, huT⟩ := Finset.not_disjoint_iff.mp hnd
      have hle := Finset.single_le_sum (f := fun v => if v ∈ A then prodProb κ A else 0)
        (fun v _ => by by_cases hv : v ∈ A <;> simp [hv, prodProb_nonneg h0 h1 A]) huT
      simpa [huA] using hle
  calc (∑ A : Finset W, if ¬ Disjoint A T then prodProb κ A else 0)
      ≤ ∑ A : Finset W, ∑ u ∈ T, if u ∈ A then prodProb κ A else 0 :=
        Finset.sum_le_sum fun A _ => hpt A
    _ = ∑ u ∈ T, ∑ A : Finset W, if u ∈ A then prodProb κ A else 0 := Finset.sum_comm
    _ = ∑ _u ∈ T, κ := Finset.sum_congr rfl fun u _ => sum_prodProb_mem κ u
    _ = (T.card : ℝ) * κ := by simp

lemma sum_prodProb_disjoint_and_hit (κ : ℝ) {T R : Finset W} (hTR : Disjoint T R) :
    (∑ A : Finset W, if Disjoint A T ∧ ¬ Disjoint A R then prodProb κ A else 0) =
      (1 - κ) ^ T.card * (1 - (1 - κ) ^ R.card) := by
  have hsplit :
      (∑ A : Finset W, if Disjoint A T ∧ ¬ Disjoint A R then prodProb κ A else 0) +
      (∑ A : Finset W, if Disjoint A (T ∪ R) then prodProb κ A else 0) =
      (∑ A : Finset W, if Disjoint A T then prodProb κ A else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    simp only [Finset.disjoint_union_right]
    by_cases hT : Disjoint A T <;> by_cases hR : Disjoint A R <;> simp [hT, hR]
  rw [sum_prodProb_disjoint, sum_prodProb_disjoint, card_union_of_disjoint hTR, pow_add] at hsplit
  linarith

/-! ### Elementary Real Bounds -/

private lemma one_sub_pow_le_exp_neg {κ : ℝ} (h1 : κ ≤ 1) (m : ℕ) :
    (1 - κ) ^ m ≤ Real.exp (-(m : ℝ) * κ) := by
  have hnn : 0 ≤ 1 - κ := by linarith
  have hstep : 1 - κ ≤ Real.exp (-κ) := by
    have := Real.add_one_le_exp (-κ)
    linarith
  calc (1 - κ) ^ m
      ≤ (Real.exp (-κ)) ^ m := pow_le_pow_left₀ hnn hstep m
    _ = Real.exp ((m : ℝ) * (-κ)) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp (-(m : ℝ) * κ) := by ring_nf

private lemma one_sub_pow_ge_one_sub_mul {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * κ ≤ (1 - κ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have hnn : 0 ≤ 1 - κ := by linarith
    have hstep : (1 - (m : ℝ) * κ) * (1 - κ) ≤ (1 - κ) ^ m * (1 - κ) :=
      mul_le_mul_of_nonneg_right ih hnn
    rw [pow_succ]
    have hprod : 0 ≤ (m : ℝ) * κ * κ := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) h0) h0
    nlinarith

private lemma exp_neg_four_le : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h4]
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) he1 4
    norm_num at hpow
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) he4

private lemma one_sub_exp_neg_ge_div {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ 1 - Real.exp (-u) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos h1
  have hsub : 1 - 1 / (1 + u) = u / (1 + u) := by
    field_simp; ring
  linarith

private lemma cfr_of_saving_ge_real {ι : Type*} [Fintype ι]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S : ι → Finset W) (w : ι → ℝ) (hw_sum : ∑ i : ι, w i = 1)
    {T : Finset W} (hT : T.card < domNum H)
    (hsave : 2 * (((domNum H - T.card : ℕ) : ℝ)) / (domNum H : ℝ) ≤
      ∑ i : ι, w i * ((2 - cfrPrice H T (S i) : ℕ) : ℝ)) :
    ∑ i : ι, w i * (cfrPrice H T (S i) : ℝ) ≤ 2 * (T.card : ℝ) / (domNum H : ℝ) := by
  have hHpos : (0 : ℝ) < (domNum H : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hT
  have hsub : ((domNum H - T.card : ℕ) : ℝ) = (domNum H : ℝ) - (T.card : ℝ) := by
    exact_mod_cast Nat.cast_sub (le_of_lt hT)
  have hconv : ∑ i : ι, w i * ((2 - cfrPrice H T (S i) : ℕ) : ℝ) =
      2 - ∑ i : ι, w i * (cfrPrice H T (S i) : ℝ) := by
    have heq : ∀ i : ι, ((2 - cfrPrice H T (S i) : ℕ) : ℝ) = 2 - (cfrPrice H T (S i) : ℝ) := by
      intro i
      exact_mod_cast Nat.cast_sub (cfrPrice_le_two H T (S i))
    simp_rw [heq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hconv, hsub] at hsave
  have hsplit : 2 * ((domNum H : ℝ) - (T.card : ℝ)) / (domNum H : ℝ) =
      2 - 2 * (T.card : ℝ) / (domNum H : ℝ) := by
    field_simp
  linarith

/-! ### Main Theorem: Pin-Free `Theorem E₀` -/

set_option maxHeartbeats 600000 in
/-- **Theorem E₀ (Pin-Free CFR Criterion, Theorem 4.2):**
Let `H` be a finite graph with `γ = γ(H) ≥ 2`, `b ≥ max_v (d_H(v) + 2)`, and `ρ ∈ (0, 1/40]`.
If `H` satisfies `(A2)` and `(A4)`–`(A9)`, then `γ(G) * γ(H) ≤ γ(G □ H)` for **every**
finite graph `G`. -/
theorem vizing_of_theorem_E0 [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 40)
    (b : ℕ) (hb_ge : ∀ v : W, bDeg H v ≤ b)
    (hγ_ge2 : 2 ≤ domNum H)
    (hA2 : 80 * (Fintype.card W : ℝ) ≤ (domNum H : ℝ) * (b : ℝ))
    (hA4 : ∀ x y : W, x ≠ y → (6 / 5 : ℝ) * (b : ℝ) ≤ ((closedNbhdSet H {x, y}).card : ℝ))
    (hA5 : ∀ T : Finset W, T.card = domNum H - 1 → 2 ≤ (missedSet H T).card)
    (hA6 : ∀ T : Finset W, 2 ≤ domNum H - T.card →
      ((domNum H - T.card : ℕ) : ℝ) ≤ (domNum H : ℝ) / 5 →
      4 * ((domNum H - T.card : ℕ) : ℝ) / ρ ≤ ((missedSet H T).card : ℝ))
    (hA7 : ∀ T : Finset W, (domNum H : ℝ) / 10 < (T.card : ℝ) →
      (T.card : ℝ) ≤ 4 * (domNum H : ℝ) / 5 →
      8 * (domNum H : ℝ) / ρ ≤ ((missedSet H T).card : ℝ))
    (hA8 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
      (2 * (domNum H : ℝ) / ρ) * Real.log (8 * (domNum H : ℝ) / ρ) ≤ ((missedSet H T).card : ℝ))
    (hA9 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
      (blockedCount H T : ℝ) ≤ (overlapCount H T : ℝ) + ρ * (b : ℝ) * (T.card : ℝ) / 8) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  classical
  set n : ℕ := Fintype.card W
  set γ : ℕ := domNum H
  have hn_pos_nat : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hγ_pos_nat : 0 < γ := by omega
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ_pos_nat
  have hγ_ge2r : (2 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ_ge2
  have hb_pos_nat : 0 < b := by
    obtain ⟨v0⟩ := ‹Nonempty W›
    have := hb_ge v0
    unfold bDeg at this
    omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos_nat

  -- Parameters α = 2(1 - ρ)n / (γb) and κ = ρ / (2γ)
  let α : ℝ := 2 * (1 - ρ) * (n : ℝ) / ((γ : ℝ) * (b : ℝ))
  let κ : ℝ := ρ / (2 * (γ : ℝ))

  have h1mρ : 0 ≤ 1 - ρ := by linarith
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1mρ) hn_pos.le)
      (mul_pos hγ_pos hb_pos).le
  have hα_le : α ≤ 1 / 40 := by
    dsimp only [α]
    rw [div_le_iff₀ (mul_pos hγ_pos hb_pos)]
    nlinarith
  have h1mα_nn : 0 ≤ 1 - α := by linarith
  have h1mα_le : 1 - α ≤ 1 := by linarith
  have h1mα_ge : (39 / 40 : ℝ) ≤ 1 - α := by linarith
  have hκ_pos : 0 < κ := div_pos hρ_pos (by linarith)
  have hκ_nn : 0 ≤ κ := hκ_pos.le
  have hκ_le : κ ≤ 1 := by
    dsimp only [κ]
    rw [div_le_one (by linarith)]
    linarith

  -- Explicit finite column family indexed by W ⊕ Finset W:
  --   inl v  ↦ {v} with weight α / n
  --   inr A  ↦ (if A = ∅ then univ else A) with weight (1 - α) * prodProb κ A
  let S : W ⊕ Finset W → Finset W := fun
    | Sum.inl v => {v}
    | Sum.inr A => if A = ∅ then Finset.univ else A
  let wt : W ⊕ Finset W → ℝ := fun
    | Sum.inl _ => α / (n : ℝ)
    | Sum.inr A => (1 - α) * prodProb κ A

  have hS_ne : ∀ idx, (S idx).Nonempty := by
    rintro (v | A)
    · exact Finset.singleton_nonempty v
    · dsimp only [S]
      split_ifs with hA
      · exact Finset.univ_nonempty
      · exact Finset.ne_empty_iff_nonempty.mp hA
  have hwt_nn : ∀ idx, 0 ≤ wt idx := by
    rintro (v | A)
    · exact div_nonneg hα_nn hn_pos.le
    · exact mul_nonneg h1mα_nn (prodProb_nonneg hκ_nn hκ_le A)
  have hwt_sum : ∑ idx, wt idx = 1 := by
    rw [Fintype.sum_sum_type]
    dsimp only [wt]
    have h1 : ∑ _v : W, α / (n : ℝ) = α := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (n : ℝ) * (α / (n : ℝ)) = α
      field_simp
    have h2 : ∑ A : Finset W, (1 - α) * prodProb κ A = 1 - α := by
      rw [← Finset.mul_sum, sum_prodProb_eq_one, mul_one]
    rw [h1, h2]
    ring

  -- Apply real-weighted CFR!
  apply vizing_of_cfr_real G H S wt hS_ne hwt_nn hwt_sum
  intro T hT_lt

  -- Case 0: T = ∅
  by_cases hT0 : T.card = 0
  · have hTe : T = ∅ := card_eq_zero.mp hT0
    subst hTe
    have hzero : ∑ idx, wt idx * (cfrPrice H ∅ (S idx) : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro idx _
      rw [cfrPrice_empty_row (hS_ne idx), Nat.cast_zero, mul_zero]
    rw [hzero]; simp

  have hT_pos : 1 ≤ T.card := Nat.pos_of_ne_zero hT0

  -- Helper: expand total CFR expectation into singletons + product column S₀
  have hexpand : ∑ idx, wt idx * (cfrPrice H T (S idx) : ℝ) =
      (α / (n : ℝ)) * (∑ v : W, (cfrPrice H T {v} : ℝ)) +
      (1 - α) * (∑ A : Finset W, prodProb κ A * (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) := by
    rw [Fintype.sum_sum_type]
    dsimp only [S, wt]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro A _; ring

  -- Key product-column upper bound: {p(T; S₀(A)) > 0} ⊆ {¬ Disjoint A T} ∪ {Disjoint A R(T)}
  -- (note A = ∅ automatically satisfies Disjoint A R(T), so no separate empty term needed!)
  have hS0_upper :
      (∑ A : Finset W, prodProb κ A * (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) ≤
        2 * (T.card : ℝ) * κ + 2 * Real.exp (-((missedSet H T).card : ℝ) * κ) := by
    have hpt : ∀ A : Finset W,
        prodProb κ A * (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ) ≤
          2 * (if ¬ Disjoint A T then prodProb κ A else 0) +
          2 * (if Disjoint A (missedSet H T) then prodProb κ A else 0) := by
      intro A
      have hp_nn : 0 ≤ prodProb κ A := prodProb_nonneg hκ_nn hκ_le A
      have hc2 : (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ) ≤ 2 := by
        exact_mod_cast cfrPrice_le_two H T _
      by_cases hA0 : A = ∅
      · have hdisjR : Disjoint A (missedSet H T) := by rw [hA0]; exact disjoint_empty_left _
        simp only [hdisjR, ↓reduceIte]
        have hnn1 : 0 ≤ (if ¬ Disjoint A T then prodProb κ A else 0) := by
          by_cases hAT : Disjoint A T <;> simp [hAT, hp_nn]
        nlinarith
      · simp only [hA0, ↓reduceIte] at hc2 ⊢
        by_cases hAT : Disjoint A T
        · by_cases hAR : Disjoint A (missedSet H T)
          · simp only [hAT, hAR, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
            nlinarith
          · have hnotSub : ¬ (A ⊆ closedNbhdSet H T) := by
              intro hsub
              obtain ⟨x, hxA, hxR⟩ := Finset.not_disjoint_iff.mp hAR
              exact (mem_missedSet.mp hxR) (hsub hxA)
            rw [cfrPrice_eq_zero_of hAT.symm hnotSub, Nat.cast_zero, mul_zero]
            simp [hAT, hAR]
        · simp only [hAT, not_false_eq_true, ↓reduceIte]
          have hnn2 : 0 ≤ (if Disjoint A (missedSet H T) then prodProb κ A else 0) := by
            by_cases hAR : Disjoint A (missedSet H T) <;> simp [hAR, hp_nn]
          nlinarith
    have hsum := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => hpt A
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hhit := sum_prodProb_hit_le hκ_nn hκ_le T
    have hmiss : (∑ A : Finset W, if Disjoint A (missedSet H T) then prodProb κ A else 0) ≤
        Real.exp (-((missedSet H T).card : ℝ) * κ) := by
      rw [sum_prodProb_disjoint]
      exact one_sub_pow_le_exp_neg hκ_le _
    linarith

  -- CASE (1): 1 ≤ |T| ≤ γ/10
  by_cases hC1 : (T.card : ℝ) ≤ (γ : ℝ) / 10
  · rw [hexpand]
    -- Singletons via (A9)
    have hsing : (α / (n : ℝ)) * (∑ v : W, (cfrPrice H T {v} : ℝ)) ≤
        2 * (1 - ρ) * (T.card : ℝ) / (γ : ℝ) + ρ * (T.card : ℝ) / (4 * (γ : ℝ)) := by
      have hnat := sum_cfrPrice_singleton_le_overlap H T
      have hq : (∑ v : W, (cfrPrice H T {v} : ℝ)) + (overlapCount H T : ℝ) ≤
          (∑ u ∈ T, (bDeg H u : ℝ)) + (blockedCount H T : ℝ) := by
        exact_mod_cast hnat
      have hb_sum : ∑ u ∈ T, (bDeg H u : ℝ) ≤ (T.card : ℝ) * (b : ℝ) := by
        calc ∑ u ∈ T, (bDeg H u : ℝ)
            ≤ ∑ _u ∈ T, (b : ℝ) := Finset.sum_le_sum fun u _ => by exact_mod_cast hb_ge u
          _ = (T.card : ℝ) * (b : ℝ) := by simp
      have hA9_T := hA9 T hT_pos hC1
      have hraw : ∑ v : W, (cfrPrice H T {v} : ℝ) ≤
          (T.card : ℝ) * (b : ℝ) + ρ * (b : ℝ) * (T.card : ℝ) / 8 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hraw (div_nonneg hα_nn hn_pos.le)
      have hαb : (α / (n : ℝ)) * (b : ℝ) = 2 * (1 - ρ) / (γ : ℝ) := by
        dsimp only [α]; field_simp
      have hrew : (α / (n : ℝ)) * ((T.card : ℝ) * (b : ℝ) + ρ * (b : ℝ) * (T.card : ℝ) / 8) =
          2 * (1 - ρ) * (T.card : ℝ) / (γ : ℝ) +
          (1 - ρ) * (ρ * (T.card : ℝ) / (4 * (γ : ℝ))) := by
        have h1 : (α / (n : ℝ)) * ((T.card : ℝ) * (b : ℝ)) =
            (T.card : ℝ) * ((α / (n : ℝ)) * (b : ℝ)) := by ring
        have h2 : (α / (n : ℝ)) * (ρ * (b : ℝ) * (T.card : ℝ) / 8) =
            (ρ * (T.card : ℝ) / 8) * ((α / (n : ℝ)) * (b : ℝ)) := by ring
        rw [mul_add, h1, h2, hαb]; ring
      rw [hrew] at hmul
      have hterm_nn : 0 ≤ ρ * (T.card : ℝ) / (4 * (γ : ℝ)) :=
        div_nonneg (mul_nonneg hρ_pos.le (Nat.cast_nonneg _)) (by linarith)
      have hdrop : (1 - ρ) * (ρ * (T.card : ℝ) / (4 * (γ : ℝ))) ≤
          1 * (ρ * (T.card : ℝ) / (4 * (γ : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hterm_nn
      linarith
    -- Background via (A8)
    have hexp_le : Real.exp (-((missedSet H T).card : ℝ) * κ) ≤ ρ / (8 * (γ : ℝ)) := by
      have hA8_T := hA8 T hT_pos hC1
      have harg_pos : 0 < 8 * (γ : ℝ) / ρ := div_pos (by linarith) hρ_pos
      have hκ_mul : Real.log (8 * (γ : ℝ) / ρ) ≤ ((missedSet H T).card : ℝ) * κ := by
        have h1 := mul_le_mul_of_nonneg_right hA8_T hκ_nn
        have h2 : (2 * (γ : ℝ) / ρ) * Real.log (8 * (γ : ℝ) / ρ) * κ =
            Real.log (8 * (γ : ℝ) / ρ) := by
          dsimp only [κ]; field_simp
        linarith
      calc Real.exp (-((missedSet H T).card : ℝ) * κ)
          ≤ Real.exp (-Real.log (8 * (γ : ℝ) / ρ)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = (8 * (γ : ℝ) / ρ)⁻¹ := by rw [Real.exp_neg, Real.exp_log harg_pos]
        _ = ρ / (8 * (γ : ℝ)) := by field_simp
    have hbg_nn : 0 ≤ ∑ A : Finset W, prodProb κ A *
        (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ) :=
      Finset.sum_nonneg fun A _ => mul_nonneg (prodProb_nonneg hκ_nn hκ_le A) (Nat.cast_nonneg _)
    have hbg : (1 - α) * (∑ A : Finset W, prodProb κ A *
        (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) ≤
        ρ * (T.card : ℝ) / (γ : ℝ) + ρ / (4 * (γ : ℝ)) := by
      have h1 : (1 - α) * (∑ A : Finset W, prodProb κ A *
          (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) ≤
          1 * (∑ A : Finset W, prodProb κ A *
          (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1mα_le hbg_nn
      have h2 : 2 * (T.card : ℝ) * κ = ρ * (T.card : ℝ) / (γ : ℝ) := by
        dsimp only [κ]; field_simp
      have h3 : 2 * (ρ / (8 * (γ : ℝ))) = ρ / (4 * (γ : ℝ)) := by ring
      linarith
    have hT1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT_pos
    have hcomb : 2 * (1 - ρ) * (T.card : ℝ) / (γ : ℝ) + ρ * (T.card : ℝ) / (4 * (γ : ℝ)) +
        (ρ * (T.card : ℝ) / (γ : ℝ) + ρ / (4 * (γ : ℝ))) ≤ 2 * (T.card : ℝ) / (γ : ℝ) := by
      rw [← sub_nonneg]
      have hrew : 2 * (T.card : ℝ) / (γ : ℝ) -
          (2 * (1 - ρ) * (T.card : ℝ) / (γ : ℝ) + ρ * (T.card : ℝ) / (4 * (γ : ℝ)) +
          (ρ * (T.card : ℝ) / (γ : ℝ) + ρ / (4 * (γ : ℝ)))) =
          ρ * (3 * (T.card : ℝ) - 1) / (4 * (γ : ℝ)) := by
        field_simp; ring
      rw [hrew]
      exact div_nonneg (mul_nonneg hρ_pos.le (by linarith)) (by linarith)
    linarith

  -- CASE (2): γ/10 < |T| ≤ 4γ/5
  by_cases hC2 : (T.card : ℝ) ≤ 4 * (γ : ℝ) / 5
  · have hT_gt : (γ : ℝ) / 10 < (T.card : ℝ) := not_le.mp hC1
    rw [hexpand]
    have hsing : (α / (n : ℝ)) * (∑ v : W, (cfrPrice H T {v} : ℝ)) ≤ 2 * α := by
      have hsum : ∑ v : W, (cfrPrice H T {v} : ℝ) ≤ 2 * (n : ℝ) := by
        calc ∑ v : W, (cfrPrice H T {v} : ℝ)
            ≤ ∑ _v : W, (2 : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast cfrPrice_le_two _ _ _
          _ = 2 * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              change (n : ℝ) * 2 = 2 * (n : ℝ); ring
      calc (α / (n : ℝ)) * (∑ v : W, (cfrPrice H T {v} : ℝ))
          ≤ (α / (n : ℝ)) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsum (div_nonneg hα_nn hn_pos.le)
        _ = 2 * α := by field_simp
    have hbg_nn : 0 ≤ ∑ A : Finset W, prodProb κ A *
        (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ) :=
      Finset.sum_nonneg fun A _ => mul_nonneg (prodProb_nonneg hκ_nn hκ_le A) (Nat.cast_nonneg _)
    have hκT : 2 * (T.card : ℝ) * κ ≤ 1 / 50 := by
      have h1 : 2 * (T.card : ℝ) * κ ≤ 2 * (4 * (γ : ℝ) / 5) * κ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 (by norm_num)) hκ_nn
      have h2 : 2 * (4 * (γ : ℝ) / 5) * κ = (4 / 5) * ρ := by
        dsimp only [κ]; field_simp
      linarith
    have hexp4 : Real.exp (-((missedSet H T).card : ℝ) * κ) ≤ 1 / 16 := by
      have hA7_T := hA7 T hT_gt hC2
      have hge4 : (4 : ℝ) ≤ ((missedSet H T).card : ℝ) * κ := by
        have h1 := mul_le_mul_of_nonneg_right hA7_T hκ_nn
        have h2 : (8 * (γ : ℝ) / ρ) * κ = 4 := by
          dsimp only [κ]; field_simp; ring
        linarith
      calc Real.exp (-((missedSet H T).card : ℝ) * κ)
          ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 16 := exp_neg_four_le
    have hbg : (1 - α) * (∑ A : Finset W, prodProb κ A *
        (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) ≤ 1 / 50 + 2 * (1 / 16) := by
      have h1 : (1 - α) * (∑ A : Finset W, prodProb κ A *
          (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) ≤
          1 * (∑ A : Finset W, prodProb κ A *
          (cfrPrice H T (if A = ∅ then Finset.univ else A) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1mα_le hbg_nn
      linarith
    have hlow : (1 / 5 : ℝ) < 2 * (T.card : ℝ) / (γ : ℝ) := by
      rw [lt_div_iff₀ hγ_pos]; linarith
    linarith

  -- Remaining cases: 4γ/5 < |T| < γ, so 1 ≤ j = γ - |T| ≤ γ/5
  have hT_big : 4 * (γ : ℝ) / 5 < (T.card : ℝ) := not_le.mp hC2
  set j : ℕ := γ - T.card
  have hj_pos : 1 ≤ j := by omega
  have hj_le_fifth : (j : ℝ) ≤ (γ : ℝ) / 5 := by
    have hsub : (j : ℝ) = (γ : ℝ) - (T.card : ℝ) := by exact_mod_cast Nat.cast_sub (le_of_lt hT_lt)
    linarith

  -- Switch to saving form: E[2 - p(T; S)] ≥ 2 j / γ
  apply cfr_of_saving_ge_real H S wt hwt_sum hT_lt
  have hsave_expand :
      ∑ idx, wt idx * ((2 - cfrPrice H T (S idx) : ℕ) : ℝ) =
      (α / (n : ℝ)) * (∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℝ)) +
      (1 - α) * (∑ A : Finset W, prodProb κ A *
        ((2 - cfrPrice H T (if A = ∅ then Finset.univ else A) : ℕ) : ℝ)) := by
    rw [Fintype.sum_sum_type]
    dsimp only [S, wt]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro A _; ring
  rw [hsave_expand]
  have hsing_nn : 0 ≤ (α / (n : ℝ)) * (∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℝ)) :=
    mul_nonneg (div_nonneg hα_nn hn_pos.le) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hbg_nn : 0 ≤ (1 - α) * (∑ A : Finset W, prodProb κ A *
      ((2 - cfrPrice H T (if A = ∅ then Finset.univ else A) : ℕ) : ℝ)) :=
    mul_nonneg h1mα_nn (Finset.sum_nonneg fun A _ =>
      mul_nonneg (prodProb_nonneg hκ_nn hκ_le A) (Nat.cast_nonneg _))

  -- CASE (3): j = 1 (i.e., |T| = γ - 1)
  by_cases hj1 : j = 1
  · have hT_card_eq : T.card = γ - 1 := by omega
    have hR2 : 2 ≤ (missedSet H T).card := hA5 T hT_card_eq
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (missedSet H T).card)
    have hsub : ({x, y} : Finset W) ⊆ missedSet H T := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hx
      · rw [mem_singleton.mp hz']; exact hy
    have hsing_ge : 2 * (j : ℝ) / (γ : ℝ) ≤
        (α / (n : ℝ)) * (∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℝ)) := by
      have h1 : ((closedNbhdSet H {x, y}).card : ℝ) ≤
          ∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℝ) := by
        exact_mod_cast sum_cfrSave_singleton_ge_card_nbhd H hsub
      have h2 := hA4 x y hxy
      have h3 : (α / (n : ℝ)) * ((6 / 5 : ℝ) * (b : ℝ)) =
          2 * (1 - ρ) * (6 / 5 : ℝ) / (γ : ℝ) := by
        dsimp only [α]; field_simp
      have h4 : 2 * (j : ℝ) / (γ : ℝ) ≤ 2 * (1 - ρ) * (6 / 5 : ℝ) / (γ : ℝ) := by
        rw [hj1]; push_cast
        rw [div_le_div_iff_of_pos_right hγ_pos]
        linarith
      have h5 := mul_le_mul_of_nonneg_left (h2.trans h1) (div_nonneg hα_nn hn_pos.le)
      linarith
    linarith

  -- CASE (4): 2 ≤ j ≤ γ/5
  have hj_ge2 : 2 ≤ j := by omega
  set x : ℝ := (j : ℝ) / (γ : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg j) hγ_pos.le
  have hx_le : x ≤ 1 / 5 := by
    dsimp only [x]; rw [div_le_iff₀ hγ_pos]; linarith
  -- Good event: Disjoint A T ∧ ¬ Disjoint A R(T) ⇒ A ≠ ∅ and p(T; A) = 0 (saving = 2)
  have hbg_ge : 2 * (1 - α) * ((1 - κ) ^ T.card * (1 - (1 - κ) ^ (missedSet H T).card)) ≤
      (1 - α) * (∑ A : Finset W, prodProb κ A *
        ((2 - cfrPrice H T (if A = ∅ then Finset.univ else A) : ℕ) : ℝ)) := by
    have hpt : ∀ A : Finset W,
        2 * (if Disjoint A T ∧ ¬ Disjoint A (missedSet H T) then prodProb κ A else 0) ≤
        prodProb κ A * ((2 - cfrPrice H T (if A = ∅ then Finset.univ else A) : ℕ) : ℝ) := by
      intro A
      have hp_nn : 0 ≤ prodProb κ A := prodProb_nonneg hκ_nn hκ_le A
      by_cases hgood : Disjoint A T ∧ ¬ Disjoint A (missedSet H T)
      · simp only [hgood]
        rcases hgood with ⟨hAT, hAR⟩
        have hAne : A ≠ ∅ := by
          intro h0; subst h0; exact hAR (disjoint_empty_left _)
        have hnotSub : ¬ (A ⊆ closedNbhdSet H T) := by
          intro hsub
          obtain ⟨u, huA, huR⟩ := Finset.not_disjoint_iff.mp hAR
          exact (mem_missedSet.mp huR) (hsub huA)
        simp only [hAne, ↓reduceIte]
        rw [cfrPrice_eq_zero_of hAT.symm hnotSub]
        norm_num; ring_nf; exact le_rfl
      · simp only [hgood, ↓reduceIte, mul_zero]
        exact mul_nonneg hp_nn (Nat.cast_nonneg _)
    have hsum := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => hpt A
    rw [← Finset.mul_sum, sum_prodProb_disjoint_and_hit κ (disjoint_self_missedSet H T)] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum h1mα_nn
    linarith
  -- Lower bound (1 - κ)^{|T|} ≥ 79/80
  have hmissT : (79 / 80 : ℝ) ≤ (1 - κ) ^ T.card := by
    have h1 := one_sub_pow_ge_one_sub_mul hκ_nn hκ_le T.card
    have hT_le_γ : (T.card : ℝ) ≤ (γ : ℝ) := by exact_mod_cast le_of_lt hT_lt
    have h2 : (T.card : ℝ) * κ ≤ ρ / 2 := by
      have := mul_le_mul_of_nonneg_right hT_le_γ hκ_nn
      have hγk : (γ : ℝ) * κ = ρ / 2 := by dsimp only [κ]; field_simp
      linarith
    linarith
  -- Lower bound 1 - (1 - κ)^{|R(T)|} ≥ (10/7) * x via (A6) and 1 - e^{-u} ≥ u/(1+u)
  have hhitR : (10 / 7 : ℝ) * x ≤ 1 - (1 - κ) ^ (missedSet H T).card := by
    have hA6_T := hA6 T hj_ge2 hj_le_fifth
    have hκR : 2 * x ≤ ((missedSet H T).card : ℝ) * κ := by
      have h1 := mul_le_mul_of_nonneg_right hA6_T hκ_nn
      have h2 : (4 * (j : ℝ) / ρ) * κ = 2 * x := by
        dsimp only [κ, x]; field_simp; ring
      linarith
    have hpow : (1 - κ) ^ (missedSet H T).card ≤ Real.exp (-(2 * x)) := by
      calc (1 - κ) ^ (missedSet H T).card
          ≤ Real.exp (-((missedSet H T).card : ℝ) * κ) := one_sub_pow_le_exp_neg hκ_le _
        _ ≤ Real.exp (-(2 * x)) := Real.exp_le_exp.mpr (by linarith)
    have hdiv := one_sub_exp_neg_ge_div (u := 2 * x) (by linarith)
    have hlin : (10 / 7 : ℝ) * x ≤ (2 * x) / (1 + 2 * x) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  -- Combine: 2 * (39/40) * (79/80) * (10/7) * x = (61620 / 22400) * x > 2 * x
  have hprod_ge : (79 / 80 : ℝ) * ((10 / 7 : ℝ) * x) ≤
      (1 - κ) ^ T.card * (1 - (1 - κ) ^ (missedSet H T).card) :=
    mul_le_mul hmissT hhitR (by linarith) (pow_nonneg (by linarith) _)
  have hfinal : 2 * x ≤ 2 * (1 - α) * ((1 - κ) ^ T.card * (1 - (1 - κ) ^ (missedSet H T).card)) := by
    have hstep1 : 2 * (39 / 40 : ℝ) * ((79 / 80 : ℝ) * ((10 / 7 : ℝ) * x)) ≤
        2 * (1 - α) * ((1 - κ) ^ T.card * (1 - (1 - κ) ^ (missedSet H T).card)) := by
      apply mul_le_mul _ hprod_ge (by linarith) (by linarith)
      linarith
    linarith
  have htarget : 2 * (j : ℝ) / (γ : ℝ) = 2 * x := by dsimp only [x]; ring
  linarith

end DegSeqVizing
