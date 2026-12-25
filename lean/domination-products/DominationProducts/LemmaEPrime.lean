module

public import DominationProducts.CFR

/-!
# Finite Deterministic Weighted-CFR Core (`Lemma E'`)

Proves the finite, deterministic, zero-probability weighted-CFR core:
given rational `ρ ∈ (0, 1/40]`, integer `J ≥ 1`, and a finite weighted family `𝓕` of
nonempty subsets `S₀ ⊆ V \ W` of total weight `1` satisfying `(E1)`–`(E5)` and `(S1)`–`(S4)`,
the explicit mixture of singletons, one-at-a-time pin columns `{w} ∪ (S₀ \ T^w)`, and
background columns `S₀` satisfies the weighted CFR condition, and hence proves
exact Vizing's inequality `γ(G) * γ(H) ≤ γ(G □ H)` for **every** finite graph `G`!
-/

@[expose] public section

namespace DominationProducts

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Degree-plus-two quantity $b_v = d_H(v) + 2$ . -/
def bDeg (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) : ℕ :=
  (openNbhd H v).card + 2

/-- Set of pins $W_{\mathrm{pin}}$: all vertices $w$ such that $R_H(T) = \{w\}$ for some
$T$ with $|T| = \gamma(H) - 1$. -/
noncomputable def pinSet (H : SimpleGraph W) [DecidableRel H.Adj] : Finset W := by
  classical
  exact Finset.univ.filter (fun w : W =>
    ∃ T : Finset W, T.card = domNum H - 1 ∧ missedSet H T = {w})

/-- Pin union $T^w = \bigcup \{T : |T| = \gamma(H) - 1 \land R_H(T) = \{w\}\}$. -/
noncomputable def pinUnion (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) : Finset W := by
  classical
  exact (Finset.univ.powerset.filter (fun T : Finset W =>
    T.card = domNum H - 1 ∧ missedSet H T = {w})).biUnion id

lemma mem_pinSet_of_missed_eq_singleton {H : SimpleGraph W} [DecidableRel H.Adj]
    {T : Finset W} {w : W} (hcard : T.card = domNum H - 1) (hmiss : missedSet H T = {w}) :
    w ∈ pinSet H := by
  classical
  exact mem_filter.mpr ⟨mem_univ w, ⟨T, hcard, hmiss⟩⟩

lemma subset_pinUnion_of_missed_eq_singleton {H : SimpleGraph W} [DecidableRel H.Adj]
    {T : Finset W} {w : W} (hcard : T.card = domNum H - 1) (hmiss : missedSet H T = {w}) :
    T ⊆ pinUnion H w := by
  classical
  intro u hu
  unfold pinUnion
  rw [mem_biUnion]
  exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ T), hcard, hmiss⟩, hu⟩

/-- Helper: weighted expected saving `2 - E[p(T; S)]` is equivalent to `E[p(T; S)] ≤ 2|T|/γ`. -/
private lemma cfr_of_saving_ge {ι : Type*} [Fintype ι]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S : ι → Finset W) (w : ι → ℚ) (hw_sum : ∑ i : ι, w i = 1)
    {T : Finset W} (hT : T.card < domNum H)
    (hsave : 2 * (((domNum H - T.card : ℕ) : ℚ)) / (domNum H : ℚ) ≤
      ∑ i : ι, w i * ((2 - cfrPrice H T (S i) : ℕ) : ℚ)) :
    ∑ i : ι, w i * (cfrPrice H T (S i) : ℚ) ≤ 2 * (T.card : ℚ) / (domNum H : ℚ) := by
  have hHpos : (0 : ℚ) < (domNum H : ℚ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hT
  have hsub : ((domNum H - T.card : ℕ) : ℚ) = (domNum H : ℚ) - (T.card : ℚ) := by
    exact_mod_cast Nat.cast_sub (le_of_lt hT)
  have hconv : ∑ i : ι, w i * ((2 - cfrPrice H T (S i) : ℕ) : ℚ) =
      2 - ∑ i : ι, w i * (cfrPrice H T (S i) : ℚ) := by
    have heq : ∀ i : ι, ((2 - cfrPrice H T (S i) : ℕ) : ℚ) = 2 - (cfrPrice H T (S i) : ℚ) := by
      intro i
      exact_mod_cast Nat.cast_sub (cfrPrice_le_two H T (S i))
    simp_rw [heq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hconv, hsub] at hsave
  have hsplit : 2 * ((domNum H : ℚ) - (T.card : ℚ)) / (domNum H : ℚ) =
      2 - 2 * (T.card : ℚ) / (domNum H : ℚ) := by
    field_simp
  linarith

set_option maxHeartbeats 800000 in
/-- **Finite Deterministic Weighted-CFR Core (`Lemma E'`):**
Constructs the explicit rational-weighted CFR column family (singletons + pin columns +
background `S₀`) and verifies `∑ w_i p(T; S_i) ≤ 2|T|/γ(H)` for every `T` with `|T| < γ(H)`,
immediately yielding `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`. -/
theorem vizing_of_lemma_E_prime {ι₀ : Type*} [Fintype ι₀] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (ρ : ℚ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 40)
    (J b : ℕ) (_hJ : 1 ≤ J)
    (hb_ge : ∀ v : W, bDeg H v ≤ b)
    (hE1 : ∀ v : W, (1 - ρ) * (b : ℚ) ≤ (bDeg H v : ℚ))
    (hE2 : 80 * Fintype.card W ≤ domNum H * b)
    (hE3 : ((pinSet H).card : ℚ) ≤ (domNum H : ℚ) / (80 * ρ))
    (hE4 : ∀ (j : ℕ), 1 ≤ j → j ≤ J → ∀ R' : Finset W, R'.card = 2 * j →
      (6 / 5 : ℚ) * (j : ℚ) * (b : ℚ) ≤ ((closedNbhdSet H R').card : ℚ))
    (hE5 : ∀ T : Finset W, 2 ≤ domNum H - T.card → domNum H - T.card ≤ J →
      2 * (domNum H - T.card) ≤ (missedSet H T).card)
    (S₀ : ι₀ → Finset W) (μ : ι₀ → ℚ)
    (hS₀_ne : ∀ i, (S₀ i).Nonempty)
    (hS₀_disjW : ∀ i, Disjoint (S₀ i) (pinSet H))
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : ∑ i : ι₀, μ i = 1)
    (hS1 : ∀ u : W, u ∉ pinSet H →
      (∑ i : ι₀, if u ∈ S₀ i then μ i else 0) ≤ ρ / (domNum H : ℚ))
    (hS2 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℚ) ≤ (domNum H : ℚ) / 10 →
      let α : ℚ := 2 * (1 - ρ) * (Fintype.card W : ℚ) / ((domNum H : ℚ) * (b : ℚ))
      let π : W → ℚ := fun w => 1 / (domNum H : ℚ) - α * (bDeg H w : ℚ) / (2 * (Fintype.card W : ℚ))
      (α / (Fintype.card W : ℚ)) * ((blockedCount H T : ℚ) - (overlapCount H T : ℚ)) +
        2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) +
        2 * (∑ w ∈ pinSet H, if w ∈ closedNbhdSet H T then
          π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0)
          else 0) ≤ 0)
    (hS3 : ∀ T : Finset W, (domNum H : ℚ) / 10 < (T.card : ℚ) →
      (T.card : ℚ) ≤ 4 * (domNum H : ℚ) / 5 →
      (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) ≤ 1 / 50)
    (hS4 : ∀ T : Finset W, J < domNum H - T.card →
      ((domNum H - T.card : ℕ) : ℚ) ≤ (domNum H : ℚ) / 5 →
      (19 / 20 : ℚ) * (∑ i : ι₀, if Disjoint (S₀ i) T ∧ ¬ (S₀ i ⊆ closedNbhdSet H T) then μ i else 0) +
        (1 - ρ) * (ρ / (domNum H : ℚ)) * (((missedSet H T ∩ pinSet H).card : ℚ)) ≥
        ((domNum H - T.card : ℕ) : ℚ) / (domNum H : ℚ)) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  classical
  set n : ℕ := Fintype.card W
  set γ : ℕ := domNum H
  have hn_pos_nat : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos_nat
  have hγ_pos_nat : 0 < γ := domNum_pos H
  have hγ_pos : (0 : ℚ) < (γ : ℚ) := by exact_mod_cast hγ_pos_nat
  have hb_pos_nat : 0 < b := by
    obtain ⟨v0⟩ := ‹Nonempty W›
    have := hb_ge v0
    unfold bDeg at this
    omega
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb_pos_nat
  have hE2q : 80 * (n : ℚ) ≤ (γ : ℚ) * (b : ℚ) := by exact_mod_cast hE2

  -- Define α, π_w, and background weight w₀
  let α : ℚ := 2 * (1 - ρ) * (n : ℚ) / ((γ : ℚ) * (b : ℚ))
  let π : W → ℚ := fun w => 1 / (γ : ℚ) - α * (bDeg H w : ℚ) / (2 * (n : ℚ))
  let w₀ : ℚ := 1 - α - ∑ w ∈ pinSet H, π w

  have h1mρ : 0 ≤ 1 - ρ := by linarith
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1mρ) hn_pos.le) (mul_pos hγ_pos hb_pos).le
  have hα_le : α ≤ 1 / 40 := by
    dsimp only [α]
    rw [div_le_iff₀ (mul_pos hγ_pos hb_pos)]
    nlinarith
  have hπ_bounds : ∀ w : W, ρ / (γ : ℚ) ≤ π w ∧ π w ≤ 2 * ρ / (γ : ℚ) := by
    intro w
    have hbw_le : (bDeg H w : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb_ge w
    have hbw_ge : (1 - ρ) * (b : ℚ) ≤ (bDeg H w : ℚ) := hE1 w
    have hπ_simp : π w = (1 - (1 - ρ) * ((bDeg H w : ℚ) / (b : ℚ))) / (γ : ℚ) := by
      dsimp only [π, α]
      field_simp
    rw [hπ_simp]
    have hrat_le : (bDeg H w : ℚ) / (b : ℚ) ≤ 1 := (div_le_one hb_pos).mpr hbw_le
    have hrat_ge : 1 - ρ ≤ (bDeg H w : ℚ) / (b : ℚ) := (le_div_iff₀ hb_pos).mpr hbw_ge
    constructor
    · rw [div_le_div_iff_of_pos_right hγ_pos]
      nlinarith
    · rw [div_le_div_iff_of_pos_right hγ_pos]
      nlinarith
  have hπ_nn : ∀ w : W, 0 ≤ π w := fun w => le_trans (div_nonneg hρ_pos.le hγ_pos.le) (hπ_bounds w).1
  have hsum_π_le : ∑ w ∈ pinSet H, π w ≤ 1 / 40 := by
    calc ∑ w ∈ pinSet H, π w
        ≤ ∑ _w ∈ pinSet H, (2 * ρ / (γ : ℚ)) := Finset.sum_le_sum fun w _ => (hπ_bounds w).2
      _ = ((pinSet H).card : ℚ) * (2 * ρ / (γ : ℚ)) := by simp
      _ ≤ ((γ : ℚ) / (80 * ρ)) * (2 * ρ / (γ : ℚ)) := by
          apply mul_le_mul_of_nonneg_right hE3 (div_nonneg (by linarith) hγ_pos.le)
      _ = 1 / 40 := by field_simp; ring
  have hw₀_ge : (19 / 20 : ℚ) ≤ w₀ := by
    dsimp only [w₀]; linarith
  have hw₀_nn : 0 ≤ w₀ := by linarith
  have hw₀_le_one : w₀ ≤ 1 := by
    dsimp only [w₀]
    have : 0 ≤ ∑ w ∈ pinSet H, π w := Finset.sum_nonneg fun w _ => hπ_nn w
    linarith

  -- Build the combined finite weighted CFR family on ι := W ⊕ (W × ι₀) ⊕ ι₀
  let S : W ⊕ (W × ι₀) ⊕ ι₀ → Finset W := fun
    | Sum.inl v => {v}
    | Sum.inr (Sum.inl (w, i)) => insert w (S₀ i \ pinUnion H w)
    | Sum.inr (Sum.inr i) => S₀ i
  let wt : W ⊕ (W × ι₀) ⊕ ι₀ → ℚ := fun
    | Sum.inl _ => α / (n : ℚ)
    | Sum.inr (Sum.inl (w, i)) => if w ∈ pinSet H then π w * μ i else 0
    | Sum.inr (Sum.inr i) => w₀ * μ i

  have hS_ne : ∀ idx, (S idx).Nonempty := by
    rintro (v | ⟨w, i⟩ | i)
    · exact Finset.singleton_nonempty v
    · exact Finset.insert_nonempty w _
    · exact hS₀_ne i
  have hwt_nn : ∀ idx, 0 ≤ wt idx := by
    rintro (v | ⟨w, i⟩ | i)
    · exact div_nonneg hα_nn hn_pos.le
    · dsimp only [wt]; split_ifs
      · exact mul_nonneg (hπ_nn w) (hμ_nn i)
      · exact le_rfl
    · exact mul_nonneg hw₀_nn (hμ_nn i)
  have hwt_sum : ∑ idx, wt idx = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    dsimp only [wt]
    have h1 : ∑ _v : W, α / (n : ℚ) = α := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (n : ℚ) * (α / (n : ℚ)) = α
      field_simp
    have h2 : ∑ w : W, ∑ i : ι₀, (if w ∈ pinSet H then π w * μ i else 0) =
        ∑ w ∈ pinSet H, π w := by
      have hinner : ∀ w : W, (∑ i : ι₀, if w ∈ pinSet H then π w * μ i else 0) =
          if w ∈ pinSet H then π w else 0 := by
        intro w
        split_ifs
        · rw [← Finset.mul_sum, hμ_sum, mul_one]
        · simp
      simp_rw [hinner, ← Finset.sum_filter]
      congr 1; ext w; simp
    have h3 : ∑ i : ι₀, w₀ * μ i = w₀ := by
      rw [← Finset.mul_sum, hμ_sum, mul_one]
    rw [h1, h2, h3]
    dsimp only [w₀]; ring

  -- Useful union bound on μ{S₀ ∩ T ≠ ∅} for ANY T
  have hS₀_hit_bound : ∀ T : Finset W,
      (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) ≤
        ((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ)) := by
    intro T
    have hpt : ∀ i : ι₀, (if ¬ Disjoint (S₀ i) T then μ i else 0) ≤
        ∑ u ∈ T \ pinSet H, if u ∈ S₀ i then μ i else 0 := by
      intro i
      by_cases hnd : Disjoint (S₀ i) T
      · simp only [hnd, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun u _ => by by_cases hu : u ∈ S₀ i <;> simp [hu, hμ_nn i]
      · simp only [hnd, not_false_eq_true, ↓reduceIte]
        obtain ⟨u, huS, huT⟩ := Finset.not_disjoint_iff.mp hnd
        have huW : u ∉ pinSet H := Finset.disjoint_left.mp (hS₀_disjW i) huS
        have humem : u ∈ T \ pinSet H := mem_sdiff.mpr ⟨huT, huW⟩
        have hle := Finset.single_le_sum (f := fun v => if v ∈ S₀ i then μ i else 0)
          (fun v _ => by by_cases hv : v ∈ S₀ i <;> simp [hv, hμ_nn i]) humem
        simpa [huS] using hle
    calc (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)
        ≤ ∑ i : ι₀, ∑ u ∈ T \ pinSet H, if u ∈ S₀ i then μ i else 0 :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = ∑ u ∈ T \ pinSet H, ∑ i : ι₀, if u ∈ S₀ i then μ i else 0 := Finset.sum_comm
      _ ≤ ∑ _u ∈ T \ pinSet H, (ρ / (γ : ℚ)) :=
          Finset.sum_le_sum fun u hu => hS1 u (mem_sdiff.mp hu).2
      _ = ((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ)) := by simp

  -- Apply rational-weighted CFR!
  apply vizing_of_cfr_rat G H S wt hS_ne hwt_nn hwt_sum
  intro T hT_lt

  -- Case 0: T = ∅
  by_cases hT0 : T.card = 0
  · have hTe : T = ∅ := card_eq_zero.mp hT0
    subst hTe
    have hzero : ∑ idx, wt idx * (cfrPrice H ∅ (S idx) : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro idx _
      rw [cfrPrice_empty_row (hS_ne idx), Nat.cast_zero, mul_zero]
    rw [hzero]; simp

  have hT_pos : 1 ≤ T.card := Nat.pos_of_ne_zero hT0

  -- Helper: expand total CFR expectation into 3 parts (singletons + pin cols + S₀)
  have hexpand : ∑ idx, wt idx * (cfrPrice H T (S idx) : ℚ) =
      (α / (n : ℚ)) * (∑ v : W, (cfrPrice H T {v} : ℚ)) +
      (∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)) +
      w₀ * (∑ i : ι₀, μ i * (cfrPrice H T (S₀ i) : ℚ)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    dsimp only [S, wt]
    have h1 : (∑ v : W, α / (n : ℚ) * (cfrPrice H T {v} : ℚ)) =
        (α / (n : ℚ)) * ∑ v : W, (cfrPrice H T {v} : ℚ) := by
      rw [Finset.mul_sum]
    have h2 : (∑ w : W, ∑ i : ι₀, (if w ∈ pinSet H then π w * μ i else 0) *
        (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)) =
        ∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ) := by
      have hinner : ∀ w : W,
          (∑ i : ι₀, (if w ∈ pinSet H then π w * μ i else 0) *
            (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)) =
          if w ∈ pinSet H then
            π w * ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)
          else 0 := by
        intro w
        split_ifs
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _; ring
        · simp
      simp_rw [hinner, ← Finset.sum_filter]
      congr 1; ext w; simp
    have h3 : (∑ i : ι₀, w₀ * μ i * (cfrPrice H T (S₀ i) : ℚ)) =
        w₀ * ∑ i : ι₀, μ i * (cfrPrice H T (S₀ i) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [h1, h2, h3]
    ring

  -- CASE (1): 1 ≤ |T| ≤ γ/10
  by_cases hC1 : (T.card : ℚ) ≤ (γ : ℚ) / 10
  · rw [hexpand]
    -- Step 1a: singleton bound via overlap
    have hsing : (α / (n : ℚ)) * (∑ v : W, (cfrPrice H T {v} : ℚ)) ≤
        (α / (n : ℚ)) * (∑ u ∈ T, (bDeg H u : ℚ)) +
        (α / (n : ℚ)) * ((blockedCount H T : ℚ) - (overlapCount H T : ℚ)) := by
      have hnat := sum_cfrPrice_singleton_le_overlap H T
      have hq : (∑ v : W, (cfrPrice H T {v} : ℚ)) + (overlapCount H T : ℚ) ≤
          (∑ u ∈ T, (bDeg H u : ℚ)) + (blockedCount H T : ℚ) := by
        unfold bDeg
        exact_mod_cast hnat
      have hdiff : (∑ v : W, (cfrPrice H T {v} : ℚ)) ≤
          (∑ u ∈ T, (bDeg H u : ℚ)) + ((blockedCount H T : ℚ) - (overlapCount H T : ℚ)) := by
        linarith
      nlinarith [div_nonneg hα_nn hn_pos.le]

    -- Step 1b: bound pin columns for w ∈ pinSet H
    have hpin_term : ∀ w ∈ pinSet H,
        π w * (∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)) ≤
        (if w ∈ T then 2 * π w else
          2 * π w * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)) +
        (if w ∈ closedNbhdSet H T then
          2 * π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0)
        else 0) := by
      intro w hw
      by_cases hwT : w ∈ T
      · simp only [hwT, ↓reduceIte]
        have hle2 : ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ) ≤ 2 := by
          calc ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)
              ≤ ∑ i : ι₀, μ i * 2 := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (by exact_mod_cast cfrPrice_le_two _ _ _) (hμ_nn i)
            _ = 2 := by rw [← Finset.sum_mul, hμ_sum, one_mul]
        have hnn_extra : 0 ≤ (if w ∈ closedNbhdSet H T then
            2 * π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0)
          else 0) := by
          split_ifs
          · exact mul_nonneg (mul_nonneg (by norm_num) (hπ_nn w))
              (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hμ_nn i; exact le_rfl])
          · exact le_rfl
        nlinarith [hπ_nn w]
      · simp only [hwT, ↓reduceIte]
        have hpt : ∀ i : ι₀,
            μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ) ≤
            2 * (if ¬ Disjoint (S₀ i) T then μ i else 0) +
            2 * (if w ∈ closedNbhdSet H T then
              (if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0) else 0) := by
          intro i
          by_cases hnd : Disjoint (S₀ i) T
          · simp only [hnd, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
            have hdisj_col : Disjoint T (insert w (S₀ i \ pinUnion H w)) := by
              rw [Finset.disjoint_insert_right]
              exact ⟨hwT, (hnd.symm).mono_right Finset.sdiff_subset⟩
            by_cases hsub_col : insert w (S₀ i \ pinUnion H w) ⊆ closedNbhdSet H T
            · have hwNT : w ∈ closedNbhdSet H T := hsub_col (mem_insert_self w _)
              have hSsub : S₀ i \ pinUnion H w ⊆ closedNbhdSet H T :=
                (Finset.subset_insert w _).trans hsub_col
              simp only [hwNT, hSsub, ↓reduceIte]
              have hp2 : (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ) ≤ 2 := by
                exact_mod_cast cfrPrice_le_two _ _ _
              nlinarith [hμ_nn i]
            · rw [cfrPrice_eq_zero_of hdisj_col hsub_col, Nat.cast_zero, mul_zero]
              split_ifs <;> linarith [hμ_nn i]
          · simp only [hnd, not_false_eq_true, ↓reduceIte]
            have hp2 : (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ) ≤ 2 := by
              exact_mod_cast cfrPrice_le_two _ _ _
            have hnn2 : 0 ≤ (if w ∈ closedNbhdSet H T then
                (if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0) else 0) := by
              split_ifs <;> [exact hμ_nn i; exact le_rfl; exact le_rfl]
            nlinarith [hμ_nn i]
        have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
        have hmul := mul_le_mul_of_nonneg_left hsum_i (hπ_nn w)
        by_cases hwNT : w ∈ closedNbhdSet H T
        · simp only [hwNT, ↓reduceIte] at hmul ⊢
          linarith
        · simp only [hwNT, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero] at hmul ⊢
          linarith

    -- Step 1c: bound background column S₀
    have hbg_term :
        w₀ * (∑ i : ι₀, μ i * (cfrPrice H T (S₀ i) : ℚ)) ≤
        2 * w₀ * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) +
        2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) := by
      have hpt : ∀ i : ι₀,
          μ i * (cfrPrice H T (S₀ i) : ℚ) ≤
          2 * (if ¬ Disjoint (S₀ i) T then μ i else 0) +
          2 * (if S₀ i ⊆ closedNbhdSet H T then μ i else 0) := by
        intro i
        by_cases hnd : Disjoint (S₀ i) T
        · simp only [hnd, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
          by_cases hsub : S₀ i ⊆ closedNbhdSet H T
          · simp only [hsub, ↓reduceIte]
            have hp2 : (cfrPrice H T (S₀ i) : ℚ) ≤ 2 := by exact_mod_cast cfrPrice_le_two _ _ _
            nlinarith [hμ_nn i]
          · rw [cfrPrice_eq_zero_of hnd.symm hsub, Nat.cast_zero, mul_zero]
            simp [hsub]
        · simp only [hnd, not_false_eq_true, ↓reduceIte]
          have hp2 : (cfrPrice H T (S₀ i) : ℚ) ≤ 2 := by exact_mod_cast cfrPrice_le_two _ _ _
          have hnn : 0 ≤ (if S₀ i ⊆ closedNbhdSet H T then μ i else 0) := by
            split_ifs <;> [exact hμ_nn i; exact le_rfl]
          nlinarith [hμ_nn i]
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
      have hmul := mul_le_mul_of_nonneg_left hsum_i hw₀_nn
      have hsub_nn : 0 ≤ ∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hμ_nn i; exact le_rfl]
      nlinarith [hw₀_le_one]

    -- Combine Step 1b sums over pinSet H
    have hpin_sum := Finset.sum_le_sum hpin_term
    rw [Finset.sum_add_distrib] at hpin_sum
    have hpin_split :
        (∑ w ∈ pinSet H, if w ∈ T then 2 * π w else
          2 * π w * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)) =
        (∑ w ∈ T ∩ pinSet H, 2 * π w) +
        (∑ w ∈ pinSet H \ T, π w) * (2 * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)) := by
      have hA : (∑ w ∈ pinSet H, if w ∈ T then 2 * π w else
          2 * π w * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)) =
          (∑ w ∈ pinSet H, if w ∈ T then 2 * π w else 0) +
          (∑ w ∈ pinSet H, if w ∉ T then
            2 * π w * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w _; by_cases hwT : w ∈ T <;> simp [hwT]
      rw [hA]
      congr 1
      · rw [← Finset.sum_filter]
        congr 1; ext w; simp [and_comm]
      · rw [← Finset.sum_filter, Finset.sum_mul]
        have hf : (pinSet H).filter (fun w => w ∉ T) = pinSet H \ T := by ext w; simp [mem_sdiff]
        rw [hf]
        apply Finset.sum_congr rfl
        intro w _; ring

    have hwt_hit_le_one : (∑ w ∈ pinSet H \ T, π w) + w₀ ≤ 1 := by
      have hsub : ∑ w ∈ pinSet H \ T, π w ≤ ∑ w ∈ pinSet H, π w :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w _ _ => hπ_nn w
      dsimp only [w₀]; linarith
    have hhit_nn : 0 ≤ ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0 :=
      Finset.sum_nonneg fun i _ => by by_cases h : Disjoint (S₀ i) T <;> simp [h, hμ_nn i]

    -- Use (S2) to absorb blocked-overlap + N[T] terms
    have hS2_T := hS2 T hT_pos hC1
    have hS2_eq :
        (∑ w ∈ pinSet H, if w ∈ closedNbhdSet H T then
          2 * π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0)
          else 0) =
        2 * (∑ w ∈ pinSet H, if w ∈ closedNbhdSet H T then
          π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0)
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _; split_ifs <;> ring

    -- Vertex-by-vertex budget: each u ∈ T gets charged ≤ 2/γ!
    have hT_budget :
        (α / (n : ℚ)) * (∑ u ∈ T, (bDeg H u : ℚ)) +
        (∑ w ∈ T ∩ pinSet H, 2 * π w) +
        2 * (((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ))) ≤
        2 * (T.card : ℚ) / (γ : ℚ) := by
      have hsplitT : ∑ u ∈ T, (bDeg H u : ℚ) =
          (∑ w ∈ T ∩ pinSet H, (bDeg H w : ℚ)) + (∑ u ∈ T \ pinSet H, (bDeg H u : ℚ)) := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2)]
        congr 1; ext x; by_cases hx : x ∈ pinSet H <;> simp
      rw [hsplitT, mul_add]
      have hW_part : (α / (n : ℚ)) * (∑ w ∈ T ∩ pinSet H, (bDeg H w : ℚ)) +
          (∑ w ∈ T ∩ pinSet H, 2 * π w) =
          ((T ∩ pinSet H).card : ℚ) * (2 / (γ : ℚ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have hterm : ∀ w ∈ T ∩ pinSet H,
            (α / (n : ℚ)) * (bDeg H w : ℚ) + 2 * π w = 2 / (γ : ℚ) := by
          intro w _
          dsimp only [π]
          field_simp; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hNW_part : (α / (n : ℚ)) * (∑ u ∈ T \ pinSet H, (bDeg H u : ℚ)) +
          2 * (((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ))) ≤
          ((T \ pinSet H).card : ℚ) * (2 / (γ : ℚ)) := by
        have hsum_le : ∑ u ∈ T \ pinSet H, (bDeg H u : ℚ) ≤
            ((T \ pinSet H).card : ℚ) * (b : ℚ) := by
          calc ∑ u ∈ T \ pinSet H, (bDeg H u : ℚ)
              ≤ ∑ _u ∈ T \ pinSet H, (b : ℚ) :=
                Finset.sum_le_sum fun u _ => by exact_mod_cast hb_ge u
            _ = ((T \ pinSet H).card : ℚ) * (b : ℚ) := by simp
        have hαb : (α / (n : ℚ)) * (b : ℚ) = 2 * (1 - ρ) / (γ : ℚ) := by
          dsimp only [α]; field_simp
        have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hα_nn hn_pos.le)
        have hre : (α / (n : ℚ)) * (((T \ pinSet H).card : ℚ) * (b : ℚ)) =
            ((T \ pinSet H).card : ℚ) * (2 * (1 - ρ) / (γ : ℚ)) := by
          rw [← mul_assoc, mul_comm (α / (n : ℚ)), mul_assoc, hαb]
        rw [hre] at hmul
        have hrhs : ((T \ pinSet H).card : ℚ) * (2 * (1 - ρ) / (γ : ℚ)) +
            2 * (((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ))) =
            ((T \ pinSet H).card : ℚ) * (2 / (γ : ℚ)) := by ring
        linarith
      have hcardT : ((T ∩ pinSet H).card : ℚ) + ((T \ pinSet H).card : ℚ) = (T.card : ℚ) := by
        exact_mod_cast Finset.card_inter_add_card_sdiff T (pinSet H)
      have hcomb : ((T ∩ pinSet H).card : ℚ) * (2 / (γ : ℚ)) +
          ((T \ pinSet H).card : ℚ) * (2 / (γ : ℚ)) = 2 * (T.card : ℚ) / (γ : ℚ) := by
        rw [← add_mul, hcardT]; ring
      linarith

    have hhit_le := hS₀_hit_bound T
    have hhit_comb :
        (∑ w ∈ pinSet H \ T, π w) * (2 * ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) +
        2 * w₀ * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) ≤
        2 * (((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ))) := by
      have hfac :
          (∑ w ∈ pinSet H \ T, π w) * (2 * ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) +
          2 * w₀ * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) =
          ((∑ w ∈ pinSet H \ T, π w) + w₀) * (2 * ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) := by
        ring
      rw [hfac]
      have h1 : ((∑ w ∈ pinSet H \ T, π w) + w₀) * (2 * ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) ≤
          1 * (2 * ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) :=
        mul_le_mul_of_nonneg_right hwt_hit_le_one (mul_nonneg (by norm_num) hhit_nn)
      have h2 : 1 * (2 * ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) ≤
          2 * (((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ))) := by
        linarith only [hhit_le]
      exact h1.trans h2
    have hS2_T' :
        (α / (n : ℚ)) * ((blockedCount H T : ℚ) - (overlapCount H T : ℚ)) +
        2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) +
        (∑ w ∈ pinSet H, if w ∈ closedNbhdSet H T then
          2 * π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0)
          else 0) ≤ 0 := by
      rw [hS2_eq]
      exact hS2_T
    let A_sing := (α / (n : ℚ)) * (∑ u ∈ T, (bDeg H u : ℚ))
    let A_blk := (α / (n : ℚ)) * ((blockedCount H T : ℚ) - (overlapCount H T : ℚ))
    let A_pinT := ∑ w ∈ T ∩ pinSet H, 2 * π w
    let A_pinH := (∑ w ∈ pinSet H \ T, π w) * (2 * ∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)
    let A_pinN := ∑ w ∈ pinSet H, if w ∈ closedNbhdSet H T then
        2 * π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0) else 0
    let A_bgH := 2 * w₀ * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)
    let A_bgN := 2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0)
    have hcomb1 : (α / (n : ℚ)) * (∑ v : W, (cfrPrice H T {v} : ℚ)) +
        (∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)) +
        w₀ * (∑ i : ι₀, μ i * (cfrPrice H T (S₀ i) : ℚ)) ≤
        (A_sing + A_blk) + ((A_pinT + A_pinH) + A_pinN) + (A_bgH + A_bgN) := by
      have hpin_sum' : (∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)) ≤
          (A_pinT + A_pinH) + A_pinN := by
        rw [← hpin_split]; exact hpin_sum
      exact add_le_add (add_le_add hsing hpin_sum') hbg_term
    have hcomb2 : (A_sing + A_blk) + ((A_pinT + A_pinH) + A_pinN) + (A_bgH + A_bgN) =
        (A_sing + A_pinT + (A_pinH + A_bgH)) + (A_blk + A_bgN + A_pinN) := by ring
    have hcomb3 : A_sing + A_pinT + (A_pinH + A_bgH) ≤ 2 * (T.card : ℚ) / (γ : ℚ) :=
      (add_le_add le_rfl hhit_comb).trans hT_budget
    have hcomb4 : (A_sing + A_pinT + (A_pinH + A_bgH)) + (A_blk + A_bgN + A_pinN) ≤
        2 * (T.card : ℚ) / (γ : ℚ) + 0 := add_le_add hcomb3 hS2_T'
    rw [add_zero] at hcomb4
    exact hcomb1.trans (hcomb2 ▸ hcomb4)

  -- CASE (2): γ/10 < |T| ≤ 4γ/5
  by_cases hC2 : (T.card : ℚ) ≤ 4 * (γ : ℚ) / 5
  · have hT_gt : (γ : ℚ) / 10 < (T.card : ℚ) := not_le.mp hC1
    rw [hexpand]
    have h1 : (α / (n : ℚ)) * (∑ v : W, (cfrPrice H T {v} : ℚ)) ≤ 2 * α := by
      have hsum : ∑ v : W, (cfrPrice H T {v} : ℚ) ≤ 2 * (n : ℚ) := by
        calc ∑ v : W, (cfrPrice H T {v} : ℚ)
            ≤ ∑ _v : W, (2 : ℚ) := Finset.sum_le_sum fun v _ => by exact_mod_cast cfrPrice_le_two _ _ _
          _ = 2 * (n : ℚ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              change (n : ℚ) * 2 = 2 * (n : ℚ)
              ring
      calc (α / (n : ℚ)) * (∑ v : W, (cfrPrice H T {v} : ℚ))
          ≤ (α / (n : ℚ)) * (2 * (n : ℚ)) := mul_le_mul_of_nonneg_left hsum (div_nonneg hα_nn hn_pos.le)
        _ = 2 * α := by field_simp
    have h2 : (∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)) ≤
        2 * ∑ w ∈ pinSet H, π w := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      have hle2 : ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ) ≤ 2 := by
        calc ∑ i : ι₀, μ i * (cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℚ)
            ≤ ∑ i : ι₀, μ i * 2 := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (by exact_mod_cast cfrPrice_le_two _ _ _) (hμ_nn i)
          _ = 2 := by rw [← Finset.sum_mul, hμ_sum, one_mul]
      nlinarith [hπ_nn w]
    have h3 : w₀ * (∑ i : ι₀, μ i * (cfrPrice H T (S₀ i) : ℚ)) ≤
        2 * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) +
        2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) := by
      have hpt : ∀ i : ι₀, μ i * (cfrPrice H T (S₀ i) : ℚ) ≤
          2 * (if ¬ Disjoint (S₀ i) T then μ i else 0) +
          2 * (if S₀ i ⊆ closedNbhdSet H T then μ i else 0) := by
        intro i
        by_cases hnd : Disjoint (S₀ i) T
        · simp only [hnd, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
          by_cases hsub : S₀ i ⊆ closedNbhdSet H T
          · simp only [hsub, ↓reduceIte]
            have hp2 : (cfrPrice H T (S₀ i) : ℚ) ≤ 2 := by exact_mod_cast cfrPrice_le_two _ _ _
            nlinarith [hμ_nn i]
          · rw [cfrPrice_eq_zero_of hnd.symm hsub, Nat.cast_zero, mul_zero]
            simp [hsub]
        · simp only [hnd, not_false_eq_true, ↓reduceIte]
          have hp2 : (cfrPrice H T (S₀ i) : ℚ) ≤ 2 := by exact_mod_cast cfrPrice_le_two _ _ _
          have hnn : 0 ≤ (if S₀ i ⊆ closedNbhdSet H T then μ i else 0) := by
            split_ifs <;> [exact hμ_nn i; exact le_rfl]
          nlinarith [hμ_nn i]
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
      have hnn_rhs : 0 ≤ 2 * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) +
          2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) := by
        apply add_nonneg
        · exact mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun i _ => by by_cases h : Disjoint (S₀ i) T <;> simp [h, hμ_nn i])
        · exact mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun i _ => by by_cases h : S₀ i ⊆ closedNbhdSet H T <;> simp [h, hμ_nn i])
      calc w₀ * (∑ i : ι₀, μ i * (cfrPrice H T (S₀ i) : ℚ))
          ≤ 1 * (2 * (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) +
              2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0)) :=
            mul_le_mul hw₀_le_one hsum_i
              (Finset.sum_nonneg fun i _ => mul_nonneg (hμ_nn i) (Nat.cast_nonneg _))
              (by norm_num)
        _ = _ := one_mul _
    have hhit_le : (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) ≤ 1 / 50 := by
      have hsub : ((T \ pinSet H).card : ℚ) ≤ (T.card : ℚ) := by
        exact_mod_cast card_le_card Finset.sdiff_subset
      calc (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0)
          ≤ ((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ)) := hS₀_hit_bound T
        _ ≤ (4 * (γ : ℚ) / 5) * (ρ / (γ : ℚ)) := by
            apply mul_le_mul_of_nonneg_right (hsub.trans hC2) (div_nonneg hρ_pos.le hγ_pos.le)
        _ = (4 / 5) * ρ := by field_simp
        _ ≤ 1 / 50 := by linarith
    have hS3_T := hS3 T hT_gt hC2
    have hlow : (1 / 5 : ℚ) < 2 * (T.card : ℚ) / (γ : ℚ) := by
      rw [lt_div_iff₀ hγ_pos]; linarith
    linarith

  -- Remaining cases: 4γ/5 < |T| < γ, so 1 ≤ j = γ - |T| < γ/5
  have hT_big : 4 * (γ : ℚ) / 5 < (T.card : ℚ) := not_le.mp hC2
  set j : ℕ := γ - T.card
  have hj_pos : 1 ≤ j := by omega
  have hj_le_fifth : (j : ℚ) ≤ (γ : ℚ) / 5 := by
    have hsub : (j : ℚ) = (γ : ℚ) - (T.card : ℚ) := by exact_mod_cast Nat.cast_sub (le_of_lt hT_lt)
    linarith

  -- Use the saving form: show E[2 - p(T; S)] ≥ 2 j / γ
  apply cfr_of_saving_ge H S wt hwt_sum hT_lt

  -- Expand expected saving into 3 nonnegative parts
  have hsave_expand :
      ∑ idx, wt idx * ((2 - cfrPrice H T (S idx) : ℕ) : ℚ) =
      (α / (n : ℚ)) * (∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℚ)) +
      (∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ)) +
      w₀ * (∑ i : ι₀, μ i * ((2 - cfrPrice H T (S₀ i) : ℕ) : ℚ)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    dsimp only [S, wt]
    have h1 : (∑ v : W, α / (n : ℚ) * ((2 - cfrPrice H T {v} : ℕ) : ℚ)) =
        (α / (n : ℚ)) * ∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
    have h2 : (∑ w : W, ∑ i : ι₀, (if w ∈ pinSet H then π w * μ i else 0) *
        ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ)) =
        ∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) := by
      have hinner : ∀ w : W,
          (∑ i : ι₀, (if w ∈ pinSet H then π w * μ i else 0) *
            ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ)) =
          if w ∈ pinSet H then
            π w * ∑ i : ι₀, μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ)
          else 0 := by
        intro w
        split_ifs
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _; ring
        · simp
      simp_rw [hinner, ← Finset.sum_filter]
      congr 1; ext w; simp
    have h3 : (∑ i : ι₀, w₀ * μ i * ((2 - cfrPrice H T (S₀ i) : ℕ) : ℚ)) =
        w₀ * ∑ i : ι₀, μ i * ((2 - cfrPrice H T (S₀ i) : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [h1, h2, h3]; ring
  rw [hsave_expand]
  have hsing_nn : 0 ≤ (α / (n : ℚ)) * (∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℚ)) :=
    mul_nonneg (div_nonneg hα_nn hn_pos.le) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hpin_nn : 0 ≤ ∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i *
      ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (hπ_nn w)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hμ_nn i) (Nat.cast_nonneg _))
  have hbg_nn : 0 ≤ w₀ * (∑ i : ι₀, μ i * ((2 - cfrPrice H T (S₀ i) : ℕ) : ℚ)) :=
    mul_nonneg hw₀_nn (Finset.sum_nonneg fun i _ => mul_nonneg (hμ_nn i) (Nat.cast_nonneg _))

  by_cases hj_le_J : j ≤ J
  · -- Subcase: j ≤ J. Either (Case 3) j = 1 ∧ |R(T)| = 1, or (Case 4) |R(T)| ≥ 2j.
    by_cases hC3 : j = 1 ∧ (missedSet H T).card = 1
    · -- CASE (3): |T| = γ - 1 and R(T) = {w} (EXACT TIGHT MATCH!)
      rcases hC3 with ⟨hj1, hmiss1⟩
      obtain ⟨w, hmiss_eq⟩ := Finset.card_eq_one.mp hmiss1
      have hT_card_eq : T.card = γ - 1 := by omega
      have hw_pin : w ∈ pinSet H := mem_pinSet_of_missed_eq_singleton hT_card_eq hmiss_eq
      have hT_sub_Tw : T ⊆ pinUnion H w := subset_pinUnion_of_missed_eq_singleton hT_card_eq hmiss_eq
      have hw_miss : w ∈ missedSet H T := by rw [hmiss_eq]; exact mem_singleton_self w
      have hw_notNT : w ∉ closedNbhdSet H T := mem_missedSet.mp hw_miss
      have hw_notT : w ∉ T := fun h => hw_notNT (subset_closedNbhdSet H T h)
      have hsing_ge : (α / (n : ℚ)) * (bDeg H w : ℚ) ≤
          (α / (n : ℚ)) * (∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℚ)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hα_nn hn_pos.le)
        exact_mod_cast sum_cfrSave_singleton_ge_of_mem_missed H hw_miss
      have hpin_ge : 2 * π w ≤
          ∑ w' ∈ pinSet H, π w' * ∑ i : ι₀, μ i *
            ((2 - cfrPrice H T (insert w' (S₀ i \ pinUnion H w')) : ℕ) : ℚ) := by
        have hsingle := Finset.single_le_sum
          (f := fun w' => π w' * ∑ i : ι₀, μ i *
            ((2 - cfrPrice H T (insert w' (S₀ i \ pinUnion H w')) : ℕ) : ℚ))
          (fun w' _ => mul_nonneg (hπ_nn w')
            (Finset.sum_nonneg fun i _ => mul_nonneg (hμ_nn i) (Nat.cast_nonneg _)))
          hw_pin
        have hcol0 : ∀ i : ι₀, cfrPrice H T (insert w (S₀ i \ pinUnion H w)) = 0 := by
          intro i
          apply cfrPrice_eq_zero_of
          · rw [Finset.disjoint_insert_right]
            refine ⟨hw_notT, Finset.disjoint_left.mpr fun u huT huS => ?_⟩
            exact (mem_sdiff.mp huS).2 (hT_sub_Tw huT)
          · intro hsub
            exact hw_notNT (hsub (mem_insert_self w _))
        have hval : π w * ∑ i : ι₀, μ i *
            ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) = 2 * π w := by
          simp_rw [hcol0]
          norm_num
          rw [← Finset.sum_mul, hμ_sum, one_mul]
          ring
        linarith
      have hexact : (α / (n : ℚ)) * (bDeg H w : ℚ) + 2 * π w = 2 * (j : ℚ) / (γ : ℚ) := by
        rw [hj1]; dsimp only [π]; field_simp; ring
      linarith

    · -- CASE (4): j ≤ J and |R(T)| ≥ 2j
      have hR_ge : 2 * j ≤ (missedSet H T).card := by
        by_cases hj1 : j = 1
        · have hne : 0 < (missedSet H T).card :=
            Finset.card_pos.mpr (missedSet_nonempty_of_card_lt_domNum hT_lt)
          have hne1 : (missedSet H T).card ≠ 1 := fun h => hC3 ⟨hj1, h⟩
          omega
        · exact hE5 T (by omega) hj_le_J
      obtain ⟨R', hR'_sub, hR'_card⟩ := Finset.exists_subset_card_eq hR_ge
      have hsing_ge : 2 * (j : ℚ) / (γ : ℚ) ≤
          (α / (n : ℚ)) * (∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℚ)) := by
        have h1 : ((closedNbhdSet H R').card : ℚ) ≤ ∑ v : W, ((2 - cfrPrice H T {v} : ℕ) : ℚ) := by
          exact_mod_cast sum_cfrSave_singleton_ge_card_nbhd H hR'_sub
        have h2 := hE4 j hj_pos hj_le_J R' hR'_card
        have h3 : (α / (n : ℚ)) * ((6 / 5 : ℚ) * (j : ℚ) * (b : ℚ)) =
            2 * (1 - ρ) * (6 / 5 : ℚ) * (j : ℚ) / (γ : ℚ) := by
          dsimp only [α]; field_simp
        have h4 : 2 * (j : ℚ) / (γ : ℚ) ≤ 2 * (1 - ρ) * (6 / 5 : ℚ) * (j : ℚ) / (γ : ℚ) := by
          rw [div_le_div_iff_of_pos_right hγ_pos]
          have hjq : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
          nlinarith
        have h5 := mul_le_mul_of_nonneg_left (h2.trans h1) (div_nonneg hα_nn hn_pos.le)
        linarith
      linarith

  · -- CASE (5): J < j ≤ γ/5
    have hj_gt_J : J < j := not_le.mp hj_le_J
    -- Background saving ≥ 2 * (19/20) * μ{S₀ ∩ T = ∅ ∧ ¬ S₀ ⊆ N[T]}
    have hbg_ge : 2 * ((19 / 20 : ℚ) *
        (∑ i : ι₀, if Disjoint (S₀ i) T ∧ ¬ (S₀ i ⊆ closedNbhdSet H T) then μ i else 0)) ≤
        w₀ * (∑ i : ι₀, μ i * ((2 - cfrPrice H T (S₀ i) : ℕ) : ℚ)) := by
      have hpt : ∀ i : ι₀,
          2 * (if Disjoint (S₀ i) T ∧ ¬ (S₀ i ⊆ closedNbhdSet H T) then μ i else 0) ≤
          μ i * ((2 - cfrPrice H T (S₀ i) : ℕ) : ℚ) := by
        intro i
        split_ifs with hgood
        · rw [cfrPrice_eq_zero_of hgood.1.symm hgood.2]
          norm_num; ring_nf; exact le_rfl
        · rw [mul_zero]; exact mul_nonneg (hμ_nn i) (Nat.cast_nonneg _)
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      rw [← Finset.mul_sum] at hsum_i
      have hnn_sum : 0 ≤ ∑ i : ι₀, if Disjoint (S₀ i) T ∧ ¬ (S₀ i ⊆ closedNbhdSet H T) then μ i else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hμ_nn i; exact le_rfl]
      calc 2 * ((19 / 20 : ℚ) *
              (∑ i : ι₀, if Disjoint (S₀ i) T ∧ ¬ (S₀ i ⊆ closedNbhdSet H T) then μ i else 0))
          = (19 / 20 : ℚ) * (2 * (∑ i : ι₀, if Disjoint (S₀ i) T ∧ ¬ (S₀ i ⊆ closedNbhdSet H T) then μ i else 0)) := by ring
        _ ≤ w₀ * (∑ i : ι₀, μ i * ((2 - cfrPrice H T (S₀ i) : ℕ) : ℚ)) :=
            mul_le_mul hw₀_ge hsum_i (mul_nonneg (by norm_num) hnn_sum) hw₀_nn

    -- Pin saving from w ∈ R(T) ∩ W: each gives ≥ 2 * (ρ/γ) * (1 - ρ)
    have hmiss_prob : 1 - ρ ≤ ∑ i : ι₀, if Disjoint (S₀ i) T then μ i else 0 := by
      have hcomp : (∑ i : ι₀, if Disjoint (S₀ i) T then μ i else 0) +
          (∑ i : ι₀, if ¬ Disjoint (S₀ i) T then μ i else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        have heq : ∀ i : ι₀,
            (if Disjoint (S₀ i) T then μ i else 0) + (if ¬ Disjoint (S₀ i) T then μ i else 0) = μ i := by
          intro i; by_cases h : Disjoint (S₀ i) T <;> simp [h]
        simp_rw [heq]; exact hμ_sum
      have hhit := hS₀_hit_bound T
      have hcard_le : ((T \ pinSet H).card : ℚ) ≤ (γ : ℚ) := by
        have h1 : (T \ pinSet H).card ≤ T.card := card_le_card Finset.sdiff_subset
        exact_mod_cast le_trans h1 (le_of_lt hT_lt)
      have hprod_le : ((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ)) ≤ ρ := by
        calc ((T \ pinSet H).card : ℚ) * (ρ / (γ : ℚ))
            ≤ (γ : ℚ) * (ρ / (γ : ℚ)) := mul_le_mul_of_nonneg_right hcard_le (div_nonneg hρ_pos.le hγ_pos.le)
          _ = ρ := by field_simp
      linarith

    have hpin_ge : 2 * ((1 - ρ) * (ρ / (γ : ℚ)) * ((missedSet H T ∩ pinSet H).card : ℚ)) ≤
        ∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i *
          ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) := by
      have hsub : missedSet H T ∩ pinSet H ⊆ pinSet H := Finset.inter_subset_right
      have hdrop :
          (∑ w ∈ missedSet H T ∩ pinSet H, π w * ∑ i : ι₀, μ i *
            ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ)) ≤
          (∑ w ∈ pinSet H, π w * ∑ i : ι₀, μ i *
            ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
          mul_nonneg (hπ_nn w)
            (Finset.sum_nonneg fun i _ => mul_nonneg (hμ_nn i) (Nat.cast_nonneg _))
      have hterm : ∀ w ∈ missedSet H T ∩ pinSet H,
          2 * ((1 - ρ) * (ρ / (γ : ℚ))) ≤
          π w * ∑ i : ι₀, μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) := by
        intro w hw
        have hwNT : w ∉ closedNbhdSet H T := mem_missedSet.mp (mem_inter.mp hw).1
        have hwT : w ∉ T := fun h => hwNT (subset_closedNbhdSet H T h)
        have hinner : 2 * (1 - ρ) ≤
            ∑ i : ι₀, μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) := by
          have hpt : ∀ i : ι₀,
              2 * (if Disjoint (S₀ i) T then μ i else 0) ≤
              μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) := by
            intro i
            split_ifs with hdisj
            · have hcol0 : cfrPrice H T (insert w (S₀ i \ pinUnion H w)) = 0 := by
                apply cfrPrice_eq_zero_of
                · rw [Finset.disjoint_insert_right]
                  exact ⟨hwT, hdisj.symm.mono_right Finset.sdiff_subset⟩
                · intro hsub'
                  exact hwNT (hsub' (mem_insert_self w _))
              rw [hcol0]; norm_num; ring_nf; exact le_rfl
            · rw [mul_zero]; exact mul_nonneg (hμ_nn i) (Nat.cast_nonneg _)
          have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
          rw [← Finset.mul_sum] at hsum_i
          linarith
        have hπ_lo : ρ / (γ : ℚ) ≤ π w := (hπ_bounds w).1
        calc 2 * ((1 - ρ) * (ρ / (γ : ℚ)))
            = (ρ / (γ : ℚ)) * (2 * (1 - ρ)) := by ring
          _ ≤ π w * ∑ i : ι₀, μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) :=
              mul_le_mul hπ_lo hinner (by linarith) (hπ_nn w)
      calc 2 * ((1 - ρ) * (ρ / (γ : ℚ)) * ((missedSet H T ∩ pinSet H).card : ℚ))
          = ∑ _w ∈ missedSet H T ∩ pinSet H, 2 * ((1 - ρ) * (ρ / (γ : ℚ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ w ∈ missedSet H T ∩ pinSet H,
              π w * ∑ i : ι₀, μ i * ((2 - cfrPrice H T (insert w (S₀ i \ pinUnion H w)) : ℕ) : ℚ) :=
            Finset.sum_le_sum hterm
        _ ≤ _ := hdrop

    have hS4_T := hS4 T hj_gt_J hj_le_fifth
    have h2j : 2 * (((domNum H - T.card : ℕ) : ℚ)) / (domNum H : ℚ) =
        2 * (((γ - T.card : ℕ) : ℚ) / (γ : ℚ)) := by
      change 2 * (((γ - T.card : ℕ) : ℚ)) / (γ : ℚ) = _
      ring
    rw [h2j]
    linarith only [hsing_nn, hbg_ge, hpin_ge, hS4_T]

end DominationProducts
