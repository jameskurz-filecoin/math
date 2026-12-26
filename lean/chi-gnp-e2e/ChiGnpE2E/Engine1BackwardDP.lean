module

public import ChiGnpE2E.Engine1RowStep

/-!
# Engine 1: Row-Aware Backward Doob DP & Master Light-Table Bound (Paper 13 Theorem 3.6)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module assembles the single-row bounds from `ChiGnpE2E.Engine1RowStep` into the full
backward dynamic program (Paper 13, Section 3.5, Theorem 3.6):

1. **Part 1 — Explicit Row Ordering (`exists_engine1_row_order`):**
   Places top rows (`4 * a i < s_max`) first (`0 ≤ r < k_top`) and bottom rows (`s_max ≤ 4 * a i`)
   last (`k_top ≤ r < k`) sorted non-increasingly (`a (e r₂) ≤ a (e r₁)`).
2. **Part 2 — Elementary Harmonic & Inverse-Power Sums:**
   Exact telescoping bounds for `∑ 1/(j+1)`, `∑ 1/j^2`, and `∑ 1/(j √j)`.
3. **Part 3 — Backward Recursion `(γ_base, Λ, γ, c)` & Step-0 Non-Circular Invariants:**
   Backward induction proving `Λ_r * C(n_r, 2) ≤ C0_step0 * n_r`, `Λ_r ≤ (1/8) θ' (a_r / n_r)`,
   `γ_r ≤ 2 t`, `γ_r * (B_r - 1) ≤ 36 ρ θ'`, and `γ_{r+1} (1 - x_r) ≤ (5/4) θ' x_r`.
4. **Part 4 — Backward DP Induction (`engine1_tableExp_dp_le`), Step-5 Summation, & Master Theorem 3.6
   (`engine1_doob_dp_bound`):**
   Unified bulk (`k_top = 0`, `h_def = 0`) and heterogeneous residual (`0 ≤ h_def ≤ n / 2`)
   exponential-tilt bound directly on `Equiv.Perm (Fin n')`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

open Finset BigOperators Real

namespace ChiGnpE2E

open scoped Classical

/-! ### Part 1: Explicit Row Ordering (Top Rows First, Bottom Rows Sorted Non-Increasingly) -/

/-- Explicit row ordering placing top rows (`4 * a i < s_max`) at indices `0 .. k_top - 1`
and bottom rows (`s_max ≤ 4 * a i`) at indices `k_top .. k - 1` sorted non-increasingly. -/
public theorem exists_engine1_row_order {k s_max : ℕ} (a : Fin k → ℕ) :
    ∃ (k_top : ℕ) (e : Fin k ≃ Fin k),
      k_top = ((Finset.univ : Finset (Fin k)).filter (fun i => 4 * a i < s_max)).card
      ∧ k_top ≤ k
      ∧ (∀ r : Fin k, r.1 < k_top → 4 * a (e r) < s_max)
      ∧ (∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a (e r))
      ∧ (∀ r₁ r₂ : Fin k, k_top ≤ r₁.1 → r₁.1 ≤ r₂.1 → a (e r₂) ≤ a (e r₁)) := by
  let S_top : Finset (Fin k) := Finset.univ.filter (fun i => 4 * a i < s_max)
  let S_bot : Finset (Fin k) := Finset.univ.filter (fun i => s_max ≤ 4 * a i)
  let r_lex : Fin k → Fin k → Prop := fun i j => a j < a i ∨ (a j = a i ∧ i.1 ≤ j.1)
  have : IsTrans (Fin k) r_lex := ⟨fun i j l h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩⟩
  have : Std.Antisymm r_lex := ⟨fun i j h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · omega
    · omega
    · omega
    · exact Fin.ext (by omega)⟩
  have : Std.Total r_lex := ⟨fun i j => by
    by_cases h1 : a j < a i
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : a i < a j
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : i.1 ≤ j.1
        · exact Or.inl (Or.inr ⟨by omega, h3⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  let L_top : List (Fin k) := S_top.toList
  let L_bot : List (Fin k) := S_bot.sort r_lex
  let L : List (Fin k) := L_top ++ L_bot
  have hdisj : Disjoint S_top S_bot := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : S_top ∪ S_bot = Finset.univ := by
    ext i; simp only [S_top, S_bot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hlen_top : L_top.length = S_top.card := Finset.length_toList S_top
  have hlen_bot : L_bot.length = S_bot.card := Finset.length_sort r_lex
  have hlen_L : L.length = k := by
    dsimp only [L]; rw [List.length_append, hlen_top, hlen_bot, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_univ, Fintype.card_fin]
  have hlen_sum : L_top.length + L_bot.length = k := by
    have := hlen_L; dsimp only [L] at this; rwa [List.length_append] at this
  have hnodup_L : L.Nodup := by
    dsimp only [L]
    refine List.nodup_append.mpr ⟨Finset.nodup_toList S_top, Finset.sort_nodup S_bot r_lex, ?_⟩
    intro x hx1 y hy1 hxy
    subst hxy
    have h1 : x ∈ S_top := Finset.mem_toList.mp hx1
    have h2 : x ∈ S_bot := (Finset.mem_sort r_lex).mp hy1
    exact Finset.disjoint_left.mp hdisj h1 h2
  let f : Fin k → Fin k := fun r => L[r.1]'(by omega)
  have hf_inj : Function.Injective f := fun r₁ r₂ heq => by
    dsimp only [f] at heq
    have hidx : r₁.1 = r₂.1 := (List.Nodup.getElem_inj_iff hnodup_L).mp heq
    exact Fin.ext hidx
  let e : Fin k ≃ Fin k := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have he_apply : ∀ r : Fin k, e r = L[r.1]'(by omega) := fun _ => rfl
  refine ⟨S_top.card, e, rfl, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_le_univ S_top; simpa using this
  · intro r hr
    rw [he_apply]
    have hmem : L[r.1]'(by omega) = L_top[r.1]'(by omega) := List.getElem_append_left (by omega)
    rw [hmem]
    have hin : L_top[r.1]'(by omega) ∈ S_top := Finset.mem_toList.mp (List.getElem_mem _)
    exact (Finset.mem_filter.mp hin).2
  · intro r hr
    rw [he_apply]
    have hmem : L[r.1]'(by omega) = L_bot[r.1 - L_top.length]'(by omega) :=
      List.getElem_append_right (by omega)
    rw [hmem]
    have hin : L_bot[r.1 - L_top.length]'(by omega) ∈ S_bot := (Finset.mem_sort r_lex).mp (List.getElem_mem _)
    exact (Finset.mem_filter.mp hin).2
  · intro r₁ r₂ hr₁ hle
    rw [he_apply, he_apply]
    have h1 : L[r₁.1]'(by omega) = L_bot[r₁.1 - L_top.length]'(by omega) :=
      List.getElem_append_right (by omega)
    have h2 : L[r₂.1]'(by omega) = L_bot[r₂.1 - L_top.length]'(by omega) :=
      List.getElem_append_right (by omega)
    rw [h1, h2]
    rcases eq_or_lt_of_le (show r₁.1 - L_top.length ≤ r₂.1 - L_top.length by omega) with heq | hlt
    · have hget : L_bot[r₁.1 - L_top.length]'(by have := r₁.2; omega)
          = L_bot[r₂.1 - L_top.length]'(by have := r₂.2; omega) := by
        simp only [heq]
      rw [hget]
    · have hlen_sort : L_top.length + (S_bot.sort r_lex).length = k := hlen_sum
      have hpw := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S_bot r_lex)
        (r₁.1 - L_top.length) (r₂.1 - L_top.length) (by have := r₁.2; omega) (by have := r₂.2; omega) hlt
      dsimp only [L_bot]
      rcases hpw with h | ⟨h, _⟩ <;> omega

/-! ### Part 2: Elementary Harmonic & Inverse-Power Sums -/

/-- Exact harmonic upper bound: for every `m : ℕ`, `∑ j ∈ range m, 1 / (j + 1 : ℝ) ≤ 1 + Real.log (m + 1 : ℝ)`. -/
private lemma harmonic_le_one_add_log (m : ℕ) :
    ∑ j ∈ range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · suffices hstrong : ∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) by
      have h1 := hstrong m hm_pos
      have hlog : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show m ≤ m + 1 by omega))
      linarith only [h1, hlog]
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · rw [Finset.sum_range_succ]
        have hprev := ihn hn_pos
        have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1R_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hnR_pos hn1R_pos)
        rw [Real.log_div hnR_pos.ne' hn1R_pos.ne'] at hlog
        have halg : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
        linarith only [hprev, hlog, halg]

/-- Exact inverse-square tail bound: for `1 ≤ a`, `∑ j ∈ Ico a b, 1 / j^2 ≤ 2 / a`. -/
private lemma sum_inv_sq_Ico_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hab
    have hsplit : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hfirst : (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
      have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [haR]
    have htail : ∑ j ∈ Finset.Ico (a + 1) b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
      have hterm : ∀ j ∈ Finset.Ico (a + 1) b,
          (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := fun j hj => by
        have hj2 : 2 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
        have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
        have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at hj1_pos ⊢
        have hdiff : 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
          field_simp [hj1_pos.ne', hj_pos.ne']; ring
        rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hj_pos, hj1_pos]
      have hsum_le := Finset.sum_le_sum hterm
      have htel : ∑ j ∈ Finset.Ico (a + 1) b, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))
          = 1 / (a : ℝ) - 1 / ((b - 1 : ℕ) : ℝ) := by
        have hshift : ∑ j ∈ Finset.Ico (a + 1) b, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))
            = ∑ t ∈ range (b - (a + 1)), (1 / ((a + t : ℕ) : ℝ) - 1 / ((a + t + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun j _ => j - (a + 1)) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hj; omega
          · intro j₁ h1 j₂ h2 heq; have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
          · intro t ht; rw [Finset.mem_range] at ht
            exact ⟨a + 1 + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; have := Finset.mem_Ico.mp hj
            congr 2 <;> congr 1 <;> omega
        rw [hshift]
        have hsub := Finset.sum_range_sub' (fun t => (1 : ℝ) / ((a + t : ℕ) : ℝ)) (b - (a + 1))
        have heq1 : a + (b - (a + 1)) = b - 1 := by omega
        have heq2 : a + 0 = a := by omega
        rw [heq1, heq2] at hsub
        simpa [add_assoc] using hsub
      have hnn : (0 : ℝ) ≤ 1 / ((b - 1 : ℕ) : ℝ) := by positivity
      linarith only [hsum_le, htel, hnn]
    linarith only [hfirst, htail, show (1 : ℝ) / (a : ℝ) + 1 / (a : ℝ) = 2 / (a : ℝ) by ring]

/-- Exact inverse `3/2`-power tail bound: for `1 ≤ a`, `∑ j ∈ Ico a b, 1 / (j √j) ≤ 3 / √a`. -/
private lemma sum_inv_pow32_Ico_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Ico a b, (1 : ℝ) / ((j : ℝ) * Real.sqrt (j : ℝ)) ≤ 3 / Real.sqrt (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hab
    have hsplit : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hfirst : (1 : ℝ) / ((a : ℝ) * Real.sqrt (a : ℝ)) ≤ 1 / Real.sqrt (a : ℝ) := by
      have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hsr : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ (by positivity) hsr]
      nlinarith only [haR, hsr]
    have htail : ∑ j ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((j : ℝ) * Real.sqrt (j : ℝ)) ≤ 2 / Real.sqrt (a : ℝ) := by
      have hterm : ∀ j ∈ Finset.Ico (a + 1) b,
          (1 : ℝ) / ((j : ℝ) * Real.sqrt (j : ℝ))
            ≤ 2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ) := fun j hj => by
        have hj2 : 2 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
        have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
        have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
        have hsj : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
        have hsj1 : 0 < Real.sqrt ((j - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hj1_pos
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hsq_diff : (Real.sqrt (j : ℝ)) ^ 2 - (Real.sqrt ((j - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
          rw [Real.sq_sqrt hj_pos.le, Real.sq_sqrt hj1_pos.le, hcast]; ring
        have hdiff_sr : 1 / (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ))
            = Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ) := by
          rw [div_eq_iff (by linarith only [hsj, hsj1] : Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ) ≠ 0)]
          linarith only [hsq_diff, show (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ))
              * (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ))
              = (Real.sqrt (j : ℝ)) ^ 2 - (Real.sqrt ((j - 1 : ℕ) : ℝ)) ^ 2 by ring]
        have hrew : 2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ)
            = 2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) / (Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ)) := by
          field_simp [hsj.ne', hsj1.ne']
        have hrew2 : 2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ)
            = 2 / ((Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ)) * (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ))) := by
          rw [hrew, ← hdiff_sr]
          field_simp [hsj.ne', hsj1.ne', (add_pos hsj hsj1).ne']
        rw [hrew2, div_le_div_iff₀ (mul_pos hj_pos hsj) (mul_pos (mul_pos hsj1 hsj) (add_pos hsj hsj1))]
        have hle_sr : Real.sqrt ((j - 1 : ℕ) : ℝ) ≤ Real.sqrt (j : ℝ) :=
          Real.sqrt_le_sqrt (by rw [hcast]; linarith)
        have hprod : Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ) ≤ (j : ℝ) := by
          have := mul_le_mul_of_nonneg_right hle_sr hsj.le
          rwa [Real.mul_self_sqrt hj_pos.le] at this
        have hsum_le : Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (j : ℝ) := by linarith only [hle_sr]
        have hmul := mul_le_mul hprod hsum_le (by positivity) (by positivity)
        linarith only [hmul, show (j : ℝ) * (2 * Real.sqrt (j : ℝ)) = 2 * ((j : ℝ) * Real.sqrt (j : ℝ)) by ring]
      have hsum_le := Finset.sum_le_sum hterm
      have htel : ∑ j ∈ Finset.Ico (a + 1) b, (2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ))
          = 2 / Real.sqrt (a : ℝ) - 2 / Real.sqrt ((b - 1 : ℕ) : ℝ) := by
        have hshift : ∑ j ∈ Finset.Ico (a + 1) b, (2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ))
            = ∑ t ∈ range (b - (a + 1)), (2 / Real.sqrt ((a + t : ℕ) : ℝ) - 2 / Real.sqrt ((a + t + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun j _ => j - (a + 1)) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hj; omega
          · intro j₁ h1 j₂ h2 heq; have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
          · intro t ht; rw [Finset.mem_range] at ht
            exact ⟨a + 1 + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; have := Finset.mem_Ico.mp hj
            congr 2 <;> congr 1 <;> congr 1 <;> omega
        rw [hshift]
        have hsub := Finset.sum_range_sub' (fun t => (2 : ℝ) / Real.sqrt ((a + t : ℕ) : ℝ)) (b - (a + 1))
        have heq1 : a + (b - (a + 1)) = b - 1 := by omega
        have heq2 : a + 0 = a := by omega
        rw [heq1, heq2] at hsub
        simpa [add_assoc] using hsub
      have hnn : (0 : ℝ) ≤ 2 / Real.sqrt ((b - 1 : ℕ) : ℝ) := by positivity
      linarith only [hsum_le, htel, hnn]
    linarith only [hfirst, htail,
      show (1 : ℝ) / Real.sqrt (a : ℝ) + 2 / Real.sqrt (a : ℝ) = 3 / Real.sqrt (a : ℝ) by ring]

/-! ### Part 3: Backward DP Definitions & Step-0 Non-Circular Invariants -/

section BackwardDP

variable {k : ℕ}

/-- Suffix row-sum `n_i := ∑_{r ≥ i} a_ord r`. -/
def nSuf (a_ord : Fin k → ℕ) (i : ℕ) : ℕ :=
  ∑ r ∈ (Finset.univ : Finset (Fin k)).filter (fun r => i ≤ r.1), a_ord r

/-- Suffix quadratic energy `Q_i := ∑_{r ≥ i} C(a_ord r, 2)`. -/
def qSuf (a_ord : Fin k → ℕ) (i : ℕ) : ℕ :=
  ∑ r ∈ (Finset.univ : Finset (Fin k)).filter (fun r => i ≤ r.1), (a_ord r).choose 2

/-- Base quadratic coefficient `γ_base i := θ' * Q_i / C(n_i, 2)` (with `θ' := exp t - 1`). -/
noncomputable def gammaBase (a_ord : Fin k → ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  if 2 ≤ nSuf a_ord i then (Real.exp t - 1) * (qSuf a_ord i : ℝ) / ((nSuf a_ord i).choose 2 : ℝ) else 0

/-- Column cap `B_i := ⌈12 ρ n_i / s_max⌉`. -/
noncomputable def bCap (a_ord : Fin k → ℕ) (s_max ρ i : ℕ) : ℕ :=
  Nat.ceil (12 * (ρ : ℝ) * (nSuf a_ord i : ℝ) / (s_max : ℝ))

/-- Effective under-cap column bound `B_eff i := min (B_{i+1}) s_max`. -/
noncomputable def bEff (a_ord : Fin k → ℕ) (s_max ρ i : ℕ) : ℕ :=
  min (bCap a_ord s_max ρ (i + 1)) s_max

/-- Row fraction `x_i := a_i / n_i`. -/
noncomputable def xAt (a_ord : Fin k → ℕ) (i : ℕ) : ℝ :=
  if h : i < k then (a_ord ⟨i, h⟩ : ℝ) / (nSuf a_ord i : ℝ) else 0

/-- Under-cap column mean upper bound `μ_i := x_i * min(B_{i+1}, s_max)`. -/
noncomputable def muAt (a_ord : Fin k → ℕ) (s_max ρ i : ℕ) : ℝ :=
  xAt a_ord i * (bEff a_ord s_max ρ i : ℝ)

private lemma nSuf_zero (a_ord : Fin k → ℕ) : nSuf a_ord 0 = ∑ r : Fin k, a_ord r := by
  unfold nSuf; congr 1; ext r; simp

private lemma qSuf_zero (a_ord : Fin k → ℕ) : qSuf a_ord 0 = ∑ r : Fin k, (a_ord r).choose 2 := by
  unfold qSuf; congr 1; ext r; simp

private lemma nSuf_eq_zero_of_ge (a_ord : Fin k → ℕ) {i : ℕ} (hi : k ≤ i) : nSuf a_ord i = 0 := by
  unfold nSuf
  have : (Finset.univ : Finset (Fin k)).filter (fun r => i ≤ r.1) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty]

private lemma nSuf_step (a_ord : Fin k → ℕ) {i : ℕ} (hi : i < k) :
    nSuf a_ord i = a_ord ⟨i, hi⟩ + nSuf a_ord (i + 1) := by
  unfold nSuf
  have hpart : (Finset.univ : Finset (Fin k)).filter (fun r => i ≤ r.1)
      = insert ⟨i, hi⟩ ((Finset.univ : Finset (Fin k)).filter (fun r => i + 1 ≤ r.1)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hpart, Finset.sum_insert (by simp)]

private lemma qSuf_step (a_ord : Fin k → ℕ) {i : ℕ} (hi : i < k) :
    qSuf a_ord i = (a_ord ⟨i, hi⟩).choose 2 + qSuf a_ord (i + 1) := by
  unfold qSuf
  have hpart : (Finset.univ : Finset (Fin k)).filter (fun r => i ≤ r.1)
      = insert ⟨i, hi⟩ ((Finset.univ : Finset (Fin k)).filter (fun r => i + 1 ≤ r.1)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hpart, Finset.sum_insert (by simp)]

private lemma nSuf_mono (a_ord : Fin k → ℕ) {i j : ℕ} (hij : i ≤ j) :
    nSuf a_ord j ≤ nSuf a_ord i := by
  unfold nSuf
  exact Finset.sum_le_sum_of_subset (fun r hr => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hr).2; omega⟩)

private lemma bCap_mono (a_ord : Fin k → ℕ) (s_max ρ : ℕ) {i j : ℕ} (hij : i ≤ j) :
    bCap a_ord s_max ρ j ≤ bCap a_ord s_max ρ i := by
  unfold bCap
  refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg s_max))
  have hle : (nSuf a_ord j : ℝ) ≤ (nSuf a_ord i : ℝ) := by exact_mod_cast nSuf_mono a_ord hij
  nlinarith only [hle, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]

private lemma gammaBase_step (a_ord : Fin k → ℕ) (t : ℝ) {i : ℕ} (hi : i < k)
    (hn1 : 2 ≤ nSuf a_ord (i + 1)) :
    gammaBase a_ord t i
      = gammaBase a_ord t (i + 1) * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
        + (Real.exp t - 1) * (((a_ord ⟨i, hi⟩).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) := by
  have hn0 : 2 ≤ nSuf a_ord i := le_trans hn1 (nSuf_mono a_ord (Nat.le_succ i))
  unfold gammaBase
  simp only [hn0, hn1, ↓reduceIte]
  rw [qSuf_step a_ord hi]; push_cast
  have hpos1 : (0 : ℝ) < ((nSuf a_ord (i + 1)).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn1)
  have hpos0 : (0 : ℝ) < ((nSuf a_ord i).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn0)
  field_simp [hpos1.ne', hpos0.ne']; ring

/-- Exact bottom-row `ΔΛ_i` formula (matching `engine1_row_step_bottom`'s `hΔΛ_ge`). -/
noncomputable def deltaLambdaAt (a_ord : Fin k → ℕ) (s_max ρ : ℕ) (t γ' : ℝ) (i : ℕ) : ℝ :=
  let n_i : ℝ := (nSuf a_ord i : ℝ)
  let x : ℝ := xAt a_ord i
  let μ_i : ℝ := muAt a_ord s_max ρ i
  let B_eff : ℝ := (bEff a_ord s_max ρ i : ℝ)
  let δ_lin : ℝ := t * x - γ' * (1 - x)
  (t ^ 2 + 3 * t / n_i) * (x * (1 - x) / (n_i - 1))
    + 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / n_i)
    + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
    + 2 * δ_lin ^ 2 * x * (1 - x) * B_eff
    + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2

/-- Exact bottom-row `Δc_i` formula (using `T5_max := k * (s_max^5 + 1) * τ_tail`, independent of `b`!). -/
noncomputable def deltaCBotAt (a_ord : Fin k → ℕ) (s_max ρ : ℕ) (t τ_tail δ_glob : ℝ) (i : ℕ) : ℝ :=
  let n_i : ℝ := (nSuf a_ord i : ℝ)
  let x : ℝ := xAt a_ord i
  let μ_i : ℝ := muAt a_ord s_max ρ i
  let Si : ℝ := n_i * x * (1 - x)
  let T5_max : ℝ := (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
  3000 * t ^ 2 * μ_i ^ 2
    + 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
    + 2 * 10 ^ 8 * Real.sqrt Si * (T5_max + Real.exp (-(1 / 800000) * Si * δ_glob ^ 2)
        + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))

/-- Uniform cap-free top-row additive constant `Δc_top` (independent of `b` and `i < k_top`). -/
noncomputable def deltaCTopVal (k s_max ρ : ℕ) (t τ_tail : ℝ) : ℝ :=
  let θ' : ℝ := Real.exp t - 1
  (1 / 2 : ℝ) * Real.log (2 * Real.pi * (s_max : ℝ)) + 3 + 2 * t * (s_max : ℝ)
    + 600 * θ' ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ)
    + 3000000 * t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ)
    + 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail

/-- Backward recursion `(Λ, c)` indexed by `r = k - i` (`r = 0` is `i = k`, `r = k` is `i = 0`). -/
noncomputable def dpRec (a_ord : Fin k → ℕ) (k_top s_max ρ : ℕ) (t τ_tail δ_glob : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (0, 0)
  | r + 2 =>
      let prev := dpRec a_ord k_top s_max ρ t τ_tail δ_glob (r + 1)
      let i := k - (r + 2)
      let Λ' := prev.1
      let c' := prev.2
      let γ' := gammaBase a_ord t (i + 1) + Λ'
      let n1 := nSuf a_ord (i + 1)
      let n_i := nSuf a_ord i
      let prop := Λ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
      if k_top ≤ i then
        (prop + deltaLambdaAt a_ord s_max ρ t γ' i,
         c' + deltaCBotAt a_ord s_max ρ t τ_tail δ_glob i)
      else
        (prop, c' + deltaCTopVal k s_max ρ t τ_tail)

noncomputable def lambdaAt (a_ord : Fin k → ℕ) (k_top s_max ρ : ℕ) (t τ_tail δ_glob : ℝ) (i : ℕ) : ℝ :=
  (dpRec a_ord k_top s_max ρ t τ_tail δ_glob (k - i)).1

noncomputable def cAt (a_ord : Fin k → ℕ) (k_top s_max ρ : ℕ) (t τ_tail δ_glob : ℝ) (i : ℕ) : ℝ :=
  (dpRec a_ord k_top s_max ρ t τ_tail δ_glob (k - i)).2

noncomputable def gammaAt (a_ord : Fin k → ℕ) (k_top s_max ρ : ℕ) (t τ_tail δ_glob : ℝ) (i : ℕ) : ℝ :=
  gammaBase a_ord t i + lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob i

private lemma dpRec_step_bot (a_ord : Fin k → ℕ) (k_top s_max ρ : ℕ) (t τ_tail δ_glob : ℝ)
    {i : ℕ} (hi_lo : k_top ≤ i) (hi_hi : i + 1 < k) :
    lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob i
      = lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
          * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
        + deltaLambdaAt a_ord s_max ρ t (gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) i
    ∧ cAt a_ord k_top s_max ρ t τ_tail δ_glob i
      = cAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
        + deltaCBotAt a_ord s_max ρ t τ_tail δ_glob i := by
  have hk_eq : k - i = (k - (i + 2)) + 2 := by omega
  have hk1_eq : k - (i + 1) = (k - (i + 2)) + 1 := by omega
  have hi_back : k - ((k - (i + 2)) + 2) = i := by omega
  unfold lambdaAt cAt gammaAt
  rw [hk_eq, dpRec]
  dsimp only
  rw [hi_back, ← hk1_eq]
  simp only [hi_lo, ↓reduceIte]
  exact ⟨by unfold lambdaAt; rfl, trivial⟩

private lemma dpRec_step_top (a_ord : Fin k → ℕ) (k_top s_max ρ : ℕ) (t τ_tail δ_glob : ℝ)
    {i : ℕ} (hi_top : i < k_top) (hi_hi : i + 1 < k) :
    lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob i
      = lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
          * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
    ∧ cAt a_ord k_top s_max ρ t τ_tail δ_glob i
      = cAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
        + deltaCTopVal k s_max ρ t τ_tail := by
  have hk_eq : k - i = (k - (i + 2)) + 2 := by omega
  have hk1_eq : k - (i + 1) = (k - (i + 2)) + 1 := by omega
  have hi_back : k - ((k - (i + 2)) + 2) = i := by omega
  have hnot : ¬ k_top ≤ i := by omega
  unfold lambdaAt cAt
  rw [hk_eq, dpRec]
  dsimp only
  rw [hi_back, ← hk1_eq]
  simp only [hnot, ↓reduceIte]
  exact ⟨trivial, trivial⟩

/-- Elementary `θ' = exp t - 1` bounds for `0 < t ≤ 1 / 10000`. -/
private lemma exp_sub_one_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000) :
    t + t ^ 2 / 2 ≤ Real.exp t - 1 ∧ (Real.exp t - 1) - t ≤ t ^ 2 := by
  have hlo : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht0.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at h
    linarith only [h]
  have hhi := (abs_le.mp (abs_exp_sub_one_sub_le (u := t) (by rw [abs_of_pos ht0]; linarith only [ht1]))).2
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Bottom-row lower bound `nSuf a_ord r ≥ (k - r) * (s_max / 4)` for `k_top ≤ r ≤ k`. -/
private lemma nSuf_ge_mul_quarter (a_ord : Fin k → ℕ) {k_top s_max : ℕ}
    (hbot_lo : ∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a_ord r)
    {r : ℕ} (hr : k_top ≤ r) (hrk : r ≤ k) :
    ((k - r : ℕ) : ℝ) * ((s_max : ℝ) / 4) ≤ (nSuf a_ord r : ℝ) := by
  have hcard : ((Finset.univ : Finset (Fin k)).filter (fun u => r ≤ u.1)).card = k - r := by
    rw [← Finset.card_range (k - r)]
    refine Finset.card_bij (fun (u : Fin k) _ => u.1 - r) ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hu).2; have := u.2; omega
    · intro u₁ h1 u₂ h2 heq
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      exact Fin.ext (by omega)
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨⟨r + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
  unfold nSuf; push_cast
  calc ((k - r : ℕ) : ℝ) * ((s_max : ℝ) / 4)
      = ∑ _u ∈ (Finset.univ : Finset (Fin k)).filter (fun u => r ≤ u.1), ((s_max : ℝ) / 4) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin k)).filter (fun u => r ≤ u.1), (a_ord u : ℝ) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have h1 : (s_max : ℝ) ≤ 4 * (a_ord u : ℝ) := by
          exact_mod_cast hbot_lo u (by have := (Finset.mem_filter.mp hu).2; omega)
        linarith only [h1]

/-- Elementary upper bound `gammaBase r ≤ θ' * (a_r - 1) / (n_r - 1)` for sorted bottom rows `k_top ≤ r < k`. -/
private lemma gammaBase_le_sorted_self (a_ord : Fin k → ℕ) {k_top s_max : ℕ} {t : ℝ}
    (ht0 : 0 < t) (hs_max : 100000 ≤ s_max)
    (hbot_lo : ∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a_ord r)
    (hbot_sort : ∀ r₁ r₂ : Fin k, k_top ≤ r₁.1 → r₁.1 ≤ r₂.1 → a_ord r₂ ≤ a_ord r₁)
    {r : ℕ} (hr : k_top ≤ r) (hrk : r < k) :
    let θ' : ℝ := Real.exp t - 1
    let n_r : ℕ := nSuf a_ord r
    let a_r : ℕ := a_ord ⟨r, hrk⟩
    gammaBase a_ord t r ≤ θ' * ((a_r : ℝ) - 1) / ((n_r : ℝ) - 1) := by
  intro θ' n_r a_r
  have hn_ge : 25000 ≤ n_r := by
    have h1 := nSuf_ge_mul_quarter a_ord hbot_lo hr hrk.le
    have hkr : (1 : ℝ) ≤ ((k - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - r by omega)
    have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
    have hR : (25000 : ℝ) ≤ (n_r : ℝ) := by nlinarith only [h1, hkr, hsR]
    exact_mod_cast hR
  have hθ'0 : 0 ≤ θ' := by linarith only [Real.add_one_le_exp t, ht0]
  unfold gammaBase
  simp only [show 2 ≤ nSuf a_ord r by exact le_trans (by norm_num) hn_ge, ↓reduceIte]
  have hQ_le : (qSuf a_ord r : ℝ) ≤ (n_r : ℝ) * ((a_r : ℝ) - 1) / 2 := by
    dsimp only [qSuf, n_r, nSuf]; push_cast
    calc ∑ u ∈ Finset.univ.filter (fun u : Fin k => r ≤ u.1), ((a_ord u).choose 2 : ℝ)
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k => r ≤ u.1), (a_ord u : ℝ) * ((a_r : ℝ) - 1) / 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [choose_two_cast]
          have har : (a_ord u : ℝ) ≤ (a_r : ℝ) := by
            exact_mod_cast hbot_sort ⟨r, hrk⟩ u hr (Finset.mem_filter.mp hu).2
          nlinarith only [har, (Nat.cast_nonneg (a_ord u) : (0 : ℝ) ≤ a_ord u)]
      _ = (∑ u ∈ Finset.univ.filter (fun u : Fin k => r ≤ u.1), (a_ord u : ℝ)) * ((a_r : ℝ) - 1) / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
  have hn_pos : (0 : ℝ) < (n_r : ℝ) := by exact_mod_cast (show 0 < n_r by omega)
  have hnm1_pos : (0 : ℝ) < (n_r : ℝ) - 1 := by
    have : (25000 : ℝ) ≤ (n_r : ℝ) := by exact_mod_cast hn_ge
    linarith only [this]
  have hch_pos : (0 : ℝ) < (n_r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le hθ'0) hch_pos.le) (le_of_eq ?_)
  dsimp only [θ', n_r] at hn_pos hnm1_pos ⊢
  rw [choose_two_cast]; field_simp [hn_pos.ne', hnm1_pos.ne']

/-- Bound `muAt ≤ 13 * ρ` and `muAt ≤ x_i * s_max` and `muAt ≥ 0` on every bottom row `k_top ≤ i < k - 1`. -/
private lemma muAt_bounds (a_ord : Fin k → ℕ) {k_top s_max ρ : ℕ}
    (hs_max : 100000 ≤ s_max) (hρ : 1000 ≤ ρ)
    (ha_hi : ∀ r : Fin k, a_ord r ≤ s_max)
    (hbot_lo : ∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a_ord r)
    {i : ℕ} (hi_lo : k_top ≤ i) (hi_hi : i + 1 < k) :
    0 ≤ muAt a_ord s_max ρ i
    ∧ muAt a_ord s_max ρ i ≤ 13 * (ρ : ℝ)
    ∧ muAt a_ord s_max ρ i ≤ xAt a_ord i * (s_max : ℝ) := by
  have hi_k : i < k := by omega
  have ha_ge : (25000 : ℝ) ≤ (a_ord ⟨i, hi_k⟩ : ℝ) := by
    have h1 : (s_max : ℝ) ≤ 4 * (a_ord ⟨i, hi_k⟩ : ℝ) := by exact_mod_cast hbot_lo ⟨i, hi_k⟩ hi_lo
    have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
    linarith only [h1, hsR]
  have hn1_ge : (25000 : ℝ) ≤ (nSuf a_ord (i + 1) : ℝ) := by
    have h1 := nSuf_ge_mul_quarter a_ord hbot_lo (show k_top ≤ i + 1 by omega) (by omega)
    have hkr : (1 : ℝ) ≤ ((k - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - (i + 1) by omega)
    have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
    nlinarith only [h1, hkr, hsR]
  have hn_eq : (nSuf a_ord i : ℝ) = (a_ord ⟨i, hi_k⟩ : ℝ) + (nSuf a_ord (i + 1) : ℝ) := by
    exact_mod_cast nSuf_step a_ord hi_k
  have hn_pos : (0 : ℝ) < (nSuf a_ord i : ℝ) := by linarith only [hn_eq, ha_ge, hn1_ge]
  have hx_eq : xAt a_ord i = (a_ord ⟨i, hi_k⟩ : ℝ) / (nSuf a_ord i : ℝ) := by simp only [xAt, hi_k, ↓reduceDIte]
  have hx0 : 0 ≤ xAt a_ord i := by rw [hx_eq]; positivity
  have hx1 : xAt a_ord i ≤ 1 := by rw [hx_eq, div_le_one hn_pos]; linarith only [hn_eq, hn1_ge]
  refine ⟨mul_nonneg hx0 (Nat.cast_nonneg _), ?_, ?_⟩
  · have hBeff_le : (bEff a_ord s_max ρ i : ℝ) ≤ (bCap a_ord s_max ρ (i + 1) : ℝ) := by
      exact_mod_cast min_le_left _ _
    have hB_lt : (bCap a_ord s_max ρ (i + 1) : ℝ)
        ≤ 12 * (ρ : ℝ) * (nSuf a_ord (i + 1) : ℝ) / (s_max : ℝ) + 1 := by
      unfold bCap; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hs_pos : (0 : ℝ) < (s_max : ℝ) := by exact_mod_cast (show 0 < s_max by omega)
    have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    have ha_s : (a_ord ⟨i, hi_k⟩ : ℝ) / (s_max : ℝ) ≤ 1 := by
      rw [div_le_one hs_pos]; exact_mod_cast ha_hi ⟨i, hi_k⟩
    have hn1_n : (nSuf a_ord (i + 1) : ℝ) / (nSuf a_ord i : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; linarith only [hn_eq, ha_ge]
    have h1 : xAt a_ord i * (12 * (ρ : ℝ) * (nSuf a_ord (i + 1) : ℝ) / (s_max : ℝ))
        = 12 * (ρ : ℝ) * ((a_ord ⟨i, hi_k⟩ : ℝ) / (s_max : ℝ)) * ((nSuf a_ord (i + 1) : ℝ) / (nSuf a_ord i : ℝ)) := by
      rw [hx_eq]; field_simp [hn_pos.ne', hs_pos.ne']
    have h2 : 12 * (ρ : ℝ) * ((a_ord ⟨i, hi_k⟩ : ℝ) / (s_max : ℝ)) * ((nSuf a_ord (i + 1) : ℝ) / (nSuf a_ord i : ℝ))
        ≤ 12 * (ρ : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left ha_s (show 0 ≤ 12 * (ρ : ℝ) by positivity)
      have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (nSuf a_ord (i + 1) : ℝ) / (nSuf a_ord i : ℝ) by positivity)
      have hc := mul_le_mul_of_nonneg_left hn1_n (show 0 ≤ 12 * (ρ : ℝ) by positivity)
      linarith only [hb, hc]
    unfold muAt
    have h3 := mul_le_mul_of_nonneg_left (le_trans hBeff_le hB_lt) hx0
    nlinarith only [h3, h1, h2, hx1, hρ_ge]
  · unfold muAt
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) hx0

/-- **Step-0 Non-Circular Backward Invariant Theorem:**
Simultaneously proves across every bottom row `k_top ≤ r < k`:
1. `0 ≤ Λ_r`
2. `Λ_r * C(n_r, 2) ≤ C0_step0 * n_r` where `C0_step0 := 32 t^2 (1 + 13 ρ) s_max + 200001 t^2 (1 + 13 ρ) + 12 t / s_max`
3. `Λ_r ≤ (1 / 8) * θ' * (a_r / n_r)`
4. `γ_r ≤ 2 * t`
5. `γ_r * (B_r - 1) ≤ 36 * ρ * θ'`
and automatically implies `γ_{r+1} (1 - x_r) ≤ (5/4) θ' x_r` for `r + 1 < k`! -/
private theorem engine1_step0_invariants (a_ord : Fin k → ℕ) {k_top s_max ρ : ℕ}
    {t τ_tail δ_glob : ℝ}
    (hs_max : 100000 ≤ s_max) (hρ : 1000 ≤ ρ)
    (ha_hi : ∀ r : Fin k, a_ord r ≤ s_max)
    (hbot_lo : ∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a_ord r)
    (hbot_sort : ∀ r₁ r₂ : Fin k, k_top ≤ r₁.1 → r₁.1 ≤ r₂.1 → a_ord r₂ ≤ a_ord r₁)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000)
    (ht1μ_max : t * (1 + 13 * (ρ : ℝ)) ≤ 1 / 100000) :
    let θ' : ℝ := Real.exp t - 1
    let C0_step0 : ℝ := 32 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ)
        + 200001 * t ^ 2 * (1 + 13 * (ρ : ℝ)) + 12 * t / (s_max : ℝ)
    ∀ (r : ℕ), k_top ≤ r → (hrk : r < k) →
      0 ≤ lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r
      ∧ lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((nSuf a_ord r).choose 2 : ℝ)
          ≤ C0_step0 * (nSuf a_ord r : ℝ)
      ∧ lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r
          ≤ (1 / 8 : ℝ) * θ' * ((a_ord ⟨r, hrk⟩ : ℝ) / (nSuf a_ord r : ℝ))
      ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r ≤ 2 * t
      ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((bCap a_ord s_max ρ r : ℝ) - 1)
          ≤ 36 * (ρ : ℝ) * θ' := by
  intro θ' C0_step0
  obtain ⟨hθ'_lo, hθ'_hi⟩ := exp_sub_one_bounds ht0 ht1
  have hθ'_ge : t ≤ θ' := by dsimp only [θ']; nlinarith only [hθ'_lo, sq_nonneg t]
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le ht0 hθ'_ge
  have hθ'_le : θ' ≤ (11 / 10 : ℝ) * t := by dsimp only [θ']; nlinarith only [hθ'_hi, ht0, ht1]
  have hs_ge : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
  have hs_pos : (0 : ℝ) < (s_max : ℝ) := by linarith only [hs_ge]
  have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hC0_le : C0_step0 ≤ (1 / 1000 : ℝ) * θ' * (s_max : ℝ) := by
    dsimp only [C0_step0]
    have h1 : 32 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) ≤ (32 / 100000 : ℝ) * t * (s_max : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left ht1μ_max (show 0 ≤ 32 * t * (s_max : ℝ) by positivity)
      linarith only [hm, show 32 * t * (s_max : ℝ) * (t * (1 + 13 * (ρ : ℝ))) = 32 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) by ring]
    have h2 : 200001 * t ^ 2 * (1 + 13 * (ρ : ℝ)) ≤ (3 / 100000 : ℝ) * t * (s_max : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left ht1μ_max (show 0 ≤ 200001 * t by positivity)
      have ha : 200001 * t * (1 / 100000 : ℝ) ≤ (3 / 100000 : ℝ) * t * (s_max : ℝ) := by nlinarith only [hs_ge, ht0]
      linarith only [hm, ha, show 200001 * t * (t * (1 + 13 * (ρ : ℝ))) = 200001 * t ^ 2 * (1 + 13 * (ρ : ℝ)) by ring]
    have h3 : 12 * t / (s_max : ℝ) ≤ (1 / 100000 : ℝ) * t * (s_max : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      have hsq : (100000 : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 2 := by nlinarith only [hs_ge]
      nlinarith only [hsq, ht0]
    have h4 : (36 / 100000 : ℝ) * t * (s_max : ℝ) ≤ (1 / 1000 : ℝ) * θ' * (s_max : ℝ) := by
      nlinarith only [hθ'_ge, ht0, hs_pos]
    linarith only [h1, h2, h3, h4]
  -- Helper: given `0 ≤ Λ_r` and `Λ_r * C(n_r, 2) ≤ C0_step0 * n_r`, deduce items (3), (4), (5)!
  have hdeduce : ∀ r : ℕ, k_top ≤ r → (hrk : r < k) →
      0 ≤ lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r →
      lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((nSuf a_ord r).choose 2 : ℝ) ≤ C0_step0 * (nSuf a_ord r : ℝ) →
      lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r
          ≤ (1 / 8 : ℝ) * θ' * ((a_ord ⟨r, hrk⟩ : ℝ) / (nSuf a_ord r : ℝ))
      ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r ≤ 2 * t
      ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((bCap a_ord s_max ρ r : ℝ) - 1)
          ≤ 36 * (ρ : ℝ) * θ' := fun r hr hrk hΛ0 hΛ_C2 => by
    set n_r := nSuf a_ord r
    set a_r := a_ord ⟨r, hrk⟩
    have ha_lo : (s_max : ℝ) / 4 ≤ (a_r : ℝ) := by
      have : (s_max : ℝ) ≤ 4 * (a_r : ℝ) := by exact_mod_cast hbot_lo ⟨r, hrk⟩ hr
      linarith only [this]
    have ha_hiR : (a_r : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨r, hrk⟩
    have ha_le_n : (a_r : ℝ) ≤ (n_r : ℝ) := by
      have hmem : (⟨r, hrk⟩ : Fin k) ∈ Finset.univ.filter (fun u : Fin k => r ≤ u.1) := by simp
      exact_mod_cast Finset.single_le_sum (f := a_ord) (fun _ _ => Nat.zero_le _) hmem
    have hn_ge : (25000 : ℝ) ≤ (n_r : ℝ) := by linarith only [ha_lo, hs_ge, ha_le_n]
    have hn_pos : (0 : ℝ) < (n_r : ℝ) := by linarith only [hn_ge]
    have hnm1_pos : (0 : ℝ) < (n_r : ℝ) - 1 := by linarith only [hn_ge]
    have hΛ_le1 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r ≤ 2 * C0_step0 / ((n_r : ℝ) - 1) := by
      rw [choose_two_cast] at hΛ_C2
      rw [le_div_iff₀ hnm1_pos]
      have h1 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((n_r : ℝ) - 1) * (n_r : ℝ)
          ≤ 2 * C0_step0 * (n_r : ℝ) := by linarith only [hΛ_C2]
      exact le_of_mul_le_mul_right h1 hn_pos
    have hΛ_le2 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r ≤ (1 / 8 : ℝ) * θ' * ((a_r : ℝ) / (n_r : ℝ)) := by
      have h1 : 2 * C0_step0 / ((n_r : ℝ) - 1) ≤ (4 / 1000 : ℝ) * θ' * (s_max : ℝ) / (n_r : ℝ) := by
        rw [div_le_div_iff₀ hnm1_pos hn_pos]
        have h2 : 2 * C0_step0 ≤ (2 / 1000 : ℝ) * θ' * (s_max : ℝ) := by linarith only [hC0_le]
        have h3 : (n_r : ℝ) ≤ 2 * ((n_r : ℝ) - 1) := by linarith only [hn_ge]
        have hm := mul_le_mul h2 h3 hn_pos.le (by positivity)
        linarith only [hm]
      have h2 : (4 / 1000 : ℝ) * θ' * (s_max : ℝ) / (n_r : ℝ) ≤ (1 / 8 : ℝ) * θ' * ((a_r : ℝ) / (n_r : ℝ)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hn_pos hn_pos]
        have h3 : (4 / 1000 : ℝ) * θ' * (s_max : ℝ) ≤ (1 / 8 : ℝ) * θ' * (a_r : ℝ) := by nlinarith only [ha_lo, hθ'_pos]
        exact mul_le_mul_of_nonneg_right h3 hn_pos.le
      exact le_trans hΛ_le1 (le_trans h1 h2)
    have hgb_le := gammaBase_le_sorted_self a_ord ht0 hs_max hbot_lo hbot_sort hr hrk
    dsimp only at hgb_le
    have hgb_le_θ' : gammaBase a_ord t r ≤ θ' := by
      have h1 : ((a_r : ℝ) - 1) / ((n_r : ℝ) - 1) ≤ 1 := by rw [div_le_one hnm1_pos]; linarith only [ha_le_n]
      have := mul_le_mul_of_nonneg_left h1 hθ'_pos.le
      linarith only [hgb_le, this, show θ' * (((a_r : ℝ) - 1) / ((n_r : ℝ) - 1)) = θ' * ((a_r : ℝ) - 1) / ((n_r : ℝ) - 1) by ring]
    have hγ_le2t : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r ≤ 2 * t := by
      unfold gammaAt
      have h1 : (a_r : ℝ) / (n_r : ℝ) ≤ 1 := (div_le_one hn_pos).mpr ha_le_n
      nlinarith only [hgb_le_θ', hΛ_le2, h1, hθ'_le, hθ'_pos]
    have hB_sub : (bCap a_ord s_max ρ r : ℝ) - 1 ≤ 12 * (ρ : ℝ) * (n_r : ℝ) / (s_max : ℝ) := by
      unfold bCap
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 12 * (ρ : ℝ) * (n_r : ℝ) / (s_max : ℝ) by positivity)
      linarith only [hlt]
    have hB_ge1 : (1 : ℝ) ≤ (bCap a_ord s_max ρ r : ℝ) := by
      unfold bCap
      have h1 : (1 : ℝ) ≤ 12 * (ρ : ℝ) * (n_r : ℝ) / (s_max : ℝ) := by
        rw [le_div_iff₀ hs_pos]; nlinarith only [hρ_ge, ha_lo, ha_le_n, hs_ge]
      exact le_trans h1 (Nat.le_ceil _)
    have hD0 : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((bCap a_ord s_max ρ r : ℝ) - 1) ≤ 36 * (ρ : ℝ) * θ' := by
      have hγ_nn : 0 ≤ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r := by
        unfold gammaAt gammaBase
        have hgb0 : 0 ≤ if 2 ≤ nSuf a_ord r then (Real.exp t - 1) * (qSuf a_ord r : ℝ) / ((nSuf a_ord r).choose 2 : ℝ) else 0 := by
          split_ifs
          · exact div_nonneg (mul_nonneg hθ'_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          · exact le_rfl
        linarith only [hgb0, hΛ0]
      have h1 : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob r ≤ 2 * θ' * (s_max : ℝ) / (n_r : ℝ) := by
        unfold gammaAt
        have ha : θ' * ((a_r : ℝ) - 1) / ((n_r : ℝ) - 1) ≤ (3 / 2 : ℝ) * θ' * (s_max : ℝ) / (n_r : ℝ) := by
          rw [div_le_div_iff₀ hnm1_pos hn_pos]
          have hA : ((a_r : ℝ) - 1) * (n_r : ℝ) ≤ (3 / 2 : ℝ) * (s_max : ℝ) * ((n_r : ℝ) - 1) := by nlinarith only [ha_hiR, hn_ge, hs_ge]
          have hm := mul_le_mul_of_nonneg_left hA hθ'_pos.le
          linarith only [hm]
        have hb : (1 / 8 : ℝ) * θ' * ((a_r : ℝ) / (n_r : ℝ)) ≤ (1 / 2 : ℝ) * θ' * (s_max : ℝ) / (n_r : ℝ) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hn_pos hn_pos]
          have hB : (1 / 8 : ℝ) * θ' * (a_r : ℝ) ≤ (1 / 2 : ℝ) * θ' * (s_max : ℝ) := by nlinarith only [ha_hiR, hθ'_pos]
          exact mul_le_mul_of_nonneg_right hB hn_pos.le
        have hsum : (3 / 2 : ℝ) * θ' * (s_max : ℝ) / (n_r : ℝ) + (1 / 2 : ℝ) * θ' * (s_max : ℝ) / (n_r : ℝ) = 2 * θ' * (s_max : ℝ) / (n_r : ℝ) := by ring
        linarith only [hgb_le, ha, hΛ_le2, hb, hsum]
      have hm := mul_le_mul h1 hB_sub (by linarith only [hB_ge1]) (by positivity)
      have hrew : (2 * θ' * (s_max : ℝ) / (n_r : ℝ)) * (12 * (ρ : ℝ) * (n_r : ℝ) / (s_max : ℝ)) = 24 * (ρ : ℝ) * θ' := by
        field_simp [hn_pos.ne', hs_pos.ne']; ring
      nlinarith only [hm, hrew, hρ_ge, hθ'_pos]
    exact ⟨hΛ_le2, hγ_le2t, hD0⟩
  -- Backward induction on `m := k - 1 - r` (`m = 0` is `r = k - 1`)!
  suffices hind : ∀ m : ℕ, (hm : m < k - k_top) →
      let r := k - 1 - m
      0 ≤ lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r
      ∧ lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((nSuf a_ord r).choose 2 : ℝ)
          ≤ C0_step0 * (nSuf a_ord r : ℝ) by
    intro r hr hrk
    have hm : k - 1 - r < k - k_top := by omega
    have hpair := hind (k - 1 - r) hm
    have heq : k - 1 - (k - 1 - r) = r := by omega
    rw [heq] at hpair
    obtain ⟨h3, h4, h5⟩ := hdeduce r hr hrk hpair.1 hpair.2
    exact ⟨hpair.1, hpair.2, h3, h4, h5⟩
  intro m
  induction m with
  | zero =>
    intro hm
    have heq : k - (k - 1 - 0) = 1 := by omega
    have hΛ0 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (k - 1 - 0) = 0 := by
      unfold lambdaAt; rw [heq, dpRec]
    dsimp only; rw [hΛ0, zero_mul]
    exact ⟨le_rfl, mul_nonneg (by dsimp only [C0_step0]; positivity) (Nat.cast_nonneg _)⟩
  | succ m ihm =>
    intro hm
    set i := k - 1 - (m + 1)
    have hi_lo : k_top ≤ i := by omega
    have hi_hi : i + 1 < k := by omega
    have hi_k : i < k := by omega
    have hi1_eq : k - 1 - m = i + 1 := by omega
    have hprev := ihm (by omega)
    rw [hi1_eq] at hprev
    obtain ⟨hΛ1_le, hγ1_le2t, _⟩ := hdeduce (i + 1) (by omega) hi_hi hprev.1 hprev.2
    set a_i := a_ord ⟨i, hi_k⟩
    set n1 := nSuf a_ord (i + 1)
    set n_i := nSuf a_ord i
    set x := xAt a_ord i
    set μ_i := muAt a_ord s_max ρ i
    set γ' := gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
    have hn_eq : n_i = a_i + n1 := nSuf_step a_ord hi_k
    have hn_cast : (n_i : ℝ) = (a_i : ℝ) + (n1 : ℝ) := by exact_mod_cast hn_eq
    have ha_lo : (s_max : ℝ) / 4 ≤ (a_i : ℝ) := by
      have : (s_max : ℝ) ≤ 4 * (a_i : ℝ) := by exact_mod_cast hbot_lo ⟨i, hi_k⟩ hi_lo
      linarith only [this]
    have ha_hiR : (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hi_k⟩
    have hn1_ge : (25000 : ℝ) ≤ (n1 : ℝ) := by
      have h1 := nSuf_ge_mul_quarter a_ord hbot_lo (show k_top ≤ i + 1 by omega) (by omega)
      have hkr : (1 : ℝ) ≤ ((k - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - (i + 1) by omega)
      nlinarith only [h1, hkr, hs_ge]
    have ha_ge : (25000 : ℝ) ≤ (a_i : ℝ) := by linarith only [ha_lo, hs_ge]
    have hn_ge : (50000 : ℝ) ≤ (n_i : ℝ) := by linarith only [hn_cast, ha_ge, hn1_ge]
    have hn_pos : (0 : ℝ) < (n_i : ℝ) := by linarith only [hn_ge]
    have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by linarith only [hn1_ge]
    have hnm1_pos : (0 : ℝ) < (n_i : ℝ) - 1 := by linarith only [hn_ge]
    have hn1m1_pos : (0 : ℝ) < (n1 : ℝ) - 1 := by linarith only [hn1_ge]
    have hx_eq : x = (a_i : ℝ) / (n_i : ℝ) := by dsimp only [x, xAt, a_i, n_i]; simp only [hi_k, ↓reduceDIte]
    have h1x_eq : 1 - x = (n1 : ℝ) / (n_i : ℝ) := by rw [hx_eq, hn_cast]; field_simp [hn_pos.ne']; ring
    have hx0 : 0 < x := by rw [hx_eq]; positivity
    have hx1 : x < 1 := by rw [hx_eq, div_lt_one hn_pos]; linarith only [hn_cast, hn1_ge]
    have h1x_pos : 0 < 1 - x := by linarith only [hx1]
    obtain ⟨hμ0, hμ_hi, _⟩ := muAt_bounds a_ord hs_max hρ ha_hi hbot_lo hi_lo hi_hi
    -- Prove `γ' * (1 - x) ≤ (5/4) * θ' * x` and `|δ_lin| ≤ t * x`!
    have hγ'_nn : 0 ≤ γ' := by
      dsimp only [γ']; unfold gammaAt gammaBase
      have hgb0 : 0 ≤ if 2 ≤ nSuf a_ord (i + 1) then (Real.exp t - 1) * (qSuf a_ord (i + 1) : ℝ) / ((nSuf a_ord (i + 1)).choose 2 : ℝ) else 0 := by
        split_ifs
        · exact div_nonneg (mul_nonneg hθ'_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        · exact le_rfl
      linarith only [hgb0, hprev.1]
    have hγ'_rel : γ' * (1 - x) ≤ (5 / 4 : ℝ) * θ' * x := by
      have hgb := gammaBase_le_sorted_self a_ord ht0 hs_max hbot_lo hbot_sort (show k_top ≤ i + 1 by omega) hi_hi
      dsimp only at hgb
      have ha_sort : (a_ord ⟨i + 1, hi_hi⟩ : ℝ) ≤ (a_i : ℝ) := by
        exact_mod_cast hbot_sort ⟨i, hi_k⟩ ⟨i + 1, hi_hi⟩ hi_lo (Nat.le_succ i)
      have h1 : gammaBase a_ord t (i + 1) * (1 - x) ≤ (11 / 10 : ℝ) * θ' * x := by
        have hm : gammaBase a_ord t (i + 1) * (1 - x)
            ≤ θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ)) := by
          rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hgb (div_nonneg hn1_pos.le hn_pos.le)
        have h2 : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
            ≤ (11 / 10 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) := by
          have hrew : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
              = (θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ)) / (((n1 : ℝ) - 1) * (n_i : ℝ)) := by
            field_simp [hn1m1_pos.ne', hn_pos.ne']
          rw [hrew, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hn1m1_pos hn_pos) hn_pos]
          have hA : ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) ≤ (11 / 10 : ℝ) * (a_i : ℝ) * ((n1 : ℝ) - 1) := by
            nlinarith only [ha_sort, hn1_ge, ha_ge]
          have hmA := mul_le_mul_of_nonneg_left hA (mul_pos hθ'_pos hn_pos).le
          linarith only [hmA,
            show θ' * (n_i : ℝ) * (((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ))
                = θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) * (n_i : ℝ) by ring,
            show θ' * (n_i : ℝ) * ((11 / 10 : ℝ) * (a_i : ℝ) * ((n1 : ℝ) - 1))
                = 11 / 10 * θ' * (a_i : ℝ) * (((n1 : ℝ) - 1) * (n_i : ℝ)) by ring]
        rw [← hx_eq] at h2; exact le_trans hm h2
      have h2 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x) ≤ (1 / 8 : ℝ) * θ' * x := by
        have hm : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x)
            ≤ (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n1 : ℝ)) * ((n1 : ℝ) / (n_i : ℝ)) := by
          rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hΛ1_le (div_nonneg hn1_pos.le hn_pos.le)
        have hrew : (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n1 : ℝ)) * ((n1 : ℝ) / (n_i : ℝ))
            = (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n_i : ℝ)) := by field_simp [hn1_pos.ne', hn_pos.ne']
        have ha : (a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n_i : ℝ) ≤ x := by rw [hx_eq]; exact div_le_div_of_nonneg_right ha_sort hn_pos.le
        rw [hrew] at hm
        have h3 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1 / 8 : ℝ) * θ' by positivity)
        linarith only [hm, h3]
      dsimp only [γ']; unfold gammaAt
      have hadd : (11 / 10 : ℝ) * θ' * x + (1 / 8 : ℝ) * θ' * x ≤ (5 / 4 : ℝ) * θ' * x := by
        have : 0 ≤ θ' * x := mul_nonneg hθ'_pos.le hx0.le; linarith only [this]
      linarith only [h1, h2, hadd, show (gammaBase a_ord t (i + 1) + lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) * (1 - x)
          = gammaBase a_ord t (i + 1) * (1 - x) + lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x) by ring]
    set δ_lin : ℝ := t * x - γ' * (1 - x)
    have hδ_abs : |δ_lin| ≤ t * x := by
      dsimp only [δ_lin]; rw [abs_le]
      have h1 : (5 / 4 : ℝ) * θ' * x ≤ 2 * t * x := by nlinarith only [hθ'_le, hx0, ht0]
      constructor <;> nlinarith only [hγ'_rel, h1, hγ'_nn, h1x_pos]
    -- Bound `deltaLambdaAt ... i * C(n_i, 2) ≤ C0_step0 * a_i`!
    have hΔΛ_nn : 0 ≤ deltaLambdaAt a_ord s_max ρ t γ' i := by
      unfold deltaLambdaAt
      have h1 : 0 ≤ (t ^ 2 + 3 * t / (n_i : ℝ)) * (x * (1 - x) / ((n_i : ℝ) - 1)) := by positivity
      have h2 : 0 ≤ 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) := by positivity
      have h3 : 0 ≤ max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 := mul_nonneg (le_max_left _ _) (sq_nonneg x)
      have h4 : 0 ≤ 2 * δ_lin ^ 2 * x * (1 - x) * (bEff a_ord s_max ρ i : ℝ) := by positivity
      have h5 : 0 ≤ 350000 * t ^ 3 * (1 + μ_i) * x ^ 2 := by positivity
      linarith only [h1, h2, h3, h4, h5]
    have hΔΛ_C2 : deltaLambdaAt a_ord s_max ρ t γ' i * (n_i.choose 2 : ℝ) ≤ C0_step0 * (a_i : ℝ) := by
      rw [choose_two_cast]
      have hch_le : (n_i : ℝ) * ((n_i : ℝ) - 1) / 2 ≤ (n_i : ℝ) ^ 2 / 2 := by nlinarith only [hn_pos]
      have hx2_ch : x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) ≤ (a_i : ℝ) ^ 2 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hch_le (sq_nonneg x)
        have h2 : x ^ 2 * ((n_i : ℝ) ^ 2 / 2) = (a_i : ℝ) ^ 2 / 2 := by rw [hx_eq]; field_simp [hn_pos.ne']
        linarith only [h1, h2]
      have hT1 : (t ^ 2 + 3 * t / (n_i : ℝ)) * (x * (1 - x) / ((n_i : ℝ) - 1)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ (t ^ 2 + 12 * t / (s_max : ℝ)) * (a_i : ℝ) := by
        have hrew : (t ^ 2 + 3 * t / (n_i : ℝ)) * (x * (1 - x) / ((n_i : ℝ) - 1)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            = (t ^ 2 + 3 * t / (n_i : ℝ)) * (a_i : ℝ) * ((1 - x) / 2) := by
          rw [hx_eq]; field_simp [hn_pos.ne', hnm1_pos.ne']
        rw [hrew]
        have h3n : 3 * t / (n_i : ℝ) ≤ 12 * t / (s_max : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hs_pos]; nlinarith only [ha_lo, hn_cast, hn1_ge, ht0]
        have h1x_le1 : (1 - x) / 2 ≤ 1 := by linarith only [hx0]
        have hA : (t ^ 2 + 3 * t / (n_i : ℝ)) * (a_i : ℝ) ≤ (t ^ 2 + 12 * t / (s_max : ℝ)) * (a_i : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [h3n]) (by linarith only [ha_ge])
        have hB : 0 ≤ (t ^ 2 + 12 * t / (s_max : ℝ)) * (a_i : ℝ) := by positivity
        nlinarith only [hA, hB, h1x_le1, h1x_pos]
      have hT2 : 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ 200000 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (a_i : ℝ) := by
        have hrew : (x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            = (a_i : ℝ) * (1 - x) * (((n_i : ℝ) - 1) / (2 * (n_i : ℝ))) := by
          rw [hx_eq]; field_simp [hn_pos.ne']
        have hf : (1 - x) * (((n_i : ℝ) - 1) / (2 * (n_i : ℝ))) ≤ 1 / 2 := by
          have h1 : ((n_i : ℝ) - 1) / (2 * (n_i : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn_pos]
          nlinarith only [h1, hx0, h1x_pos]
        have h1 : 400000 * t ^ 2 * (1 + μ_i) ≤ 400000 * t ^ 2 * (1 + 13 * (ρ : ℝ)) := by nlinarith only [hμ_hi, sq_nonneg t]
        have h2 : (x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) ≤ (a_i : ℝ) * (1 / 2) := by
          rw [hrew, mul_assoc]; exact mul_le_mul_of_nonneg_left hf (by linarith only [ha_ge])
        have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith only [hm, show 400000 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * ((a_i : ℝ) * (1 / 2)) = 200000 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (a_i : ℝ) by ring,
          show 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            = 400000 * t ^ 2 * (1 + μ_i) * ((x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)) by ring]
      have hT3 : max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ t ^ 2 * (s_max : ℝ) * (a_i : ℝ) := by
        have hm : max 0 (-t * δ_lin + δ_lin ^ 2 / 2) ≤ 2 * t ^ 2 := by
          refine max_le (by positivity) ?_
          have h1 : -t * δ_lin ≤ t ^ 2 * x := by nlinarith only [(abs_le.mp hδ_abs).1, ht0]
          have h2 : δ_lin ^ 2 ≤ t ^ 2 * x ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2; rw [sq_abs] at this; linarith only [this, show (t * x) ^ 2 = t ^ 2 * x ^ 2 by ring]
          nlinarith only [h1, h2, hx0, hx1, sq_nonneg t]
        have h1 := mul_le_mul hm hx2_ch (by positivity) (by positivity)
        have h2 : (a_i : ℝ) ^ 2 ≤ (s_max : ℝ) * (a_i : ℝ) := by nlinarith only [ha_hiR, ha_ge]
        nlinarith only [h1, h2, sq_nonneg t]
      have hT4 : 2 * δ_lin ^ 2 * x * (1 - x) * (bEff a_ord s_max ρ i : ℝ) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ 13 * t ^ 2 * (ρ : ℝ) * (s_max : ℝ) * (a_i : ℝ) := by
        have hδ2 : δ_lin ^ 2 ≤ t ^ 2 * x ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2; rw [sq_abs] at this; linarith only [this, show (t * x) ^ 2 = t ^ 2 * x ^ 2 by ring]
        have hrew : 2 * δ_lin ^ 2 * x * (1 - x) * (bEff a_ord s_max ρ i : ℝ) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            = 2 * δ_lin ^ 2 * (1 - x) * μ_i * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) := by
          dsimp only [μ_i, muAt]; ring
        rw [hrew]
        have h1 : 2 * δ_lin ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) ≤ t ^ 2 * (a_i : ℝ) ^ 2 := by
          have ha := mul_le_mul_of_nonneg_right hδ2 (show 0 ≤ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) by positivity)
          have hb := mul_le_mul_of_nonneg_left hx2_ch (show 0 ≤ 2 * t ^ 2 by positivity)
          linarith only [ha, hb]
        have h2 : (1 - x) * μ_i ≤ 13 * (ρ : ℝ) := by nlinarith only [hμ_hi, hμ0, hx0, hx1]
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 : (a_i : ℝ) ^ 2 ≤ (s_max : ℝ) * (a_i : ℝ) := by nlinarith only [ha_hiR, ha_ge]
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 13 * t ^ 2 * (ρ : ℝ) by positivity)
        linarith only [h3, h5,
          show 2 * δ_lin ^ 2 * (1 - x) * μ_i * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
              = 2 * δ_lin ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) * ((1 - x) * μ_i) by ring,
          show t ^ 2 * (a_i : ℝ) ^ 2 * (13 * (ρ : ℝ)) = 13 * t ^ 2 * (ρ : ℝ) * (a_i : ℝ) ^ 2 by ring,
          show 13 * t ^ 2 * (ρ : ℝ) * ((s_max : ℝ) * (a_i : ℝ)) = 13 * t ^ 2 * (ρ : ℝ) * (s_max : ℝ) * (a_i : ℝ) by ring]
      have hT5 : 350000 * t ^ 3 * (1 + μ_i) * x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ 18 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (a_i : ℝ) := by
        have h1 : 350000 * t ^ 3 * (1 + μ_i) ≤ 36 * t ^ 2 * (1 + 13 * (ρ : ℝ)) := by
          have ha : 350000 * t ^ 3 ≤ 36 * t ^ 2 := by nlinarith only [ht0, ht1]
          nlinarith only [ha, hμ_hi, hμ0, sq_nonneg t, hρ_ge]
        have h2 := mul_le_mul h1 hx2_ch (by positivity) (by positivity)
        have h3 : (a_i : ℝ) ^ 2 ≤ (s_max : ℝ) * (a_i : ℝ) := by nlinarith only [ha_hiR, ha_ge]
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 18 * t ^ 2 * (1 + 13 * (ρ : ℝ)) by positivity)
        linarith only [h2, h4,
          show 350000 * t ^ 3 * (1 + μ_i) * x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
              = 350000 * t ^ 3 * (1 + μ_i) * (x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)) by ring,
          show 36 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * ((a_i : ℝ) ^ 2 / 2) = 18 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (a_i : ℝ) ^ 2 by ring,
          show 18 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * ((s_max : ℝ) * (a_i : ℝ))
              = 18 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (a_i : ℝ) by ring]
      unfold deltaLambdaAt
      dsimp only [C0_step0]
      have hnn1 : 0 ≤ t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (a_i : ℝ) := by positivity
      have hnn2 : 0 ≤ t ^ 2 * (1 + 13 * (ρ : ℝ)) * (a_i : ℝ) := by positivity
      nlinarith only [hT1, hT2, hT3, hT4, hT5, hnn1, hnn2, hρ_ge, hs_ge, ha_ge, sq_nonneg t]
    have hstep := (dpRec_step_bot a_ord k_top s_max ρ t τ_tail δ_glob hi_lo hi_hi).1
    have hni2 : 2 ≤ n_i := by
      have : (2 : ℝ) ≤ (n_i : ℝ) := by linarith only [hn_ge]
      exact_mod_cast this
    have hch_pos : (0 : ℝ) < (n_i.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hni2)
    constructor
    · rw [hstep]
      exact add_nonneg (mul_nonneg hprev.1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hΔΛ_nn
    · rw [hstep, add_mul, mul_assoc, div_mul_cancel₀ _ hch_pos.ne']
      linarith only [hprev.2, hΔΛ_C2,
        show C0_step0 * (n_i : ℝ) = C0_step0 * (a_i : ℝ) + C0_step0 * (n1 : ℝ) by rw [hn_cast]; ring]

/-! ### Part 4: Backward DP Induction, Step-5 Sharp Sums, & Master Theorem 3.6 -/

/-- Exact telescoping identity: `Λ_0 * C(n_0, 2) = ∑_{i=k_top}^{k-2} ΔΛ_i * C(n_i, 2)`
and `c_0 = k_top * Δc_top + ∑_{i=k_top}^{k-2} Δc_bot(i)`. -/
private lemma dpRec_telescope (a_ord : Fin k → ℕ) {k_top s_max ρ : ℕ}
    {t τ_tail δ_glob : ℝ}
    (hk_bot : k_top < k) (hs_max : 100000 ≤ s_max)
    (hbot_lo : ∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a_ord r) :
    lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * ((nSuf a_ord 0).choose 2 : ℝ)
      = ∑ i ∈ Finset.Ico k_top (k - 1),
          deltaLambdaAt a_ord s_max ρ t (gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) i
            * ((nSuf a_ord i).choose 2 : ℝ)
    ∧ cAt a_ord k_top s_max ρ t τ_tail δ_glob 0
      = (k_top : ℝ) * deltaCTopVal k s_max ρ t τ_tail
        + ∑ i ∈ Finset.Ico k_top (k - 1), deltaCBotAt a_ord s_max ρ t τ_tail δ_glob i := by
  have hn_ge2 : ∀ i : ℕ, i < k → 2 ≤ nSuf a_ord i := fun i hik => by
    have h1 := nSuf_mono a_ord (show i ≤ k - 1 by omega)
    have h2 := nSuf_ge_mul_quarter a_ord hbot_lo (show k_top ≤ k - 1 by omega) (by omega)
    have hkr : (1 : ℝ) ≤ ((k - (k - 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - (k - 1) by omega)
    have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
    have hR : (25000 : ℝ) ≤ (nSuf a_ord (k - 1) : ℝ) := by nlinarith only [h2, hkr, hsR]
    have hnat : 25000 ≤ nSuf a_ord (k - 1) := by exact_mod_cast hR
    omega
  -- Prove by backward induction on `m = k - 1 - r` for all `0 ≤ r ≤ k - 1`!
  suffices hind : ∀ m : ℕ, m ≤ k - 1 →
      let r := k - 1 - m
      lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob r * ((nSuf a_ord r).choose 2 : ℝ)
        = ∑ i ∈ Finset.Ico (max r k_top) (k - 1),
            deltaLambdaAt a_ord s_max ρ t (gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) i
              * ((nSuf a_ord i).choose 2 : ℝ)
      ∧ cAt a_ord k_top s_max ρ t τ_tail δ_glob r
        = ((k_top - r : ℕ) : ℝ) * deltaCTopVal k s_max ρ t τ_tail
          + ∑ i ∈ Finset.Ico (max r k_top) (k - 1), deltaCBotAt a_ord s_max ρ t τ_tail δ_glob i by
    have h := hind (k - 1) le_rfl
    dsimp only at h
    have heq : k - 1 - (k - 1) = 0 := by omega
    rw [heq, Nat.sub_zero, max_eq_right (Nat.zero_le k_top)] at h
    exact h
  intro m
  induction m with
  | zero =>
    intro _
    dsimp only
    have hr : k - 1 - 0 = k - 1 := by omega
    rw [hr]
    have hk1 : k - (k - 1) = 1 := by omega
    have hΛ0 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (k - 1) = 0 := by unfold lambdaAt; rw [hk1, dpRec]
    have hc0 : cAt a_ord k_top s_max ρ t τ_tail δ_glob (k - 1) = 0 := by unfold cAt; rw [hk1, dpRec]
    have hmax : max (k - 1) k_top = k - 1 := max_eq_left (by omega)
    rw [hΛ0, hc0, hmax, Finset.Ico_eq_empty (by omega), show k_top - (k - 1) = 0 by omega]
    simp
  | succ m ihm =>
    intro hm
    dsimp only
    set i := k - 1 - (m + 1)
    have hi_hi : i + 1 < k := by omega
    have hi1_eq : k - 1 - m = i + 1 := by omega
    have hprev := ihm (by omega)
    dsimp only at hprev
    rw [hi1_eq] at hprev
    have hch_pos : (0 : ℝ) < ((nSuf a_ord i).choose 2 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (hn_ge2 i (by omega)))
    by_cases hbot : k_top ≤ i
    · have hst := dpRec_step_bot a_ord k_top s_max ρ t τ_tail δ_glob hbot hi_hi
      have hmax1 : max i k_top = i := max_eq_left hbot
      have hmax2 : max (i + 1) k_top = i + 1 := max_eq_left (by omega)
      have hIco : Finset.Ico i (k - 1) = insert i (Finset.Ico (i + 1) (k - 1)) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hmax2, show k_top - (i + 1) = 0 by omega] at hprev
      rw [hmax1, hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp), show k_top - i = 0 by omega]
      constructor
      · rw [hst.1, add_mul, mul_assoc, div_mul_cancel₀ _ hch_pos.ne', hprev.1, add_comm]
      · rw [hst.2, hprev.2]; ring
    · have htop : i < k_top := by omega
      have hst := dpRec_step_top a_ord k_top s_max ρ t τ_tail δ_glob htop hi_hi
      have hmax1 : max i k_top = k_top := max_eq_right (by omega)
      have hmax2 : max (i + 1) k_top = k_top := max_eq_right (by omega)
      have hsub : ((k_top - i : ℕ) : ℝ) = ((k_top - (i + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k_top - i = k_top - (i + 1) + 1 by omega)
      rw [hmax2] at hprev
      rw [hmax1]
      constructor
      · rw [hst.1, mul_assoc, div_mul_cancel₀ _ hch_pos.ne', hprev.1]
      · rw [hst.2, hprev.2, hsub]; ring

set_option maxHeartbeats 1200000 in
/-- **Master Backward DP Induction on `tableExp`:**
Under the non-circular global conditions, proves for EVERY `r ≤ k` and EVERY column profile `b`
with `∑ b_j = nSuf (k - r)` and `∀ j, b j ≤ s_max`:
`tableExp t ρ (suffix rows from k - r) b ≤ exp (γ_{k-r} * ∑ psi2Cap B_{k-r} (b j) + c_{k-r})`! -/
private theorem engine1_tableExp_dp_le (a_ord : Fin k → ℕ) {k_top s_max ρ : ℕ}
    {t R_star M_A τ_tail δ_glob : ℝ}
    (hk_bot : k_top < k) (hs_max : 100000 ≤ s_max) (hρ : 1000 ≤ ρ)
    (ha_hi : ∀ r : Fin k, a_ord r ≤ s_max)
    (htop_hi : ∀ r : Fin k, r.1 < k_top → 4 * a_ord r < s_max)
    (hbot_lo : ∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a_ord r)
    (hbot_sort : ∀ r₁ r₂ : Fin k, k_top ≤ r₁.1 → r₁.1 ≤ r₂.1 → a_ord r₂ ≤ a_ord r₁)
    (hcap_top : s_max ^ 2 ≤ 12 * ρ * nSuf a_ord k_top)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000)
    (hsmall : (ρ : ℝ) ^ 2 * (Real.exp t - 1) ≤ 1 / (10 ^ 10 : ℝ))
    (htμ_max : t * (13 * (ρ : ℝ)) ≤ 1 / 10000)
    (htμ2_max : t * (13 * (ρ : ℝ)) ^ 2 ≤ 1 / 10000)
    (ht1μ_max : t * (1 + 13 * (ρ : ℝ)) ≤ 1 / 100000)
    (htμ_sr_max : t * (13 * (ρ : ℝ)) * (1 + Real.sqrt (13 * (ρ : ℝ))) ≤ 1 / 1000000)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10)
    (hMA_ge : (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 + (25 / 4 : ℝ) * (Real.exp t - 1) * (13 * (ρ : ℝ)) ^ 2 ≤ M_A)
    (hR0 : 0 ≤ R_star)
    (hcore_h_glob : (3 * t / 2) * (R_star ^ 2 + R_star + 13 * (ρ : ℝ)) ≤ 1 / 20)
    (hcore_δ_glob : 25 * (Real.exp t - 1) * (ρ : ℝ) * R_star ≤ 1 / 20)
    (hδ_sr_top : 50 * (Real.exp t - 1) * (ρ : ℝ) * (1 + Real.sqrt (ρ : ℝ)) ≤ 1 / 100)
    (hτ_nn : 0 ≤ τ_tail)
    (hτ_col_glob : ((s_max : ℝ) ^ 4 + 1) * τ_tail ≤ 1 / 100000)
    (hT3_glob : 30 * (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) * τ_tail
        ≤ (1 / 10 : ℝ) * t * ((s_max : ℝ) ^ 2 / (20 * (nSuf a_ord 0 : ℝ))))
    (hT4_glob : 400 * (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) * τ_tail ≤ (1 / 100 : ℝ) * ((s_max : ℝ) / 20))
    (hT5_glob : 20000 * (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail ≤ 1 / 100)
    (htail_glob : ∀ (b_c : ℕ), b_c ≤ s_max → ∀ (x_c y_c : ℝ),
        0 < x_c → x_c ≤ 4 / 5 → x_c * (b_c : ℝ) ≤ 13 * (ρ : ℝ) →
        0 < y_c → y_c ≤ 9 / 10 → |y_c - x_c| * (b_c : ℝ) ≤ 1 / 2 →
        ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|),
          binomPMF b_c y_c m ≤ τ_tail)
    (hδ0 : 0 < δ_glob) (hδ_le : δ_glob ≤ 1 / (80 * Real.sqrt (12 * (ρ : ℝ))))
    (hδ_quartic_glob : 500 * (ρ : ℝ) * (s_max : ℝ) * δ_glob ^ 4 ≤ 1 / 2)
    (hcaseB_glob : 1000001 * (ρ : ℝ) / ((s_max : ℝ) / 20) ≤ 0.10 * (Real.exp t - 1) * (ρ : ℝ) ^ 2)
    (hcaseA_glob : Real.log (3 * Real.sqrt (s_max : ℝ)) ≤ 0.015 * (ρ : ℝ) * (Real.exp t - 1) * ((s_max : ℝ) / 4))
    (hρθa_glob : 1 ≤ 0.019 * (ρ : ℝ) * (Real.exp t - 1) * ((s_max : ℝ) / 4)) :
    ∀ (r : ℕ) (hr : r ≤ k) (b : Fin k → ℕ),
      (∑ j : Fin k, b j = nSuf a_ord (k - r)) →
      (∀ j : Fin k, b j ≤ s_max) →
      tableExp k t ρ (List.ofFn (fun u : Fin r => a_ord ⟨k - r + u.1, by omega⟩)) b
        ≤ Real.exp (gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (k - r)
              * (∑ j : Fin k, (psi2Cap (bCap a_ord s_max ρ (k - r)) (b j) : ℝ))
            + cAt a_ord k_top s_max ρ t τ_tail δ_glob (k - r)) := by
  set θ' : ℝ := Real.exp t - 1
  obtain ⟨hθ'_lo, hθ'_hi⟩ := exp_sub_one_bounds ht0 ht1
  have hθ'_ge : t ≤ θ' := by dsimp only [θ']; nlinarith only [hθ'_lo, sq_nonneg t]
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le ht0 hθ'_ge
  have hθ'_le : θ' ≤ (11 / 10 : ℝ) * t := by dsimp only [θ']; nlinarith only [hθ'_hi, ht0, ht1]
  have hs_ge : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
  have hs_pos : (0 : ℝ) < (s_max : ℝ) := by linarith only [hs_ge]
  have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hstep0 := engine1_step0_invariants a_ord (τ_tail := τ_tail) (δ_glob := δ_glob)
    hs_max hρ ha_hi hbot_lo hbot_sort ht0 ht1 ht1μ_max
  dsimp only at hstep0
  have hB_top_ge : s_max ≤ bCap a_ord s_max ρ k_top := by
    unfold bCap
    have h1 : (s_max : ℝ) ≤ 12 * (ρ : ℝ) * (nSuf a_ord k_top : ℝ) / (s_max : ℝ) := by
      rw [le_div_iff₀ hs_pos]
      have hR : ((s_max ^ 2 : ℕ) : ℝ) ≤ ((12 * ρ * nSuf a_ord k_top : ℕ) : ℝ) := by exact_mod_cast hcap_top
      push_cast at hR; linarith only [hR]
    exact Nat.cast_le.mp (le_trans h1 (Nat.le_ceil _))
  -- Also prove `γ_i ≤ 2 θ' * s_max / n_{k_top}` and `0 ≤ γ_i` for ALL `i ≤ k_top`!
  have hγ_top_bound : ∀ i : ℕ, i ≤ k_top →
      0 ≤ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i
      ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i ≤ 2 * t
      ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i ≤ 2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) := by
    have hnk_ge : (25000 : ℝ) ≤ (nSuf a_ord k_top : ℝ) := by
      have h1 := nSuf_ge_mul_quarter a_ord hbot_lo le_rfl hk_bot.le
      have hkr : (1 : ℝ) ≤ ((k - k_top : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - k_top by omega)
      nlinarith only [h1, hkr, hs_ge]
    have hnk_pos : (0 : ℝ) < (nSuf a_ord k_top : ℝ) := by linarith only [hnk_ge]
    -- Base at `i = k_top`:
    have hbase : 0 ≤ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob k_top
        ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob k_top ≤ 2 * t
        ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob k_top ≤ 2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) := by
      have hs0 := hstep0 k_top le_rfl hk_bot
      have hgb := gammaBase_le_sorted_self a_ord ht0 hs_max hbot_lo hbot_sort le_rfl hk_bot
      dsimp only at hgb
      have ha_s : (a_ord ⟨k_top, hk_bot⟩ : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨k_top, hk_bot⟩
      have h1 : gammaBase a_ord t k_top ≤ (3 / 2 : ℝ) * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) := by
        have hnm1 : (0 : ℝ) < (nSuf a_ord k_top : ℝ) - 1 := by linarith only [hnk_ge]
        refine le_trans hgb ?_
        rw [div_le_div_iff₀ hnm1 hnk_pos]
        have hA : ((a_ord ⟨k_top, hk_bot⟩ : ℝ) - 1) * (nSuf a_ord k_top : ℝ)
            ≤ (3 / 2 : ℝ) * (s_max : ℝ) * ((nSuf a_ord k_top : ℝ) - 1) := by nlinarith only [ha_s, hnk_ge, hs_ge]
        have hm := mul_le_mul_of_nonneg_left hA hθ'_pos.le
        linarith only [hm]
      have h2 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob k_top ≤ (1 / 2 : ℝ) * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) := by
        refine le_trans hs0.2.2.1 ?_
        rw [← mul_div_assoc, div_le_div_iff₀ hnk_pos hnk_pos]
        have hB : (1 / 8 : ℝ) * θ' * (a_ord ⟨k_top, hk_bot⟩ : ℝ) ≤ (1 / 2 : ℝ) * θ' * (s_max : ℝ) := by
          nlinarith only [ha_s, hθ'_pos]
        exact mul_le_mul_of_nonneg_right hB hnk_pos.le
      have hgb_nn : 0 ≤ gammaBase a_ord t k_top := by
        unfold gammaBase; split_ifs
        · exact div_nonneg (mul_nonneg hθ'_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        · exact le_rfl
      have hadd : (3 / 2 : ℝ) * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)
          + (1 / 2 : ℝ) * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)
          = 2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) := by ring
      exact ⟨by unfold gammaAt; linarith only [hgb_nn, hs0.1], hs0.2.2.2.1, by unfold gammaAt; linarith only [h1, h2, hadd]⟩
    -- Step down from `k_top` to `0` by induction on `d = k_top - i`:
    suffices hd : ∀ d : ℕ, d ≤ k_top →
        let i := k_top - d
        0 ≤ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i
        ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i ≤ 2 * t
        ∧ gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i ≤ 2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) by
      intro i hi
      have h := hd (k_top - i) (by omega)
      have heq : k_top - (k_top - i) = i := by omega
      rwa [heq] at h
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ihd =>
      intro hd
      set i := k_top - (d + 1)
      have hi_top : i < k_top := by omega
      have hi_hi : i + 1 < k := by omega
      have hi_k : i < k := by omega
      have hi1 : k_top - d = i + 1 := by omega
      have hprev := ihd (by omega)
      rw [hi1] at hprev
      have hn1_ge2 : 2 ≤ nSuf a_ord (i + 1) := by
        have h1 := nSuf_mono a_ord (show i + 1 ≤ k_top by omega)
        have h2 : 25000 ≤ nSuf a_ord k_top := by exact_mod_cast hnk_ge
        omega
      have hgb_st := gammaBase_step a_ord t hi_k hn1_ge2
      have hΛ_st := (dpRec_step_top a_ord k_top s_max ρ t τ_tail δ_glob hi_top hi_hi).1
      have hγ_st : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i
          = gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
              * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
            + θ' * (((a_ord ⟨i, hi_k⟩).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) := by
        unfold gammaAt; rw [hgb_st, hΛ_st]; ring
      have hn_eq : nSuf a_ord i = a_ord ⟨i, hi_k⟩ + nSuf a_ord (i + 1) := nSuf_step a_ord hi_k
      have hch_sum : ((nSuf a_ord (i + 1)).choose 2 : ℝ) + ((a_ord ⟨i, hi_k⟩).choose 2 : ℝ)
          ≤ ((nSuf a_ord i).choose 2 : ℝ) := by
        rw [hn_eq, choose_two_cast, choose_two_cast, choose_two_cast]; push_cast
        nlinarith only [(Nat.cast_nonneg (a_ord ⟨i, hi_k⟩) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (nSuf a_ord (i + 1)) : (0 : ℝ) ≤ _)]
      have hch_pos : (0 : ℝ) < ((nSuf a_ord i).choose 2 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (le_trans hn1_ge2 (nSuf_mono a_ord (Nat.le_succ i))))
      have hrat_le1 : ((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ) ≤ 1 :=
        (div_le_one hch_pos).mpr (by linarith only [hch_sum, (Nat.cast_nonneg ((a_ord ⟨i, hi_k⟩).choose 2) : (0 : ℝ) ≤ _)])
      -- For top row `i < k_top`: `a_i < s_max / 4`, so `θ' * C(a_i, 2) / C(n_i, 2) ≤ θ' * (a_i * s_max / 4) / (n_i * (n_i - 1))`
      -- Compare `gammaAt i` with `2 * θ' * s_max / n_{k_top}`:
      -- Write `w := C(n_{i+1}, 2) / C(n_i, 2)`, note `1 - w ≥ a_i * (n_i - 1) / (n_i * (n_i - 1) / 2)`? Even simpler:
      -- `C(n_i, 2) - C(n_{i+1}, 2) = a_i * n_{i+1} + C(a_i, 2) ≥ a_i * n_{k_top}`!
      -- So `(1 - w) * (2 θ' s_max / n_{k_top}) ≥ (a_i n_{k_top} / C(n_i, 2)) * (2 θ' s_max / n_{k_top}) = 2 θ' a_i s_max / C(n_i, 2) ≥ θ' C(a_i, 2) / C(n_i, 2)`!
      have hdiff_ch : (a_ord ⟨i, hi_k⟩ : ℝ) * (nSuf a_ord k_top : ℝ)
          ≤ ((nSuf a_ord i).choose 2 : ℝ) - ((nSuf a_ord (i + 1)).choose 2 : ℝ) := by
        rw [hn_eq, choose_two_cast, choose_two_cast]; push_cast
        have h1 : (nSuf a_ord k_top : ℝ) ≤ (nSuf a_ord (i + 1) : ℝ) := by exact_mod_cast nSuf_mono a_ord (by omega)
        have h2 : (a_ord ⟨i, hi_k⟩ : ℝ) * ((a_ord ⟨i, hi_k⟩ : ℝ) - 1) / 2 ≥ 0 := by
          rw [← choose_two_cast]; exact Nat.cast_nonneg _
        nlinarith only [h1, h2, (Nat.cast_nonneg (a_ord ⟨i, hi_k⟩) : (0 : ℝ) ≤ _)]
      have htop_ch : ((a_ord ⟨i, hi_k⟩).choose 2 : ℝ) ≤ (a_ord ⟨i, hi_k⟩ : ℝ) * (s_max : ℝ) := by
        rw [choose_two_cast]
        have ha_s : (a_ord ⟨i, hi_k⟩ : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hi_k⟩
        nlinarith only [ha_s, (Nat.cast_nonneg (a_ord ⟨i, hi_k⟩) : (0 : ℝ) ≤ _)]
      have htop_bound : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i ≤ 2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) := by
        rw [hγ_st]
        have h1 : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
              * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
            ≤ (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ))
              * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hprev.2.2 (div_nonneg (Nat.cast_nonneg _) hch_pos.le)
        have h2 : θ' * (((a_ord ⟨i, hi_k⟩).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
            ≤ (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ))
              * (1 - ((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) := by
          have h1m : 1 - ((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)
              = (((nSuf a_ord i).choose 2 : ℝ) - ((nSuf a_ord (i + 1)).choose 2 : ℝ)) / ((nSuf a_ord i).choose 2 : ℝ) := by
            field_simp [hch_pos.ne']
          rw [h1m]
          have hmul1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff_ch hch_pos.le)
            (show 0 ≤ 2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) by positivity)
          have hrew : (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ))
                * ((a_ord ⟨i, hi_k⟩ : ℝ) * (nSuf a_ord k_top : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
              = 2 * θ' * ((a_ord ⟨i, hi_k⟩ : ℝ) * (s_max : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) := by
            field_simp [hnk_pos.ne', hch_pos.ne']
          have hmul2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htop_ch hch_pos.le) hθ'_pos.le
          have hnn : 0 ≤ θ' * ((a_ord ⟨i, hi_k⟩ : ℝ) * (s_max : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) := by positivity
          linarith only [hmul1, hrew, hmul2, hnn]
        linarith only [h1, h2]
      have h2t : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i ≤ 2 * t := by
        rw [hγ_st]
        have h1 : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
              * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
            ≤ (2 * t) * (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hprev.2.1 (div_nonneg (Nat.cast_nonneg _) hch_pos.le)
        have h2 : θ' ≤ 2 * t := by linarith only [hθ'_le, ht0]
        have h3 : θ' * (((a_ord ⟨i, hi_k⟩).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
            ≤ (2 * t) * (((a_ord ⟨i, hi_k⟩).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (div_nonneg (Nat.cast_nonneg _) hch_pos.le)
        have h4 : (((nSuf a_ord (i + 1)).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ))
            + (((a_ord ⟨i, hi_k⟩).choose 2 : ℝ) / ((nSuf a_ord i).choose 2 : ℝ)) ≤ 1 := by
          rw [← add_div, div_le_one hch_pos]; exact hch_sum
        nlinarith only [h1, h3, h4, ht0]
      exact ⟨by rw [hγ_st]; exact add_nonneg (mul_nonneg hprev.1 (by positivity)) (by positivity), h2t, htop_bound⟩
  -- Now run the main backward induction on `r : ℕ` (`0 ≤ r ≤ k`)!
  intro r
  induction r with
  | zero =>
    intro _ b hb_sum _
    simp only [Nat.sub_zero] at hb_sum ⊢
    have hns0 : nSuf a_ord k = 0 := nSuf_eq_zero_of_ge a_ord le_rfl
    have hγ0 : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob k = 0 := by
      unfold gammaAt gammaBase lambdaAt; rw [Nat.sub_self, dpRec, hns0]; simp
    have hc0 : cAt a_ord k_top s_max ρ t τ_tail δ_glob k = 0 := by
      unfold cAt; rw [Nat.sub_self, dpRec]
    rw [hγ0, hc0]; simp [tableExp]
  | succ r ihr =>
    intro hr b hb_sum hb_smax
    set i := k - (r + 1)
    have hi_k : i < k := by omega
    have hi1_eq : k - r = i + 1 := by omega
    have hlist : List.ofFn (fun u : Fin (r + 1) => a_ord ⟨i + u.1, by omega⟩)
        = a_ord ⟨i, hi_k⟩ :: List.ofFn (fun u : Fin r => a_ord ⟨(i + 1) + u.1, by omega⟩) := by
      rw [List.ofFn_succ]; congr 1
      refine congrArg List.ofFn ?_; funext u; congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hlist]
    dsimp only [tableExp]
    set a_i := a_ord ⟨i, hi_k⟩
    set n_i := nSuf a_ord i
    set n1 := nSuf a_ord (i + 1)
    set B_i := bCap a_ord s_max ρ i
    set B' := bCap a_ord s_max ρ (i + 1)
    set γ_i := gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i
    set γ' := gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
    set c_i := cAt a_ord k_top s_max ρ t τ_tail δ_glob i
    set c' := cAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
    set box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    set slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a_i)
    set E : Fin k → ℕ → ℝ := fun j m =>
      t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B' (b j - m) : ℝ) - γ_i * (psi2Cap B_i (b j) : ℝ)
    have hn_eq : n_i = a_i + n1 := nSuf_step a_ord hi_k
    -- Apply IH inside the sum and factor out `exp(γ_i * ∑ psi2Cap B_i (b j) + c')`!
    have hfactor : ∑ m ∈ slice, multivarHypergeomPMF b a_i m
          * (∏ j : Fin k, Real.exp (t * ((min (m j) ρ).choose 2 : ℝ)))
          * tableExp k t ρ (List.ofFn (fun u : Fin r => a_ord ⟨(i + 1) + u.1, by omega⟩)) (fun j => b j - m j)
        ≤ Real.exp (γ_i * (∑ j : Fin k, (psi2Cap B_i (b j) : ℝ)) + c')
          * ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E j (m j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hmb : ∀ j : Fin k, m j ≤ b j := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j))
      have hsum_m : ∑ j : Fin k, m j = a_i := (Finset.mem_filter.mp hm).2
      have hsum_bm : ∑ j : Fin k, (b j - m j) = n1 := by
        have h1 : (∑ j : Fin k, (b j - m j)) + ∑ j : Fin k, m j = ∑ j : Fin k, b j := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hmb j)
        have h2 : ∑ j : Fin k, b j = n_i := hb_sum
        omega
      have hih := ihr (by omega) (fun j => b j - m j) (by rw [hi1_eq]; exact hsum_bm) (fun j => le_trans (Nat.sub_le _ _) (hb_smax j))
      have hih' : tableExp k t ρ (List.ofFn (fun u : Fin r => a_ord ⟨(i + 1) + u.1, by omega⟩)) (fun j => b j - m j)
          ≤ Real.exp (γ' * (∑ j : Fin k, (psi2Cap B' (b j - m j) : ℝ)) + c') := by
        have hlist_ih : List.ofFn (fun u : Fin r => a_ord ⟨k - r + u.1, by omega⟩)
            = List.ofFn (fun u : Fin r => a_ord ⟨(i + 1) + u.1, by omega⟩) := by
          refine congrArg List.ofFn ?_; funext u; congr 1; exact Fin.ext (by simp only [hi1_eq])
        rw [hlist_ih, hi1_eq] at hih
        exact hih
      have hpmf_nn : 0 ≤ multivarHypergeomPMF b a_i m := by unfold multivarHypergeomPMF; positivity
      have hprod_nn : 0 ≤ ∏ j : Fin k, Real.exp (t * ((min (m j) ρ).choose 2 : ℝ)) :=
        Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_left hih' (mul_nonneg hpmf_nn hprod_nn)
      refine le_trans h1 (le_of_eq ?_)
      rw [← Real.exp_sum, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 1; congr 1
      dsimp only [E]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    refine le_trans hfactor ?_
    -- Now split into the 3 row regimes:
    -- (1) `r = 0` (`i = k - 1`, final row): `engine1_row_step_full`;
    -- (2) `r ≥ 1 ∧ k_top ≤ i` (bottom row): `engine1_row_step_bottom`;
    -- (3) `r ≥ 1 ∧ i < k_top` (top row): `a_i = 0`, `a_i = 1`, or `2 ≤ a_i`!
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · -- Final row `i = k - 1`, `n1 = 0`, `a_i = n_i`!
      have hn1_0 : n1 = 0 := nSuf_eq_zero_of_ge a_ord (by omega)
      have ha_eq_n : a_i = n_i := by omega
      have hc_eq : c_i = c' := by
        dsimp only [c_i, c']; unfold cAt
        rw [show k - i = 1 by omega, show k - (i + 1) = 0 by omega, dpRec, dpRec]
      have hγ_ge_t : t ≤ γ_i := by
        have hi_ge_ktop : k_top ≤ i := by dsimp only [i]; omega
        have ha_lo : s_max ≤ 4 * a_i := hbot_lo ⟨i, hi_k⟩ hi_ge_ktop
        have hΛ0 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob i = 0 := by
          unfold lambdaAt; rw [show k - i = 1 by omega, dpRec]
        have hq_eq : qSuf a_ord i = a_i.choose 2 := by
          have hq1 : qSuf a_ord (i + 1) = 0 := by
            unfold qSuf
            have : (Finset.univ : Finset (Fin k)).filter (fun u => i + 1 ≤ u.1) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
            rw [this, Finset.sum_empty]
          rw [qSuf_step a_ord hi_k, hq1, add_zero]
        dsimp only [γ_i]; unfold gammaAt gammaBase
        have hns_eq : nSuf a_ord i = a_i := ha_eq_n.symm
        rw [hΛ0, add_zero, hq_eq, hns_eq]
        have ha2 : 2 ≤ a_i := by omega
        simp only [ha2, ↓reduceIte]
        have hch_pos : (0 : ℝ) < (a_i.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha2)
        rw [mul_div_cancel_right₀ _ hch_pos.ne']; exact hθ'_ge
      have hρ_Bi : ρ ≤ B_i := by
        dsimp only [B_i]; unfold bCap
        have hi_ge_ktop : k_top ≤ i := by dsimp only [i]; omega
        have ha_lo : (s_max : ℝ) / 4 ≤ (n_i : ℝ) := by
          have : (s_max : ℝ) ≤ 4 * (a_i : ℝ) := by exact_mod_cast hbot_lo ⟨i, hi_k⟩ hi_ge_ktop
          rw [← ha_eq_n]; linarith only [this]
        have h1 : (ρ : ℝ) ≤ 12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ) := by
          rw [le_div_iff₀ hs_pos]; nlinarith only [ha_lo, hρ_ge, hs_ge]
        exact Nat.cast_le.mp (le_trans h1 (Nat.le_ceil _))
      have hfull := engine1_row_step_full (t := t) (γ' := γ') (γ_i := γ_i) (B' := B') (B_i := B_i) (ρ := ρ)
        (b := b) (n_i := n_i) hb_sum ht0.le hγ_ge_t hρ_Bi
      dsimp only at hfull
      rw [← ha_eq_n] at hfull
      rw [hc_eq]
      have hm := mul_le_mul_of_nonneg_left hfull (Real.exp_pos (γ_i * ∑ j, (psi2Cap B_i (b j) : ℝ) + c')).le
      linarith only [hm]
    · have hi_hi : i + 1 < k := by omega
      by_cases hbot : k_top ≤ i
      · -- ================= BOTTOM ROW (`k_top ≤ i < k - 1`) =================
        have hdp := dpRec_step_bot a_ord k_top s_max ρ t τ_tail δ_glob hbot hi_hi
        have hst1 := hstep0 (i + 1) (by omega) hi_hi
        have hn1_ge2 : 2 ≤ n1 := by
          have h1 := nSuf_ge_mul_quarter a_ord hbot_lo (show k_top ≤ i + 1 by omega) (by omega)
          have hkr : (1 : ℝ) ≤ ((k - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - (i + 1) by omega)
          have hR : (25000 : ℝ) ≤ (n1 : ℝ) := by nlinarith only [h1, hkr, hs_ge]
          have hnat : 25000 ≤ n1 := by exact_mod_cast hR
          omega
        have hgb_st := gammaBase_step a_ord t hi_k hn1_ge2
        have hγ_st : γ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
            + θ' * ((a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
            + deltaLambdaAt a_ord s_max ρ t γ' i ≤ γ_i := by
          have h1 : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob i
              = gammaBase a_ord t i + lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob i := rfl
          dsimp only [γ_i, γ', n1, n_i, a_i, θ']
          rw [h1, hgb_st, hdp.1]
          unfold gammaAt; linarith
        have ha_lo : (s_max : ℝ) / 4 ≤ (a_i : ℝ) := by
          have : (s_max : ℝ) ≤ 4 * (a_i : ℝ) := by exact_mod_cast hbot_lo ⟨i, hi_k⟩ hbot
          linarith only [this]
        have hn1_lo : (s_max : ℝ) / 4 ≤ (n1 : ℝ) := by
          have h1 := nSuf_ge_mul_quarter a_ord hbot_lo (show k_top ≤ i + 1 by omega) (by omega)
          have hkr : (1 : ℝ) ≤ ((k - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - (i + 1) by omega)
          nlinarith only [h1, hkr, hs_ge]
        have hx_eq : xAt a_ord i = (a_i : ℝ) / (n_i : ℝ) := by dsimp only [xAt, a_i, n_i]; simp only [hi_k, ↓reduceDIte]
        have hγ'_nn : 0 ≤ γ' := by
          dsimp only [γ']; unfold gammaAt gammaBase
          have hgb0 : 0 ≤ if 2 ≤ nSuf a_ord (i + 1) then (Real.exp t - 1) * (qSuf a_ord (i + 1) : ℝ) / ((nSuf a_ord (i + 1)).choose 2 : ℝ) else 0 := by
            simp only [show 2 ≤ nSuf a_ord (i + 1) from hn1_ge2, ↓reduceIte]
            exact div_nonneg (mul_nonneg (show 0 ≤ Real.exp t - 1 from hθ'_pos.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          linarith only [hgb0, hst1.1]
        have hn_cast : (n_i : ℝ) = (a_i : ℝ) + (n1 : ℝ) := by exact_mod_cast hn_eq
        have hn_pos : (0 : ℝ) < (n_i : ℝ) := by linarith only [hn_cast, ha_lo, hn1_lo, hs_ge]
        have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by linarith only [hn1_lo, hs_ge]
        have hx0 : 0 < (a_i : ℝ) / (n_i : ℝ) := div_pos (by linarith only [ha_lo, hs_ge]) hn_pos
        have h1x_eq : 1 - (a_i : ℝ) / (n_i : ℝ) = (n1 : ℝ) / (n_i : ℝ) := by
          rw [hn_cast]; field_simp [hn_pos.ne']; ring
        have h1x_pos : 0 < 1 - (a_i : ℝ) / (n_i : ℝ) := by rw [h1x_eq]; positivity
        have hx45 : (a_i : ℝ) / (n_i : ℝ) ≤ 4 / 5 := by
          rw [div_le_iff₀ hn_pos, hn_cast]
          have ha_s : (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hi_k⟩
          linarith only [ha_s, hn1_lo]
        -- `γ' * (1 - x) ≤ (5/4) * θ' * x`:
        have hγ'_rel : γ' * (1 - (a_i : ℝ) / (n_i : ℝ)) ≤ (5 / 4 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) := by
          have hgb := gammaBase_le_sorted_self a_ord ht0 hs_max hbot_lo hbot_sort (show k_top ≤ i + 1 by omega) hi_hi
          dsimp only at hgb
          have ha_sort : (a_ord ⟨i + 1, hi_hi⟩ : ℝ) ≤ (a_i : ℝ) := by
            exact_mod_cast hbot_sort ⟨i, hi_k⟩ ⟨i + 1, hi_hi⟩ hbot (Nat.le_succ i)
          have h1 : gammaBase a_ord t (i + 1) * (1 - (a_i : ℝ) / (n_i : ℝ))
              ≤ (11 / 10 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) := by
            have hm : gammaBase a_ord t (i + 1) * (1 - (a_i : ℝ) / (n_i : ℝ))
                ≤ θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ)) := by
              rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hgb (div_nonneg hn1_pos.le hn_pos.le)
            have hn1m1 : (0 : ℝ) < (n1 : ℝ) - 1 := by linarith only [hn1_lo, hs_ge]
            have h2 : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
                ≤ (11 / 10 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) := by
              have hrew : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
                  = (θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ)) / (((n1 : ℝ) - 1) * (n_i : ℝ)) := by
                field_simp [hn1m1.ne', hn_pos.ne']
              rw [hrew, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hn1m1 hn_pos) hn_pos]
              have hA : ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) ≤ (11 / 10 : ℝ) * (a_i : ℝ) * ((n1 : ℝ) - 1) := by
                nlinarith only [ha_sort, hn1_lo, ha_lo, hs_ge]
              have hmA := mul_le_mul_of_nonneg_left hA (mul_pos hθ'_pos hn_pos).le
              linarith only [hmA,
                show θ' * (n_i : ℝ) * (((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ))
                    = θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) * (n_i : ℝ) by ring,
                show θ' * (n_i : ℝ) * ((11 / 10 : ℝ) * (a_i : ℝ) * ((n1 : ℝ) - 1))
                    = 11 / 10 * θ' * (a_i : ℝ) * (((n1 : ℝ) - 1) * (n_i : ℝ)) by ring]
            exact le_trans hm h2
          have h2 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - (a_i : ℝ) / (n_i : ℝ))
              ≤ (1 / 8 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) := by
            have hm : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - (a_i : ℝ) / (n_i : ℝ))
                ≤ (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n1 : ℝ)) * ((n1 : ℝ) / (n_i : ℝ)) := by
              rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hst1.2.2.1 (div_nonneg hn1_pos.le hn_pos.le)
            have hrew : (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n1 : ℝ)) * ((n1 : ℝ) / (n_i : ℝ))
                = (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n_i : ℝ)) := by field_simp [hn1_pos.ne', hn_pos.ne']
            have ha := div_le_div_of_nonneg_right ha_sort hn_pos.le
            rw [hrew] at hm
            have h3 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1 / 8 : ℝ) * θ' by positivity)
            linarith only [hm, h3]
          dsimp only [γ']; unfold gammaAt
          have hadd : (11 / 10 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) + (1 / 8 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ))
              ≤ (5 / 4 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) := by
            have : 0 ≤ θ' * ((a_i : ℝ) / (n_i : ℝ)) := mul_nonneg hθ'_pos.le hx0.le; linarith only [this]
          linarith only [h1, h2, hadd,
            show (gammaBase a_ord t (i + 1) + lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) * (1 - (a_i : ℝ) / (n_i : ℝ))
                = gammaBase a_ord t (i + 1) * (1 - (a_i : ℝ) / (n_i : ℝ))
                  + lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - (a_i : ℝ) / (n_i : ℝ)) by ring]
        obtain ⟨hμ0, hμ_hi, _⟩ := muAt_bounds a_ord hs_max hρ ha_hi hbot_lo hbot hi_hi
        set μ_i := muAt a_ord s_max ρ i
        have hμ_ge : ((a_i : ℝ) / (n_i : ℝ)) * ((min B' s_max : ℕ) : ℝ) ≤ μ_i := by
          dsimp only [μ_i, muAt, bEff, B']; rw [hx_eq]
        have hΔΛ_nn : 0 ≤ deltaLambdaAt a_ord s_max ρ t γ' i := by
          unfold deltaLambdaAt; rw [hx_eq]
          have h1 : 0 ≤ (t ^ 2 + 3 * t / (n_i : ℝ)) * (((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) / ((n_i : ℝ) - 1)) := by
            have : (0 : ℝ) < (n_i : ℝ) - 1 := by linarith only [hn_cast, ha_lo, hn1_lo, hs_ge]
            positivity
          have h2 : 0 ≤ 400000 * t ^ 2 * (1 + μ_i) * (((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) / (n_i : ℝ)) := by positivity
          have h3 : 0 ≤ max 0 (-t * (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ)))
              + (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) ^ 2 / 2) * ((a_i : ℝ) / (n_i : ℝ)) ^ 2 :=
            mul_nonneg (le_max_left _ _) (sq_nonneg _)
          have h4 : 0 ≤ 2 * (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) ^ 2
              * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) * (bEff a_ord s_max ρ i : ℝ) := by positivity
          have h5 : 0 ≤ 350000 * t ^ 3 * (1 + μ_i) * ((a_i : ℝ) / (n_i : ℝ)) ^ 2 := by positivity
          linarith only [h1, h2, h3, h4, h5]
        have hSi_lo : (s_max : ℝ) / 20 ≤ (a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ)) := by nlinarith only [ha_lo, hx45]
        have hSi_hi : (a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ)) ≤ (s_max : ℝ) := by
          have ha_s : (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hi_k⟩
          nlinarith only [ha_s, hx0, h1x_pos]
        have hSi_eq_a : (n_i : ℝ) * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ))
            = (a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ)) := by field_simp [hn_pos.ne']
        -- Lower bound `s_max^2 / (20 * n_0) ≤ μ_i` for `hT3_small`:
        have hμ_lo : (s_max : ℝ) ^ 2 / (20 * (nSuf a_ord 0 : ℝ)) ≤ μ_i := by
          have hn0_ge : (n_i : ℝ) ≤ (nSuf a_ord 0 : ℝ) := by exact_mod_cast nSuf_mono a_ord (Nat.zero_le i)
          have hn0_pos : (0 : ℝ) < (nSuf a_ord 0 : ℝ) := lt_of_lt_of_le hn_pos hn0_ge
          by_cases hBs : s_max ≤ B'
          · have hmin : min B' s_max = s_max := min_eq_right hBs
            have h1 : ((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) ≤ μ_i := by rw [← hmin]; exact hμ_ge
            have h2 : (s_max : ℝ) ^ 2 / (20 * (nSuf a_ord 0 : ℝ)) ≤ ((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hn_pos]
              have hA : (s_max : ℝ) * (n_i : ℝ) ≤ 20 * (a_i : ℝ) * (nSuf a_ord 0 : ℝ) := by nlinarith only [ha_lo, hn0_ge, hs_ge]
              nlinarith only [hA, hs_pos]
            exact le_trans h2 h1
          · push Not at hBs
            have hmin : min B' s_max = B' := min_eq_left hBs.le
            have h1 : ((a_i : ℝ) / (n_i : ℝ)) * (B' : ℝ) ≤ μ_i := by rw [← hmin]; exact hμ_ge
            have hB'_ge : 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) ≤ (B' : ℝ) := by
              dsimp only [B']; unfold bCap; exact Nat.le_ceil _
            have h2 : (3 / 5 : ℝ) * (ρ : ℝ) ≤ ((a_i : ℝ) / (n_i : ℝ)) * (B' : ℝ) := by
              have ha := mul_le_mul_of_nonneg_left hB'_ge hx0.le
              have hb : ((a_i : ℝ) / (n_i : ℝ)) * (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ))
                  = 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) := by
                rw [h1x_eq]; field_simp [hn_pos.ne', hs_pos.ne']
              have h3 : (1 / 4 : ℝ) ≤ (a_i : ℝ) / (s_max : ℝ) := by rw [le_div_iff₀ hs_pos]; linarith only [ha_lo]
              have h4 : (1 / 5 : ℝ) ≤ 1 - (a_i : ℝ) / (n_i : ℝ) := by linarith only [hx45]
              have hc : (3 / 5 : ℝ) * (ρ : ℝ) ≤ 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) := by
                have hprod : (1 / 20 : ℝ) ≤ ((a_i : ℝ) / (s_max : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) := by nlinarith only [h3, h4]
                nlinarith only [hprod, hρ_ge]
              linarith only [ha, hb, hc]
            have h3 : (s_max : ℝ) ^ 2 / (20 * (nSuf a_ord 0 : ℝ)) ≤ (3 / 5 : ℝ) * (ρ : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              have hnk_n0 : (nSuf a_ord k_top : ℝ) ≤ (nSuf a_ord 0 : ℝ) := by exact_mod_cast nSuf_mono a_ord (Nat.zero_le k_top)
              have hcapR : (s_max : ℝ) ^ 2 ≤ 12 * (ρ : ℝ) * (nSuf a_ord k_top : ℝ) := by
                have hR : ((s_max ^ 2 : ℕ) : ℝ) ≤ ((12 * ρ * nSuf a_ord k_top : ℕ) : ℝ) := by exact_mod_cast hcap_top
                push_cast at hR; exact hR
              nlinarith only [hcapR, hnk_n0, hρ_ge]
            exact le_trans h3 (le_trans h2 h1)
        -- Sum bounds for `b^3 + 1`, `b^4 + 1`, `b^5 + 1`:
        have hsum_pow : ∀ p : ℕ, ∑ j : Fin k, ((b j : ℝ) ^ p + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ p + 1) := fun p => by
          calc ∑ j : Fin k, ((b j : ℝ) ^ p + 1)
              ≤ ∑ _j : Fin k, ((s_max : ℝ) ^ p + 1) := Finset.sum_le_sum fun j _ => by
                have : (b j : ℝ) ^ p ≤ (s_max : ℝ) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb_smax j) p
                linarith only [this]
            _ = (k : ℝ) * ((s_max : ℝ) ^ p + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        -- Invoke `engine1_row_step_bottom`!
        have hbot_step := engine1_row_step_bottom (s_max := s_max) (a_i := a_i) (n1 := n1) (n_i := n_i)
          (B' := B') (B_i := B_i) (ρ := ρ) (b := b) (t := t) (θ' := θ') (γ' := γ') (γ_i := γ_i)
          (ΔΛ_i := deltaLambdaAt a_ord s_max ρ t γ' i)
          (Δc_i := deltaCBotAt a_ord s_max ρ t τ_tail δ_glob i)
          (R_star := R_star) (M_A := M_A) (μ_i := μ_i) (τ_tail := τ_tail) (δ_i := δ_glob)
          hn_eq hb_sum hs_max ha_lo (ha_hi ⟨i, hi_k⟩) hn1_lo hρ rfl rfl hb_smax
          ht0 ht1 hθ'_lo hθ'_hi hγ'_nn hγ'_rel hst1.2.2.2.1 hst1.2.2.2.2 hsmall hγ_st hΔΛ_nn
          (by unfold deltaLambdaAt; rw [hx_eq]; dsimp only [μ_i, bEff, B']; exact le_rfl)
          hμ0 hμ_ge hμ_hi
          (le_trans (mul_le_mul_of_nonneg_left hμ_hi ht0.le) htμ_max)
          (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ0 hμ_hi 2) ht0.le) htμ2_max)
          (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hμ_hi]) ht0.le) ht1μ_max)
          (le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hμ_hi ht0.le)
            (by linarith only [Real.sqrt_le_sqrt hμ_hi]) (by positivity) (by positivity)) htμ_sr_max)
          hMA0 hMA_le
          (le_trans (by
            have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ0 hμ_hi 2) (show 0 ≤ (25 / 4 : ℝ) * θ' by positivity)
            linarith only [this]) hMA_ge)
          (le_trans (mul_le_mul (show (t + γ') / 2 ≤ 3 * t / 2 by linarith only [hst1.2.2.2.1])
            (by linarith only [hμ_hi]) (by positivity) (by positivity)) hcore_h_glob)
          (le_trans (mul_le_mul_of_nonneg_right (by nlinarith only [hμ_hi, ht0, hθ'_ge, hρ_ge]) hR0) hcore_δ_glob)
          hτ_nn
          (le_trans (mul_le_mul_of_nonneg_right (by
            have : ((min B' s_max : ℕ) : ℝ) ^ 4 ≤ (s_max : ℝ) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast min_le_right B' s_max) 4
            linarith only [this]) hτ_nn) hτ_col_glob)
          (by
            rw [hSi_eq_a]
            have h1 : 30 * (∑ j : Fin k, ((b j : ℝ) ^ 3 + 1)) * τ_tail ≤ 30 * (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) * τ_tail := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum_pow 3) (by norm_num : (0 : ℝ) ≤ 30)) hτ_nn
              linarith only [this, show 30 * ((k : ℝ) * ((s_max : ℝ) ^ 3 + 1)) * τ_tail = 30 * (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) * τ_tail by ring]
            have hSi_ge1 : (1 : ℝ) ≤ (a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ)) := by linarith only [hSi_lo, hs_ge]
            have h2 : (1 / 10 : ℝ) * t * ((s_max : ℝ) ^ 2 / (20 * (nSuf a_ord 0 : ℝ)))
                ≤ (1 / 10 : ℝ) * t * μ_i * ((a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ))) := by
              have ha := mul_le_mul_of_nonneg_left hμ_lo (show 0 ≤ (1 / 10 : ℝ) * t by positivity)
              have hb := mul_le_mul_of_nonneg_left hSi_ge1 (show 0 ≤ (1 / 10 : ℝ) * t * μ_i by positivity)
              linarith only [ha, hb]
            exact le_trans h1 (le_trans hT3_glob h2))
          (by
            rw [hSi_eq_a]
            have h1 : 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail ≤ 400 * (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) * τ_tail := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum_pow 4) (by norm_num : (0 : ℝ) ≤ 400)) hτ_nn
              linarith only [this, show 400 * ((k : ℝ) * ((s_max : ℝ) ^ 4 + 1)) * τ_tail = 400 * (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) * τ_tail by ring]
            exact le_trans h1 (le_trans hT4_glob (by linarith only [hSi_lo])))
          (by
            have h1 : 20000 * (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail ≤ 20000 * (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum_pow 5) (by norm_num : (0 : ℝ) ≤ 20000)) hτ_nn
              linarith only [this, show 20000 * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1)) * τ_tail = 20000 * (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail by ring]
            exact le_trans h1 hT5_glob)
          (fun j hbjB y hy0 hy9 hdy =>
            htail_glob (b j) (hb_smax j) ((a_i : ℝ) / (n_i : ℝ)) y hx0 hx45
              (le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le_min hbjB (hb_smax j)) hx0.le) (le_trans hμ_ge hμ_hi))
              hy0 hy9 hdy)
          hδ0 hδ_le
          (by
            have hsq := pow_le_pow_left₀ hδ0.le hδ_le 2
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
            have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 48 * (ρ : ℝ) by positivity)
            have hrew : 48 * (ρ : ℝ) * (1 / (80 ^ 2 * (12 * (ρ : ℝ)))) = 1 / 1600 := by
              field_simp [show (ρ : ℝ) ≠ 0 by linarith only [hρ_ge]]; ring
            linarith only [h1, hrew, show 12 * (ρ : ℝ) * (2 * δ_glob) ^ 2 = 48 * (ρ : ℝ) * δ_glob ^ 2 by ring])
          (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSi_hi (by positivity)) (by positivity)) hδ_quartic_glob)
          (le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hSi_lo) hcaseB_glob)
          (le_trans (Real.log_le_log (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith only [hSi_lo, hs_ge])))
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSi_hi) (by norm_num)))
            (le_trans hcaseA_glob (mul_le_mul_of_nonneg_left ha_lo (by positivity))))
          (le_trans hρθa_glob (mul_le_mul_of_nonneg_left ha_lo (by positivity)))
          (by
            dsimp only [deltaCBotAt]; rw [hx_eq]
            have hT5_le : (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail :=
              mul_le_mul_of_nonneg_right (hsum_pow 5) hτ_nn
            have hm := mul_le_mul_of_nonneg_left hT5_le (show 0 ≤ 2 * 10 ^ 8 * Real.sqrt ((n_i : ℝ) * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ))) by positivity)
            linarith only [hm])
        dsimp only at hbot_step
        have hm := mul_le_mul_of_nonneg_left hbot_step (Real.exp_pos (γ_i * ∑ j, (psi2Cap B_i (b j) : ℝ) + c')).le
        rw [← Real.exp_add] at hm
        refine le_trans hm (le_of_eq (congrArg Real.exp ?_))
        dsimp only [c_i, c']; rw [hdp.2]; ring
      · -- ================= TOP ROW (`i < k_top`, CAP-FREE `s_max ≤ B' ≤ B_i`) =================
        have hi_top : i < k_top := by omega
        have hdp := dpRec_step_top a_ord k_top s_max ρ t τ_tail δ_glob hi_top hi_hi
        have hB'_ge_smax : s_max ≤ B' := le_trans hB_top_ge (bCap_mono a_ord s_max ρ (by omega))
        have hB'_Bi : B' ≤ B_i := bCap_mono a_ord s_max ρ (Nat.le_succ i)
        have hγ'_bd := hγ_top_bound (i + 1) (by omega)
        have hnk_ge : (25000 : ℝ) ≤ (nSuf a_ord k_top : ℝ) := by
          have h1 := nSuf_ge_mul_quarter a_ord hbot_lo le_rfl hk_bot.le
          have hkr : (1 : ℝ) ≤ ((k - k_top : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - k_top by omega)
          nlinarith only [h1, hkr, hs_ge]
        have hn1_ge2 : 2 ≤ n1 := by
          have h1 := nSuf_mono a_ord (show i + 1 ≤ k_top by omega)
          have h2 : 25000 ≤ nSuf a_ord k_top := by exact_mod_cast hnk_ge
          omega
        have hgb_st := gammaBase_step a_ord t hi_k hn1_ge2
        have hγ_st : γ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
            + θ' * ((a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ)) ≤ γ_i := by
          dsimp only [γ_i, γ']; unfold gammaAt; rw [hgb_st, hdp.1]; linarith
        have hΔtop_nn : 0 ≤ deltaCTopVal k s_max ρ t τ_tail := by
          unfold deltaCTopVal
          have hlog : 0 ≤ Real.log (2 * Real.pi * (s_max : ℝ)) :=
            Real.log_nonneg (by nlinarith only [Real.pi_gt_three, hs_ge])
          have h1 : 0 ≤ 600 * (Real.exp t - 1) ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) := by positivity
          have h2 : 0 ≤ 3000000 * t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ) := by positivity
          have h3 : 0 ≤ 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail := by positivity
          linarith only [hlog, h1, h2, h3, show 0 ≤ 2 * t * (s_max : ℝ) by positivity]
        -- Case split on `a_i = 0`, `a_i = 1`, or `2 ≤ a_i`:
        rcases Nat.eq_zero_or_pos a_i with ha0 | ha_posN
        · -- `a_i = 0`: `engine1_row_step_zero` gives `≤ 1 ≤ exp Δc_top`!
          have hn_eq0 : n1 = n_i := by omega
          have hγ_eq : γ' ≤ γ_i := by
            rw [hn_eq0, div_self (Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 ≤ n_i))).ne', mul_one,
                ha0, Nat.choose_zero_succ, Nat.cast_zero, zero_div, mul_zero, add_zero] at hγ_st
            exact hγ_st
          have hstep := engine1_row_step_zero (t := t) (γ' := γ') (γ_i := γ_i) (B' := B') (B_i := B_i) (ρ := ρ)
            (b := b) hγ_eq hB'_Bi hγ'_bd.1
          dsimp only at hstep
          dsimp only [slice, box, E]
          rw [ha0]
          have h1 := le_trans hstep (Real.one_le_exp hΔtop_nn)
          have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (γ_i * ∑ j, (psi2Cap B_i (b j) : ℝ) + c')).le
          rw [← Real.exp_add] at hm
          refine le_trans hm (le_of_eq (congrArg Real.exp ?_))
          dsimp only [c_i, c']; rw [hdp.2]; ring
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha_posN) with ha1 | ha2
          · -- `a_i = 1`: `engine1_row_step_one` gives `≤ exp (γ' * s_max) ≤ exp Δc_top`!
            have ha1' : a_i = 1 := ha1.symm
            have hn1_sub : n1 = n_i - 1 := by omega
            have hγ_ge1 : γ' * (((n_i - 1).choose 2 : ℝ) / (n_i.choose 2 : ℝ)) ≤ γ_i := by
              rw [hn1_sub, ha1', show (1 : ℕ).choose 2 = 0 by rfl, Nat.cast_zero, zero_div, mul_zero, add_zero] at hγ_st
              exact hγ_st
            have hstep := engine1_row_step_one (t := t) (γ' := γ') (γ_i := γ_i) (B' := B') (B_i := B_i)
              (s_max := s_max) (ρ := ρ) (b := b) (n_i := n_i) hb_sum (by omega)
              (fun j => le_trans (hb_smax j) hB'_ge_smax) hB'_Bi hb_smax hγ'_bd.1 hγ_ge1
            dsimp only at hstep
            dsimp only [slice, box, E]
            rw [ha1']
            have hle_top : γ' * (s_max : ℝ) ≤ deltaCTopVal k s_max ρ t τ_tail := by
              have h1 : γ' * (s_max : ℝ) ≤ 2 * t * (s_max : ℝ) := mul_le_mul_of_nonneg_right hγ'_bd.2.1 hs_pos.le
              unfold deltaCTopVal
              have hlog : 0 ≤ Real.log (2 * Real.pi * (s_max : ℝ)) :=
                Real.log_nonneg (by nlinarith only [Real.pi_gt_three, hs_ge])
              have h2 : 0 ≤ 600 * (Real.exp t - 1) ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) := by positivity
              have h3 : 0 ≤ 3000000 * t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ) := by positivity
              have h4 : 0 ≤ 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail := by positivity
              linarith only [h1, hlog, h2, h3, h4]
            have hm := mul_le_mul_of_nonneg_left (le_trans hstep (Real.exp_le_exp.mpr hle_top)) (Real.exp_pos (γ_i * ∑ j, (psi2Cap B_i (b j) : ℝ) + c')).le
            rw [← Real.exp_add] at hm
            refine le_trans hm (le_of_eq (congrArg Real.exp ?_))
            dsimp only [c_i, c']; rw [hdp.2]; ring
          · -- `2 ≤ a_i < s_max / 4`: `engine1_row_step_top` with `μ_top := ρ`!
            have ha_top : 4 * a_i < s_max := htop_hi ⟨i, hi_k⟩ hi_top
            have ha_le_s : (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hi_k⟩
            have hnk_pos : (0 : ℝ) < (nSuf a_ord k_top : ℝ) := by linarith only [hnk_ge]
            have hni_ge_nk : (nSuf a_ord k_top : ℝ) ≤ (n_i : ℝ) := by exact_mod_cast nSuf_mono a_ord (by omega)
            have hn_pos : (0 : ℝ) < (n_i : ℝ) := lt_of_lt_of_le hnk_pos hni_ge_nk
            have hcapR : (s_max : ℝ) ^ 2 ≤ 12 * (ρ : ℝ) * (nSuf a_ord k_top : ℝ) := by
              have hR : ((s_max ^ 2 : ℕ) : ℝ) ≤ ((12 * ρ * nSuf a_ord k_top : ℕ) : ℝ) := by exact_mod_cast hcap_top
              push_cast at hR; exact hR
            have hx0 : 0 < (a_i : ℝ) / (n_i : ℝ) := div_pos (by exact_mod_cast ha_posN) hn_pos
            have hx45 : (a_i : ℝ) / (n_i : ℝ) ≤ 4 / 5 := by
              rw [div_le_iff₀ hn_pos]
              have hn_cast : (n_i : ℝ) = (a_i : ℝ) + (n1 : ℝ) := by exact_mod_cast hn_eq
              have hn1_ge_nk : (nSuf a_ord k_top : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast nSuf_mono a_ord (by omega)
              have h1 : (a_i : ℝ) < (s_max : ℝ) / 4 := by
                have h4 : 4 * (a_i : ℝ) < (s_max : ℝ) := by exact_mod_cast ha_top
                linarith only [h4]
              have h2 : (s_max : ℝ) / 4 ≤ (nSuf a_ord k_top : ℝ) := by
                have := nSuf_ge_mul_quarter a_ord hbot_lo le_rfl hk_bot.le
                have hkr : (1 : ℝ) ≤ ((k - k_top : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - k_top by omega)
                nlinarith only [this, hkr, hs_ge]
              linarith only [hn_cast, hn1_ge_nk, h1, h2]
            -- `μ_top := 3 * ρ` covers `x * s_max ≤ 3 * ρ`!
            have hxs_le_3ρ : ((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) ≤ 3 * (ρ : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
              have h1 : (a_i : ℝ) * (s_max : ℝ) ≤ (s_max : ℝ) ^ 2 / 4 := by
                have : 4 * (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_top.le
                nlinarith only [this, hs_pos]
              nlinarith only [h1, hcapR, hni_ge_nk, hρ_ge]
            have hδ_top : |(t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) * (s_max : ℝ)|
                ≤ 24 * θ' * (ρ : ℝ) := by
              have h1 : t * ((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) ≤ 24 * θ' * (ρ : ℝ) := by
                have := mul_le_mul_of_nonneg_left hxs_le_3ρ ht0.le
                nlinarith only [this, hθ'_ge, hρ_ge, ht0]
              have h2 : γ' * (1 - (a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) ≤ 24 * θ' * (ρ : ℝ) := by
                have h1x_le1 : 1 - (a_i : ℝ) / (n_i : ℝ) ≤ 1 := by linarith only [hx0]
                have h1x_nn : 0 ≤ 1 - (a_i : ℝ) / (n_i : ℝ) := by linarith only [hx45]
                have ha : γ' * (1 - (a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) ≤ γ' * (s_max : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hγ'_bd.1 h1x_le1) hs_pos.le
                have hb : γ' * (s_max : ℝ) ≤ 2 * θ' * (s_max : ℝ) ^ 2 / (nSuf a_ord k_top : ℝ) := by
                  have := mul_le_mul_of_nonneg_right hγ'_bd.2.2 hs_pos.le
                  linarith only [this, show 2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) * (s_max : ℝ)
                      = 2 * θ' * (s_max : ℝ) ^ 2 / (nSuf a_ord k_top : ℝ) by ring]
                have hc : 2 * θ' * (s_max : ℝ) ^ 2 / (nSuf a_ord k_top : ℝ) ≤ 24 * θ' * (ρ : ℝ) := by
                  rw [div_le_iff₀ hnk_pos]; nlinarith only [hcapR, hθ'_pos]
                linarith only [ha, hb, hc]
              have hnn1 : 0 ≤ t * ((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) := by positivity
              have hnn2 : 0 ≤ γ' * (1 - (a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) := by
                have h1x_nn : 0 ≤ 1 - (a_i : ℝ) / (n_i : ℝ) := by linarith only [hx45]
                exact mul_nonneg (mul_nonneg hγ'_bd.1 h1x_nn) hs_pos.le
              rw [sub_mul, abs_le]; constructor <;> linarith only [h1, h2, hnn1, hnn2]
            have hsr3 : 1 + Real.sqrt (3 * (ρ : ℝ)) ≤ 2 * (1 + Real.sqrt (ρ : ℝ)) := by
              have h1 : Real.sqrt (3 * (ρ : ℝ)) ≤ 2 * Real.sqrt (ρ : ℝ) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
                have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
                nlinarith only [this, Real.sqrt_nonneg (ρ : ℝ)]
              linarith only [h1]
            have hstep := engine1_row_step_top (a_i := a_i) (n1 := n1) (n_i := n_i) (B' := B') (B_i := B_i)
              (s_max := s_max) (ρ := ρ) (b := b) (t := t) (θ' := θ') (γ' := γ') (γ_i := γ_i)
              (R_star := R_star) (M_A := M_A) (μ_top := 3 * (ρ : ℝ)) (τ_tail := τ_tail)
              hn_eq hb_sum ha2 (by omega) hx45 hb_smax hB'_ge_smax hB'_Bi ht0 ht1 hθ'_lo hγ'_bd.1
              (by linarith only [hγ'_bd.2.1])
              (Or.inr fun j => by
                have hbj : (b j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_smax j
                have hbj2 : (b j : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbj 2
                have h1 : γ' * ((a_i : ℝ) / (n_i : ℝ)) * (b j : ℝ) ^ 2
                    ≤ (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)) * (3 * (ρ : ℝ)) * (s_max : ℝ) := by
                  have ha := mul_le_mul hγ'_bd.2.2 hbj2 (by positivity) (by positivity)
                  have hb := mul_le_mul_of_nonneg_left ha hx0.le
                  have hc : ((a_i : ℝ) / (n_i : ℝ)) * (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ) * (s_max : ℝ) ^ 2)
                      = (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)) * (((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ)) * (s_max : ℝ) := by ring
                  have hd : (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)) * (((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ)) * (s_max : ℝ)
                      ≤ (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)) * (3 * (ρ : ℝ)) * (s_max : ℝ) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxs_le_3ρ (by positivity)) hs_pos.le
                  linarith only [hb, hc, hd, show γ' * ((a_i : ℝ) / (n_i : ℝ)) * (b j : ℝ) ^ 2
                      = ((a_i : ℝ) / (n_i : ℝ)) * (γ' * (b j : ℝ) ^ 2) by ring]
                have h2 : (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)) * (3 * (ρ : ℝ)) * (s_max : ℝ)
                    ≤ 72 * θ' * (ρ : ℝ) ^ 2 := by
                  have hrew : (2 * θ' * (s_max : ℝ) / (nSuf a_ord k_top : ℝ)) * (3 * (ρ : ℝ)) * (s_max : ℝ)
                      = 6 * θ' * (ρ : ℝ) * ((s_max : ℝ) ^ 2 / (nSuf a_ord k_top : ℝ)) := by ring
                  rw [hrew]
                  have hdiv : (s_max : ℝ) ^ 2 / (nSuf a_ord k_top : ℝ) ≤ 12 * (ρ : ℝ) := by
                    rw [div_le_iff₀ hnk_pos]; exact hcapR
                  have := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 6 * θ' * (ρ : ℝ) by positivity)
                  linarith only [this]
                have h3 : 72 * θ' * (ρ : ℝ) ^ 2 ≤ (25 / 4 : ℝ) * θ' * (13 * (ρ : ℝ)) ^ 2 := by
                  nlinarith only [hθ'_pos, sq_nonneg (ρ : ℝ)]
                linarith only [h1, h2, h3, hMA_ge])
              hγ_st (by positivity) hxs_le_3ρ
              (le_trans (mul_le_mul hδ_top hsr3 (by positivity) (by positivity)) (by nlinarith only [hδ_sr_top, hθ'_pos, hρ_ge, Real.sqrt_nonneg (ρ : ℝ)]))
              hMA0 hMA_le
              (le_trans (by nlinarith only [hθ'_pos, sq_nonneg (ρ : ℝ)]) hMA_ge)
              (le_trans (mul_le_mul (show (t + γ') / 2 ≤ 3 * t / 2 by linarith only [hγ'_bd.2.1])
                (by linarith only [hρ_ge]) (by positivity) (by positivity)) hcore_h_glob)
              (le_trans (mul_le_mul_of_nonneg_right hδ_top hR0) (by nlinarith only [hcore_δ_glob, hθ'_pos, hρ_ge, hR0]))
              hτ_nn
              (fun j => htail_glob (b j) (hb_smax j) ((a_i : ℝ) / (n_i : ℝ)) ((a_i : ℝ) / (n_i : ℝ))
                hx0 hx45
                (le_trans (mul_le_mul_of_nonneg_left (show (b j : ℝ) ≤ (s_max : ℝ) by exact_mod_cast hb_smax j) hx0.le) (by linarith only [hxs_le_3ρ, hρ_ge]))
                hx0 (by linarith only [hx45]) (by simp))
            dsimp only at hstep
            -- Show the top-row exponent `≤ deltaCTopVal k s_max ρ t τ_tail`!
            have hexp_le : (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a_i : ℝ)) + 1
                + ((θ' + γ') * (((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) / ((n_i : ℝ) - 1))
                    + max 0 (-t * (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ)))
                        + (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) ^ 2 / 2)
                        * ((a_i : ℝ) / (n_i : ℝ)) ^ 2
                    + 2 * (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) ^ 2
                        * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ)
                    + 350000 * t ^ 3 * (1 + 3 * (ρ : ℝ)) * ((a_i : ℝ) / (n_i : ℝ)) ^ 2) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                + 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail
                ≤ deltaCTopVal k s_max ρ t τ_tail := by
              set x := (a_i : ℝ) / (n_i : ℝ)
              set δ_lin := t * x - γ' * (1 - x)
              have hlog_le : Real.log (2 * Real.pi * (a_i : ℝ)) ≤ Real.log (2 * Real.pi * (s_max : ℝ)) :=
                Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ha_le_s (by positivity))
              have hδ_le : |δ_lin| ≤ 24 * θ' * (ρ : ℝ) / (s_max : ℝ) := by
                rw [le_div_iff₀ hs_pos]
                rwa [abs_mul, abs_of_pos hs_pos] at hδ_top
              have hδ2_le : δ_lin ^ 2 ≤ 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) ^ 2 := by
                have h := pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
                rw [sq_abs, div_pow, show (24 * θ' * (ρ : ℝ)) ^ 2 = 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 by ring] at h
                exact h
              have h1x_le1 : 1 - x ≤ 1 := by linarith only [hx0]
              have h1x_nn : 0 ≤ 1 - x := by linarith only [hx45]
              have hnm1_ge : (n_i : ℝ) / 2 ≤ (n_i : ℝ) - 1 := by linarith only [hni_ge_nk, hnk_ge]
              have hnm1_pos : (0 : ℝ) < (n_i : ℝ) - 1 := by linarith only [hnm1_ge, hn_pos]
              have ht1 : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * ((n_i : ℝ) * (s_max : ℝ) / 2) ≤ 1 := by
                have h1 : θ' + γ' ≤ 4 * θ' := by dsimp only [γ']; linarith only [hγ'_bd.2.1, hθ'_ge, hθ'_pos]
                have h2 : x * (1 - x) / ((n_i : ℝ) - 1) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                    ≤ (a_i : ℝ) * (s_max : ℝ) / (n_i : ℝ) := by
                  have hrew : x * (1 - x) / ((n_i : ℝ) - 1) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                      = ((a_i : ℝ) * (s_max : ℝ) * (1 - x)) / (2 * ((n_i : ℝ) - 1)) := by
                    dsimp only [x]; field_simp [hn_pos.ne', hnm1_pos.ne']
                  rw [hrew, div_le_div_iff₀ (by positivity) hn_pos]
                  have ha : (a_i : ℝ) * (s_max : ℝ) * (1 - x) ≤ (a_i : ℝ) * (s_max : ℝ) :=
                    mul_le_of_le_one_right (by positivity) h1x_le1
                  have hb : (n_i : ℝ) ≤ 2 * ((n_i : ℝ) - 1) := by linarith only [hnm1_ge]
                  exact mul_le_mul ha hb hn_pos.le (by positivity)
                have h3 : (a_i : ℝ) * (s_max : ℝ) / (n_i : ℝ) ≤ 3 * (ρ : ℝ) := by
                  rw [div_mul_eq_mul_div] at hxs_le_3ρ; exact hxs_le_3ρ
                have h4 := mul_le_mul h1 (le_trans h2 h3) (by positivity) (by positivity)
                have h5 : 4 * θ' * (3 * (ρ : ℝ)) ≤ 1 := by nlinarith only [hsmall, hρ_ge, hθ'_pos]
                linarith only [h4, h5]
              have ht2 : max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2) ≤ 1 := by
                have hmax : max 0 (-t * δ_lin + δ_lin ^ 2 / 2) ≤ 300 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) := by
                  refine max_le (by positivity) ?_
                  have ha : -t * δ_lin ≤ 24 * θ' ^ 2 * (ρ : ℝ) / (s_max : ℝ) := by
                    have := (abs_le.mp hδ_le).1
                    have hm := mul_le_mul_of_nonneg_left (neg_le_neg this) ht0.le
                    have h1 : t * (24 * θ' * (ρ : ℝ) / (s_max : ℝ)) ≤ 24 * θ' ^ 2 * (ρ : ℝ) / (s_max : ℝ) := by
                      rw [← mul_div_assoc]
                      refine div_le_div_of_nonneg_right ?_ hs_pos.le
                      have hm2 := mul_le_mul_of_nonneg_right hθ'_ge (show 0 ≤ 24 * θ' * (ρ : ℝ) by positivity)
                      linarith only [hm2, show θ' * (24 * θ' * (ρ : ℝ)) = 24 * θ' ^ 2 * (ρ : ℝ) by ring]
                    linarith only [hm, h1]
                  have hb : δ_lin ^ 2 / 2 ≤ 288 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) := by
                    have hinv : 1 / (s_max : ℝ) ^ 2 ≤ 1 / (s_max : ℝ) := by
                      rw [div_le_div_iff₀ (by positivity) hs_pos]; nlinarith only [hs_ge]
                    have h1 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 by positivity)
                    linarith only [hδ2_le, h1,
                      show 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 * (1 / (s_max : ℝ) ^ 2) = 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) ^ 2 by ring,
                      show 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 * (1 / (s_max : ℝ)) = 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) by ring,
                      show 288 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) = (576 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ)) / 2 by ring]
                  have hc : 24 * θ' ^ 2 * (ρ : ℝ) / (s_max : ℝ) ≤ 12 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) := by
                    refine div_le_div_of_nonneg_right ?_ hs_pos.le
                    have hρ2 : 24 * (ρ : ℝ) ≤ 12 * (ρ : ℝ) ^ 2 := by nlinarith only [hρ_ge]
                    have hm := mul_le_mul_of_nonneg_left hρ2 (sq_nonneg θ')
                    linarith only [hm]
                  linarith only [ha, hb, hc,
                    show 12 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) + 288 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ)
                        = 300 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ) by ring]
                have hx2n : x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2) ≤ 2 * (s_max : ℝ) * (ρ : ℝ) := by
                  have hrew : x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2) = (a_i : ℝ) * (x * (s_max : ℝ)) / 2 := by
                    dsimp only [x]; field_simp [hn_pos.ne']
                  rw [hrew]; nlinarith only [ha_le_s, hxs_le_3ρ, hs_pos, hρ_ge]
                have hm := mul_le_mul hmax hx2n (by positivity) (by positivity)
                have hrew : (300 * θ' ^ 2 * (ρ : ℝ) ^ 2 / (s_max : ℝ)) * (2 * (s_max : ℝ) * (ρ : ℝ))
                    = 600 * (θ' * (ρ : ℝ) ^ 2) * (θ' * (ρ : ℝ)) := by field_simp [hs_pos.ne']; ring
                have hθρ1 : θ' * (ρ : ℝ) ≤ 1 / (10 ^ 10 : ℝ) := by nlinarith only [hsmall, hρ_ge, hθ'_pos]
                have h600 : 600 * (θ' * (ρ : ℝ) ^ 2) * (θ' * (ρ : ℝ)) ≤ 1 := by
                  have hmul := mul_le_mul hsmall hθρ1 (by positivity) (by positivity)
                  nlinarith only [hmul]
                linarith only [hm, hrew, h600]
              have ht3 : 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                  ≤ 600 * θ' ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) := by
                have hrew : 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                    = δ_lin ^ 2 * (s_max : ℝ) ^ 2 * ((a_i : ℝ) * (1 - x)) := by
                  dsimp only [x]; field_simp [hn_pos.ne']
                rw [hrew]
                have h1 : δ_lin ^ 2 * (s_max : ℝ) ^ 2 ≤ 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 := by
                  have := mul_le_mul_of_nonneg_right hδ2_le (sq_nonneg (s_max : ℝ))
                  rwa [div_mul_cancel₀ _ (sq_pos_of_pos hs_pos).ne'] at this
                have h2 : (a_i : ℝ) * (1 - x) ≤ (s_max : ℝ) := by nlinarith only [ha_le_s, h1x_le1, hs_pos]
                have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
                have h576 : 576 * θ' ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) ≤ 600 * θ' ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) := by
                  have hnn : 0 ≤ θ' ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) := by positivity
                  linarith only [hnn]
                linarith only [hm, h576]
              have ht4 : 350000 * t ^ 3 * (1 + 3 * (ρ : ℝ)) * x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2)
                  ≤ 3000000 * t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ) := by
                have hrew : x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2) = (a_i : ℝ) * (x * (s_max : ℝ)) / 2 := by
                  dsimp only [x]; field_simp [hn_pos.ne']
                have h1 : x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2) ≤ (3 / 2 : ℝ) * (s_max : ℝ) * (ρ : ℝ) := by
                  rw [hrew]; nlinarith only [ha_le_s, hxs_le_3ρ, hs_pos, hρ_ge]
                have h2 : 1 + 3 * (ρ : ℝ) ≤ 3 * (1 + (ρ : ℝ)) := by linarith only [hρ_ge]
                have h3 : 350000 * t ^ 3 * (1 + 3 * (ρ : ℝ)) ≤ 1050000 * t ^ 3 * (1 + (ρ : ℝ)) := by
                  have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 350000 * t ^ 3 by positivity)
                  linarith only [hm]
                have hm := mul_le_mul h3 h1 (by positivity) (by positivity)
                have hnn : 0 ≤ t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ) := by positivity
                linarith only [hm, hnn,
                  show 350000 * t ^ 3 * (1 + 3 * (ρ : ℝ)) * x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2)
                      = 350000 * t ^ 3 * (1 + 3 * (ρ : ℝ)) * (x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2)) by ring,
                  show 1050000 * t ^ 3 * (1 + (ρ : ℝ)) * ((3 / 2 : ℝ) * (s_max : ℝ) * (ρ : ℝ))
                      = 1575000 * (t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ)) by ring,
                  show 3000000 * t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ)
                      = 3000000 * (t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ)) by ring]
              unfold deltaCTopVal
              have h2ts : 0 ≤ 2 * t * (s_max : ℝ) := by positivity
              linarith only [hlog_le, ht1, ht2, ht3, ht4, h2ts,
                show ((θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
                    + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
                    + 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ)
                    + 350000 * t ^ 3 * (1 + 3 * (ρ : ℝ)) * x ^ 2) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                  = (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                    + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2)
                    + 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ) * ((n_i : ℝ) * (s_max : ℝ) / 2)
                    + 350000 * t ^ 3 * (1 + 3 * (ρ : ℝ)) * x ^ 2 * ((n_i : ℝ) * (s_max : ℝ) / 2) by ring]
            have hm := mul_le_mul_of_nonneg_left (le_trans hstep (Real.exp_le_exp.mpr hexp_le)) (Real.exp_pos (γ_i * ∑ j, (psi2Cap B_i (b j) : ℝ) + c')).le
            rw [← Real.exp_add] at hm
            refine le_trans hm (le_of_eq (congrArg Real.exp ?_))
            dsimp only [c_i, c']; rw [hdp.2]; ring

set_option maxHeartbeats 1200000 in
/-- **Step-5 Sharp Bottom-Row Summation Bounds:**
Bounds BOTH `∑_{i ∈ Ico k_top (k - 1)} deltaCBotAt ... i` and
`∑_{i ∈ Ico k_top (k - 1)} deltaLambdaAt ... i * C(n_i, 2)` in explicit closed form
in terms of `(t, ρ, s_max, k, n', δ_glob, τ_tail, δ_row, h_def)`. -/
private theorem engine1_step5_sums (a_ord : Fin k → ℕ) {k_top s_max ρ : ℕ}
    {t τ_tail δ_glob δ_row h_def : ℝ}
    (hk_bot : k_top < k) (hs_max : 100000 ≤ s_max) (hρ : 1000 ≤ ρ)
    (ha_hi : ∀ r : Fin k, a_ord r ≤ s_max)
    (hbot_lo : ∀ r : Fin k, k_top ≤ r.1 → s_max ≤ 4 * a_ord r)
    (hbot_sort : ∀ r₁ r₂ : Fin k, k_top ≤ r₁.1 → r₁.1 ≤ r₂.1 → a_ord r₂ ≤ a_ord r₁)
    (hδ_row0 : 0 ≤ δ_row) (hh_def0 : 0 ≤ h_def)
    (hdef_sum : ∑ r : Fin k, max (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord r : ℝ)) ≤ h_def)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000)
    (ht1μ_max : t * (1 + 13 * (ρ : ℝ)) ≤ 1 / 100000)
    (hτ_nn : 0 ≤ τ_tail) (_hδ0 : 0 < δ_glob) :
    let n' : ℕ := nSuf a_ord 0
    let η_bulk : ℝ := (δ_row + 1) / (s_max : ℝ) + 600 * t * (1 + 13 * (ρ : ℝ)) + 200 / (s_max : ℝ) ^ 2
    (∑ i ∈ Finset.Ico k_top (k - 1), deltaCBotAt a_ord s_max ρ t τ_tail δ_glob i
      ≤ 610000 * t ^ 2 * (s_max : ℝ) * (ρ : ℝ)
        + 2 * 10 ^ 9 * t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ))
        + 4 * 10 ^ 10 * t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ))
        + 5 * 10 ^ 11 * t * (ρ : ℝ)
        + 2 * 10 ^ 8 * (k : ℝ) * Real.sqrt (s_max : ℝ)
            * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
              + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
              + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20))))
    ∧ (∑ i ∈ Finset.Ico k_top (k - 1),
          deltaLambdaAt a_ord s_max ρ t (gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) i
            * ((nSuf a_ord i).choose 2 : ℝ)
      ≤ 200001 * t ^ 2 * (n' : ℝ)
        + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ)
        + 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
        + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
        + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
        + 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def) := by
  intro n' η_bulk
  set θ' : ℝ := Real.exp t - 1
  obtain ⟨hθ'_lo, hθ'_hi⟩ := exp_sub_one_bounds ht0 ht1
  have hθ'_ge : t ≤ θ' := by dsimp only [θ']; nlinarith only [hθ'_lo, sq_nonneg t]
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le ht0 hθ'_ge
  have hθ'_le : θ' ≤ (11 / 10 : ℝ) * t := by dsimp only [θ']; nlinarith only [hθ'_hi, ht0, ht1]
  have hs_ge : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
  have hs_pos : (0 : ℝ) < (s_max : ℝ) := by linarith only [hs_ge]
  have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_ge]
  have hstep0 := engine1_step0_invariants a_ord (τ_tail := τ_tail) (δ_glob := δ_glob)
    hs_max hρ ha_hi hbot_lo hbot_sort ht0 ht1 ht1μ_max
  dsimp only at hstep0
  -- Reindex `i ∈ Ico k_top (k - 1)` by `j = k - i ∈ Ico 2 (k - k_top + 1)` for row-aware sums!
  have hni_ge_j : ∀ i ∈ Finset.Ico k_top (k - 1),
      ((k - i : ℕ) : ℝ) * ((s_max : ℝ) / 4) ≤ (nSuf a_ord i : ℝ) := fun i hi =>
    nSuf_ge_mul_quarter a_ord hbot_lo (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
  have hxi_le_j : ∀ i ∈ Finset.Ico k_top (k - 1),
      xAt a_ord i ≤ 4 / ((k - i : ℕ) : ℝ) := fun i hi => by
    have hik : i < k := by have := (Finset.mem_Ico.mp hi).2; omega
    have hj_pos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - i by omega)
    have hni_ge := hni_ge_j i hi
    have hni_pos : (0 : ℝ) < (nSuf a_ord i : ℝ) := lt_of_lt_of_le (by positivity) hni_ge
    rw [show xAt a_ord i = (a_ord ⟨i, hik⟩ : ℝ) / (nSuf a_ord i : ℝ) by simp only [xAt, hik, ↓reduceDIte], div_le_div_iff₀ hni_pos hj_pos]
    have ha_s : (a_ord ⟨i, hik⟩ : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hik⟩
    nlinarith only [hni_ge, ha_s, hj_pos]
  have hμ_le_j : ∀ i ∈ Finset.Ico k_top (k - 1),
      muAt a_ord s_max ρ i ≤ 4 * (s_max : ℝ) / ((k - i : ℕ) : ℝ) := fun i hi => by
    have h1 := (muAt_bounds a_ord hs_max hρ ha_hi hbot_lo (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)).2.2
    have h2 := mul_le_mul_of_nonneg_right (hxi_le_j i hi) hs_pos.le
    linarith only [h1, h2, show 4 / ((k - i : ℕ) : ℝ) * (s_max : ℝ) = 4 * (s_max : ℝ) / ((k - i : ℕ) : ℝ) by ring]
  -- Elementary sums over `Ico k_top (k - 1)` by bijection `i ↦ k - i`:
  have hsum_inv_j : ∑ i ∈ Finset.Ico k_top (k - 1), (1 : ℝ) / ((k - i : ℕ) : ℝ)
      ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
    have hbij : ∑ i ∈ Finset.Ico k_top (k - 1), (1 : ℝ) / ((k - i : ℕ) : ℝ)
        = ∑ j ∈ Finset.Ico 2 (k - k_top + 1), (1 : ℝ) / (j : ℝ) := by
      refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico]; have := Finset.mem_Ico.mp hi; omega
      · intro i₁ h1 i₂ h2 heq; have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hsub : Finset.Ico 2 (k - k_top + 1) ⊆ Finset.Ico 1 (k + 1) := fun j hj => by
      rw [Finset.mem_Ico] at hj ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hsub fun _ _ _ => by positivity
    have hshift : ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (j : ℝ)
        = ∑ t ∈ range k, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hj; omega
      · intro j₁ h1 j₂ h2 heq; have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have := Finset.mem_Ico.mp hj; congr 2; omega
    rw [hshift] at h1
    exact le_trans h1 (harmonic_le_one_add_log k)
  have hsum_inv_j2 : ∑ i ∈ Finset.Ico k_top (k - 1), (1 : ℝ) / ((k - i : ℕ) : ℝ) ^ 2 ≤ 2 := by
    have hbij : ∑ i ∈ Finset.Ico k_top (k - 1), (1 : ℝ) / ((k - i : ℕ) : ℝ) ^ 2
        = ∑ j ∈ Finset.Ico 2 (k - k_top + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico]; have := Finset.mem_Ico.mp hi; omega
      · intro i₁ h1 i₂ h2 heq; have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hsub : Finset.Ico 2 (k - k_top + 1) ⊆ Finset.Ico 1 (k + 1) := fun j hj => by
      rw [Finset.mem_Ico] at hj ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) hsub fun _ _ _ => by positivity
    exact le_trans h1 (by simpa using sum_inv_sq_Ico_le (a := 1) (b := k + 1) le_rfl)
  -- Split sums for `∑ μ_i^2` and `∑ μ_i * √μ_i` at `j₀ := ⌊s_max / ρ⌋ + 1`:
  set j₀ : ℕ := Nat.floor ((s_max : ℝ) / (ρ : ℝ)) + 1
  have hj0_ge1 : 1 ≤ j₀ := by omega
  have hj0_ge : (s_max : ℝ) / (ρ : ℝ) ≤ (j₀ : ℝ) := by
    dsimp only [j₀]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hj0_sub_le : ((j₀ - 1 : ℕ) : ℝ) ≤ (s_max : ℝ) / (ρ : ℝ) := by
    dsimp only [j₀]; rw [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  have hsum_μ : ∑ i ∈ Finset.Ico k_top (k - 1), muAt a_ord s_max ρ i
      ≤ 4 * (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) := by
    calc ∑ i ∈ Finset.Ico k_top (k - 1), muAt a_ord s_max ρ i
        ≤ ∑ i ∈ Finset.Ico k_top (k - 1), (4 * (s_max : ℝ)) * (1 / ((k - i : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun i hi => by have := hμ_le_j i hi; linarith only [this, show (4 * (s_max : ℝ)) * (1 / ((k - i : ℕ) : ℝ)) = 4 * (s_max : ℝ) / ((k - i : ℕ) : ℝ) by ring]
      _ = 4 * (s_max : ℝ) * ∑ i ∈ Finset.Ico k_top (k - 1), (1 : ℝ) / ((k - i : ℕ) : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ 4 * (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv_j (by positivity)
  have hsum_μ2 : ∑ i ∈ Finset.Ico k_top (k - 1), (muAt a_ord s_max ρ i) ^ 2 ≤ 201 * (s_max : ℝ) * (ρ : ℝ) := by
    set S1 := (Finset.Ico k_top (k - 1)).filter (fun i => k - i < j₀)
    set S2 := (Finset.Ico k_top (k - 1)).filter (fun i => j₀ ≤ k - i)
    have hsplit : ∑ i ∈ Finset.Ico k_top (k - 1), (muAt a_ord s_max ρ i) ^ 2
        = (∑ i ∈ S1, (muAt a_ord s_max ρ i) ^ 2) + ∑ i ∈ S2, (muAt a_ord s_max ρ i) ^ 2 := by
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.Ico k_top (k - 1)) (fun i => k - i < j₀) (fun i => (muAt a_ord s_max ρ i) ^ 2)).symm
      have heq : (Finset.Ico k_top (k - 1)).filter (fun i => ¬ k - i < j₀) = S2 := by
        ext i; simp only [S2, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
      rw [h, heq]
    rw [hsplit]
    have hcard_S1 : S1.card ≤ j₀ - 1 := by
      have hinj : S1.card ≤ (Finset.Ico 1 j₀).card := by
        refine Finset.card_le_card_of_injOn (fun i => k - i) ?_ ?_
        · intro i hi; simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ h1 i₂ h2 heq
          dsimp only at heq
          have h1' : k_top ≤ i₁ ∧ i₁ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
          have h2' : k_top ≤ i₂ ∧ i₂ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
          omega
      simpa using hinj
    have h1 : ∑ i ∈ S1, (muAt a_ord s_max ρ i) ^ 2 ≤ 169 * (s_max : ℝ) * (ρ : ℝ) := by
      calc ∑ i ∈ S1, (muAt a_ord s_max ρ i) ^ 2
          ≤ ∑ _i ∈ S1, (13 * (ρ : ℝ)) ^ 2 := Finset.sum_le_sum fun i hi => by
            have hm := muAt_bounds a_ord hs_max hρ ha_hi hbot_lo (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1 (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2; omega)
            exact pow_le_pow_left₀ hm.1 hm.2.1 2
        _ = (S1.card : ℝ) * (169 * (ρ : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((j₀ - 1 : ℕ) : ℝ) * (169 * (ρ : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S1) (by positivity)
        _ ≤ ((s_max : ℝ) / (ρ : ℝ)) * (169 * (ρ : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hj0_sub_le (by positivity)
        _ = 169 * (s_max : ℝ) * (ρ : ℝ) := by field_simp [hρ_pos.ne']
    have h2 : ∑ i ∈ S2, (muAt a_ord s_max ρ i) ^ 2 ≤ 32 * (s_max : ℝ) * (ρ : ℝ) := by
      have hterm : ∑ i ∈ S2, (muAt a_ord s_max ρ i) ^ 2
          ≤ 16 * (s_max : ℝ) ^ 2 * ∑ i ∈ S2, (1 : ℝ) / ((k - i : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_mem := (Finset.mem_filter.mp hi).1
        have hm0 := (muAt_bounds a_ord hs_max hρ ha_hi hbot_lo (Finset.mem_Ico.mp hi_mem).1 (by have := (Finset.mem_Ico.mp hi_mem).2; omega)).1
        have hsq := pow_le_pow_left₀ hm0 (hμ_le_j i hi_mem) 2
        rw [div_pow] at hsq
        linarith only [hsq, show (4 * (s_max : ℝ)) ^ 2 / ((k - i : ℕ) : ℝ) ^ 2 = 16 * (s_max : ℝ) ^ 2 * (1 / ((k - i : ℕ) : ℝ) ^ 2) by ring]
      have hbij : ∑ i ∈ S2, (1 : ℝ) / ((k - i : ℕ) : ℝ) ^ 2 ≤ ∑ j ∈ Finset.Ico j₀ (k + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
        have hsum_img : ∑ i ∈ S2, (1 : ℝ) / ((k - i : ℕ) : ℝ) ^ 2
            = ∑ j ∈ S2.image (fun i => k - i), (1 : ℝ) / (j : ℝ) ^ 2 := by
          rw [Finset.sum_image]
          intro i₁ h1 i₂ h2 heq
          dsimp only at heq
          have h1' : k_top ≤ i₁ ∧ i₁ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
          have h2' : k_top ≤ i₂ ∧ i₂ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
          omega
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
        have h2 := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Ico]; omega
      have htail := le_trans hbij (sum_inv_sq_Ico_le (b := k + 1) hj0_ge1)
      have h3 : 16 * (s_max : ℝ) ^ 2 * (2 / (j₀ : ℝ)) ≤ 32 * (s_max : ℝ) * (ρ : ℝ) := by
        have hdiv : 2 / (j₀ : ℝ) ≤ 2 * (ρ : ℝ) / (s_max : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hs_pos]
          have := (div_le_iff₀ hρ_pos).mp hj0_ge; nlinarith only [this, hρ_pos]
        have hm := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 16 * (s_max : ℝ) ^ 2 by positivity)
        have hrew : 16 * (s_max : ℝ) ^ 2 * (2 * (ρ : ℝ) / (s_max : ℝ)) = 32 * (s_max : ℝ) * (ρ : ℝ) := by
          field_simp [hs_pos.ne']; ring
        linarith only [hm, hrew]
      exact le_trans hterm (le_trans (mul_le_mul_of_nonneg_left htail (by positivity)) h3)
    linarith only [h1, h2]
  have hsum_μ32 : ∑ i ∈ Finset.Ico k_top (k - 1), muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i)
      ≤ 74 * (s_max : ℝ) * Real.sqrt (ρ : ℝ) := by
    set S1 := (Finset.Ico k_top (k - 1)).filter (fun i => k - i < j₀)
    set S2 := (Finset.Ico k_top (k - 1)).filter (fun i => j₀ ≤ k - i)
    have hsplit : ∑ i ∈ Finset.Ico k_top (k - 1), muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i)
        = (∑ i ∈ S1, muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i))
          + ∑ i ∈ S2, muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i) := by
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.Ico k_top (k - 1)) (fun i => k - i < j₀)
        (fun i => muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i))).symm
      have heq : (Finset.Ico k_top (k - 1)).filter (fun i => ¬ k - i < j₀) = S2 := by
        ext i; simp only [S2, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
      rw [h, heq]
    rw [hsplit]
    have hcard_S1 : S1.card ≤ j₀ - 1 := by
      have hinj : S1.card ≤ (Finset.Ico 1 j₀).card := by
        refine Finset.card_le_card_of_injOn (fun i => k - i) ?_ ?_
        · intro i hi; simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ h1 i₂ h2 heq
          dsimp only at heq
          have h1' : k_top ≤ i₁ ∧ i₁ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
          have h2' : k_top ≤ i₂ ∧ i₂ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
          omega
      simpa using hinj
    have h1 : ∑ i ∈ S1, muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i)
        ≤ 50 * (s_max : ℝ) * Real.sqrt (ρ : ℝ) := by
      have h13sr : 13 * Real.sqrt 13 ≤ 50 := by
        have : Real.sqrt 13 ≤ 37 / 10 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith only [this]
      calc ∑ i ∈ S1, muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i)
          ≤ ∑ _i ∈ S1, (50 * (ρ : ℝ) * Real.sqrt (ρ : ℝ)) := Finset.sum_le_sum fun i hi => by
            have hm := muAt_bounds a_ord hs_max hρ ha_hi hbot_lo (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1 (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2; omega)
            have ha := mul_le_mul hm.2.1 (Real.sqrt_le_sqrt hm.2.1) (Real.sqrt_nonneg _) (by positivity)
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13)] at ha
            have hb : 13 * (ρ : ℝ) * (Real.sqrt 13 * Real.sqrt (ρ : ℝ)) = (13 * Real.sqrt 13) * ((ρ : ℝ) * Real.sqrt (ρ : ℝ)) := by ring
            nlinarith only [ha, hb, h13sr, show 0 ≤ (ρ : ℝ) * Real.sqrt (ρ : ℝ) by positivity]
        _ = (S1.card : ℝ) * (50 * (ρ : ℝ) * Real.sqrt (ρ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((j₀ - 1 : ℕ) : ℝ) * (50 * (ρ : ℝ) * Real.sqrt (ρ : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S1) (by positivity)
        _ ≤ ((s_max : ℝ) / (ρ : ℝ)) * (50 * (ρ : ℝ) * Real.sqrt (ρ : ℝ)) := mul_le_mul_of_nonneg_right hj0_sub_le (by positivity)
        _ = 50 * (s_max : ℝ) * Real.sqrt (ρ : ℝ) := by field_simp [hρ_pos.ne']
    have h2 : ∑ i ∈ S2, muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i)
        ≤ 24 * (s_max : ℝ) * Real.sqrt (ρ : ℝ) := by
      have hterm : ∑ i ∈ S2, muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i)
          ≤ 8 * (s_max : ℝ) * Real.sqrt (s_max : ℝ)
              * ∑ i ∈ S2, (1 : ℝ) / (((k - i : ℕ) : ℝ) * Real.sqrt ((k - i : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_mem := (Finset.mem_filter.mp hi).1
        have hmu := hμ_le_j i hi_mem
        have hm := mul_le_mul hmu (Real.sqrt_le_sqrt hmu) (Real.sqrt_nonneg _) (by positivity)
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by norm_num] at hm
        linarith only [hm, show 4 * (s_max : ℝ) / ((k - i : ℕ) : ℝ) * (2 * Real.sqrt (s_max : ℝ) / Real.sqrt ((k - i : ℕ) : ℝ))
            = 8 * (s_max : ℝ) * Real.sqrt (s_max : ℝ) * (1 / (((k - i : ℕ) : ℝ) * Real.sqrt ((k - i : ℕ) : ℝ))) by ring]
      have hbij : ∑ i ∈ S2, (1 : ℝ) / (((k - i : ℕ) : ℝ) * Real.sqrt ((k - i : ℕ) : ℝ))
          ≤ ∑ j ∈ Finset.Ico j₀ (k + 1), (1 : ℝ) / ((j : ℝ) * Real.sqrt (j : ℝ)) := by
        have hsum_img : ∑ i ∈ S2, (1 : ℝ) / (((k - i : ℕ) : ℝ) * Real.sqrt ((k - i : ℕ) : ℝ))
            = ∑ j ∈ S2.image (fun i => k - i), (1 : ℝ) / ((j : ℝ) * Real.sqrt (j : ℝ)) := by
          rw [Finset.sum_image]
          intro i₁ h1 i₂ h2 heq
          dsimp only at heq
          have h1' : k_top ≤ i₁ ∧ i₁ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
          have h2' : k_top ≤ i₂ ∧ i₂ < k - 1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
          omega
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
        have h2 := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Ico]; omega
      have htail := le_trans hbij (sum_inv_pow32_Ico_le (b := k + 1) hj0_ge1)
      have hsr_j0 : Real.sqrt (s_max : ℝ) / Real.sqrt (ρ : ℝ) ≤ Real.sqrt (j₀ : ℝ) := by
        rw [← Real.sqrt_div hs_pos.le]; exact Real.sqrt_le_sqrt hj0_ge
      have hdiv : 3 / Real.sqrt (j₀ : ℝ) ≤ 3 * Real.sqrt (ρ : ℝ) / Real.sqrt (s_max : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hs_pos)]
        have := (div_le_iff₀ (Real.sqrt_pos.mpr hρ_pos)).mp hsr_j0
        nlinarith only [this, Real.sqrt_pos.mpr hρ_pos]
      have h3 : 8 * (s_max : ℝ) * Real.sqrt (s_max : ℝ) * (3 / Real.sqrt (j₀ : ℝ))
          ≤ 24 * (s_max : ℝ) * Real.sqrt (ρ : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 8 * (s_max : ℝ) * Real.sqrt (s_max : ℝ))
        have hrew : 8 * (s_max : ℝ) * Real.sqrt (s_max : ℝ) * (3 * Real.sqrt (ρ : ℝ) / Real.sqrt (s_max : ℝ))
            = 24 * (s_max : ℝ) * Real.sqrt (ρ : ℝ) := by
          field_simp [(Real.sqrt_pos.mpr hs_pos).ne']; ring
        linarith only [hm, hrew]
      exact le_trans hterm (le_trans (mul_le_mul_of_nonneg_left htail (by positivity)) h3)
    linarith only [h1, h2]
  -- ================= PART A: `∑ deltaCBotAt ... i` =================
  constructor
  · have hpt : ∀ i ∈ Finset.Ico k_top (k - 1),
        deltaCBotAt a_ord s_max ρ t τ_tail δ_glob i
          ≤ 3000 * t ^ 2 * (muAt a_ord s_max ρ i) ^ 2
            + 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * muAt a_ord s_max ρ i
            + 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * (muAt a_ord s_max ρ i * Real.sqrt (muAt a_ord s_max ρ i))
            + 2 * 10 ^ 9 * t / (s_max : ℝ) * (muAt a_ord s_max ρ i) ^ 2
            + 2 * 10 ^ 8 * Real.sqrt (s_max : ℝ)
                * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
                  + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
                  + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20))) := fun i hi => by
      have hik : i < k := by have := (Finset.mem_Ico.mp hi).2; omega
      have hni_eq : (nSuf a_ord i : ℝ) = (a_ord ⟨i, hik⟩ : ℝ) + (nSuf a_ord (i + 1) : ℝ) := by exact_mod_cast nSuf_step a_ord hik
      have ha_lo : (s_max : ℝ) / 4 ≤ (a_ord ⟨i, hik⟩ : ℝ) := by
        have : (s_max : ℝ) ≤ 4 * (a_ord ⟨i, hik⟩ : ℝ) := by exact_mod_cast hbot_lo ⟨i, hik⟩ (Finset.mem_Ico.mp hi).1
        linarith only [this]
      have ha_hiR : (a_ord ⟨i, hik⟩ : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hik⟩
      have hn1_lo : (s_max : ℝ) / 4 ≤ (nSuf a_ord (i + 1) : ℝ) := by
        have h1 := nSuf_ge_mul_quarter a_ord hbot_lo (show k_top ≤ i + 1 by have := (Finset.mem_Ico.mp hi).1; omega) (by omega)
        have hkr : (1 : ℝ) ≤ ((k - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - (i + 1) by have := (Finset.mem_Ico.mp hi).2; omega)
        nlinarith only [h1, hkr, hs_ge]
      have hni_pos : (0 : ℝ) < (nSuf a_ord i : ℝ) := by linarith only [hni_eq, ha_lo, hn1_lo, hs_ge]
      have hx_eq : xAt a_ord i = (a_ord ⟨i, hik⟩ : ℝ) / (nSuf a_ord i : ℝ) := by simp only [xAt, hik, ↓reduceDIte]
      have hx45 : xAt a_ord i ≤ 4 / 5 := by rw [hx_eq, div_le_iff₀ hni_pos, hni_eq]; linarith only [ha_hiR, hn1_lo]
      have hx0 : 0 < xAt a_ord i := by rw [hx_eq]; exact div_pos (by linarith only [ha_lo, hs_ge]) hni_pos
      set Si := (nSuf a_ord i : ℝ) * xAt a_ord i * (1 - xAt a_ord i)
      have hSi_eq : Si = (a_ord ⟨i, hik⟩ : ℝ) * (1 - xAt a_ord i) := by dsimp only [Si]; rw [hx_eq]; field_simp [hni_pos.ne']
      have hSi_lo : (s_max : ℝ) / 20 ≤ Si := by rw [hSi_eq]; nlinarith only [ha_lo, hx45]
      have hSi_hi : Si ≤ (s_max : ℝ) := by rw [hSi_eq]; nlinarith only [ha_hiR, hx0]
      have hSi_pos : 0 < Si := by linarith only [hSi_lo, hs_ge]
      have hinv_sr : 1 / Real.sqrt Si ≤ 5 / Real.sqrt (s_max : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hSi_pos) (Real.sqrt_pos.mpr hs_pos)]
        have h1 : Real.sqrt (s_max : ℝ) ≤ 5 * Real.sqrt ((s_max : ℝ) / 20) := by
          rw [Real.sqrt_div hs_pos.le]
          have : Real.sqrt 20 ≤ 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 20))]
          nlinarith only [this, Real.sqrt_nonneg (s_max : ℝ)]
        have h2 := Real.sqrt_le_sqrt hSi_lo
        nlinarith only [h1, h2]
      have hinv_Si : 1 / Si ≤ 20 / (s_max : ℝ) := by rw [div_le_div_iff₀ hSi_pos hs_pos]; linarith only [hSi_lo]
      have hμ0 := (muAt_bounds a_ord hs_max hρ ha_hi hbot_lo (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)).1
      set μ := muAt a_ord s_max ρ i
      have hb1 : 10 ^ 8 * (t * μ * (1 + Real.sqrt μ) / Real.sqrt Si)
          ≤ 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * μ
            + 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * (μ * Real.sqrt μ) := by
        have hm := mul_le_mul_of_nonneg_left hinv_sr (show 0 ≤ 10 ^ 8 * t * μ * (1 + Real.sqrt μ) by positivity)
        linarith only [hm,
          show 10 ^ 8 * t * μ * (1 + Real.sqrt μ) * (1 / Real.sqrt Si) = 10 ^ 8 * (t * μ * (1 + Real.sqrt μ) / Real.sqrt Si) by ring,
          show 10 ^ 8 * t * μ * (1 + Real.sqrt μ) * (5 / Real.sqrt (s_max : ℝ))
              = 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * μ
                + 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * (μ * Real.sqrt μ) by ring]
      have hb2 : 10 ^ 8 * (t * μ ^ 2 / Si) ≤ 2 * 10 ^ 9 * t / (s_max : ℝ) * μ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hinv_Si (show 0 ≤ 10 ^ 8 * t * μ ^ 2 by positivity)
        linarith only [hm,
          show 10 ^ 8 * t * μ ^ 2 * (1 / Si) = 10 ^ 8 * (t * μ ^ 2 / Si) by ring,
          show 10 ^ 8 * t * μ ^ 2 * (20 / (s_max : ℝ)) = 2 * 10 ^ 9 * t / (s_max : ℝ) * μ ^ 2 by ring]
      have hb3 : 2 * 10 ^ 8 * Real.sqrt Si * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
              + Real.exp (-(1 / 800000) * Si * δ_glob ^ 2)
              + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))
          ≤ 2 * 10 ^ 8 * Real.sqrt (s_max : ℝ) * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
              + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
              + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20))) := by
        have he1 : Real.exp (-(1 / 800000) * Si * δ_glob ^ 2) ≤ Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith only [hSi_lo, sq_nonneg δ_glob])
        have he2 : Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si) ≤ Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hSi_lo (neg_nonpos.mpr (by positivity)))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSi_hi) (by positivity))
          (by linarith only [he1, he2]) (by positivity) (by positivity)
      unfold deltaCBotAt; dsimp only [Si, μ] at hb1 hb2 hb3 ⊢; linarith only [hb1, hb2, hb3]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_le : ((Finset.Ico k_top (k - 1)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show (Finset.Ico k_top (k - 1)).card ≤ k by simp; omega)
    have h1 := mul_le_mul_of_nonneg_left hsum_μ2 (show 0 ≤ 3000 * t ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsum_μ (show 0 ≤ 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) by positivity)
    have h2_rew : 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * (4 * (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
        = 2 * 10 ^ 9 * t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) := by
      have hq : (s_max : ℝ) / Real.sqrt (s_max : ℝ) = Real.sqrt (s_max : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hs_pos).ne', Real.mul_self_sqrt hs_pos.le]
      linear_combination 2 * 10 ^ 9 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ)) * hq
    have h3 := mul_le_mul_of_nonneg_left hsum_μ32 (show 0 ≤ 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) by positivity)
    have h3_rew : 5 * 10 ^ 8 * t / Real.sqrt (s_max : ℝ) * (74 * (s_max : ℝ) * Real.sqrt (ρ : ℝ))
        = 3.7 * 10 ^ 10 * t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) := by
      rw [Real.sqrt_mul hs_pos.le]
      have hq : (s_max : ℝ) / Real.sqrt (s_max : ℝ) = Real.sqrt (s_max : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hs_pos).ne', Real.mul_self_sqrt hs_pos.le]
      linear_combination 3.7 * 10 ^ 10 * t * Real.sqrt (ρ : ℝ) * hq
    have h4 := mul_le_mul_of_nonneg_left hsum_μ2 (show 0 ≤ 2 * 10 ^ 9 * t / (s_max : ℝ) by positivity)
    have h4_rew : 2 * 10 ^ 9 * t / (s_max : ℝ) * (201 * (s_max : ℝ) * (ρ : ℝ)) = 4.02 * 10 ^ 11 * t * (ρ : ℝ) := by
      field_simp [hs_pos.ne']; ring
    have h5 := mul_le_mul_of_nonneg_right hcard_le (show 0 ≤ 2 * 10 ^ 8 * Real.sqrt (s_max : ℝ) * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
        + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
        + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20))) by positivity)
    have hnn1 : 0 ≤ t ^ 2 * (s_max : ℝ) * (ρ : ℝ) := by positivity
    have hnn3 : 0 ≤ t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) := by positivity
    have hnn4 : 0 ≤ t * (ρ : ℝ) := by positivity
    linarith only [hsum, h1, h2, h2_rew, h3, h3_rew, h4, h4_rew, h5, hnn1, hnn3, hnn4,
      show 3000 * t ^ 2 * (201 * (s_max : ℝ) * (ρ : ℝ)) = 603000 * (t ^ 2 * (s_max : ℝ) * (ρ : ℝ)) by ring,
      show (k : ℝ) * (2 * 10 ^ 8 * Real.sqrt (s_max : ℝ) * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
          + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20))))
        = 2 * 10 ^ 8 * (k : ℝ) * Real.sqrt (s_max : ℝ) * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
          + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20))) by ring]
  -- ================= PART B: `∑ deltaLambdaAt ... i * C(n_i, 2)` =================
  · have hpt_Λ : ∀ i ∈ Finset.Ico k_top (k - 1),
        let aiR : ℝ := if h : i < k then (a_ord ⟨i, h⟩ : ℝ) else 0
        deltaLambdaAt a_ord s_max ρ t (gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) i
            * ((nSuf a_ord i).choose 2 : ℝ)
          ≤ 200001 * t ^ 2 * aiR
            + 200000 * t ^ 2 * (s_max : ℝ) * muAt a_ord s_max ρ i
            + 12 * t * (1 / ((k - i : ℕ) : ℝ))
            + 4 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 / ((k - i : ℕ) : ℝ))
            + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 / ((k - i : ℕ) : ℝ))
            + 23040 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def * (1 / ((k - i : ℕ) : ℝ) ^ 2)
            + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * aiR := fun i hi => by
      have hi_lo : k_top ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_hi : i + 1 < k := by have := (Finset.mem_Ico.mp hi).2; omega
      have hik : i < k := by omega
      dsimp only; simp only [hik, ↓reduceDIte]
      set a_i := a_ord ⟨i, hik⟩
      set n1 := nSuf a_ord (i + 1)
      set n_i := nSuf a_ord i
      set x := xAt a_ord i
      set μ := muAt a_ord s_max ρ i
      set γ' := gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
      set δ_lin := t * x - γ' * (1 - x)
      have hn_eq : n_i = a_i + n1 := nSuf_step a_ord hik
      have hn_cast : (n_i : ℝ) = (a_i : ℝ) + (n1 : ℝ) := by exact_mod_cast hn_eq
      have ha_lo : (s_max : ℝ) / 4 ≤ (a_i : ℝ) := by
        have : (s_max : ℝ) ≤ 4 * (a_i : ℝ) := by exact_mod_cast hbot_lo ⟨i, hik⟩ hi_lo
        linarith only [this]
      have ha_hiR : (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi ⟨i, hik⟩
      have hn1_lo : (s_max : ℝ) / 4 ≤ (n1 : ℝ) := by
        have h1 : ((k - (i + 1) : ℕ) : ℝ) * ((s_max : ℝ) / 4) ≤ (n1 : ℝ) :=
          nSuf_ge_mul_quarter a_ord hbot_lo (by omega) (by omega)
        have hkr : (1 : ℝ) ≤ ((k - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - (i + 1) by omega)
        nlinarith only [h1, hkr, hs_ge]
      have ha_ge : (25000 : ℝ) ≤ (a_i : ℝ) := by linarith only [ha_lo, hs_ge]
      have hn1_ge : (25000 : ℝ) ≤ (n1 : ℝ) := by linarith only [hn1_lo, hs_ge]
      have hn_ge : (50000 : ℝ) ≤ (n_i : ℝ) := by linarith only [hn_cast, ha_ge, hn1_ge]
      have hn_pos : (0 : ℝ) < (n_i : ℝ) := by linarith only [hn_ge]
      have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by linarith only [hn1_ge]
      have hnm1_pos : (0 : ℝ) < (n_i : ℝ) - 1 := by linarith only [hn_ge]
      have hn1m1_pos : (0 : ℝ) < (n1 : ℝ) - 1 := by linarith only [hn1_ge]
      have hx_eq : x = (a_i : ℝ) / (n_i : ℝ) := by dsimp only [x, xAt, a_i, n_i]; simp only [hik, ↓reduceDIte]
      have h1x_eq : 1 - x = (n1 : ℝ) / (n_i : ℝ) := by rw [hx_eq, hn_cast]; field_simp [hn_pos.ne']; ring
      have hx0 : 0 < x := by rw [hx_eq]; positivity
      have hx45 : x ≤ 4 / 5 := by rw [hx_eq, div_le_iff₀ hn_pos, hn_cast]; linarith only [ha_hiR, hn1_lo]
      have hx1 : x < 1 := by linarith only [hx45]
      have h1x_pos : 0 < 1 - x := by linarith only [hx1]
      have hxj : x ≤ 4 / ((k - i : ℕ) : ℝ) := hxi_le_j i hi
      have hni_j := hni_ge_j i hi
      have hj_pos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - i by omega)
      obtain ⟨hμ0, hμ_hi, _⟩ := muAt_bounds a_ord hs_max hρ ha_hi hbot_lo hi_lo hi_hi
      have hst1 := hstep0 (i + 1) (by omega) hi_hi
      -- Sharp `|δ_lin|` bound using `hdef_sum` + `hst1.2.1`!
      have hδ_sharp : |δ_lin| ≤ 12 * t * x * (η_bulk + min 1 (h_def / (n1 : ℝ))) := by
        -- Split `δ_lin = (t - θ') * x + (θ' * x - gammaBase (i+1) * (1 - x)) - Λ_{i+1} * (1 - x)`!
        have hsp : δ_lin = (t - θ') * x + (θ' * x - gammaBase a_ord t (i + 1) * (1 - x))
            - lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x) := by
          dsimp only [δ_lin, γ']; unfold gammaAt; ring
        have hp1 : |(t - θ') * x| ≤ t ^ 2 * x := by
          rw [abs_mul, abs_of_pos hx0, abs_of_nonpos (by linarith only [hθ'_ge])]
          have : θ' - t ≤ t ^ 2 := hθ'_hi
          nlinarith only [this, hx0]
        have hp3 : |lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x)|
            ≤ (560 * t * (1 + 13 * (ρ : ℝ)) + 192 / (s_max : ℝ) ^ 2) * (t * x) := by
          rw [abs_of_nonneg (mul_nonneg hst1.1 h1x_pos.le)]
          have hC0_bd : 32 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 200001 * t ^ 2 * (1 + 13 * (ρ : ℝ)) + 12 * t / (s_max : ℝ)
              ≤ 35 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 12 * t / (s_max : ℝ) := by
            have h1 : 200001 * t ^ 2 * (1 + 13 * (ρ : ℝ)) ≤ 3 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) := by
              have ha : (200001 : ℝ) ≤ 3 * (s_max : ℝ) := by linarith only [hs_ge]
              have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ t ^ 2 * (1 + 13 * (ρ : ℝ)) by positivity)
              linarith only [hm]
            linarith only [h1]
          have hΛ_le : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)
              ≤ 4 * (35 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 12 * t / (s_max : ℝ)) / (n1 : ℝ) := by
            have hch := hst1.2.1
            rw [choose_two_cast] at hch
            have h1 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * ((n1 : ℝ) - 1) * (n1 : ℝ)
                ≤ 2 * (35 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 12 * t / (s_max : ℝ)) * (n1 : ℝ) := by
              nlinarith only [hch, hC0_bd, hn1_pos]
            have h2 := le_of_mul_le_mul_right h1 hn1_pos
            rw [le_div_iff₀ hn1_pos]
            nlinarith only [h2, hn1_ge, hst1.1]
          have hm : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x)
              ≤ 4 * (35 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 12 * t / (s_max : ℝ)) / (n1 : ℝ) * ((n1 : ℝ) / (n_i : ℝ)) := by
            rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hΛ_le (div_nonneg hn1_pos.le hn_pos.le)
          have hcan : 4 * (35 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 12 * t / (s_max : ℝ)) / (n1 : ℝ) * ((n1 : ℝ) / (n_i : ℝ))
              = 4 * (35 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 12 * t / (s_max : ℝ)) / (n_i : ℝ) := by
            field_simp [hn1_pos.ne', hn_pos.ne']
          rw [hcan] at hm
          have hs_x : (s_max : ℝ) / (n_i : ℝ) ≤ 4 * x := by
            rw [hx_eq, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [ha_lo]) hn_pos.le
          have hinv_x : (1 / (s_max : ℝ)) / (n_i : ℝ) ≤ 4 * x / (s_max : ℝ) ^ 2 := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : (s_max : ℝ) ≤ 4 * (a_i : ℝ) := by linarith only [ha_lo]
            have hrew : x * (n_i : ℝ) = (a_i : ℝ) := by rw [hx_eq]; field_simp [hn_pos.ne']
            nlinarith only [this, hrew, hs_pos]
          have hcomb : 4 * (35 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) + 12 * t / (s_max : ℝ)) / (n_i : ℝ)
              = 140 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * ((s_max : ℝ) / (n_i : ℝ)) + 48 * t * ((1 / (s_max : ℝ)) / (n_i : ℝ)) := by ring
          rw [hcomb] at hm
          have hA := mul_le_mul_of_nonneg_left hs_x (show 0 ≤ 140 * t ^ 2 * (1 + 13 * (ρ : ℝ)) by positivity)
          have hB := mul_le_mul_of_nonneg_left hinv_x (show 0 ≤ 48 * t by positivity)
          linarith only [hm, hA, hB,
            show 140 * t ^ 2 * (1 + 13 * (ρ : ℝ)) * (4 * x) + 48 * t * (4 * x / (s_max : ℝ) ^ 2)
                = (560 * t * (1 + 13 * (ρ : ℝ)) + 192 / (s_max : ℝ) ^ 2) * (t * x) by ring]
        -- Now bound `|θ' * x - gammaBase (i + 1) * (1 - x)|`:
        have hp2 : |θ' * x - gammaBase a_ord t (i + 1) * (1 - x)|
            ≤ 10 * θ' * x * ((δ_row + 1) / (s_max : ℝ) + min 1 (h_def / (n1 : ℝ))) := by
          have hgb_le := gammaBase_le_sorted_self a_ord ht0 hs_max hbot_lo hbot_sort (by omega) hi_hi
          dsimp only at hgb_le
          have hlo : -(θ' * x * (8 / (s_max : ℝ))) ≤ θ' * x - gammaBase a_ord t (i + 1) * (1 - x) := by
            have ha_sort : (a_ord ⟨i + 1, hi_hi⟩ : ℝ) ≤ (a_i : ℝ) := by
              exact_mod_cast hbot_sort ⟨i, hik⟩ ⟨i + 1, hi_hi⟩ hi_lo (Nat.le_succ i)
            have hm : gammaBase a_ord t (i + 1) * (1 - x)
                ≤ θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ)) := by
              rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hgb_le (div_nonneg hn1_pos.le hn_pos.le)
            have h1 : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
                ≤ θ' * x * (1 + 8 / (s_max : ℝ)) := by
              rw [hx_eq]
              have hrew : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
                  = (θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ)) / (((n1 : ℝ) - 1) * (n_i : ℝ)) := by
                field_simp [hn1m1_pos.ne', hn_pos.ne']
              have hrew2 : θ' * ((a_i : ℝ) / (n_i : ℝ)) * (1 + 8 / (s_max : ℝ))
                  = (θ' * (a_i : ℝ) * ((s_max : ℝ) + 8)) / ((n_i : ℝ) * (s_max : ℝ)) := by
                field_simp [hn_pos.ne', hs_pos.ne']
              rw [hrew, hrew2, div_le_div_iff₀ (mul_pos hn1m1_pos hn_pos) (mul_pos hn_pos hs_pos)]
              have ha_n1 : ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) * (s_max : ℝ)
                  ≤ (a_i : ℝ) * ((s_max : ℝ) + 8) * ((n1 : ℝ) - 1) := by
                have hA : ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) * (s_max : ℝ)
                    ≤ ((a_i : ℝ) - 1) * (n1 : ℝ) * (s_max : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha_sort]) hn1_pos.le) hs_pos.le
                have hB : 2 * (a_i : ℝ) * (s_max : ℝ) ≤ 8 * (a_i : ℝ) * (n1 : ℝ) := by
                  nlinarith only [hn1_lo, ha_ge]
                nlinarith only [hA, hB, hs_ge, ha_ge, hn1_ge]
              have hmul := mul_le_mul_of_nonneg_left ha_n1 (show 0 ≤ θ' * (n_i : ℝ) by positivity)
              linarith only [hmul,
                show θ' * (n_i : ℝ) * (((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) * (s_max : ℝ))
                    = θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) * ((n_i : ℝ) * (s_max : ℝ)) by ring,
                show θ' * (n_i : ℝ) * ((a_i : ℝ) * ((s_max : ℝ) + 8) * ((n1 : ℝ) - 1))
                    = θ' * (a_i : ℝ) * ((s_max : ℝ) + 8) * (((n1 : ℝ) - 1) * (n_i : ℝ)) by ring]
            linarith only [hm, h1, show θ' * x * (1 + 8 / (s_max : ℝ)) = θ' * x + θ' * x * (8 / (s_max : ℝ)) by ring]
          have hhi : θ' * x - gammaBase a_ord t (i + 1) * (1 - x)
              ≤ 10 * θ' * x * ((δ_row + 1) / (s_max : ℝ) + min 1 (h_def / (n1 : ℝ))) := by
            have hgb_nn : 0 ≤ gammaBase a_ord t (i + 1) := by
              unfold gammaBase; split_ifs
              · exact div_nonneg (mul_nonneg hθ'_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
              · exact le_rfl
            by_cases hhd : 1 ≤ h_def / (n1 : ℝ)
            · rw [min_eq_left hhd]
              have hnn : 0 ≤ (δ_row + 1) / (s_max : ℝ) := by positivity
              have h1 : θ' * x - gammaBase a_ord t (i + 1) * (1 - x) ≤ θ' * x := by
                nlinarith only [hgb_nn, h1x_pos]
              have h2 : θ' * x ≤ 10 * θ' * x * ((δ_row + 1) / (s_max : ℝ) + 1) := by
                have hge1 : 1 ≤ 10 * ((δ_row + 1) / (s_max : ℝ) + 1) := by linarith only [hnn]
                have hm := mul_le_mul_of_nonneg_left hge1 (mul_pos hθ'_pos hx0).le
                linarith only [hm]
              linarith only [h1, h2]
            · push Not at hhd
              rw [min_eq_right hhd.le]
              have hn1_2 : 2 ≤ nSuf a_ord (i + 1) := by
                have : (2 : ℝ) ≤ (n1 : ℝ) := by linarith only [hn1_ge]
                exact_mod_cast this
              have hgb_eq : gammaBase a_ord t (i + 1) * (1 - x)
                  = θ' * (2 * (qSuf a_ord (i + 1) : ℝ)) / ((n_i : ℝ) * ((n1 : ℝ) - 1)) := by
                unfold gammaBase
                simp only [hn1_2, ↓reduceIte]
                change θ' * (qSuf a_ord (i + 1) : ℝ) / (n1.choose 2 : ℝ) * (1 - x) = _
                rw [h1x_eq, choose_two_cast]
                field_simp [hn_pos.ne', hn1_pos.ne', hn1m1_pos.ne']
              have hdiff_eq : θ' * x - gammaBase a_ord t (i + 1) * (1 - x)
                  = θ' * ((a_i : ℝ) * ((n1 : ℝ) - 1) - 2 * (qSuf a_ord (i + 1) : ℝ))
                      / ((n_i : ℝ) * ((n1 : ℝ) - 1)) := by
                rw [hgb_eq, hx_eq]; field_simp [hn_pos.ne', hn1m1_pos.ne']
              have hsum_diff : (a_i : ℝ) * ((n1 : ℝ) - 1) - 2 * (qSuf a_ord (i + 1) : ℝ)
                  ≤ (δ_row + 1) * (n1 : ℝ) + (s_max : ℝ) * h_def := by
                have h2Q : 2 * (qSuf a_ord (i + 1) : ℝ)
                    = ∑ u ∈ Finset.univ.filter (fun u : Fin k => i + 1 ≤ u.1),
                        (a_ord u : ℝ) * ((a_ord u : ℝ) - 1) := by
                  unfold qSuf; push_cast; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u _ => by rw [choose_two_cast]; ring
                have hn1_sum : (n1 : ℝ) = ∑ u ∈ Finset.univ.filter (fun u : Fin k => i + 1 ≤ u.1), (a_ord u : ℝ) := by
                  dsimp only [n1]; unfold nSuf; push_cast; rfl
                have hsub_id : (a_i : ℝ) * (n1 : ℝ) - 2 * (qSuf a_ord (i + 1) : ℝ)
                    = ∑ u ∈ Finset.univ.filter (fun u : Fin k => i + 1 ≤ u.1),
                        (a_ord u : ℝ) * ((a_i : ℝ) - (a_ord u : ℝ) + 1) := by
                  rw [hn1_sum, h2Q, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun u _ => by ring
                have hpt_u : ∀ u ∈ Finset.univ.filter (fun u : Fin k => i + 1 ≤ u.1),
                    (a_ord u : ℝ) * ((a_i : ℝ) - (a_ord u : ℝ) + 1)
                      ≤ (δ_row + 1) * (a_ord u : ℝ) + (s_max : ℝ) * max (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord u : ℝ)) := fun u _ => by
                  have hau_le : (a_ord u : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi u
                  have h1 : (a_i : ℝ) - (a_ord u : ℝ) + 1
                      ≤ (δ_row + 1) + max (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord u : ℝ)) := by
                    have := le_max_right (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord u : ℝ))
                    linarith only [ha_hiR, this]
                  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (a_ord u))
                  have h3 := mul_le_mul_of_nonneg_right hau_le (le_max_left (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord u : ℝ)))
                  linarith only [h2, h3]
                have hsum_le : (a_i : ℝ) * (n1 : ℝ) - 2 * (qSuf a_ord (i + 1) : ℝ)
                    ≤ (δ_row + 1) * (n1 : ℝ) + (s_max : ℝ) * h_def := by
                  rw [hsub_id]
                  calc _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k => i + 1 ≤ u.1),
                            ((δ_row + 1) * (a_ord u : ℝ) + (s_max : ℝ) * max (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord u : ℝ))) :=
                          Finset.sum_le_sum hpt_u
                    _ = (δ_row + 1) * (n1 : ℝ)
                          + (s_max : ℝ) * ∑ u ∈ Finset.univ.filter (fun u : Fin k => i + 1 ≤ u.1),
                              max (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord u : ℝ)) := by
                          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn1_sum]
                    _ ≤ (δ_row + 1) * (n1 : ℝ) + (s_max : ℝ) * h_def := by
                          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
                            (f := fun u : Fin k => max (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord u : ℝ)))
                            (Finset.filter_subset (fun u : Fin k => i + 1 ≤ u.1) Finset.univ)
                            fun u _ _ => le_max_left (0 : ℝ) _
                          have := mul_le_mul_of_nonneg_left (le_trans hsub hdef_sum) hs_pos.le
                          linarith only [this]
                linarith only [hsum_le, ha_ge]
              rw [hdiff_eq]
              have hdiv1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_diff hθ'_pos.le) (show 0 ≤ (n_i : ℝ) * ((n1 : ℝ) - 1) by positivity)
              have h1 : θ' * ((δ_row + 1) * (n1 : ℝ)) / ((n_i : ℝ) * ((n1 : ℝ) - 1))
                  ≤ 8 * θ' * x * ((δ_row + 1) / (s_max : ℝ)) := by
                rw [hx_eq]
                have hrew : 8 * θ' * ((a_i : ℝ) / (n_i : ℝ)) * ((δ_row + 1) / (s_max : ℝ))
                    = 8 * θ' * (a_i : ℝ) * (δ_row + 1) / ((n_i : ℝ) * (s_max : ℝ)) := by ring
                rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
                have ha : (n1 : ℝ) * (s_max : ℝ) ≤ 8 * (a_i : ℝ) * ((n1 : ℝ) - 1) := by nlinarith only [ha_lo, hn1_ge, hs_ge]
                have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ θ' * (δ_row + 1) * (n_i : ℝ) by positivity)
                linarith only [hm,
                  show θ' * (δ_row + 1) * (n_i : ℝ) * ((n1 : ℝ) * (s_max : ℝ))
                      = θ' * ((δ_row + 1) * (n1 : ℝ)) * ((n_i : ℝ) * (s_max : ℝ)) by ring,
                  show θ' * (δ_row + 1) * (n_i : ℝ) * (8 * (a_i : ℝ) * ((n1 : ℝ) - 1))
                      = 8 * θ' * (a_i : ℝ) * (δ_row + 1) * ((n_i : ℝ) * ((n1 : ℝ) - 1)) by ring]
              have h2 : θ' * ((s_max : ℝ) * h_def) / ((n_i : ℝ) * ((n1 : ℝ) - 1))
                  ≤ 8 * θ' * x * (h_def / (n1 : ℝ)) := by
                rw [hx_eq]
                have hrew : 8 * θ' * ((a_i : ℝ) / (n_i : ℝ)) * (h_def / (n1 : ℝ))
                    = 8 * θ' * (a_i : ℝ) * h_def / ((n_i : ℝ) * (n1 : ℝ)) := by ring
                rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
                have ha : (s_max : ℝ) * (n1 : ℝ) ≤ 8 * (a_i : ℝ) * ((n1 : ℝ) - 1) := by nlinarith only [ha_lo, hn1_ge, hs_ge]
                have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ θ' * h_def * (n_i : ℝ) by positivity)
                linarith only [hm,
                  show θ' * h_def * (n_i : ℝ) * ((s_max : ℝ) * (n1 : ℝ))
                      = θ' * ((s_max : ℝ) * h_def) * ((n_i : ℝ) * (n1 : ℝ)) by ring,
                  show θ' * h_def * (n_i : ℝ) * (8 * (a_i : ℝ) * ((n1 : ℝ) - 1))
                      = 8 * θ' * (a_i : ℝ) * h_def * ((n_i : ℝ) * ((n1 : ℝ) - 1)) by ring]
              have hnn1 : 0 ≤ θ' * x * ((δ_row + 1) / (s_max : ℝ)) := by positivity
              have hnn2 : 0 ≤ θ' * x * (h_def / (n1 : ℝ)) := by positivity
              linarith only [hdiv1, h1, h2, hnn1, hnn2,
                show θ' * ((δ_row + 1) * (n1 : ℝ) + (s_max : ℝ) * h_def) / ((n_i : ℝ) * ((n1 : ℝ) - 1))
                    = θ' * ((δ_row + 1) * (n1 : ℝ)) / ((n_i : ℝ) * ((n1 : ℝ) - 1))
                      + θ' * ((s_max : ℝ) * h_def) / ((n_i : ℝ) * ((n1 : ℝ) - 1)) by ring]
          rw [abs_le]
          refine ⟨?_, hhi⟩
          have h8 : 8 / (s_max : ℝ) ≤ 10 * ((δ_row + 1) / (s_max : ℝ) + min 1 (h_def / (n1 : ℝ))) := by
            have hmin0 : 0 ≤ min (1 : ℝ) (h_def / (n1 : ℝ)) := le_min zero_le_one (by positivity)
            have hδ : 8 / (s_max : ℝ) ≤ 10 * ((δ_row + 1) / (s_max : ℝ)) := by
              rw [show 10 * ((δ_row + 1) / (s_max : ℝ)) = (10 * δ_row + 10) / (s_max : ℝ) by ring]
              exact div_le_div_of_nonneg_right (by linarith only [hδ_row0]) hs_pos.le
            linarith only [hδ, hmin0]
          have hm := mul_le_mul_of_nonneg_left h8 (show 0 ≤ θ' * x by positivity)
          linarith only [hlo, hm]
        rw [hsp]
        have htri1 := abs_sub ((t - θ') * x + (θ' * x - gammaBase a_ord t (i + 1) * (1 - x)))
          (lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x))
        have htri2 := abs_add_le ((t - θ') * x) (θ' * x - gammaBase a_ord t (i + 1) * (1 - x))
        have hp2' : |θ' * x - gammaBase a_ord t (i + 1) * (1 - x)|
            ≤ 11 * t * x * ((δ_row + 1) / (s_max : ℝ) + min 1 (h_def / (n1 : ℝ))) := by
          have hnn : 0 ≤ (δ_row + 1) / (s_max : ℝ) + min (1 : ℝ) (h_def / (n1 : ℝ)) :=
            add_nonneg (by positivity) (le_min zero_le_one (by positivity))
          have h10 : 10 * θ' * x ≤ 11 * t * x := by nlinarith only [hθ'_le, hx0]
          have hm := mul_le_mul_of_nonneg_right h10 hnn
          exact le_trans hp2 hm
        have hnn_m : 0 ≤ min (1 : ℝ) (h_def / (n1 : ℝ)) := le_min zero_le_one (by positivity)
        have hnn_d : 0 ≤ (δ_row + 1) / (s_max : ℝ) := by positivity
        dsimp only [η_bulk]
        have h1 : t ^ 2 * x + 11 * t * x * ((δ_row + 1) / (s_max : ℝ) + min 1 (h_def / (n1 : ℝ)))
            + (560 * t * (1 + 13 * (ρ : ℝ)) + 192 / (s_max : ℝ) ^ 2) * (t * x)
            ≤ 12 * t * x * (((δ_row + 1) / (s_max : ℝ) + 600 * t * (1 + 13 * (ρ : ℝ)) + 200 / (s_max : ℝ) ^ 2)
              + min 1 (h_def / (n1 : ℝ))) := by
          have hcore : t + 11 * ((δ_row + 1) / (s_max : ℝ) + min 1 (h_def / (n1 : ℝ)))
              + (560 * t * (1 + 13 * (ρ : ℝ)) + 192 / (s_max : ℝ) ^ 2)
              ≤ 12 * (((δ_row + 1) / (s_max : ℝ) + 600 * t * (1 + 13 * (ρ : ℝ)) + 200 / (s_max : ℝ) ^ 2)
                + min 1 (h_def / (n1 : ℝ))) := by
            have hinv0 : 0 ≤ 1 / (s_max : ℝ) ^ 2 := by positivity
            have htρ : 0 ≤ t * (1 + 13 * (ρ : ℝ)) := by positivity
            have ht_le : t ≤ t * (1 + 13 * (ρ : ℝ)) := by nlinarith only [ht0, hρ_ge]
            linarith only [hnn_d, hnn_m, ht_le, hinv0, htρ,
              show 192 / (s_max : ℝ) ^ 2 = 192 * (1 / (s_max : ℝ) ^ 2) by ring,
              show 200 / (s_max : ℝ) ^ 2 = 200 * (1 / (s_max : ℝ) ^ 2) by ring]
          have hm := mul_le_mul_of_nonneg_left hcore (mul_pos ht0 hx0).le
          linarith only [hm]
        linarith only [htri1, htri2, hp1, hp2', hp3, h1]
      -- Also get the crude `|δ_lin| ≤ t * x` (for Term 3):
      have hδ_crude : |δ_lin| ≤ t * x := by
        have hgb := gammaBase_le_sorted_self a_ord ht0 hs_max hbot_lo hbot_sort (by omega) hi_hi
        dsimp only at hgb
        have ha_sort : (a_ord ⟨i + 1, hi_hi⟩ : ℝ) ≤ (a_i : ℝ) := by
          exact_mod_cast hbot_sort ⟨i, hik⟩ ⟨i + 1, hi_hi⟩ hi_lo (Nat.le_succ i)
        have h1 : gammaBase a_ord t (i + 1) * (1 - x) ≤ (11 / 10 : ℝ) * θ' * x := by
          have hm : gammaBase a_ord t (i + 1) * (1 - x)
              ≤ θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ)) := by
            rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hgb (div_nonneg hn1_pos.le hn_pos.le)
          have h2 : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
              ≤ (11 / 10 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) := by
            have hrew : θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) / ((n1 : ℝ) - 1) * ((n1 : ℝ) / (n_i : ℝ))
                = (θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ)) / (((n1 : ℝ) - 1) * (n_i : ℝ)) := by
              field_simp [hn1m1_pos.ne', hn_pos.ne']
            rw [hrew, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hn1m1_pos hn_pos) hn_pos]
            have hA : ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) ≤ (11 / 10 : ℝ) * (a_i : ℝ) * ((n1 : ℝ) - 1) := by
              nlinarith only [ha_sort, hn1_ge, ha_ge]
            have hmA := mul_le_mul_of_nonneg_left hA (mul_pos hθ'_pos hn_pos).le
            linarith only [hmA,
              show θ' * (n_i : ℝ) * (((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ))
                  = θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) - 1) * (n1 : ℝ) * (n_i : ℝ) by ring,
              show θ' * (n_i : ℝ) * ((11 / 10 : ℝ) * (a_i : ℝ) * ((n1 : ℝ) - 1))
                  = 11 / 10 * θ' * (a_i : ℝ) * (((n1 : ℝ) - 1) * (n_i : ℝ)) by ring]
          rw [← hx_eq] at h2; exact le_trans hm h2
        have h2 : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x) ≤ (1 / 8 : ℝ) * θ' * x := by
          have hm : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - x)
              ≤ (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n1 : ℝ)) * ((n1 : ℝ) / (n_i : ℝ)) := by
            rw [h1x_eq]; exact mul_le_mul_of_nonneg_right hst1.2.2.1 (div_nonneg hn1_pos.le hn_pos.le)
          have hrew : (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n1 : ℝ)) * ((n1 : ℝ) / (n_i : ℝ))
              = (1 / 8 : ℝ) * θ' * ((a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n_i : ℝ)) := by field_simp [hn1_pos.ne', hn_pos.ne']
          have ha : (a_ord ⟨i + 1, hi_hi⟩ : ℝ) / (n_i : ℝ) ≤ x := by rw [hx_eq]; exact div_le_div_of_nonneg_right ha_sort hn_pos.le
          rw [hrew] at hm
          have h3 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1 / 8 : ℝ) * θ' by positivity)
          linarith only [hm, h3]
        have hγ'_nn : 0 ≤ γ' := by
          dsimp only [γ']; unfold gammaAt gammaBase
          have hgb0 : 0 ≤ if 2 ≤ nSuf a_ord (i + 1) then (Real.exp t - 1) * (qSuf a_ord (i + 1) : ℝ) / ((nSuf a_ord (i + 1)).choose 2 : ℝ) else 0 := by
            split_ifs
            · exact div_nonneg (mul_nonneg hθ'_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            · exact le_rfl
          linarith only [hgb0, hst1.1]
        have hrel : γ' * (1 - x) ≤ 2 * t * x := by
          dsimp only [γ']; unfold gammaAt; nlinarith only [h1, h2, hθ'_le, hx0, ht0]
        dsimp only [δ_lin]; rw [abs_le]; constructor <;> nlinarith only [hrel, hγ'_nn, h1x_pos]
      -- Now bound each of the 5 terms of `deltaLambdaAt ... i * C(n_i, 2)`!
      rw [choose_two_cast]
      have hch_le : (n_i : ℝ) * ((n_i : ℝ) - 1) / 2 ≤ (n_i : ℝ) ^ 2 / 2 := by nlinarith only [hn_pos]
      have hx2_ch : x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) ≤ (a_i : ℝ) ^ 2 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hch_le (sq_nonneg x)
        have h2 : x ^ 2 * ((n_i : ℝ) ^ 2 / 2) = (a_i : ℝ) ^ 2 / 2 := by rw [hx_eq]; field_simp [hn_pos.ne']
        linarith only [h1, h2]
      have hT1 : (t ^ 2 + 3 * t / (n_i : ℝ)) * (x * (1 - x) / ((n_i : ℝ) - 1)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ t ^ 2 * (a_i : ℝ) + 12 * t * (1 / ((k - i : ℕ) : ℝ)) := by
        have hrew : (t ^ 2 + 3 * t / (n_i : ℝ)) * (x * (1 - x) / ((n_i : ℝ) - 1)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            = (t ^ 2 * (a_i : ℝ) + 3 * t * x) * ((1 - x) / 2) := by
          rw [hx_eq]; field_simp [hn_pos.ne', hnm1_pos.ne']
        rw [hrew]
        have h1 : (1 - x) / 2 ≤ 1 := by linarith only [hx0]
        have h2 : 3 * t * x ≤ 12 * t * (1 / ((k - i : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hxj (show 0 ≤ 3 * t by positivity)
          linarith only [this, show 3 * t * (4 / ((k - i : ℕ) : ℝ)) = 12 * t * (1 / ((k - i : ℕ) : ℝ)) by ring]
        have h3 : (t ^ 2 * (a_i : ℝ) + 3 * t * x) * ((1 - x) / 2) ≤ t ^ 2 * (a_i : ℝ) + 3 * t * x :=
          mul_le_of_le_one_right (by positivity) h1
        linarith only [h3, h2]
      have hT2 : 400000 * t ^ 2 * (1 + μ) * (x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ 200000 * t ^ 2 * (a_i : ℝ) + 200000 * t ^ 2 * (s_max : ℝ) * μ := by
        have hrew : (x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            = (a_i : ℝ) * ((1 - x) * (((n_i : ℝ) - 1) / (2 * (n_i : ℝ)))) := by
          rw [hx_eq]; field_simp [hn_pos.ne']
        have hf : (1 - x) * (((n_i : ℝ) - 1) / (2 * (n_i : ℝ))) ≤ 1 / 2 := by
          have h1 : ((n_i : ℝ) - 1) / (2 * (n_i : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn_pos]
          nlinarith only [h1, hx0, h1x_pos]
        have h1 := mul_le_mul_of_nonneg_left hf (show 0 ≤ 400000 * t ^ 2 * (1 + μ) * (a_i : ℝ) by positivity)
        have h2 : 200000 * t ^ 2 * (a_i : ℝ) * μ ≤ 200000 * t ^ 2 * (s_max : ℝ) * μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_hiR (by positivity : 0 ≤ 200000 * t ^ 2)) hμ0
        have hrew2 : 400000 * t ^ 2 * (1 + μ) * (x * (1 - x) / (n_i : ℝ)) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            = 400000 * t ^ 2 * (1 + μ) * (a_i : ℝ) * ((1 - x) * (((n_i : ℝ) - 1) / (2 * (n_i : ℝ)))) := by
          rw [mul_assoc (400000 * t ^ 2 * (1 + μ)), hrew]; ring
        rw [hrew2]
        linarith only [h1, h2,
          show 400000 * t ^ 2 * (1 + μ) * (a_i : ℝ) * (1 / 2) = 200000 * t ^ 2 * (a_i : ℝ) + 200000 * t ^ 2 * (a_i : ℝ) * μ by ring]
      have hT3 : max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ 4 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 / ((k - i : ℕ) : ℝ)) := by
        have hm : max 0 (-t * δ_lin + δ_lin ^ 2 / 2) ≤ 2 * t ^ 2 * x := by
          refine max_le (by positivity) ?_
          have h1 : -t * δ_lin ≤ t ^ 2 * x := by nlinarith only [(abs_le.mp hδ_crude).1, ht0]
          have h2 : δ_lin ^ 2 ≤ t ^ 2 * x ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hδ_crude 2; rw [sq_abs] at this; linarith only [this, show (t * x) ^ 2 = t ^ 2 * x ^ 2 by ring]
          nlinarith only [h1, h2, hx0, hx1, sq_nonneg t]
        have h1 := mul_le_mul hm hx2_ch (by positivity) (by positivity)
        have ha2 : (a_i : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha_hiR 2
        have h2 : 2 * t ^ 2 * x * ((a_i : ℝ) ^ 2 / 2) ≤ t ^ 2 * (s_max : ℝ) ^ 2 * (4 / ((k - i : ℕ) : ℝ)) := by
          have ha := mul_le_mul hxj ha2 (sq_nonneg _) (by positivity)
          have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
          linarith only [hb, show 2 * t ^ 2 * x * ((a_i : ℝ) ^ 2 / 2) = t ^ 2 * (x * (a_i : ℝ) ^ 2) by ring,
            show t ^ 2 * (4 / ((k - i : ℕ) : ℝ) * (s_max : ℝ) ^ 2) = t ^ 2 * (s_max : ℝ) ^ 2 * (4 / ((k - i : ℕ) : ℝ)) by ring]
        linarith only [h1, h2, show t ^ 2 * (s_max : ℝ) ^ 2 * (4 / ((k - i : ℕ) : ℝ))
            = 4 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 / ((k - i : ℕ) : ℝ)) by ring]
      have hT4 : 2 * δ_lin ^ 2 * x * (1 - x) * (bEff a_ord s_max ρ i : ℝ) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 / ((k - i : ℕ) : ℝ))
            + 23040 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def * (1 / ((k - i : ℕ) : ℝ) ^ 2) := by
        have hδ2 : δ_lin ^ 2 ≤ 288 * t ^ 2 * x ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hδ_sharp 2; rw [sq_abs] at hsq
          have h2ab : (η_bulk + min 1 (h_def / (n1 : ℝ))) ^ 2 ≤ 2 * η_bulk ^ 2 + 2 * (min 1 (h_def / (n1 : ℝ))) ^ 2 := by
            nlinarith only [sq_nonneg (η_bulk - min 1 (h_def / (n1 : ℝ)))]
          have hm := mul_le_mul_of_nonneg_left h2ab (show 0 ≤ (12 * t * x) ^ 2 by positivity)
          linarith only [hsq, hm,
            show (12 * t * x * (η_bulk + min 1 (h_def / (n1 : ℝ)))) ^ 2 = (12 * t * x) ^ 2 * (η_bulk + min 1 (h_def / (n1 : ℝ))) ^ 2 by ring,
            show (12 * t * x) ^ 2 * (2 * η_bulk ^ 2 + 2 * (min 1 (h_def / (n1 : ℝ))) ^ 2)
                = 288 * t ^ 2 * x ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) by ring]
        have hmin2 : (min (1 : ℝ) (h_def / (n1 : ℝ))) ^ 2 ≤ 20 * h_def / (((k - i : ℕ) : ℝ) * (s_max : ℝ)) := by
          have hm0 : 0 ≤ min (1 : ℝ) (h_def / (n1 : ℝ)) := le_min zero_le_one (by positivity)
          have h1 : (min (1 : ℝ) (h_def / (n1 : ℝ))) ^ 2 ≤ h_def / (n1 : ℝ) := by
            have := mul_le_mul (min_le_left (1 : ℝ) (h_def / (n1 : ℝ))) (min_le_right (1 : ℝ) (h_def / (n1 : ℝ))) hm0 zero_le_one
            linarith only [this, show (min (1 : ℝ) (h_def / (n1 : ℝ))) * (min (1 : ℝ) (h_def / (n1 : ℝ))) = (min (1 : ℝ) (h_def / (n1 : ℝ))) ^ 2 by ring]
          have h2 : (n_i : ℝ) ≤ 5 * (n1 : ℝ) := by
            have : 1 / 5 ≤ (n1 : ℝ) / (n_i : ℝ) := by rw [← h1x_eq]; linarith only [hx45]
            rw [le_div_iff₀ hn_pos] at this; linarith only [this]
          have h3 : h_def / (n1 : ℝ) ≤ 20 * h_def / (((k - i : ℕ) : ℝ) * (s_max : ℝ)) := by
            rw [div_le_div_iff₀ hn1_pos (by positivity)]
            nlinarith only [h2, hni_j, hh_def0]
          exact le_trans h1 h3
        have hBeff_s : (bEff a_ord s_max ρ i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast min_le_right _ _
        have hstep1 : 2 * δ_lin ^ 2 * x * (1 - x) * (bEff a_ord s_max ρ i : ℝ) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
            ≤ 288 * t ^ 2 * (s_max : ℝ) ^ 3 * x * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) := by
          have ha : (1 - x) * (bEff a_ord s_max ρ i : ℝ) ≤ (s_max : ℝ) := by
            nlinarith only [hBeff_s, hx0, h1x_pos, (Nat.cast_nonneg (bEff a_ord s_max ρ i) : (0 : ℝ) ≤ _)]
          have hb : 2 * δ_lin ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
              ≤ 288 * t ^ 2 * (s_max : ℝ) ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hδ2 (show 0 ≤ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) by positivity)
            have h2 := mul_le_mul_of_nonneg_left hx2_ch (show 0 ≤ 576 * t ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) by positivity)
            have ha2 : (a_i : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha_hiR 2
            have h3 := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 288 * t ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) by positivity)
            linarith only [h1, h2, h3,
              show 288 * t ^ 2 * x ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) * (2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2))
                  = 576 * t ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) * (x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)) by ring,
              show 576 * t ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) * ((a_i : ℝ) ^ 2 / 2)
                  = 288 * t ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) * (a_i : ℝ) ^ 2 by ring,
              show 288 * t ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) * (s_max : ℝ) ^ 2
                  = 288 * t ^ 2 * (s_max : ℝ) ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) by ring]
          have hc := mul_le_mul hb ha (by positivity) (by positivity)
          have hd := mul_le_mul_of_nonneg_right hc hx0.le
          linarith only [hd,
            show 2 * δ_lin ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) * ((1 - x) * (bEff a_ord s_max ρ i : ℝ)) * x
                = 2 * δ_lin ^ 2 * x * (1 - x) * (bEff a_ord s_max ρ i : ℝ) * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2) by ring,
            show 288 * t ^ 2 * (s_max : ℝ) ^ 2 * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) * (s_max : ℝ) * x
                = 288 * t ^ 2 * (s_max : ℝ) ^ 3 * x * (η_bulk ^ 2 + (min 1 (h_def / (n1 : ℝ))) ^ 2) by ring]
        have hstep2 : 288 * t ^ 2 * (s_max : ℝ) ^ 3 * x * η_bulk ^ 2
            ≤ 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 / ((k - i : ℕ) : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hxj (show 0 ≤ 288 * t ^ 2 * (s_max : ℝ) ^ 3 * η_bulk ^ 2 by positivity)
          have hnn : 0 ≤ η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 / ((k - i : ℕ) : ℝ)) := by positivity
          linarith only [hm, hnn,
            show 288 * t ^ 2 * (s_max : ℝ) ^ 3 * η_bulk ^ 2 * x = 288 * t ^ 2 * (s_max : ℝ) ^ 3 * x * η_bulk ^ 2 by ring,
            show 288 * t ^ 2 * (s_max : ℝ) ^ 3 * η_bulk ^ 2 * (4 / ((k - i : ℕ) : ℝ))
                = 1152 * (η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 / ((k - i : ℕ) : ℝ))) by ring]
        have hstep3 : 288 * t ^ 2 * (s_max : ℝ) ^ 3 * x * (min 1 (h_def / (n1 : ℝ))) ^ 2
            ≤ 23040 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def * (1 / ((k - i : ℕ) : ℝ) ^ 2) := by
          have hm := mul_le_mul hxj hmin2 (sq_nonneg _) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 288 * t ^ 2 * (s_max : ℝ) ^ 3 by positivity)
          have hrew : 288 * t ^ 2 * (s_max : ℝ) ^ 3 * (4 / ((k - i : ℕ) : ℝ) * (20 * h_def / (((k - i : ℕ) : ℝ) * (s_max : ℝ))))
              = 23040 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def * (1 / ((k - i : ℕ) : ℝ) ^ 2) := by
            field_simp [hs_pos.ne', hj_pos.ne']; ring
          linarith only [hm2, hrew,
            show 288 * t ^ 2 * (s_max : ℝ) ^ 3 * (x * (min 1 (h_def / (n1 : ℝ))) ^ 2)
                = 288 * t ^ 2 * (s_max : ℝ) ^ 3 * x * (min 1 (h_def / (n1 : ℝ))) ^ 2 by ring]
        linarith only [hstep1, hstep2, hstep3]
      have hT5 : 350000 * t ^ 3 * (1 + μ) * x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
          ≤ 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (a_i : ℝ) := by
        have h1 : 350000 * t ^ 3 * (1 + μ) ≤ 350000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) := by nlinarith only [hμ_hi, pow_nonneg ht0.le 3]
        have h2 := mul_le_mul h1 hx2_ch (by positivity) (by positivity)
        have h3 : (a_i : ℝ) ^ 2 ≤ (s_max : ℝ) * (a_i : ℝ) := by nlinarith only [ha_hiR, ha_ge]
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) by positivity)
        linarith only [h2, h4,
          show 350000 * t ^ 3 * (1 + μ) * x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)
              = 350000 * t ^ 3 * (1 + μ) * (x ^ 2 * ((n_i : ℝ) * ((n_i : ℝ) - 1) / 2)) by ring,
          show 350000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * ((a_i : ℝ) ^ 2 / 2) = 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (a_i : ℝ) ^ 2 by ring,
          show 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * ((s_max : ℝ) * (a_i : ℝ))
              = 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (a_i : ℝ) by ring]
      unfold deltaLambdaAt; dsimp only [x, μ, n_i, δ_lin] at hT1 hT2 hT3 hT4 hT5 ⊢
      linarith only [hT1, hT2, hT3, hT4, hT5]
    -- Sum `hpt_Λ` over `Ico k_top (k - 1)`!
    have hsum_ai : ∑ i ∈ Finset.Ico k_top (k - 1), (if h : i < k then (a_ord ⟨i, h⟩ : ℝ) else 0) ≤ (n' : ℝ) := by
      have h1 : ∑ i ∈ Finset.Ico k_top (k - 1), (if h : i < k then (a_ord ⟨i, h⟩ : ℝ) else 0)
          = ∑ r ∈ (Finset.univ : Finset (Fin k)).filter (fun r => k_top ≤ r.1 ∧ r.1 < k - 1), (a_ord r : ℝ) := by
        refine Finset.sum_bij (fun i hi => ⟨i, by have := (Finset.mem_Ico.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_Ico.mp hi
        · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
        · intro r hr; have := (Finset.mem_filter.mp hr).2
          exact ⟨r.1, Finset.mem_Ico.mpr this, Fin.ext rfl⟩
        · intro i hi; simp [show i < k by have := (Finset.mem_Ico.mp hi).2; omega]
      rw [h1]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : Fin k => (a_ord r : ℝ))
        (Finset.filter_subset (fun r : Fin k => k_top ≤ r.1 ∧ r.1 < k - 1) Finset.univ) fun r _ _ => Nat.cast_nonneg (a_ord r)
      have hn'_eq : ∑ r : Fin k, (a_ord r : ℝ) = (n' : ℝ) := by dsimp only [n']; rw [nSuf_zero]; push_cast; rfl
      linarith only [hsub, hn'_eq]
    have hsum := Finset.sum_le_sum hpt_Λ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have ha1 := mul_le_mul_of_nonneg_left hsum_ai (show 0 ≤ 200001 * t ^ 2 by positivity)
    have ha2 := mul_le_mul_of_nonneg_left hsum_μ (show 0 ≤ 200000 * t ^ 2 * (s_max : ℝ) by positivity)
    have ha3 := mul_le_mul_of_nonneg_left hsum_inv_j (show 0 ≤ 12 * t by positivity)
    have ha4 := mul_le_mul_of_nonneg_left hsum_inv_j (show 0 ≤ 4 * t ^ 2 * (s_max : ℝ) ^ 2 by positivity)
    have ha5 := mul_le_mul_of_nonneg_left hsum_inv_j (show 0 ≤ 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 by positivity)
    have ha6 := mul_le_mul_of_nonneg_left hsum_inv_j2 (show 0 ≤ 23040 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def by positivity)
    have ha7 := mul_le_mul_of_nonneg_left hsum_ai (show 0 ≤ 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) by positivity)
    linarith only [hsum, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
      show 200000 * t ^ 2 * (s_max : ℝ) * (4 * (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
          + 4 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          = 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ)) by ring,
      show 23040 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def * 2 = 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def by ring]

/-- **MASTER THEOREM 3.6 (Engine 1 Row-Aware Backward Doob DP Light-Table Bound):**
Unifies BOTH **Case I bulk** (`k_top = 0`, `h_def = 0`) and **Case II heterogeneous residual**
(`0 < h_def ≤ n / 2`) on `Equiv.Perm (Fin n')`, proving that the uniform permutation average of
`1_{Region I(r₀)} * exp(t * C(σ₀, τ₀ ∘ π))` is bounded by
`exp((exp t - 1) * F(σ₀) * F(τ₀) / C(n', 2) + err_DP)`! -/
public theorem engine1_doob_dp_bound {n' k s_max ρ r₀ : ℕ}
    (σ₀ τ₀ : Fin n' → Fin k)
    {t R_star M_A τ_tail δ_glob δ_row h_def : ℝ}
    (hr₀ : r₀ ≤ ρ + 1) (hs_max : 100000 ≤ s_max) (hρ : 1000 ≤ ρ)
    (ha_hi : ∀ i : Fin k, (colorClassFinset σ₀ i).card ≤ s_max)
    (hb_hi : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (hδ_row0 : 0 ≤ δ_row) (hh_def0 : 0 ≤ h_def)
    (hdef_sum : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - δ_row - ((colorClassFinset σ₀ i).card : ℝ)) ≤ h_def)
    (hbot_ne : ((Finset.univ : Finset (Fin k)).filter (fun i => s_max ≤ 4 * (colorClassFinset σ₀ i).card)).Nonempty)
    (hcap_top : s_max ^ 2 ≤ 12 * ρ * ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => s_max ≤ 4 * (colorClassFinset σ₀ i).card),
        (colorClassFinset σ₀ i).card)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000)
    (hsmall : (ρ : ℝ) ^ 2 * (Real.exp t - 1) ≤ 1 / (10 ^ 10 : ℝ))
    (htμ_max : t * (13 * (ρ : ℝ)) ≤ 1 / 10000)
    (htμ2_max : t * (13 * (ρ : ℝ)) ^ 2 ≤ 1 / 10000)
    (ht1μ_max : t * (1 + 13 * (ρ : ℝ)) ≤ 1 / 100000)
    (htμ_sr_max : t * (13 * (ρ : ℝ)) * (1 + Real.sqrt (13 * (ρ : ℝ))) ≤ 1 / 1000000)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10)
    (hMA_ge : (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 + (25 / 4 : ℝ) * (Real.exp t - 1) * (13 * (ρ : ℝ)) ^ 2 ≤ M_A)
    (hR0 : 0 ≤ R_star)
    (hcore_h_glob : (3 * t / 2) * (R_star ^ 2 + R_star + 13 * (ρ : ℝ)) ≤ 1 / 20)
    (hcore_δ_glob : 25 * (Real.exp t - 1) * (ρ : ℝ) * R_star ≤ 1 / 20)
    (hδ_sr_top : 50 * (Real.exp t - 1) * (ρ : ℝ) * (1 + Real.sqrt (ρ : ℝ)) ≤ 1 / 100)
    (hτ_nn : 0 ≤ τ_tail)
    (hτ_col_glob : ((s_max : ℝ) ^ 4 + 1) * τ_tail ≤ 1 / 100000)
    (hT3_glob : 30 * (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) * τ_tail ≤ (1 / 10 : ℝ) * t * ((s_max : ℝ) ^ 2 / (20 * (n' : ℝ))))
    (hT4_glob : 400 * (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) * τ_tail ≤ (1 / 100 : ℝ) * ((s_max : ℝ) / 20))
    (hT5_glob : 20000 * (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail ≤ 1 / 100)
    (htail_glob : ∀ (b_c : ℕ), b_c ≤ s_max → ∀ (x_c y_c : ℝ),
        0 < x_c → x_c ≤ 4 / 5 → x_c * (b_c : ℝ) ≤ 13 * (ρ : ℝ) →
        0 < y_c → y_c ≤ 9 / 10 → |y_c - x_c| * (b_c : ℝ) ≤ 1 / 2 →
        ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|),
          binomPMF b_c y_c m ≤ τ_tail)
    (hδ0 : 0 < δ_glob) (hδ_le : δ_glob ≤ 1 / (80 * Real.sqrt (12 * (ρ : ℝ))))
    (hδ_quartic_glob : 500 * (ρ : ℝ) * (s_max : ℝ) * δ_glob ^ 4 ≤ 1 / 2)
    (hcaseB_glob : 1000001 * (ρ : ℝ) / ((s_max : ℝ) / 20) ≤ 0.10 * (Real.exp t - 1) * (ρ : ℝ) ^ 2)
    (hcaseA_glob : Real.log (3 * Real.sqrt (s_max : ℝ)) ≤ 0.015 * (ρ : ℝ) * (Real.exp t - 1) * ((s_max : ℝ) / 4))
    (hρθa_glob : 1 ≤ 0.019 * (ρ : ℝ) * (Real.exp t - 1) * ((s_max : ℝ) / 4)) :
    let k_top : ℕ := ((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ₀ i).card < s_max)).card
    let η_bulk : ℝ := (δ_row + 1) / (s_max : ℝ) + 600 * t * (1 + 13 * (ρ : ℝ)) + 200 / (s_max : ℝ) ^ 2
    (∑ p : Equiv.Perm (Fin n'),
        if isRegionI r₀ σ₀ (τ₀ ∘ p) then Real.exp (t * (overlapBadEdges σ₀ (τ₀ ∘ p) : ℝ)) else 0)
      / (n'.factorial : ℝ)
      ≤ Real.exp (
          (Real.exp t - 1) * (((monoEdges σ₀).card : ℝ) * ((monoEdges τ₀).card : ℝ) / (n'.choose 2 : ℝ))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (
              200001 * t ^ 2 * (n' : ℝ)
              + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ)
              + 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
              + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
              + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
              + 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def)
          + (k_top : ℝ) * deltaCTopVal k s_max ρ t τ_tail
          + 610000 * t ^ 2 * (s_max : ℝ) * (ρ : ℝ)
          + 2 * 10 ^ 9 * t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 4 * 10 ^ 10 * t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ))
          + 5 * 10 ^ 11 * t * (ρ : ℝ)
          + 2 * 10 ^ 8 * (k : ℝ) * Real.sqrt (s_max : ℝ)
              * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
                + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
                + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)))) := by
  intro k_top η_bulk
  let a : Fin k → ℕ := fun i => (colorClassFinset σ₀ i).card
  let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
  obtain ⟨k_top', e, hk_top_eq, hk_top_le, htop_hi, hbot_lo, hbot_sort⟩ := exists_engine1_row_order (s_max := s_max) a
  have hk_top_id : k_top' = k_top := hk_top_eq
  subst hk_top_id
  let a_ord : Fin k → ℕ := fun r => a (e r)
  -- Verify `k_top < k`, `nSuf a_ord 0 = n'`, and `nSuf a_ord k_top = ∑_{S_bot} a i`!
  have hk_bot : k_top < k := by
    obtain ⟨i₀, hi₀⟩ := hbot_ne
    have h1 : s_max ≤ 4 * a i₀ := (Finset.mem_filter.mp hi₀).2
    have h2 : ¬ (e.symm i₀).1 < k_top := fun hlt => by
      have := htop_hi (e.symm i₀) hlt; simp only [Equiv.apply_symm_apply] at this; omega
    have := (e.symm i₀).2; omega
  have hnSuf0_eq : nSuf a_ord 0 = n' := by
    rw [nSuf_zero]
    calc ∑ r : Fin k, a (e r) = ∑ i : Fin k, a i := Equiv.sum_comp e a
      _ = n' := sum_card_colorClassFinset σ₀
  have hqSuf0_eq : qSuf a_ord 0 = (monoEdges σ₀).card := by
    rw [qSuf_zero, card_monoEdges σ₀]
    exact Equiv.sum_comp e (fun i => (colorClassFinset σ₀ i).card.choose 2)
  have hnSuf_ktop_eq : nSuf a_ord k_top
      = ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => s_max ≤ 4 * a i), a i := by
    unfold nSuf
    refine Finset.sum_bij (fun (r : Fin k) _ => e r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hbot_lo r hr
    · intro r₁ _ r₂ _ h; exact e.injective h
    · intro i hi
      refine ⟨e.symm i, ?_, Equiv.apply_symm_apply e i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt; push Not at hlt
      have := htop_hi (e.symm i) hlt; simp only [Equiv.apply_symm_apply] at this; omega
    · intro _ _; rfl
  have hdef_ord : ∑ r : Fin k, max (0 : ℝ) ((s_max : ℝ) - δ_row - (a_ord r : ℝ)) ≤ h_def := by
    have heq : ∑ r : Fin k, max (0 : ℝ) ((s_max : ℝ) - δ_row - (a (e r) : ℝ))
        = ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - δ_row - (a i : ℝ)) :=
      Equiv.sum_comp e (fun i => max (0 : ℝ) ((s_max : ℝ) - δ_row - (a i : ℝ)))
    rwa [heq]
  -- Step 1: reduce permutation average to `tableExp k t ρ (List.ofFn a_ord) b`!
  have hperm := avg_perm_overlap_le_tableExp (t := t) hr₀ σ₀ τ₀ e
  dsimp only at hperm
  -- Step 2: apply `engine1_tableExp_dp_le` at `r = k`!
  have hdp := engine1_tableExp_dp_le a_ord (k_top := k_top) (s_max := s_max) (ρ := ρ)
    (t := t) (R_star := R_star) (M_A := M_A) (τ_tail := τ_tail) (δ_glob := δ_glob)
    hk_bot hs_max hρ (fun r => ha_hi (e r)) htop_hi hbot_lo hbot_sort
    (by rw [hnSuf_ktop_eq]; exact hcap_top)
    ht0 ht1 hsmall htμ_max htμ2_max ht1μ_max htμ_sr_max hMA0 hMA_le hMA_ge hR0
    hcore_h_glob hcore_δ_glob hδ_sr_top hτ_nn hτ_col_glob
    (by rw [hnSuf0_eq]; exact hT3_glob) hT4_glob hT5_glob htail_glob
    hδ0 hδ_le hδ_quartic_glob hcaseB_glob hcaseA_glob hρθa_glob
    k le_rfl b (by rw [Nat.sub_self, hnSuf0_eq]; exact sum_card_colorClassFinset τ₀) hb_hi
  have hlist_eq : List.ofFn (fun u : Fin k => a_ord ⟨k - k + u.1, by omega⟩) = List.ofFn (fun r : Fin k => a (e r)) := by
    refine congrArg List.ofFn ?_; funext u; dsimp only [a_ord]; congr 1; exact Fin.ext (by simp)
  rw [hlist_eq, Nat.sub_self] at hdp
  refine le_trans (le_trans hperm hdp) (Real.exp_le_exp.mpr ?_)
  -- Step 3: simplify `gammaAt 0 * ∑ psi2Cap (bCap 0) (b j) + cAt 0` via `dpRec_telescope` + `engine1_step5_sums`!
  have hB0_ge_smax : s_max ≤ bCap a_ord s_max ρ 0 := by
    refine le_trans ?_ (bCap_mono a_ord s_max ρ (Nat.zero_le k_top))
    unfold bCap
    have hs_pos : (0 : ℝ) < (s_max : ℝ) := by exact_mod_cast (show 0 < s_max by omega)
    have h1 : (s_max : ℝ) ≤ 12 * (ρ : ℝ) * (nSuf a_ord k_top : ℝ) / (s_max : ℝ) := by
      rw [le_div_iff₀ hs_pos, hnSuf_ktop_eq]
      have hR : ((s_max * s_max : ℕ) : ℝ) ≤ ((12 * ρ * ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => s_max ≤ 4 * a i), a i : ℕ) : ℝ) := by
        exact_mod_cast (by simpa only [sq] using hcap_top)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hR
    exact Nat.cast_le.mp (le_trans h1 (Nat.le_ceil _))
  have hpsi_eq : ∑ j : Fin k, (psi2Cap (bCap a_ord s_max ρ 0) (b j) : ℝ) = ((monoEdges τ₀).card : ℝ) := by
    rw [card_monoEdges τ₀]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [b, psi2Cap]; simp only [le_trans (hb_hi j) hB0_ge_smax, ↓reduceIte]
  rw [hpsi_eq]
  have hn'_ge2 : 2 ≤ n' := by
    have h1 := nSuf_ge_mul_quarter a_ord hbot_lo le_rfl hk_bot.le
    have hkr : (1 : ℝ) ≤ ((k - k_top : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - k_top by omega)
    have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
    have hnk : (25000 : ℝ) ≤ (nSuf a_ord k_top : ℝ) := by nlinarith only [h1, hkr, hsR]
    have hle : nSuf a_ord k_top ≤ n' := by rw [← hnSuf0_eq]; exact nSuf_mono a_ord (Nat.zero_le k_top)
    have hnkN : 25000 ≤ nSuf a_ord k_top := by exact_mod_cast hnk
    omega
  have hgb0_eq : gammaBase a_ord t 0 * ((monoEdges τ₀).card : ℝ)
      = (Real.exp t - 1) * (((monoEdges σ₀).card : ℝ) * ((monoEdges τ₀).card : ℝ) / (n'.choose 2 : ℝ)) := by
    unfold gammaBase; rw [hnSuf0_eq, hqSuf0_eq]; simp only [hn'_ge2, ↓reduceIte]; ring
  have hFτ_le : ((monoEdges τ₀).card : ℝ) ≤ (n' : ℝ) * (s_max : ℝ) / 2 := by
    rw [card_monoEdges τ₀]; push_cast
    calc ∑ j : Fin k, ((colorClassFinset τ₀ j).card.choose 2 : ℝ)
        ≤ ∑ j : Fin k, ((colorClassFinset τ₀ j).card : ℝ) * (s_max : ℝ) / 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [choose_two_cast]
          have hbj : ((colorClassFinset τ₀ j).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_hi j
          nlinarith only [hbj, (Nat.cast_nonneg (colorClassFinset τ₀ j).card : (0 : ℝ) ≤ _)]
      _ = (n' : ℝ) * (s_max : ℝ) / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_mul,
              show ∑ j : Fin k, ((colorClassFinset τ₀ j).card : ℝ) = (n' : ℝ) by exact_mod_cast sum_card_colorClassFinset τ₀]
  have htel := dpRec_telescope a_ord (ρ := ρ) (t := t) (τ_tail := τ_tail) (δ_glob := δ_glob) hk_bot hs_max hbot_lo
  have hs5 := engine1_step5_sums a_ord (t := t) (τ_tail := τ_tail) (δ_glob := δ_glob)
    (δ_row := δ_row) (h_def := h_def) hk_bot hs_max hρ (fun r => ha_hi (e r)) hbot_lo hbot_sort
    hδ_row0 hh_def0 hdef_ord ht0 ht1 ht1μ_max hτ_nn hδ0
  dsimp only at hs5
  rw [hnSuf0_eq] at htel hs5
  have hΛ0_nn : 0 ≤ lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 := by
    have hch_pos : (0 : ℝ) < (n'.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn'_ge2)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico k_top (k - 1),
        deltaLambdaAt a_ord s_max ρ t (gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1)) i
          * ((nSuf a_ord i).choose 2 : ℝ) := by
      refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ (Nat.cast_nonneg _)
      have hik : i < k := by have := (Finset.mem_Ico.mp hi).2; omega
      have hni_ge2 : 2 ≤ nSuf a_ord i := by
        have h1 := nSuf_ge_mul_quarter a_ord hbot_lo (Finset.mem_Ico.mp hi).1 hik.le
        have hkr : (1 : ℝ) ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - i by omega)
        have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
        have hR : (25000 : ℝ) ≤ (nSuf a_ord i : ℝ) := by nlinarith only [h1, hkr, hsR]
        have hN : 25000 ≤ nSuf a_ord i := by exact_mod_cast hR
        omega
      have hx_nn : 0 ≤ xAt a_ord i := by
        rw [show xAt a_ord i = (a_ord ⟨i, hik⟩ : ℝ) / (nSuf a_ord i : ℝ) by simp only [xAt, hik, ↓reduceDIte]]; positivity
      have hx_le1 : xAt a_ord i ≤ 1 := by
        rw [show xAt a_ord i = (a_ord ⟨i, hik⟩ : ℝ) / (nSuf a_ord i : ℝ) by simp only [xAt, hik, ↓reduceDIte],
            div_le_one (by exact_mod_cast (show 0 < nSuf a_ord i by omega))]
        have := nSuf_step a_ord hik; exact_mod_cast (show a_ord ⟨i, hik⟩ ≤ nSuf a_ord i by omega)
      have h1x_nn : 0 ≤ 1 - xAt a_ord i := by linarith only [hx_le1]
      have hnm1 : (0 : ℝ) < (nSuf a_ord i : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (nSuf a_ord i : ℝ) := by exact_mod_cast hni_ge2
        linarith only [this]
      have hμ0 : 0 ≤ muAt a_ord s_max ρ i := mul_nonneg hx_nn (Nat.cast_nonneg _)
      unfold deltaLambdaAt
      have h1 : 0 ≤ (t ^ 2 + 3 * t / (nSuf a_ord i : ℝ)) * (xAt a_ord i * (1 - xAt a_ord i) / ((nSuf a_ord i : ℝ) - 1)) := by positivity
      have h2 : 0 ≤ 400000 * t ^ 2 * (1 + muAt a_ord s_max ρ i) * (xAt a_ord i * (1 - xAt a_ord i) / (nSuf a_ord i : ℝ)) := by positivity
      have h3 : 0 ≤ max 0 (-t * (t * xAt a_ord i - gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - xAt a_ord i))
          + (t * xAt a_ord i - gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - xAt a_ord i)) ^ 2 / 2) * (xAt a_ord i) ^ 2 :=
        mul_nonneg (le_max_left _ _) (sq_nonneg _)
      have h4 : 0 ≤ 2 * (t * xAt a_ord i - gammaAt a_ord k_top s_max ρ t τ_tail δ_glob (i + 1) * (1 - xAt a_ord i)) ^ 2
          * xAt a_ord i * (1 - xAt a_ord i) * (bEff a_ord s_max ρ i : ℝ) := by positivity
      have h5 : 0 ≤ 350000 * t ^ 3 * (1 + muAt a_ord s_max ρ i) * (xAt a_ord i) ^ 2 := by positivity
      linarith only [h1, h2, h3, h4, h5]
    rw [← htel.1] at hsum_nn
    exact nonneg_of_mul_nonneg_left hsum_nn hch_pos
  have hΛ0_mul : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * ((monoEdges τ₀).card : ℝ)
      ≤ ((s_max : ℝ) / ((n' : ℝ) - 1)) * (lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * (n'.choose 2 : ℝ)) := by
    have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
    have hn'm1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge2
      linarith only [this]
    have h1 := mul_le_mul_of_nonneg_left hFτ_le hΛ0_nn
    have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * (n'.choose 2 : ℝ))
        = lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * ((n' : ℝ) * (s_max : ℝ) / 2) := by
      rw [choose_two_cast]; field_simp [hn'm1_pos.ne']
    linarith only [h1, hrew]
  have hΛ0_bd : lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * ((monoEdges τ₀).card : ℝ)
      ≤ ((s_max : ℝ) / ((n' : ℝ) - 1))
        * (200001 * t ^ 2 * (n' : ℝ)
          + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ)
          + 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def) := by
    refine le_trans hΛ0_mul ?_
    rw [htel.1]
    exact mul_le_mul_of_nonneg_left hs5.2 (div_nonneg (Nat.cast_nonneg s_max) (by
      have : (2 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge2
      linarith only [this]))
  have hsplit : gammaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * ((monoEdges τ₀).card : ℝ)
      = gammaBase a_ord t 0 * ((monoEdges τ₀).card : ℝ)
        + lambdaAt a_ord k_top s_max ρ t τ_tail δ_glob 0 * ((monoEdges τ₀).card : ℝ) := by
    unfold gammaAt; ring
  rw [hsplit, hgb0_eq, htel.2]
  linarith only [hΛ0_bd, hs5.1]

end BackwardDP

end ChiGnpE2E


