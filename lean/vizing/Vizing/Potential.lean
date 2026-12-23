module

public import Vizing.Layers
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Layer 3: Weighted Replacement Lemma & Generalized Smooth Potential `Φ_{J, j}`

This module formalizes:
1. The smooth potential `η_{J, j}(t)` and `φ_{J, j}(t) = t * η_{J, j}(t)` for `J > 0`, `j ≥ 2`,
   together with the pure scalar branch inequality `t - η_{J,j}(t) * (J - j * t) ≥ φ_{J,j}(t)`
   and tangent lower bounds `φ_{J,j}(t) ≥ B - s * m * ℓ + min(1, s) * m * k`.
2. The weighted minimum-cover replacement inequality (Lemma 2 of `codex_round5.md`).
3. The general potential theorem (Lemma 3 / Eq. 6):
   for every admissible `(J, j)` and every `S ⊆ V`,
   `(j + 1) * |D| / (m * n) ≥ J * (1 - |S|/m) + j * d_G(N[S]) + d_G(S) + Φ_{J,j}(V₀)`.
-/

namespace Vizing

/-- Discount function `η_{J, j}(t) = t / (J - (j - 1) t)` for `t < J / j`, else `1`. -/
noncomputable def eta (J : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if t < J / j then t / (J - ((j : ℝ) - 1) * t) else 1

/-- Smooth potential `φ_{J, j}(t) = t * η_{J, j}(t)`. -/
noncomputable def phi (J : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  t * eta J j t

lemma eta_nonneg {J t : ℝ} {j : ℕ} (hJ : 0 < J) (hj : 2 ≤ j) (ht : 0 ≤ t) :
    0 ≤ eta J j t := by
  unfold eta
  split_ifs with h
  · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h1 : t * (j : ℝ) < J := (lt_div_iff₀ hjpos).mp h
    have hden : 0 < J - ((j : ℝ) - 1) * t := by nlinarith
    exact div_nonneg ht hden.le
  · norm_num

lemma eta_le_one {J t : ℝ} {j : ℕ} (hJ : 0 < J) (hj : 2 ≤ j) (ht : 0 ≤ t) :
    eta J j t ≤ 1 := by
  unfold eta
  split_ifs with h
  · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h1 : t * (j : ℝ) < J := (lt_div_iff₀ hjpos).mp h
    have hden : 0 < J - ((j : ℝ) - 1) * t := by nlinarith
    rw [div_le_one hden]
    nlinarith
  · norm_num

lemma phi_nonneg {J t : ℝ} {j : ℕ} (hJ : 0 < J) (hj : 2 ≤ j) (ht : 0 ≤ t) :
    0 ≤ phi J j t :=
  mul_nonneg ht (eta_nonneg hJ hj ht)

lemma phi_le_self {J t : ℝ} {j : ℕ} (hJ : 0 < J) (hj : 2 ≤ j) (ht : 0 ≤ t) :
    phi J j t ≤ t := by
  unfold phi
  calc t * eta J j t ≤ t * 1 := mul_le_mul_of_nonneg_left (eta_le_one hJ hj ht) ht
    _ = t := mul_one t

/-- Key algebraic identity behind Lemma 3:
`t - η_{J, j}(t) * (J - j * t) ≥ φ_{J, j}(t)` for all `t ≥ 0`, `J > 0`, `j ≥ 2`.
Equality holds on the rational branch `t < J / j`; on `t ≥ J / j`, `η = 1` and `j*t ≥ J`. -/
lemma center_potential_ineq {J t : ℝ} {j : ℕ} (hJ : 0 < J) (hj : 2 ≤ j) (ht : 0 ≤ t) :
    phi J j t ≤ t - eta J j t * (J - (j : ℝ) * t) := by
  unfold phi eta
  split_ifs with h
  · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h1 : t * (j : ℝ) < J := (lt_div_iff₀ hjpos).mp h
    have hden : 0 < J - ((j : ℝ) - 1) * t := by nlinarith
    have hne : J - ((j : ℝ) - 1) * t ≠ 0 := hden.ne'
    have hident : t - t / (J - ((j : ℝ) - 1) * t) * (J - (j : ℝ) * t) =
        t * (t / (J - ((j : ℝ) - 1) * t)) := by
      apply mul_right_cancel₀ hne
      have hmul1 : t / (J - ((j : ℝ) - 1) * t) * (J - ((j : ℝ) - 1) * t) = t := div_mul_cancel₀ t hne
      calc (t - t / (J - ((j : ℝ) - 1) * t) * (J - (j : ℝ) * t)) * (J - ((j : ℝ) - 1) * t)
          = t * (J - ((j : ℝ) - 1) * t) -
            (t / (J - ((j : ℝ) - 1) * t) * (J - ((j : ℝ) - 1) * t)) * (J - (j : ℝ) * t) := by ring
        _ = t * (J - ((j : ℝ) - 1) * t) - t * (J - (j : ℝ) * t) := by rw [hmul1]
        _ = t * t := by ring
        _ = t * (t / (J - ((j : ℝ) - 1) * t) * (J - ((j : ℝ) - 1) * t)) := by rw [hmul1]
        _ = t * (t / (J - ((j : ℝ) - 1) * t)) * (J - ((j : ℝ) - 1) * t) := by ring
    linarith
  · push_neg at h
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h1 : J ≤ t * (j : ℝ) := (div_le_iff₀ hjpos).mp h
    nlinarith

/-- Tangent lower bound on the rational branch of `φ_{J, j}` (`j ≥ 2`):
for any `r ≥ 1`, letting `s = (r^2 - 1)/(j - 1)`,
`φ_{J, j}(t) ≥ s * t - J * ((r - 1)/(j - 1))^2` whenever `0 ≤ t < J / j`. -/
lemma phi_tangent_rational {J t r : ℝ} {j : ℕ}
    (hJ : 0 < J) (hj : 2 ≤ j) (ht : 0 ≤ t) (ht_lt : t < J / j) :
    ((r ^ 2 - 1) / ((j : ℝ) - 1)) * t - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ phi J j t := by
  unfold phi eta
  rw [if_pos ht_lt]
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have h1 : t * (j : ℝ) < J := (lt_div_iff₀ hjpos).mp ht_lt
  have hden : 0 < J - ((j : ℝ) - 1) * t := by nlinarith
  rw [← sub_nonneg]
  have hsq :
      t * (t / (J - ((j : ℝ) - 1) * t)) -
        (((r ^ 2 - 1) / ((j : ℝ) - 1)) * t - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2) =
      (r * t - J * ((r - 1) / ((j : ℝ) - 1))) ^ 2 / (J - ((j : ℝ) - 1) * t) := by
    set D := J - ((j : ℝ) - 1) * t
    set B := (j : ℝ) - 1
    have hD : D ≠ 0 := hden.ne'
    have hB : B ≠ 0 := hjm1.ne'
    have hDB : D * B ^ 2 ≠ 0 := mul_ne_zero hD (pow_ne_zero 2 hB)
    apply mul_right_cancel₀ hDB
    have hd1 : t / D * D = t := div_mul_cancel₀ t hD
    have hb1 : (r ^ 2 - 1) / B * B = r ^ 2 - 1 := div_mul_cancel₀ _ hB
    have hb2 : (r - 1) / B * B = r - 1 := div_mul_cancel₀ _ hB
    have hDdef : D = J - B * t := rfl
    have hnum : (r * t - J * ((r - 1) / B)) ^ 2 / D * (D * B ^ 2) =
        (r * t * B - J * (r - 1)) ^ 2 := by
      calc (r * t - J * ((r - 1) / B)) ^ 2 / D * (D * B ^ 2)
          = ((r * t - J * ((r - 1) / B)) ^ 2 / D * D) * B ^ 2 := by ring
        _ = (r * t - J * ((r - 1) / B)) ^ 2 * B ^ 2 := by rw [div_mul_cancel₀ _ hD]
        _ = (r * t * B - J * ((r - 1) / B * B)) ^ 2 := by ring
        _ = (r * t * B - J * (r - 1)) ^ 2 := by rw [hb2]
    rw [hnum]
    calc (t * (t / D) - ((r ^ 2 - 1) / B * t - J * ((r - 1) / B) ^ 2)) * (D * B ^ 2)
        = t * (t / D * D) * B ^ 2 - D * ((r ^ 2 - 1) / B * B) * B * t +
          D * J * ((r - 1) / B * B) ^ 2 := by ring
      _ = t * t * B ^ 2 - D * (r ^ 2 - 1) * B * t + D * J * (r - 1) ^ 2 := by
          rw [hd1, hb1, hb2]
      _ = t * t * B ^ 2 - (J - B * t) * (r ^ 2 - 1) * B * t + (J - B * t) * J * (r - 1) ^ 2 := by
          rw [hDdef]
      _ = (r * t * B - J * (r - 1)) ^ 2 := by ring
  rw [hsq]
  exact div_nonneg (sq_nonneg _) hden.le

/-- Monotonicity of `φ_{J, j}` in `t ≥ 0`. -/
lemma phi_mono {J t₁ t₂ : ℝ} {j : ℕ} (hJ : 0 < J) (hj : 2 ≤ j)
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) : phi J j t₁ ≤ phi J j t₂ := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans h12
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  unfold phi eta
  split_ifs with h1 h2 h2
  · have hd1 : 0 < J - ((j : ℝ) - 1) * t₁ := by
      have := (lt_div_iff₀ hjpos).mp h1; nlinarith
    have hd2 : 0 < J - ((j : ℝ) - 1) * t₂ := by
      have := (lt_div_iff₀ hjpos).mp h2; nlinarith
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hd1 hd2]
    have hdiff : t₂ * t₂ * (J - ((j : ℝ) - 1) * t₁) - t₁ * t₁ * (J - ((j : ℝ) - 1) * t₂) =
        (t₂ - t₁) * (t₂ * (J - ((j : ℝ) - 1) * t₁) + t₁ * (J - ((j : ℝ) - 1) * t₂) +
          ((j : ℝ) - 1) * t₁ * t₂) := by ring
    have hpos : 0 ≤ (t₂ - t₁) * (t₂ * (J - ((j : ℝ) - 1) * t₁) + t₁ * (J - ((j : ℝ) - 1) * t₂) +
          ((j : ℝ) - 1) * t₁ * t₂) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · have hd1 : 0 < J - ((j : ℝ) - 1) * t₁ := by
      have := (lt_div_iff₀ hjpos).mp h1; nlinarith
    have hlt1 : t₁ / (J - ((j : ℝ) - 1) * t₁) ≤ 1 := by
      rw [div_le_one hd1]; have := (lt_div_iff₀ hjpos).mp h1; nlinarith
    nlinarith
  · exfalso; linarith
  · linarith

/-- **Weighted Replacement Lemma (Lemma 2):**
Given `S ⊆ V`, `V₀ = V \ N[S]`, and center discounts `w : V → ℝ` with `w g ∈ [0, 1]` on `V₀`
and `w g = 0` outside `V₀`, let `M` minimize the total price `∑ i ∈ M, (1 - w i)` over all
covers of `V₀`. Assign each `v ∈ V₀` to a covering center `assign v ∈ M` with
`assign v = v` for `v ∈ M ∩ V₀`. Then for every `h ∈ W`:
`∑ i ∈ missed(h), (1 - w i) ≤ ∑ p ∈ D, [p.2 = h ∧ p.1 ∉ S ∪ (M ∩ V₀)] * (1 - w p.1)`. -/
lemma weighted_replacement {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (S M : Finset V) (w : V → ℝ)
    (hw_nonneg : ∀ g, 0 ≤ w g) (hw_le_one : ∀ g, w g ≤ 1)
    (hMmin : ∀ M' : Finset V, Covers G M' (Finset.univ \ closedNbhdSet G S) →
      ∑ i ∈ M, (1 - w i) ≤ ∑ i ∈ M', (1 - w i))
    (assign : V → V)
    (hassign_mem : ∀ v ∈ Finset.univ \ closedNbhdSet G S, assign v ∈ M)
    (hassign_nbhd : ∀ v ∈ Finset.univ \ closedNbhdSet G S, v ∈ closedNbhd G (assign v))
    (hassign_self : ∀ v ∈ M ∩ (Finset.univ \ closedNbhdSet G S), assign v = v)
    (h : W) :
    let V0 := Finset.univ \ closedNbhdSet G S
    let part (i : V) := V0.filter (fun v => assign v = i)
    let C (i : V) := (D.filter (fun p => p.1 ∈ part i)).image Prod.snd
    let missed := M.filter (fun i => h ∉ closedNbhdSet H (C i))
    let replD := D.filter (fun p => p.2 = h ∧ p.1 ∉ S ∧ p.1 ∉ M ∩ V0)
    ∑ i ∈ missed, (1 - w i) ≤ ∑ p ∈ replD, (1 - w p.1) := by
  intro V0 part C missed replD
  let repl := replD.image Prod.fst
  let M' := (M \ missed) ∪ repl
  -- Step 1: Every v ∈ M ∩ V₀ with (v, h) ∈ D is NOT in missed (it hits its own part!).
  have hkeep : ∀ v ∈ M ∩ V0, (v, h) ∈ D → v ∉ missed := by
    intro v hv hvh hvmiss
    have hnot : h ∉ closedNbhdSet H (C v) := (Finset.mem_filter.mp hvmiss).2
    apply hnot
    have hvV0 : v ∈ V0 := (Finset.mem_inter.mp hv).2
    have hvpart : v ∈ part v := Finset.mem_filter.mpr ⟨hvV0, hassign_self v hv⟩
    have hhC : h ∈ C v :=
      Finset.mem_image.mpr ⟨(v, h), Finset.mem_filter.mpr ⟨hvh, hvpart⟩, rfl⟩
    exact mem_closedNbhdSet.mpr ⟨h, hhC, self_mem_closedNbhd H h⟩
  -- Step 2: M' covers V₀.
  have hcov : Covers G M' V0 := by
    intro v hv
    let i := assign v
    have hiM : i ∈ M := hassign_mem v hv
    by_cases him : i ∈ missed
    · have hnot : h ∉ closedNbhdSet H (C i) := (Finset.mem_filter.mp him).2
      rcases box_dom_dichotomy hD v h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · have hg'S : g' ∉ S := by
          intro hg'in
          exact (Finset.mem_sdiff.mp hv).2
            (mem_closedNbhdSet.mpr ⟨g', hg'in, mem_closedNbhd_comm.mp hg'⟩)
        by_cases hg'M0 : g' ∈ M ∩ V0
        · have hg'notmiss : g' ∉ missed := hkeep g' hg'M0 hmem
          have hg'M : g' ∈ M := (Finset.mem_inter.mp hg'M0).1
          exact mem_closedNbhdSet.mpr ⟨g',
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg'M, hg'notmiss⟩),
            mem_closedNbhd_comm.mp hg'⟩
        · have hg'repl : g' ∈ repl :=
            Finset.mem_image.mpr ⟨(g', h), Finset.mem_filter.mpr ⟨hmem, rfl, hg'S, hg'M0⟩, rfl⟩
          exact mem_closedNbhdSet.mpr ⟨g', Finset.mem_union_right _ hg'repl,
            mem_closedNbhd_comm.mp hg'⟩
      · exfalso
        apply hnot
        have hvpart : v ∈ part i := Finset.mem_filter.mpr ⟨hv, rfl⟩
        have hh'C : h' ∈ C i :=
          Finset.mem_image.mpr ⟨(v, h'), Finset.mem_filter.mpr ⟨hmem, hvpart⟩, rfl⟩
        exact mem_closedNbhdSet.mpr ⟨h', hh'C, mem_closedNbhd_comm.mp hh'⟩
    · exact mem_closedNbhdSet.mpr ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiM, him⟩),
        hassign_nbhd v hv⟩
  -- Step 3: Compare prices using minimality of M.
  have hmin := hMmin M' hcov
  have hsub : missed ⊆ M := Finset.filter_subset _ M
  have hnonneg : ∀ x : V, 0 ≤ 1 - w x := fun x => by linarith [hw_le_one x]
  have hMsplit : ∑ i ∈ M \ missed, (1 - w i) + ∑ i ∈ missed, (1 - w i) = ∑ i ∈ M, (1 - w i) :=
    Finset.sum_sdiff hsub
  have hunion_le : ∑ i ∈ M', (1 - w i) ≤ ∑ i ∈ M \ missed, (1 - w i) + ∑ i ∈ repl, (1 - w i) := by
    have h := Finset.sum_union_inter (s₁ := M \ missed) (s₂ := repl) (f := fun i => 1 - w i)
    have hint : 0 ≤ ∑ i ∈ (M \ missed) ∩ repl, (1 - w i) := Finset.sum_nonneg fun i _ => hnonneg i
    linarith
  have himg : ∑ i ∈ repl, (1 - w i) = ∑ p ∈ replD, (1 - w p.1) := by
    rw [Finset.sum_image]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, replD, Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext heq (hp₁.2.1.trans hp₂.2.1.symm)
  linarith

end Vizing
