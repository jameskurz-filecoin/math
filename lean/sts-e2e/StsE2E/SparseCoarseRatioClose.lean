module

public import StsE2E.SparseCoarseRatioAssembly

@[expose] public section

/-!
# Appendix A.3 Closure: Proposition A.20 (Coarse Consecutive Level Ratio) & Nonemptiness

This module closes Appendix A.3 of Paper 18 (`prop:app-coarse-ratio`), proving:
1. Exact algebraic identities (`eq:app-taylor`, `2 ∑ u = -∑ a_x - 2 u^T a_x - u^T K_x u`,
   `Δ = ℓ^2 / L - 1_U^T W_{UU} 1_U`) and quadratic power Taylor bound `pow_taylor2_bound`;
2. Internal-mass error bound (`eq:app-internal-err`) and signed degree–triangle sum bound
   (`eq:app-signed-err`), cleanly reusable in Appendix A.4;
3. Shift of typicality `TypicalEvent h' 1 P' → TypicalEvent h 2 P'` from `Ω_{i+1}`'s mean
   `h' = h - 6/N` to source mean `h`;
4. Mean & second-moment bounds on `Δ`, `μ - μ_0`, and `f̄_S - 1`;
5. Enlarged-range asymptotic parameter threshold lemma `enlarged_regime_params_of_large_N`;
6. **Proposition A.20 (`prop_A20_coarse_ratio`)**: for any fixed `κ₀ > 0`, there exist `N₀, C`
   such that on `(1/2) N^{κ₀} ≤ h ≤ (N - 1)/8`, `Nonempty (PackingLevel N i)` implies
   `Nonempty (PackingLevel N (i + 1))` and `|q_i - 1| ≤ C / h`;
7. **Global nonemptiness (`packingLevel_nonempty_enlarged`)**: induction from `i = 0` via
   `prop_4_2_dense_ratio` and `prop_A20_coarse_ratio` proving `Nonempty (PackingLevel N i)`
   across the entire range `h ≥ (1/2) N^{κ₀}`.
-/

namespace StsE2E

open scoped BigOperators
open Matrix Finset

/-! ### 1. Exact Algebraic Identities & Quadratic Power Taylor Bound -/

/-- Exact identities (`eq:app-taylor`) relating `C_x^2 / s_x`, `μ`, `Δ = C_x - ℓ * (s_x / L)`,
    and `μ_0 = 1 - 1 / h - h / L` whenever `ℓ + s_x = L` with `L > 0, s_x > 0, h > 0`. -/
theorem delta_Cx_exact_identities {L h ℓ sx Cx : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hsx : 0 < sx) (hsum : ℓ + sx = L) :
    let Δ := Cx - ℓ * (sx / L)
    let μ := 1 - 1 / h - Cx / sx
    let μ0 := 1 - 1 / h - h / L
    Cx ^ 2 / sx = (ℓ ^ 2 / L) * (1 - ℓ / L) + 2 * ℓ * Δ / L + Δ ^ 2 / sx ∧
    μ - μ0 = -(ℓ - h) / L - Δ / sx := by
  intro Δ μ μ0
  have hsx_eq : sx = L - ℓ := by linarith
  have hCx_eq : Cx = ℓ * (sx / L) + Δ := by dsimp only [Δ]; ring
  constructor
  · rw [hCx_eq]
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hsx0 : sx ≠ 0 := ne_of_gt hsx
    field_simp [hL0, hsx0]
    rw [hsx_eq]; ring
  · dsimp only [μ, μ0]
    rw [hCx_eq]
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hsx0 : sx ≠ 0 := ne_of_gt hsx
    have hh0 : h ≠ 0 := ne_of_gt hh
    field_simp [hL0, hsx0, hh0]
    ring

/-- Exact Sinkhorn sum identity (`eq:app-avg-scaling`): for any symmetric matrix `K` and fixed
    point `f = 1 + u` satisfying `(1 + u_a) * (K *ᵥ (1 + u))_a = 1`, with `a = rowExcess K`:
    `2 ∑_a u_a = -∑_a a_a - 2 u^T a - u^T K u`. -/
theorem sinkhorn_sum_u_exact {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hK_sym : Kᵀ = K) (u : Fin m → ℝ)
    (hfix : ∀ i : Fin m, (1 + u i) * (K.mulVec (fun j => 1 + u j)) i = 1) :
    2 * ∑ i : Fin m, u i =
      -(∑ i : Fin m, rowExcess K i) - 2 * dotProduct u (rowExcess K) -
      dotProduct u (K.mulVec u) := by
  have hKu_sum : ∑ i : Fin m, (K.mulVec u) i = ∑ i : Fin m, u i + dotProduct u (rowExcess K) := by
    have h1 : ∑ i : Fin m, (K.mulVec u) i = ∑ j : Fin m, u j * ∑ i : Fin m, K i j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1]
    have hcol : ∀ j : Fin m, ∑ i : Fin m, K i j = 1 + rowExcess K j := fun j => by
      have hs : ∀ i, K i j = K j i := fun i => by
        have := congr_fun (congr_fun hK_sym j) i
        simpa [Matrix.transpose_apply] using this
      simp_rw [hs]; unfold rowExcess; ring
    simp_rw [hcol]
    have hsp : ∑ j : Fin m, u j * (1 + rowExcess K j) =
        ∑ j : Fin m, u j + ∑ j : Fin m, u j * rowExcess K j := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    exact hsp
  have hK1 : ∀ i : Fin m, (K.mulVec (fun j => 1 + u j)) i = 1 + rowExcess K i + (K.mulVec u) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, rowExcess]
    have hsp : ∑ j : Fin m, K i j * (1 + u j) = ∑ j : Fin m, K i j + ∑ j : Fin m, K i j * u j := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsp]; ring
  have hsum : ∑ i : Fin m, (1 + u i) * (K.mulVec (fun j => 1 + u j)) i = (m : ℝ) := by
    simp_rw [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hexp : ∑ i : Fin m, (1 + u i) * (K.mulVec (fun j => 1 + u j)) i =
      (m : ℝ) + ∑ i : Fin m, u i + ∑ i : Fin m, rowExcess K i + ∑ i : Fin m, (K.mulVec u) i +
      dotProduct u (rowExcess K) + dotProduct u (K.mulVec u) := by
    simp_rw [hK1]
    have hterm : ∀ i : Fin m, (1 + u i) * (1 + rowExcess K i + (K.mulVec u) i) =
        1 + u i + rowExcess K i + (K.mulVec u) i + u i * rowExcess K i + u i * (K.mulVec u) i :=
      fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rfl
  rw [hsum, hKu_sum] at hexp
  linarith

/-- Linear and quadratic Taylor bounds for powers `μ^m - μ0^m` on `[0, 2]`:
    1. `|μ^m - μ0^m| ≤ m * 2^m * |μ - μ0|`
    2. `|μ^m - μ0^m - m * μ0^(m - 1) * (μ - μ0)| ≤ m^2 * 2^m * (μ - μ0)^2`. -/
theorem pow_taylor2_bound {μ μ0 : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2)
    (h00 : 0 ≤ μ0) (h02 : μ0 ≤ 2) (m : ℕ) :
    |μ ^ m - μ0 ^ m| ≤ (m : ℝ) * 2 ^ m * |μ - μ0| ∧
    |μ ^ m - μ0 ^ m - (m : ℝ) * μ0 ^ (m - 1) * (μ - μ0)| ≤
      (m : ℝ) ^ 2 * 2 ^ m * (μ - μ0) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : |μ ^ (k + 1) - μ0 ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1) * |μ - μ0| := by
      have hid : μ ^ (k + 1) - μ0 ^ (k + 1) = μ * (μ ^ k - μ0 ^ k) + (μ - μ0) * μ0 ^ k := by ring
      rw [hid]
      have hμk : |μ0 ^ k| ≤ 2 ^ k := by
        rw [abs_of_nonneg (pow_nonneg h00 k)]
        exact pow_le_pow_left₀ h00 h02 k
      calc |μ * (μ ^ k - μ0 ^ k) + (μ - μ0) * μ0 ^ k|
          ≤ |μ * (μ ^ k - μ0 ^ k)| + |(μ - μ0) * μ0 ^ k| := abs_add_le _ _
        _ = μ * |μ ^ k - μ0 ^ k| + |μ - μ0| * |μ0 ^ k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hμ0]
        _ ≤ 2 * ((k : ℝ) * 2 ^ k * |μ - μ0|) + |μ - μ0| * 2 ^ k := by
            exact add_le_add
              (mul_le_mul hμ2 ih.1 (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left hμk (abs_nonneg _))
        _ ≤ ((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1) * |μ - μ0| := by
            push_cast
            have h2k : (0 : ℝ) ≤ 2 ^ k * |μ - μ0| := by positivity
            linarith [show 2 * ((k : ℝ) * 2 ^ k * |μ - μ0|) + |μ - μ0| * 2 ^ k =
              (2 * (k : ℝ) + 1) * (2 ^ k * |μ - μ0|) by ring,
              show ((k : ℝ) + 1) * 2 ^ (k + 1) * |μ - μ0| =
              (2 * (k : ℝ) + 2) * (2 ^ k * |μ - μ0|) by ring]
    refine ⟨h1, ?_⟩
    cases k with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, Nat.sub_self, sub_self, abs_zero]
      positivity
    | succ r =>
      have hid : μ ^ (r + 1 + 1) - μ0 ^ (r + 1 + 1) -
          ((r + 1 + 1 : ℕ) : ℝ) * μ0 ^ (r + 1 + 1 - 1) * (μ - μ0) =
          μ0 * (μ ^ (r + 1) - μ0 ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * μ0 ^ (r + 1 - 1) * (μ - μ0)) +
          (μ - μ0) * (μ ^ (r + 1) - μ0 ^ (r + 1)) := by
        simp only [Nat.add_sub_cancel]; push_cast; ring
      rw [hid]
      have hsq : |μ - μ0| * |μ - μ0| = (μ - μ0) ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
      calc |μ0 * (μ ^ (r + 1) - μ0 ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * μ0 ^ (r + 1 - 1) * (μ - μ0)) +
            (μ - μ0) * (μ ^ (r + 1) - μ0 ^ (r + 1))|
          ≤ |μ0 * (μ ^ (r + 1) - μ0 ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * μ0 ^ (r + 1 - 1) * (μ - μ0))| +
            |(μ - μ0) * (μ ^ (r + 1) - μ0 ^ (r + 1))| := abs_add_le _ _
        _ = μ0 * |μ ^ (r + 1) - μ0 ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * μ0 ^ (r + 1 - 1) * (μ - μ0)| +
            |μ - μ0| * |μ ^ (r + 1) - μ0 ^ (r + 1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h00]
        _ ≤ 2 * (((r + 1 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 1) * (μ - μ0) ^ 2) +
            |μ - μ0| * (((r + 1 : ℕ) : ℝ) * 2 ^ (r + 1) * |μ - μ0|) := by
            exact add_le_add
              (mul_le_mul h02 ih.2 (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left ih.1 (abs_nonneg _))
        _ = (2 * ((r + 1 : ℕ) : ℝ) ^ 2 + ((r + 1 : ℕ) : ℝ)) * (2 ^ (r + 1) * (μ - μ0) ^ 2) := by
            have : |μ - μ0| * (((r + 1 : ℕ) : ℝ) * 2 ^ (r + 1) * |μ - μ0|) =
                ((r + 1 : ℕ) : ℝ) * 2 ^ (r + 1) * (|μ - μ0| * |μ - μ0|) := by ring
            rw [this, hsq]; ring
        _ ≤ ((r + 1 + 1 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 1 + 1) * (μ - μ0) ^ 2 := by
            have hfac : 2 * ((r + 1 : ℕ) : ℝ) ^ 2 + ((r + 1 : ℕ) : ℝ) ≤
                2 * ((r + 1 + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith
            have hpos : 0 ≤ 2 ^ (r + 1) * (μ - μ0) ^ 2 := by positivity
            calc (2 * ((r + 1 : ℕ) : ℝ) ^ 2 + ((r + 1 : ℕ) : ℝ)) * (2 ^ (r + 1) * (μ - μ0) ^ 2)
                ≤ (2 * ((r + 1 + 1 : ℕ) : ℝ) ^ 2) * (2 ^ (r + 1) * (μ - μ0) ^ 2) :=
                  mul_le_mul_of_nonneg_right hfac hpos
              _ = ((r + 1 + 1 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 1 + 1) * (μ - μ0) ^ 2 := by ring

/-! ### 2. Internal-Mass Identity, Root-Averaged Error (`eq:app-internal-err`), and Signed Sum (`eq:app-signed-err`) -/

/-- Exact identity `Δ = C_x - ℓ * (s_x / L) = ℓ^2 / L - 1_U^T W_{UU} 1_U` for any Sinkhorn fixed
    point `f = 1 + u` of `ambientKernel`. -/
theorem delta_eq_internal_mass {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (f : Fin (N - 1) → ℝ)
    (hf_eq : ∀ a : Fin (N - 1), f a * ((ambientKernel (by omega) P x h).mulVec f) a = 1) :
    let hN1 : 1 ≤ N := by omega
    let L : ℝ := ((N - 1 : ℕ) : ℝ)
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P x a
    let sx : ℝ := ∑ a : Fin (N - 1), indS hN1 P x a
    let Cx : ℝ := ∑ a : Fin (N - 1), vecC hN1 P x h f a
    let W := scaledW hN1 P x h f
    Cx - ℓ * (sx / L) = ℓ ^ 2 / L - dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) := by
  intro hN1 L ℓ sx Cx W
  have hL_pos : 0 < L := Nat.cast_pos.mpr (by omega)
  have hℓsx : ℓ + sx = L := by
    dsimp only [ℓ, sx, L]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ a : Fin (N - 1), indU hN1 P x a + indS hN1 P x a = 1 := fun a => by
      unfold indU indS; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hW_row : ∀ a : Fin (N - 1), ∑ b : Fin (N - 1), W a b = 1 := scaledW_row_sum hN1 P x hf_eq
  have hW_sym : Wᵀ = W := scaledW_symm hN1 P x h f
  -- `Cx = ∑_{a, b} indS a * W a b * indU b = ∑_b indU b * (1 - ∑_a indU a * W a b) = ℓ - 1_U^T W 1_U`!
  have hCx_eq : Cx = ℓ - dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) := by
    have h1 : Cx = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), indS hN1 P x a * (W a b * indU hN1 P x b) := by
      dsimp only [Cx, vecC]
      apply Finset.sum_congr rfl; intro a _
      change indS hN1 P x a * ∑ b, W a b * indU hN1 P x b = _
      rw [Finset.mul_sum]
    have h2 : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), indS hN1 P x a * (W a b * indU hN1 P x b) =
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), (1 - indU hN1 P x a) * (W a b * indU hN1 P x b) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      have : indS hN1 P x a = 1 - indU hN1 P x a := by unfold indS indU; split_ifs <;> norm_num
      rw [this]
    have h3 : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), (1 - indU hN1 P x a) * (W a b * indU hN1 P x b) =
        (∑ b : Fin (N - 1), indU hN1 P x b * ∑ a : Fin (N - 1), W a b) -
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), indU hN1 P x a * (W a b * indU hN1 P x b) := by
      have hsp : ∀ a b : Fin (N - 1), (1 - indU hN1 P x a) * (W a b * indU hN1 P x b) =
          W a b * indU hN1 P x b - indU hN1 P x a * (W a b * indU hN1 P x b) := fun a b => by ring
      simp_rw [hsp, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    have hcol : ∀ b : Fin (N - 1), ∑ a : Fin (N - 1), W a b = 1 := fun b => by
      have hs : ∀ a, W a b = W b a := fun a => by
        have := congr_fun (congr_fun hW_sym b) a
        simpa [Matrix.transpose_apply] using this
      simp_rw [hs]; exact hW_row b
    rw [h1, h2, h3]
    simp_rw [hcol, mul_one]
    have hdot : dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) =
        ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), indU hN1 P x a * (W a b * indU hN1 P x b) := by
      simp only [dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
    rw [hdot]
  rw [hCx_eq]
  have hsx_eq : sx = L - ℓ := by linarith
  rw [hsx_eq]
  field_simp [ne_of_gt hL_pos]; ring

/-- Double counting of neighborhood codegree sums over all roots `x`:
    `∑_x ∑_{y ∈ U_x} g y * deg_A(y, U_x) = ∑_y g y * τ_y`. -/
theorem sum_degA_U_eq_rootTriangles {N i : ℕ} (hN : 1 ≤ N) (P : PackingLevel N i)
    (g : Fin N → ℝ) :
    ∑ x : Fin N, ∑ a : Fin (N - 1),
      indU hN P x a * g (offRoot hN x a) *
        (∑ b : Fin (N - 1), indU hN P x b * leaveAdj P (offRoot hN x a) (offRoot hN x b)) =
    ∑ y : Fin N, g y * rootTriangles P y := by
  have hL : ∀ x : Fin N,
      ∑ a : Fin (N - 1), indU hN P x a * g (offRoot hN x a) *
        (∑ b : Fin (N - 1), indU hN P x b * leaveAdj P (offRoot hN x a) (offRoot hN x b)) =
      ∑ y : Fin N, ∑ z : Fin N, leaveAdj P x y * g y * leaveAdj P x z * leaveAdj P y z := by
    intro x
    have hinner : ∀ a : Fin (N - 1),
        ∑ b : Fin (N - 1), indU hN P x b * leaveAdj P (offRoot hN x a) (offRoot hN x b) =
        ∑ z : Fin N, leaveAdj P x z * leaveAdj P (offRoot hN x a) z := fun a => by
      have h1 : ∀ b : Fin (N - 1), indU hN P x b * leaveAdj P (offRoot hN x a) (offRoot hN x b) =
          leaveAdj P x (offRoot hN x b) * leaveAdj P (offRoot hN x a) (offRoot hN x b) := fun b => by
        unfold indU leaveAdj; split_ifs <;> rfl
      simp_rw [h1]
      rw [sum_offRoot_eq_sum_erase hN x (fun z => leaveAdj P x z * leaveAdj P (offRoot hN x a) z)]
      have hx0 : leaveAdj P x x * leaveAdj P (offRoot hN x a) x = 0 := by
        rw [leaveAdj_diag, zero_mul]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hx0, add_zero]
    simp_rw [hinner]
    have h2 : ∀ a : Fin (N - 1),
        indU hN P x a * g (offRoot hN x a) *
          (∑ z : Fin N, leaveAdj P x z * leaveAdj P (offRoot hN x a) z) =
        leaveAdj P x (offRoot hN x a) * g (offRoot hN x a) *
          (∑ z : Fin N, leaveAdj P x z * leaveAdj P (offRoot hN x a) z) := fun a => by
      unfold indU leaveAdj; split_ifs <;> rfl
    simp_rw [h2]
    rw [sum_offRoot_eq_sum_erase hN x (fun y =>
      leaveAdj P x y * g y * (∑ z : Fin N, leaveAdj P x z * leaveAdj P y z))]
    have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
      (fun y => leaveAdj P x y * g y * (∑ z : Fin N, leaveAdj P x z * leaveAdj P y z)) (Finset.mem_univ x)
    have hx0 : leaveAdj P x x * g x * (∑ z : Fin N, leaveAdj P x z * leaveAdj P x z) = 0 := by
      rw [leaveAdj_diag, zero_mul, zero_mul]
    rw [hx0, add_zero] at hadd
    rw [hadd]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  unfold rootTriangles
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [leaveAdj_symm P y x, leaveAdj_symm P x z]
  ring

/-- Pointwise internal-mass expansion (`eq:app-internal-err` integrand) on any packing `P` and root `x`:
    for `y, z ∈ U_x`, `P_x(y, z) = 0`, so `W_{yz} = h⁻¹ A_{yz} (1 + u_y) (1 + u_z)`.
    Hence `|1_U^T W_{UU} 1_U - (τ_x / h - (2 / h^2) ∑_{y ∈ U} δ_y deg_A(y, U))| ≤
      (2 / h) ∑_{y ∈ U} |u_y + δ_y / h| deg_A(y, U) + (1 / h) ∑_{y ∈ U} u_y^2 deg_A(y, U)`. -/
theorem internal_mass_pointwise_err {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (u : Fin (N - 1) → ℝ) :
    let hN1 : 1 ≤ N := by omega
    let W := scaledW hN1 P x h (fun a => 1 + u a)
    let δ : Fin N → ℝ := fun v => ((leaveGraph N P.1).degree v : ℝ) - h
    let degU : Fin (N - 1) → ℝ := fun a =>
      ∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b)
    |dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) -
      (rootTriangles P x / h -
        (2 / h ^ 2) * ∑ a : Fin (N - 1), indU hN1 P x a * δ (offRoot hN1 x a) * degU a)| ≤
    (2 / h) * ∑ a : Fin (N - 1),
        indU hN1 P x a * |u a + δ (offRoot hN1 x a) / h| * degU a +
      (1 / h) * ∑ a : Fin (N - 1),
        indU hN1 P x a * u a ^ 2 * degU a := by
  intro hN1 W δ degU
  -- For `a, b ∈ U_x`, `linkMatEntry P x (offRoot x a) (offRoot x b) = 0`!
  have hP0 : ∀ a b : Fin (N - 1),
      indU hN1 P x a * indU hN1 P x b * linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b) = 0 := by
    intro a b
    by_cases ha : (leaveGraph N P.1).Adj x (offRoot hN1 x a)
    · have hp0 : linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b) = 0 := by
        unfold linkMatEntry
        exact ite_eq_right_of_eq_false _ _ (eq_false fun hlink =>
          ha.2 {x, offRoot hN1 x a, offRoot hN1 x b} hlink.2.2.2 ⟨by simp, by simp⟩)
      rw [hp0, mul_zero]
    · have hu0 : indU hN1 P x a = 0 := by unfold indU; exact ite_eq_right_of_eq_false _ _ (eq_false ha)
      rw [hu0, zero_mul, zero_mul]
  -- Expand `1_U^T W 1_U` in terms of `A_{ab}`:
  have hWUU : dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) =
      h⁻¹ * ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) *
          (1 + u a + u b + u a * u b) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    simp only [W, scaledW, ambientKernel, ambientGraphMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hp := hP0 a b
    have hsplit : indU hN1 P x a * ((1 + u a) * (h⁻¹ * (leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) +
          linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b))) * (1 + u b) * indU hN1 P x b) =
        h⁻¹ * (indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) *
          (1 + u a + u b + u a * u b)) +
        h⁻¹ * (1 + u a) * (1 + u b) *
          (indU hN1 P x a * indU hN1 P x b * linkMatEntry P x (offRoot hN1 x a) (offRoot hN1 x b)) := by ring
    rw [hsplit, hp, mul_zero, add_zero]
  -- Identify the `1` part with `rootTriangles P x / h`:
  have htau : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) =
      rootTriangles P x := by
    have h1 : ∀ a : Fin (N - 1), ∑ b : Fin (N - 1),
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) =
        leaveAdj P x (offRoot hN1 x a) * ∑ z : Fin N,
          leaveAdj P x z * leaveAdj P (offRoot hN1 x a) z := fun a => by
      have ha : indU hN1 P x a = leaveAdj P x (offRoot hN1 x a) := by unfold indU leaveAdj; split_ifs <;> rfl
      have hinner : ∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) =
          ∑ z : Fin N, leaveAdj P x z * leaveAdj P (offRoot hN1 x a) z := by
        have hb : ∀ b, indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) =
            leaveAdj P x (offRoot hN1 x b) * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) := fun b => by
          unfold indU leaveAdj; split_ifs <;> rfl
        simp_rw [hb]
        rw [sum_offRoot_eq_sum_erase hN1 x (fun z => leaveAdj P x z * leaveAdj P (offRoot hN1 x a) z)]
        have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
          (fun z => leaveAdj P x z * leaveAdj P (offRoot hN1 x a) z) (Finset.mem_univ x)
        rw [leaveAdj_diag, zero_mul, add_zero] at hadd; exact hadd
      rw [← ha, ← hinner, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
    simp_rw [h1]
    rw [sum_offRoot_eq_sum_erase hN1 x (fun y =>
      leaveAdj P x y * ∑ z : Fin N, leaveAdj P x z * leaveAdj P y z)]
    have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
      (fun y => leaveAdj P x y * ∑ z : Fin N, leaveAdj P x z * leaveAdj P y z) (Finset.mem_univ x)
    rw [leaveAdj_diag, zero_mul, add_zero] at hadd; rw [hadd]
    unfold rootTriangles
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
    rw [leaveAdj_symm P x z]; ring
  -- Identify `∑_{a, b} indU a * indU b * A_{ab} * (u a + u b) = 2 ∑_a indU a * u a * degU a`:
  have hlin : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a + u b) =
      2 * ∑ a : Fin (N - 1), indU hN1 P x a * u a * degU a := by
    have hsp : ∀ a b : Fin (N - 1),
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a + u b) =
        indU hN1 P x a * u a * (indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b)) +
        indU hN1 P x b * u b * (indU hN1 P x a * leaveAdj P (offRoot hN1 x b) (offRoot hN1 x a)) := fun a b => by
      rw [leaveAdj_symm P (offRoot hN1 x b) (offRoot hN1 x a)]; ring
    simp_rw [hsp, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        indU hN1 P x a * u a * (indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b)) =
        ∑ a : Fin (N - 1), indU hN1 P x a * u a * degU a := by
      apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]
    have h2 : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        indU hN1 P x b * u b * (indU hN1 P x a * leaveAdj P (offRoot hN1 x b) (offRoot hN1 x a)) =
        ∑ b : Fin (N - 1), indU hN1 P x b * u b * degU b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _; rw [← Finset.mul_sum]
    rw [h1, h2]; ring
  -- Bound the quadratic term `|∑_{a, b} indU a * indU b * A_{ab} * (u a * u b)| ≤ ∑_a indU a * u a^2 * degU a`:
  have hquad : |∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a * u b)| ≤
      ∑ a : Fin (N - 1), indU hN1 P x a * u a ^ 2 * degU a := by
    have hnn : ∀ a b : Fin (N - 1),
        0 ≤ indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) := fun a b =>
      mul_nonneg (mul_nonneg (by unfold indU; split_ifs <;> norm_num)
        (by unfold indU; split_ifs <;> norm_num)) (leaveAdj_nonneg P _ _)
    calc |∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a * u b)|
        ≤ ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          |indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a * u b)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) *
            ((u a ^ 2 + u b ^ 2) / 2) := by
          apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
          rw [abs_mul, abs_of_nonneg (hnn a b)]
          have hab : |u a * u b| ≤ (u a ^ 2 + u b ^ 2) / 2 := by
            rw [abs_mul]
            nlinarith [sq_nonneg (|u a| - |u b|), sq_abs (u a), sq_abs (u b)]
          exact mul_le_mul_of_nonneg_left hab (hnn a b)
      _ = ∑ a : Fin (N - 1), indU hN1 P x a * u a ^ 2 * degU a := by
          have hsp : ∀ a b : Fin (N - 1),
              indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) *
                ((u a ^ 2 + u b ^ 2) / 2) =
              (1 / 2) * (indU hN1 P x a * u a ^ 2 * (indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b))) +
              (1 / 2) * (indU hN1 P x b * u b ^ 2 * (indU hN1 P x a * leaveAdj P (offRoot hN1 x b) (offRoot hN1 x a))) :=
            fun a b => by rw [leaveAdj_symm P (offRoot hN1 x b) (offRoot hN1 x a)]; ring
          simp_rw [hsp, Finset.sum_add_distrib]
          have h1 : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
              (1 / 2) * (indU hN1 P x a * u a ^ 2 * (indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b))) =
              (1 / 2) * ∑ a : Fin (N - 1), indU hN1 P x a * u a ^ 2 * degU a := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          have h2 : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
              (1 / 2) * (indU hN1 P x b * u b ^ 2 * (indU hN1 P x a * leaveAdj P (offRoot hN1 x b) (offRoot hN1 x a))) =
              (1 / 2) * ∑ b : Fin (N - 1), indU hN1 P x b * u b ^ 2 * degU b := by
            rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [h1, h2]; ring
  -- Assemble the full difference:
  have hdiff : dotProduct (indU hN1 P x) (W.mulVec (indU hN1 P x)) -
      (rootTriangles P x / h -
        (2 / h ^ 2) * ∑ a : Fin (N - 1), indU hN1 P x a * δ (offRoot hN1 x a) * degU a) =
      (2 / h) * ∑ a : Fin (N - 1), indU hN1 P x a * (u a + δ (offRoot hN1 x a) / h) * degU a +
      (1 / h) * ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a * u b) := by
    rw [hWUU]
    have hsp : ∀ a b : Fin (N - 1),
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) *
          (1 + u a + u b + u a * u b) =
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) +
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a + u b) +
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a * u b) :=
      fun a b => by ring
    simp_rw [hsp, Finset.sum_add_distrib, htau, hlin]
    have hcomb : (2 / h) * ∑ a : Fin (N - 1), indU hN1 P x a * (u a + δ (offRoot hN1 x a) / h) * degU a =
        (2 / h) * ∑ a : Fin (N - 1), indU hN1 P x a * u a * degU a +
        (2 / h ^ 2) * ∑ a : Fin (N - 1), indU hN1 P x a * δ (offRoot hN1 x a) * degU a := by
      have ht : ∀ a : Fin (N - 1),
          indU hN1 P x a * (u a + δ (offRoot hN1 x a) / h) * degU a =
          indU hN1 P x a * u a * degU a + h⁻¹ * (indU hN1 P x a * δ (offRoot hN1 x a) * degU a) :=
        fun a => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      field_simp [ne_of_gt hh]
    rw [hcomb]; field_simp [ne_of_gt hh]; ring
  rw [hdiff]
  have hdegU_nn : ∀ a : Fin (N - 1), 0 ≤ degU a := fun a =>
    Finset.sum_nonneg fun b _ => mul_nonneg (by unfold indU; split_ifs <;> norm_num) (leaveAdj_nonneg P _ _)
  have hlin_abs : |(2 / h) * ∑ a : Fin (N - 1), indU hN1 P x a * (u a + δ (offRoot hN1 x a) / h) * degU a| ≤
      (2 / h) * ∑ a : Fin (N - 1), indU hN1 P x a * |u a + δ (offRoot hN1 x a) / h| * degU a := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / h)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (by unfold indU; split_ifs <;> norm_num), abs_of_nonneg (hdegU_nn a)]
  have hq_abs : |(1 / h) * ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        indU hN1 P x a * indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) * (u a * u b)| ≤
      (1 / h) * ∑ a : Fin (N - 1), indU hN1 P x a * u a ^ 2 * degU a := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h)]
    exact mul_le_mul_of_nonneg_left hquad (by positivity)
  exact (abs_add_le _ _).trans (add_le_add hlin_abs hq_abs)

/-- Bound on `degU a` under `TypicalEvent h scale P` whenever `a ∈ U_x`:
    `degU a ≤ scale * kLocConst * (log N + h^2 / N)`. -/
lemma degU_le_Dstar_of_typical {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h scale : ℝ} (hT : TypicalEvent h scale P) (a : Fin (N - 1)) :
    let hN1 : 1 ≤ N := by omega
    ∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) ≤
      scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) := by
  intro hN1
  have h1 : ∑ b : Fin (N - 1), indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) =
      ((Finset.univ.filter (fun v : Fin N =>
        (leaveGraph N P.1).Adj (offRoot hN1 x a) v ∧ (leaveGraph N P.1).Adj x v)).card : ℝ) := by
    have hrew : ∀ b : Fin (N - 1),
        indU hN1 P x b * leaveAdj P (offRoot hN1 x a) (offRoot hN1 x b) =
        if (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x b) ∧
            (leaveGraph N P.1).Adj x (offRoot hN1 x b) then 1 else 0 := fun b => by
      unfold indU leaveAdj; by_cases h1 : (leaveGraph N P.1).Adj x (offRoot hN1 x b) <;>
        by_cases h2 : (leaveGraph N P.1).Adj (offRoot hN1 x a) (offRoot hN1 x b) <;>
        simp [h1, h2]
    simp_rw [hrew]
    rw [sum_offRoot_eq_sum_erase hN1 x (fun v =>
      if (leaveGraph N P.1).Adj (offRoot hN1 x a) v ∧ (leaveGraph N P.1).Adj x v then (1 : ℝ) else 0)]
    have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
      (fun v => if (leaveGraph N P.1).Adj (offRoot hN1 x a) v ∧ (leaveGraph N P.1).Adj x v then (1 : ℝ) else 0)
      (Finset.mem_univ x)
    have hx0 : (if (leaveGraph N P.1).Adj (offRoot hN1 x a) x ∧ (leaveGraph N P.1).Adj x x
        then (1 : ℝ) else 0) = 0 := by
      have hne : ¬(leaveGraph N P.1).Adj x x := SimpleGraph.irrefl _
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.2)
    rw [hx0, add_zero] at hadd; rw [hadd]
    simp [Finset.sum_boole]
  rw [h1]
  exact hT.2.2.2.1 (offRoot hN1 x a) x (offRoot_ne hN1 x a)

/-! ### 3. Typicality Shift from `Ω_{i+1}` Mean `h' = h - 6/N` to Source Mean `h` -/

/-- Shifting `TypicalEvent` from `h' = h - 6 / N` (with `scale = 1`) to source mean `h`
    (with `scale = 2`) on `PackingLevel N (i + 1)`: holds deterministically for `N ≥ 100`, `h' ≥ 1`! -/
theorem typical_shift_one_to_two {N i : ℕ} (hN : 100 ≤ N) {h : ℝ}
    (hh' : 1 ≤ h - 6 / (N : ℝ)) (P' : PackingLevel N i)
    (hT' : TypicalEvent (h - 6 / (N : ℝ)) 1 P') :
    TypicalEvent h 2 P' := by
  set h' := h - 6 / (N : ℝ)
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hh'_pos : 0 < h' := by linarith
  have hh_ge : h' ≤ h := by dsimp only [h']; linarith [show (0 : ℝ) < 6 / (N : ℝ) by positivity]
  have hh_pos : 0 < h := by linarith
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have h6N : 6 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
  have hsh : 1 ≤ Real.sqrt h := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hkD : 1 ≤ kDegConst := by
    unfold kDegConst bernsteinConst
    have h1 : (1 : ℝ) ≤ Real.sqrt (32 / (1 / (64 * Real.exp 16))) := by
      have he : 1 ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (32 / (1 / (64 * Real.exp 16))) :=
            Real.sqrt_le_sqrt (by rw [one_div, div_inv_eq_mul]; nlinarith)
    linarith
  have hcS : 2 ≤ cSpecConst := by
    unfold cSpecConst
    have h1 : 0 ≤ alphaCGJ (Real.exp 2) 2560 := by
      unfold alphaCGJ
      have h3 : 0 < Real.exp 1 := Real.exp_pos 1
      have h4 : 0 < max (Real.exp 2) (Real.exp 1) := lt_of_lt_of_le h3 (le_max_right _ _)
      positivity
    have h2 : 0 ≤ kLightConst := by
      unfold kLightConst
      have := bernsteinConst_pos
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    nlinarith [Real.sqrt_nonneg 2]
  -- Wait: let's check `cSpecConst` definition cleanly! Let's prove each of the 5 conjuncts of `TypicalEvent`:
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Degree deviation: `|d_v - h| ≤ |d_v - h'| + 6/N ≤ kDegConst √(h' log N) + 1 ≤ 2 kDegConst √(h log N)`:
    intro v
    have h1 := hT'.1 v
    rw [one_mul] at h1
    have hsq_le : Real.sqrt (h' * Real.log (N : ℝ)) ≤ Real.sqrt (h * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hh_ge (by linarith))
    have hsq1 : 1 ≤ Real.sqrt (h * Real.log (N : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
    have htri : |((leaveGraph N P'.1).degree v : ℝ) - h| ≤
        |((leaveGraph N P'.1).degree v : ℝ) - h'| + 6 / (N : ℝ) := by
      have : ((leaveGraph N P'.1).degree v : ℝ) - h =
          (((leaveGraph N P'.1).degree v : ℝ) - h') - 6 / (N : ℝ) := by dsimp only [h']; ring
      rw [this]; exact (abs_sub _ _).trans (by rw [abs_of_pos (by positivity : 0 < 6 / (N : ℝ))])
    nlinarith
  · -- (2) Spectral norm: `‖A - h Π‖ ≤ ‖A - h' Π‖ + (6/N) ‖Π‖ ≤ cSpecConst √h' + 6/N ≤ 2 cSpecConst √h`:
    have h1 := hT'.2.1
    rw [one_mul] at h1
    have hsplit : leaveAdjMat ((packingLevelEquivColoredZero N i) P') - h • uniformProj N =
        (leaveAdjMat ((packingLevelEquivColoredZero N i) P') - h' • uniformProj N) -
        (6 / (N : ℝ)) • uniformProj N := by
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h']; ring
    rw [hsplit]
    have hPi : matOpNorm (uniformProj N) ≤ 1 := by
      -- `uniformProj N` is symmetric with row sums `1`!
      refine schur_test_symm_matOpNorm (uniformProj N) ?_ (by norm_num) ?_
      · ext a b; simp [uniformProj]
      · intro a; simp [uniformProj, abs_of_pos hN_pos, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hN_pos)]
    have hsmul : matOpNorm ((6 / (N : ℝ)) • uniformProj N) ≤ 6 / (N : ℝ) := by
      refine schur_test_symm_matOpNorm ((6 / (N : ℝ)) • uniformProj N) ?_ (by positivity) ?_
      · ext a b; simp [uniformProj]
      · intro a
        simp only [Matrix.smul_apply, smul_eq_mul, uniformProj, Matrix.of_apply, abs_mul, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 6 / (N : ℝ)), abs_one, abs_of_pos hN_pos,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by field_simp [ne_of_gt hN_pos])
    have hsh' : Real.sqrt h' ≤ Real.sqrt h := Real.sqrt_le_sqrt hh_ge
    have htri := matOpNorm_sub_le (leaveAdjMat ((packingLevelEquivColoredZero N i) P') - h' • uniformProj N)
      ((6 / (N : ℝ)) • uniformProj N)
    nlinarith [cSpecConst_pos]
  · -- (3) Degree L2: `∑ (d_v - h)^2 ≤ 2 ∑ (d_v - h')^2 + 2 N (6/N)^2 ≤ (2 cSpecConst)^2 N h`:
    have h1 := hT'.2.2.1
    rw [one_mul] at h1
    have hpt : ∀ v : Fin N, (((leaveGraph N P'.1).degree v : ℝ) - h) ^ 2 ≤
        2 * (((leaveGraph N P'.1).degree v : ℝ) - h') ^ 2 + 2 * (6 / (N : ℝ)) ^ 2 := fun v => by
      have : ((leaveGraph N P'.1).degree v : ℝ) - h =
          (((leaveGraph N P'.1).degree v : ℝ) - h') - 6 / (N : ℝ) := by dsimp only [h']; ring
      rw [this]; nlinarith [sq_nonneg ((((leaveGraph N P'.1).degree v : ℝ) - h') + 6 / (N : ℝ))]
    have hsum := (Finset.sum_le_sum fun v _ => hpt v).trans (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul])
    have h6sq : (N : ℝ) * (2 * (6 / (N : ℝ)) ^ 2) ≤ (N : ℝ) * h := by
      have h72 : 72 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
      have : (N : ℝ) * (2 * (6 / (N : ℝ)) ^ 2) = 72 / (N : ℝ) := by field_simp [ne_of_gt hN_pos]; ring
      rw [this]; nlinarith
    have hc2 : 1 ≤ cSpecConst ^ 2 := by nlinarith
    have h4 : (2 * cSpecConst) ^ 2 * (N : ℝ) * h = 4 * (cSpecConst ^ 2 * (N : ℝ) * h) := by ring
    have hle_h : cSpecConst ^ 2 * (N : ℝ) * h' ≤ cSpecConst ^ 2 * (N : ℝ) * h :=
      mul_le_mul_of_nonneg_left hh_ge (by positivity)
    have h1' : (N : ℝ) * h ≤ cSpecConst ^ 2 * (N : ℝ) * h := by
      have h0 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ (N : ℝ) * h)
      rw [one_mul, ← mul_assoc] at h0; exact h0
    have hnn : 0 ≤ cSpecConst ^ 2 * (N : ℝ) * h := by positivity
    linarith
  · -- (4) Codegrees: `h' ≤ h` directly implies `log N + h'^2 / N ≤ log N + h^2 / N`:
    intro y r hyr
    have h1 := hT'.2.2.2.1 y r hyr
    rw [one_mul] at h1
    have hsq : h' ^ 2 / (N : ℝ) ≤ h ^ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hN_pos)
    have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
    nlinarith
  · -- (5) Link-mate codegrees: identical to (4)!
    intro x y hyx hxy
    have h1 := hT'.2.2.2.2 x y hyx hxy
    rw [one_mul] at h1
    have hsq : h' ^ 2 / (N : ℝ) ≤ h ^ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hN_pos)
    have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
    nlinarith

/-! ### 4. Pointwise & Root-Averaged Bounds on `f̄_S - 1`, `Δ`, `μ - μ_0` -/

/-- Exact formula for `∑_{a : Fin (N - 1)} rowExcess (ambientKernel hN1 P x h) a`:
    equals `(∑_v d_v - N h + h - 2 ℓ + s_x) / h`. -/
lemma sum_ambientKernel_rowExcess {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) :
    let hN1 : 1 ≤ N := by omega
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P x a
    let sx : ℝ := ∑ a : Fin (N - 1), indS hN1 P x a
    ∑ a : Fin (N - 1), rowExcess (ambientKernel hN1 P x h) a =
      ((∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) - (N : ℝ) * h + h - 2 * ℓ + sx) / h := by
  intro hN1 ℓ sx
  have h1 : ∀ a : Fin (N - 1), rowExcess (ambientKernel hN1 P x h) a =
      (((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) - h +
        indS hN1 P x a - indU hN1 P x a) / h := fun a => by
    rw [ambientKernel_rowExcess hN1 P x hh a]
    have hS : (if (leaveGraph N P.1).Adj x (offRoot hN1 x a) then (0 : ℝ) else 1) = indS hN1 P x a := by
      unfold indS; split_ifs <;> rfl
    have hU : leaveAdj P x (offRoot hN1 x a) = indU hN1 P x a := by
      unfold leaveAdj indU; split_ifs <;> rfl
    rw [hS, hU]
  simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdeg_sum : ∑ a : Fin (N - 1), ((leaveGraph N P.1).degree (offRoot hN1 x a) : ℝ) =
      (∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) - ℓ := by
    rw [sum_offRoot_eq_sum_erase hN1 x (fun v => ((leaveGraph N P.1).degree v : ℝ))]
    have hdx : ((leaveGraph N P.1).degree x : ℝ) = ℓ := by
      dsimp only [ℓ]
      have h2 : ∀ a : Fin (N - 1), indU hN1 P x a = leaveAdj P x (offRoot hN1 x a) := fun a => by
        unfold indU leaveAdj; split_ifs <;> rfl
      simp_rw [h2]
      rw [sum_offRoot_eq_sum_erase hN1 x (fun v => leaveAdj P x v)]
      have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun v => leaveAdj P x v) (Finset.mem_univ x)
      rw [leaveAdj_diag, add_zero] at hadd
      rw [hadd]; exact (leaveAdj_row_sum P x).symm
    have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
      (fun v => ((leaveGraph N P.1).degree v : ℝ)) (Finset.mem_univ x)
    linarith
  have hconst : ∑ _a : Fin (N - 1), h = ((N : ℝ) - 1) * h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hdeg_sum, hconst]; ring

/-- Pointwise coarse bound `|ū| ≤ C / h` on `TypicalEvent h scale P` directly from
    `sinkhorn_sum_u_exact` and `prop_A13_ambient_sinkhorn`! -/
theorem avg_u_coarse_bound {N i : ℕ} (hN : 100 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h scale : ℝ} (hh : 1 ≤ h) (hh_le : h ≤ ((N - 1 : ℕ) : ℝ) / 8) (hscale : 1 ≤ scale)
    (hT : TypicalEvent h scale P)
    (hdeg_sum_tot : |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (u : Fin (N - 1) → ℝ)
    (hfix : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hu_l2 : vecL2Norm u ≤ 4 * (scale * cSpecConst + 3) * Real.sqrt ((N : ℝ) / h))
    (ha_l2 : vecL2Norm (rowExcess (ambientKernel (by omega) P x h)) ≤
      (scale * cSpecConst + 3) * Real.sqrt ((N : ℝ) / h))
    (hK_spec : matOpNorm (ambientKernel (by omega) P x h - uniformProj (N - 1)) ≤ 1) :
    let L : ℝ := ((N - 1 : ℕ) : ℝ)
    |(∑ a : Fin (N - 1), u a) / L| ≤ (40 * (scale * cSpecConst + 3) ^ 2 + 2) / h := by
  intro L
  have hN1 : 1 ≤ N := by omega
  set C3 := scale * cSpecConst + 3
  have hC3 : 3 ≤ C3 := by dsimp only [C3]; linarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_pos : 0 < L := by dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  have hh_pos : 0 < h := by linarith
  have hL_ge : (N : ℝ) / 2 ≤ L := by dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  have hex := sinkhorn_sum_u_exact (ambientKernel_symm hN1 P x h) u hfix
  set Kx := ambientKernel hN1 P x h
  set ax := rowExcess Kx
  -- 1. `|∑ ax| ≤ 2 L / h`:
  have hsum_ax : |∑ a : Fin (N - 1), ax a| ≤ 2 * L / h := by
    have hax := sum_ambientKernel_rowExcess (by omega : 2 ≤ N) P x hh_pos
    dsimp only at hax
    rw [hax]
    have hℓ_le : ∑ a : Fin (N - 1), indU hN1 P x a ≤ 2 * h := by
      have hdx : ∑ a : Fin (N - 1), indU hN1 P x a = ((leaveGraph N P.1).degree x : ℝ) := by
        have h2 : ∀ a, indU hN1 P x a = leaveAdj P x (offRoot hN1 x a) := fun a => by
          unfold indU leaveAdj; split_ifs <;> rfl
        simp_rw [h2, sum_offRoot_eq_sum_erase hN1 x (fun v => leaveAdj P x v)]
        have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun v => leaveAdj P x v) (Finset.mem_univ x)
        rw [leaveAdj_diag, add_zero] at hadd; rw [hadd]
        exact leaveAdj_row_sum P x
      rw [hdx]; have := (le_abs_self _).trans (hT.1 x); linarith
    have hℓ_nn : 0 ≤ ∑ a : Fin (N - 1), indU hN1 P x a :=
      Finset.sum_nonneg fun a _ => by unfold indU; split_ifs <;> norm_num
    have hsx_le : ∑ a : Fin (N - 1), indS hN1 P x a ≤ L := by
      calc ∑ a : Fin (N - 1), indS hN1 P x a ≤ ∑ _a : Fin (N - 1), (1 : ℝ) :=
            Finset.sum_le_sum fun a _ => by unfold indS; split_ifs <;> norm_num
        _ = L := by simp [L]
    have hsx_nn : 0 ≤ ∑ a : Fin (N - 1), indS hN1 P x a :=
      Finset.sum_nonneg fun a _ => by unfold indS; split_ifs <;> norm_num
    rw [abs_div, abs_of_pos hh_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hh_pos)
    have hnum_le : |(∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) - (N : ℝ) * h +
        h - 2 * (∑ a : Fin (N - 1), indU hN1 P x a) + ∑ a : Fin (N - 1), indS hN1 P x a| ≤
        6 + h + 4 * h + L := by
      have h1 := abs_add_le ((∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) - (N : ℝ) * h)
        (h - 2 * (∑ a : Fin (N - 1), indU hN1 P x a) + ∑ a : Fin (N - 1), indS hN1 P x a)
      have h2 : |h - 2 * (∑ a : Fin (N - 1), indU hN1 P x a) + ∑ a : Fin (N - 1), indS hN1 P x a| ≤
          h + 2 * (∑ a : Fin (N - 1), indU hN1 P x a) + ∑ a : Fin (N - 1), indS hN1 P x a := by
        rw [abs_le]; constructor <;> linarith
      have : (∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) - (N : ℝ) * h +
          h - 2 * (∑ a : Fin (N - 1), indU hN1 P x a) + ∑ a : Fin (N - 1), indS hN1 P x a =
          ((∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) - (N : ℝ) * h) +
          (h - 2 * (∑ a : Fin (N - 1), indU hN1 P x a) + ∑ a : Fin (N - 1), indS hN1 P x a) := by ring
      rw [this]; linarith
    linarith
  -- 2. `|u^T ax| ≤ ‖u‖ ‖ax‖ ≤ 4 C3^2 N / h`:
  have huax : |dotProduct u ax| ≤ 4 * C3 ^ 2 * (N : ℝ) / h := by
    calc |dotProduct u ax| ≤ vecL2Norm u * vecL2Norm ax := abs_dotProduct_le_vecL2Norm u ax
      _ ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (C3 * Real.sqrt ((N : ℝ) / h)) :=
          mul_le_mul hu_l2 ha_l2 (vecL2Norm_nonneg _) (by positivity)
      _ = 4 * C3 ^ 2 * (Real.sqrt ((N : ℝ) / h) * Real.sqrt ((N : ℝ) / h)) := by ring
      _ = 4 * C3 ^ 2 * ((N : ℝ) / h) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 * C3 ^ 2 * (N : ℝ) / h := by ring
  -- 3. `|u^T Kx u| ≤ ‖Kx‖ ‖u‖^2 ≤ 2 ‖u‖^2 ≤ 32 C3^2 N / h`:
  have huKu : |dotProduct u (Kx.mulVec u)| ≤ 32 * C3 ^ 2 * (N : ℝ) / h := by
    have hPi : matOpNorm (uniformProj (N - 1)) ≤ 1 := by
      refine schur_test_symm_matOpNorm (uniformProj (N - 1)) ?_ (by norm_num) ?_
      · ext a b; simp [uniformProj]
      · intro a
        have hL_pos' : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := hL_pos
        simp only [uniformProj, Matrix.of_apply, abs_div, abs_one, abs_of_pos hL_pos',
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (mul_one_div_cancel (ne_of_gt hL_pos'))
    have hKop : matOpNorm Kx ≤ 2 := by
      have hsp : Kx = (Kx - uniformProj (N - 1)) + uniformProj (N - 1) := by ext a b; simp
      rw [hsp]; linarith [matOpNorm_add_le (Kx - uniformProj (N - 1)) (uniformProj (N - 1))]
    calc |dotProduct u (Kx.mulVec u)|
        ≤ vecL2Norm u * vecL2Norm (Kx.mulVec u) := abs_dotProduct_le_vecL2Norm u _
      _ ≤ vecL2Norm u * (matOpNorm Kx * vecL2Norm u) :=
          mul_le_mul_of_nonneg_left (vecL2Norm_mulVec_le Kx u) (vecL2Norm_nonneg _)
      _ ≤ (4 * C3 * Real.sqrt ((N : ℝ) / h)) * (2 * (4 * C3 * Real.sqrt ((N : ℝ) / h))) := by
          refine mul_le_mul hu_l2 (mul_le_mul hKop hu_l2 (vecL2Norm_nonneg _) (by norm_num))
            (mul_nonneg (matOpNorm_nonneg _) (vecL2Norm_nonneg _)) (by positivity)
      _ = 32 * C3 ^ 2 * (Real.sqrt ((N : ℝ) / h) * Real.sqrt ((N : ℝ) / h)) := by ring
      _ = 32 * C3 ^ 2 * ((N : ℝ) / h) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 32 * C3 ^ 2 * (N : ℝ) / h := by ring
  -- Combine into `|(∑ u) / L|`:
  have h2u : |2 * ∑ a : Fin (N - 1), u a| ≤ 2 * L / h + 40 * C3 ^ 2 * (N : ℝ) / h := by
    rw [hex]
    have htri : |-(∑ a : Fin (N - 1), ax a) - 2 * dotProduct u ax - dotProduct u (Kx.mulVec u)| ≤
        |∑ a : Fin (N - 1), ax a| + 2 * |dotProduct u ax| + |dotProduct u (Kx.mulVec u)| := by
      have h1 := abs_sub (-(∑ a : Fin (N - 1), ax a) - 2 * dotProduct u ax) (dotProduct u (Kx.mulVec u))
      have h2 := abs_sub (-(∑ a : Fin (N - 1), ax a)) (2 * dotProduct u ax)
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have h40' : 2 * (4 * C3 ^ 2 * (N : ℝ) / h) + 32 * C3 ^ 2 * (N : ℝ) / h = 40 * C3 ^ 2 * (N : ℝ) / h := by ring
    linarith
  have hNL : (N : ℝ) / L ≤ 2 := by rw [div_le_iff₀ hL_pos]; linarith
  rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2u
  have hNL2 : (N : ℝ) ≤ 2 * L := by linarith
  have h40 : 40 * C3 ^ 2 * (N : ℝ) / h ≤ 80 * C3 ^ 2 * L / h := by
    have h1 : 40 * C3 ^ 2 * (N : ℝ) / h = (40 * C3 ^ 2 / h) * (N : ℝ) := by ring
    have h2 : 80 * C3 ^ 2 * L / h = (40 * C3 ^ 2 / h) * (2 * L) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hNL2 (by positivity)
  have hfin : |∑ a : Fin (N - 1), u a| ≤ (40 * C3 ^ 2 + 1) * L / h := by
    have h1 : (2 * L / h + 80 * C3 ^ 2 * L / h) = 2 * ((40 * C3 ^ 2 + 1) * L / h) := by ring
    linarith
  calc |∑ a : Fin (N - 1), u a| ≤ (40 * C3 ^ 2 + 1) * L / h := hfin
    _ ≤ (40 * C3 ^ 2 + 2) / h * L := by
        have : (40 * C3 ^ 2 + 2) / h * L = (40 * C3 ^ 2 + 2) * L / h := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hh_pos)

/-! ### 5. Root-Averaged `f̄_S - 1`, `Δ`, `μ - μ_0`, and Enlarged-Range Asymptotic Regime -/

/-- Root-averaged coarse bounds on `|f̄_S - 1|` and `(f̄_S - 1)^2` for any typical packing `P`
    with Sinkhorn multipliers `u_x` satisfying `prop_A13_ambient_sinkhorn` and `lemma_A14_root_free`:
    `(1/N) ∑_x |f̄_S(x) - 1| ≤ C_f / h` and `(1/N) ∑_x (f̄_S(x) - 1)^2 ≤ C_f2 / h`! -/
theorem fbar_root_avg_coarse {N i j : ℕ} (hN : 100 ≤ N) (_hj : 1 ≤ j)
    (P : PackingLevel N i) {h scale : ℝ} (hh : 1 ≤ h) (hh_le : h ≤ ((N - 1 : ℕ) : ℝ) / 8)
    (hscale : 1 ≤ scale) (hT : TypicalEvent h scale P)
    (hdeg_sum_tot : |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h| ≤ 6)
    (hdeg_small : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    (u_of : Fin N → Fin (N - 1) → ℝ)
    (hu_fix : ∀ x a, (1 + u_of x a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u_of x b)) a = 1)
    (hu_l2 : ∀ x, vecL2Norm (u_of x) ≤ 4 * (scale * cSpecConst + 3) * Real.sqrt ((N : ℝ) / h))
    (ha_l2 : ∀ x, vecL2Norm (rowExcess (ambientKernel (by omega) P x h)) ≤
      (scale * cSpecConst + 3) * Real.sqrt ((N : ℝ) / h))
    (hK_spec : ∀ x, matOpNorm (ambientKernel (by omega) P x h - uniformProj (N - 1)) ≤ 1)
    (havg_u2 : (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
        (leaveGraph N P.1).Adj x (offRoot (by omega) x a)), u_of x a ^ 2 ≤
      64 * (scale * cSpecConst + 3) ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h)
    (havg_ud : (N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
        (leaveGraph N P.1).Adj x (offRoot (by omega) x a)),
        |u_of x a + (((leaveGraph N P.1).degree (offRoot (by omega) x a) : ℝ) - h) / h| ≤
      1000 * (scale * cSpecConst + 3) ^ 3 + 672 * (j : ℝ)) :
    let hN1 : 1 ≤ N := by omega
    let C3 := scale * cSpecConst + 3
    let fbar : Fin N → ℝ := fun x =>
      (∑ a : Fin (N - 1), indS hN1 P x a * (1 + u_of x a)) / (∑ a : Fin (N - 1), indS hN1 P x a)
    ((N : ℝ)⁻¹ * ∑ x : Fin N, |fbar x - 1| ≤
      (80 * C3 ^ 2 + 4) / h + (2 * (1000 * C3 ^ 3 + 672 * (j : ℝ)) + 2 * C3 ^ 2 + 12) / ((N - 1 : ℕ) : ℝ)) ∧
    ((N : ℝ)⁻¹ * ∑ x : Fin N, (fbar x - 1) ^ 2 ≤
      8 * (40 * C3 ^ 2 + 2) ^ 2 / h ^ 2 +
      16 * h * (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h) / ((N - 1 : ℕ) : ℝ) ^ 2) := by
  intro hN1 C3 fbar
  set L : ℝ := ((N - 1 : ℕ) : ℝ)
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : 0 < L := by dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  have hh_pos : 0 < h := by linarith
  have hC3 : 3 ≤ C3 := by dsimp only [C3]; linarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
  have hdeg_le : ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h := fun v => by
    have := (le_abs_self _).trans (hT.1 v); linarith
  have hℓ_eq : ∀ x : Fin N, ∑ a : Fin (N - 1), indU hN1 P x a = ((leaveGraph N P.1).degree x : ℝ) := fun x => by
    have h2 : ∀ a, indU hN1 P x a = leaveAdj P x (offRoot hN1 x a) := fun a => by
      unfold indU leaveAdj; split_ifs <;> rfl
    simp_rw [h2, sum_offRoot_eq_sum_erase hN1 x (fun v => leaveAdj P x v)]
    have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun v => leaveAdj P x v) (Finset.mem_univ x)
    rw [leaveAdj_diag, add_zero] at hadd; rw [hadd]
    exact leaveAdj_row_sum P x
  have hsx_ge : ∀ x : Fin N, L / 2 ≤ ∑ a : Fin (N - 1), indS hN1 P x a := fun x => by
    have hsum : (∑ a : Fin (N - 1), indU hN1 P x a) + (∑ a : Fin (N - 1), indS hN1 P x a) = L := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ a, indU hN1 P x a + indS hN1 P x a = 1 := fun a => by unfold indU indS; split_ifs <;> norm_num
      simp_rw [h1]; simp [L]
    have hℓ := hdeg_le x
    rw [← hℓ_eq x] at hℓ
    linarith
  -- Identity `fbar x - 1 = (L * ubar x - Z x) / sx x`, where `Z x = ∑_{a ∈ U_x} u_of x a`:
  let ubar : Fin N → ℝ := fun x => (∑ a : Fin (N - 1), u_of x a) / L
  let Z : Fin N → ℝ := fun x => ∑ a : Fin (N - 1), indU hN1 P x a * u_of x a
  have hfbar_id : ∀ x : Fin N, fbar x - 1 = (L * ubar x - Z x) / (∑ a : Fin (N - 1), indS hN1 P x a) := fun x => by
    have hsx_pos : 0 < ∑ a : Fin (N - 1), indS hN1 P x a := by linarith [hsx_ge x]
    dsimp only [fbar, ubar, Z]
    have hnum : ∑ a : Fin (N - 1), indS hN1 P x a * (1 + u_of x a) =
        (∑ a : Fin (N - 1), indS hN1 P x a) + (∑ a : Fin (N - 1), u_of x a) -
        ∑ a : Fin (N - 1), indU hN1 P x a * u_of x a := by
      have h1 : ∀ a, indS hN1 P x a * (1 + u_of x a) = indS hN1 P x a + (1 - indU hN1 P x a) * u_of x a := fun a => by
        have : indS hN1 P x a = 1 - indU hN1 P x a := by unfold indS indU; split_ifs <;> norm_num
        rw [this]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      have h2 : ∀ a, (1 - indU hN1 P x a) * u_of x a = u_of x a - indU hN1 P x a * u_of x a := fun a => by ring
      simp_rw [h2, Finset.sum_sub_distrib]; ring
    rw [hnum]
    field_simp [ne_of_gt hsx_pos, ne_of_gt hL_pos]; ring
  have hubar_le : ∀ x : Fin N, |ubar x| ≤ (40 * C3 ^ 2 + 2) / h := fun x =>
    avg_u_coarse_bound hN P x hh hh_le hscale hT hdeg_sum_tot hdeg_small (u_of x) (hu_fix x)
      (hu_l2 x) (ha_l2 x) (hK_spec x)
  -- Bound `(1/N) ∑_x |Z x|` via `Z x = -(A δ)_x / h + R_x`:
  let δ : Fin N → ℝ := fun v => ((leaveGraph N P.1).degree v : ℝ) - h
  have hZ_avg : (N : ℝ)⁻¹ * ∑ x : Fin N, |Z x| ≤
      (1000 * C3 ^ 3 + 672 * (j : ℝ)) + C3 ^ 2 + 6 := by
    have hZ_split : ∀ x : Fin N, |Z x| ≤
        |∑ v : Fin N, leaveAdj P x v * δ v| / h +
        ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)), |u_of x a + δ (offRoot hN1 x a) / h| := fun x => by
      have hAd : ∑ a : Fin (N - 1), indU hN1 P x a * (δ (offRoot hN1 x a) / h) =
          (∑ v : Fin N, leaveAdj P x v * δ v) / h := by
        have h1 : ∀ a, indU hN1 P x a * (δ (offRoot hN1 x a) / h) =
            (leaveAdj P x (offRoot hN1 x a) * δ (offRoot hN1 x a)) / h := fun a => by
          unfold indU leaveAdj; split_ifs <;> ring
        simp_rw [h1, ← Finset.sum_div]
        congr 1
        rw [sum_offRoot_eq_sum_erase hN1 x (fun v => leaveAdj P x v * δ v)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), leaveAdj_diag, zero_mul, add_zero]
      have hZx : Z x = -(∑ v : Fin N, leaveAdj P x v * δ v) / h +
          ∑ a : Fin (N - 1), indU hN1 P x a * (u_of x a + δ (offRoot hN1 x a) / h) := by
        dsimp only [Z]
        have h1 : ∑ a : Fin (N - 1), indU hN1 P x a * (u_of x a + δ (offRoot hN1 x a) / h) =
            (∑ a : Fin (N - 1), indU hN1 P x a * u_of x a) +
            ∑ a : Fin (N - 1), indU hN1 P x a * (δ (offRoot hN1 x a) / h) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; ring
        rw [h1, hAd]; ring
      rw [hZx]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [neg_div, abs_neg, abs_div, abs_of_pos hh_pos]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hrew : ∑ a : Fin (N - 1), |indU hN1 P x a * (u_of x a + δ (offRoot hN1 x a) / h)| =
            ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
              (leaveGraph N P.1).Adj x (offRoot hN1 x a)), |u_of x a + δ (offRoot hN1 x a) / h| := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          unfold indU; split_ifs <;> simp
        rw [hrew]
    -- Bound `(1/N) ∑_x |(A δ)_x| / h ≤ (1 / (h √N)) ‖A δ‖ ≤ C3^2 + 6`:
    have hAd_avg : (N : ℝ)⁻¹ * ∑ x : Fin N, |∑ v : Fin N, leaveAdj P x v * δ v| / h ≤ C3 ^ 2 + 6 := by
      let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of (leaveAdj P)
      have hA_eq : A = leaveAdjMat ((packingLevelEquivColoredZero N i) P) := by
        ext a b
        simp only [A, leaveAdjMat, leaveAdj, graphAdjMat, Matrix.of_apply,
          packingLevelEquivColoredZero, Equiv.coe_fn_mk, coloredLeaveGraph]
        have hnone : ∀ (t : Fin 0), ¬(t.elim0 : SimpleGraph (Fin N)).Adj a b := fun t => t.elim0
        by_cases h1 : (leaveGraph N P.1).Adj a b
        · simp [h1]
        · simp [h1]
      have hδ_l2 : vecL2Norm δ ≤ scale * cSpecConst * Real.sqrt ((N : ℝ) * h) := by
        unfold vecL2Norm
        rw [← Real.sqrt_sq (by positivity [cSpecConst_pos] : 0 ≤ scale * cSpecConst * Real.sqrt ((N : ℝ) * h))]
        apply Real.sqrt_le_sqrt
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 := hT.2.2.1
        rwa [mul_assoc] at h1
      have hEδ : vecL2Norm ((A - h • uniformProj N).mulVec δ) ≤ (scale * cSpecConst) ^ 2 * h * Real.sqrt (N : ℝ) := by
        calc vecL2Norm ((A - h • uniformProj N).mulVec δ)
            ≤ matOpNorm (A - h • uniformProj N) * vecL2Norm δ := vecL2Norm_mulVec_le _ _
          _ ≤ (scale * cSpecConst * Real.sqrt h) * (scale * cSpecConst * Real.sqrt ((N : ℝ) * h)) := by
              rw [hA_eq]
              exact mul_le_mul hT.2.1 hδ_l2 (vecL2Norm_nonneg _) (by positivity [cSpecConst_pos])
          _ = (scale * cSpecConst) ^ 2 * (Real.sqrt h * Real.sqrt h) * Real.sqrt (N : ℝ) := by
              rw [Real.sqrt_mul (le_of_lt hN_pos)]; ring
          _ = (scale * cSpecConst) ^ 2 * h * Real.sqrt (N : ℝ) := by
              rw [Real.mul_self_sqrt (le_of_lt hh_pos)]
      have hPiδ : vecL2Norm ((h • uniformProj N).mulVec δ) ≤ 6 * h / Real.sqrt (N : ℝ) := by
        have hconst : ∀ x : Fin N, ((h • uniformProj N).mulVec δ) x = (h / (N : ℝ)) * ∑ v : Fin N, δ v := fun x => by
          change ∑ v : Fin N, (h * (1 / (N : ℝ))) * δ v = _
          rw [← Finset.mul_sum]; ring
        have hsum_δ : ∑ v : Fin N, δ v = (∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ)) - (N : ℝ) * h := by
          simp [δ, Finset.sum_sub_distrib]
        unfold vecL2Norm
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (le_of_lt hN_pos), Real.sqrt_sq_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < h / (N : ℝ)), hsum_δ]
        have h1 : Real.sqrt (N : ℝ) * (h / (N : ℝ) * |∑ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) - (N : ℝ) * h|) ≤
            Real.sqrt (N : ℝ) * (h / (N : ℝ) * 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdeg_sum_tot (by positivity)) (Real.sqrt_nonneg _)
        refine h1.trans (le_of_eq ?_)
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
        have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
        calc Real.sqrt (N : ℝ) * (h / (N : ℝ) * 6)
            = Real.sqrt (N : ℝ) * (h / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * 6) := by rw [hsqN]
          _ = 6 * h / Real.sqrt (N : ℝ) := by field_simp [ne_of_gt hsN_pos]
      have hAδ_l2 : vecL2Norm (A.mulVec δ) ≤ (scale * cSpecConst) ^ 2 * h * Real.sqrt (N : ℝ) + 6 * h / Real.sqrt (N : ℝ) := by
        have hsp : A.mulVec δ = (A - h • uniformProj N).mulVec δ + (h • uniformProj N).mulVec δ := by
          rw [← Matrix.add_mulVec, sub_add_cancel]
        rw [hsp]
        exact (vecL2Norm_add_le _ _).trans (add_le_add hEδ hPiδ)
      have hcs : ∑ x : Fin N, |∑ v : Fin N, leaveAdj P x v * δ v| ≤ Real.sqrt (N : ℝ) * vecL2Norm (A.mulVec δ) := by
        have h1 := abs_dotProduct_le_vecL2Norm (fun _ : Fin N => (1 : ℝ)) (fun x => |A.mulVec δ x|)
        have hL : ∑ x : Fin N, |∑ v : Fin N, leaveAdj P x v * δ v| =
            |dotProduct (fun _ : Fin N => (1 : ℝ)) (fun x => |A.mulVec δ x|)| := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg zero_le_one (abs_nonneg _))]
          unfold dotProduct; apply Finset.sum_congr rfl; intro x _; simp [A, Matrix.mulVec, dotProduct]
        have h1n : vecL2Norm (fun _ : Fin N => (1 : ℝ)) = Real.sqrt (N : ℝ) := by
          unfold vecL2Norm; simp
        have h2n : vecL2Norm (fun x => |A.mulVec δ x|) = vecL2Norm (A.mulVec δ) := by
          unfold vecL2Norm; simp_rw [sq_abs]
        rw [hL, ← h1n, ← h2n]; exact h1
      rw [← Finset.sum_div]
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
      have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      calc (N : ℝ)⁻¹ * ((∑ x : Fin N, |∑ v : Fin N, leaveAdj P x v * δ v|) / h)
          ≤ (N : ℝ)⁻¹ * ((Real.sqrt (N : ℝ) * vecL2Norm (A.mulVec δ)) / h) := by
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (le_of_lt hh_pos)) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ((Real.sqrt (N : ℝ) *
              ((scale * cSpecConst) ^ 2 * h * Real.sqrt (N : ℝ) + 6 * h / Real.sqrt (N : ℝ))) / h) := by
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAδ_l2 (Real.sqrt_nonneg _)) (le_of_lt hh_pos))
              (by positivity)
        _ = (scale * cSpecConst) ^ 2 + 6 / (N : ℝ) := by
            have hmul : Real.sqrt (N : ℝ) * ((scale * cSpecConst) ^ 2 * h * Real.sqrt (N : ℝ) + 6 * h / Real.sqrt (N : ℝ)) =
                (scale * cSpecConst) ^ 2 * h * (N : ℝ) + 6 * h := by
              rw [mul_add]
              have h1 : Real.sqrt (N : ℝ) * ((scale * cSpecConst) ^ 2 * h * Real.sqrt (N : ℝ)) =
                  (scale * cSpecConst) ^ 2 * h * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
              rw [h1, hsqN]; field_simp [ne_of_gt hsN_pos]
            rw [hmul]; field_simp [ne_of_gt hN_pos, ne_of_gt hh_pos]
        _ ≤ C3 ^ 2 + 6 := by
            have h6N : 6 / (N : ℝ) ≤ 6 := by rw [div_le_iff₀ hN_pos]; linarith
            have hc : (scale * cSpecConst) ^ 2 ≤ C3 ^ 2 := by
              dsimp only [C3]; nlinarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
            linarith
    have hsum := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun x _ => hZ_split x).trans_eq Finset.sum_add_distrib
    have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hN_pos))
    rw [mul_add] at havg
    linarith
  -- Bound `(1/N) ∑_x Z x^2 ≤ 2 h * havg_u2` by Cauchy-Schwarz on `|U_x| ≤ 2 h`:
  have hZ2_avg : (N : ℝ)⁻¹ * ∑ x : Fin N, Z x ^ 2 ≤
      2 * h * (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h) := by
    have hpt : ∀ x : Fin N, Z x ^ 2 ≤
        2 * h * ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
          (leaveGraph N P.1).Adj x (offRoot hN1 x a)), u_of x a ^ 2 := fun x => by
      let Sx := Finset.univ.filter (fun a : Fin (N - 1) => (leaveGraph N P.1).Adj x (offRoot hN1 x a))
      have hZx : Z x = ∑ a ∈ Sx, u_of x a := by
        dsimp only [Z, Sx]; rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro a _; unfold indU; split_ifs <;> simp
      have hcard : (Sx.card : ℝ) ≤ 2 * h := by
        have h1 : (Sx.card : ℝ) = ∑ a : Fin (N - 1), indU hN1 P x a := by
          dsimp only [Sx]; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _; unfold indU; split_ifs <;> simp
        rw [h1, hℓ_eq x]; exact hdeg_le x
      rw [hZx]
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq Sx (fun _ => (1 : ℝ)) (fun a => u_of x a)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs0
      exact hcs0.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, Z x ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, (2 * h * ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x a)), u_of x a ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ = 2 * h * ((N : ℝ)⁻¹ * ∑ x : Fin N, ∑ a ∈ Finset.univ.filter (fun a : Fin (N - 1) =>
            (leaveGraph N P.1).Adj x (offRoot hN1 x a)), u_of x a ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * h * (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h) :=
          mul_le_mul_of_nonneg_left havg_u2 (by positivity)
  constructor
  · -- Part 1: `(1/N) ∑_x |fbar x - 1|`:
    have hpt : ∀ x : Fin N, |fbar x - 1| ≤ 2 * |ubar x| + 2 / L * |Z x| := fun x => by
      have hsx := hsx_ge x
      have hsx_pos : 0 < ∑ a : Fin (N - 1), indS hN1 P x a := by linarith
      rw [hfbar_id x, abs_div, abs_of_pos hsx_pos]
      calc |L * ubar x - Z x| / (∑ a : Fin (N - 1), indS hN1 P x a)
          ≤ (L * |ubar x| + |Z x|) / (L / 2) := by
            have hnum : |L * ubar x - Z x| ≤ L * |ubar x| + |Z x| := by
              refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hL_pos]
            exact div_le_div₀ (by positivity) hnum (by positivity) hsx
        _ = 2 * |ubar x| + 2 / L * |Z x| := by field_simp [ne_of_gt hL_pos]
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, |fbar x - 1|
        ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, (2 * ((40 * C3 ^ 2 + 2) / h) + 2 / L * |Z x|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => (hpt x).trans ?_) (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left (hubar_le x) (by norm_num)) le_rfl
      _ = 2 * ((40 * C3 ^ 2 + 2) / h) + 2 / L * ((N : ℝ)⁻¹ * ∑ x : Fin N, |Z x|) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [ne_of_gt hN_pos]
      _ ≤ 2 * ((40 * C3 ^ 2 + 2) / h) + 2 / L * ((1000 * C3 ^ 3 + 672 * (j : ℝ)) + C3 ^ 2 + 6) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ_avg (by positivity))
      _ = (80 * C3 ^ 2 + 4) / h + (2 * (1000 * C3 ^ 3 + 672 * (j : ℝ)) + 2 * C3 ^ 2 + 12) / L := by ring
  · -- Part 2: `(1/N) ∑_x (fbar x - 1)^2`:
    have hpt : ∀ x : Fin N, (fbar x - 1) ^ 2 ≤ 8 * ubar x ^ 2 + 8 / L ^ 2 * Z x ^ 2 := fun x => by
      have hsx := hsx_ge x
      have hsx_pos : 0 < ∑ a : Fin (N - 1), indS hN1 P x a := by linarith
      rw [hfbar_id x, div_pow]
      have hnum : (L * ubar x - Z x) ^ 2 ≤ 2 * L ^ 2 * ubar x ^ 2 + 2 * Z x ^ 2 := by
        nlinarith [sq_nonneg (L * ubar x + Z x)]
      have hden : (L / 2) ^ 2 ≤ (∑ a : Fin (N - 1), indS hN1 P x a) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsx 2
      calc (L * ubar x - Z x) ^ 2 / (∑ a : Fin (N - 1), indS hN1 P x a) ^ 2
          ≤ (2 * L ^ 2 * ubar x ^ 2 + 2 * Z x ^ 2) / (L / 2) ^ 2 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 8 * ubar x ^ 2 + 8 / L ^ 2 * Z x ^ 2 := by field_simp [ne_of_gt hL_pos]; ring
    calc (N : ℝ)⁻¹ * ∑ x : Fin N, (fbar x - 1) ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, (8 * ((40 * C3 ^ 2 + 2) / h) ^ 2 + 8 / L ^ 2 * Z x ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => (hpt x).trans ?_) (by positivity)
          have hsq : ubar x ^ 2 ≤ ((40 * C3 ^ 2 + 2) / h) ^ 2 := by
            rw [← sq_abs (ubar x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hubar_le x) 2
          exact add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) le_rfl
      _ = 8 * ((40 * C3 ^ 2 + 2) / h) ^ 2 + 8 / L ^ 2 * ((N : ℝ)⁻¹ * ∑ x : Fin N, Z x ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [ne_of_gt hN_pos]
      _ ≤ 8 * ((40 * C3 ^ 2 + 2) / h) ^ 2 +
            8 / L ^ 2 * (2 * h * (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ2_avg (by positivity))
      _ = 8 * (40 * C3 ^ 2 + 2) ^ 2 / h ^ 2 +
            16 * h * (64 * C3 ^ 2 + 4 * (336 * (j : ℝ)) ^ 2 / h) / L ^ 2 := by ring

/-! ### 6. Enlarged-Range Asymptotic Threshold Helper (`enlarged_regime_params_of_large_N`) -/

set_option maxHeartbeats 800000 in
/-- Auxiliary lemma with opaque `j` for `enlarged_regime_params_of_large_N`. -/
private theorem enlarged_regime_params_aux {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (j : ℕ) (hj10_nat : 10 ≤ j) (hj_ge_κ : 200 / min κ₀ 1 ≤ (j : ℝ)) :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := ((N - 1 : ℕ) : ℝ)
      ∀ h : ℝ, (1 / 2 : ℝ) * (N : ℝ) ^ κ₀ ≤ h → h ≤ L / 8 →
        let h' : ℝ := h - 6 / (N : ℝ)
        -- Basic positivity and range bounds:
        1 ≤ h' ∧ h' ≤ L / 8 ∧ 1 ≤ h ∧ h ≤ (N : ℝ) ∧
        -- For BOTH `scale ∈ {1, 2}`:
        (∀ scale : ℝ, 1 ≤ scale → scale ≤ 2 →
          let C3 := scale * cSpecConst + 3
          let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
          let δ_W := 28 * C3 / Real.sqrt h
          let r_u := 42 * (j : ℝ) * η
          let Dstar := scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
          scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h ∧
          kDegConst * Real.sqrt (h' * Real.log (N : ℝ)) ≤ h' ∧
          C3 / Real.sqrt h ≤ 1 / 4 ∧
          2 * (j : ℝ) * (η + 2 * (C3 / Real.sqrt h)) ≤ 1 / 2 ∧
          Real.sqrt (N : ℝ) * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 ∧
          Real.sqrt L * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 ∧
          32 * (21 * (j : ℝ)) ^ 2 * η ≤ 1 ∧
          r_u ≤ 1 ∧
          δ_W ≤ 1 / 16 ∧
          δ_W ^ (j / 5) ≤ 1 / L ∧
          δ_W + 4 / h + 6 * r_u / h ≤ 1 / 8 ∧
          4 * (j : ℝ) * (δ_W * Real.sqrt (2 * h) / Real.sqrt (L / 2)) ^ 2 ≤ 1 / 4 ∧
          Dstar / h ≤ 1 + 2 * kLocConst ∧
          (j : ℝ) * r_u ≤ 1 / 8 ∧
          (δ_W + 4 / h + 6 * r_u / h) ^ (j - 1) ≤ 1 / L ^ 2 ∧
          (δ_W + 6 * r_u / h) ^ (j / 5) ≤ 1 / L) := by
  set κ := min κ₀ 1
  have hκ_pos : 0 < κ := lt_min hκ₀ zero_lt_one
  have hκ_le1 : κ ≤ 1 := min_le_right κ₀ 1
  have hκ_le : κ ≤ κ₀ := min_le_left κ₀ 1
  set q : ℝ := κ / 8
  have hq_pos : 0 < q := by positivity
  -- Constant `M` dominating all fixed constants depending on `j`, `cSpecConst`, `kDegConst`, `kLocConst`:
  set C3max : ℝ := 2 * cSpecConst + 3
  set Kmax : ℝ := 2 * kDegConst + 1
  obtain ⟨M, hM_ge, hM_big⟩ : ∃ M : ℝ, 1000 ≤ M ∧
      100000 * (j : ℝ) ^ 3 * (C3max + Kmax + kLocConst + 1) ^ 2 ≤ M :=
    ⟨max 1000 (100000 * (j : ℝ) ^ 3 * (C3max + Kmax + kLocConst + 1) ^ 2), le_max_left _ _, le_max_right _ _⟩
  -- Asymptotic inequalities from `log x = o(x^q)` and `x^q → ∞`:
  have hlog_ev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ q := by
    have h1 := (isLittleO_log_rpow_atTop hq_pos).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) q)] at hx
    exact hx
  have hpow_ev : ∀ᶠ x : ℝ in Filter.atTop, M ≤ x ^ q :=
    (tendsto_rpow_atTop hq_pos).eventually (Filter.eventually_ge_atTop M)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hlog_ev.and hpow_ev)
  refine ⟨max 1000 (Nat.ceil R₀), le_max_left _ _, ?_⟩
  intro N hN L h hh_lo hh_hi h'
  have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1000 _).trans hN
  have hNR₀ : R₀ ≤ (N : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast (le_max_right 1000 _).trans hN)
  obtain ⟨hlogN, hMq⟩ := hR₀ (N : ℝ) hNR₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hL_pos : 0 < L := by dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  have hL_le_N : L ≤ (N : ℝ) := by dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  have hL_ge : (N : ℝ) / 2 ≤ L := by dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  have hNq_pos : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hN_pos q
  -- Lower bound on `h`: `(1/2) N^{8q} ≤ (1/2) N^{κ₀} ≤ h`, and `N^q ≥ M ≥ 1000`:
  have hN8q_eq : (N : ℝ) ^ κ = ((N : ℝ) ^ q) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    congr 1; dsimp only [q]; ring
  have hN8q_le : (N : ℝ) ^ κ ≤ (N : ℝ) ^ κ₀ := Real.rpow_le_rpow_of_exponent_le hN_ge1 hκ_le
  have hh_ge_q8 : (1 / 2 : ℝ) * ((N : ℝ) ^ q) ^ 8 ≤ h := by
    calc (1 / 2 : ℝ) * ((N : ℝ) ^ q) ^ 8 = (1 / 2 : ℝ) * (N : ℝ) ^ κ := by rw [hN8q_eq]
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ κ₀ := mul_le_mul_of_nonneg_left hN8q_le (by norm_num)
      _ ≤ h := hh_lo
  have hM2_le : M ^ 2 ≤ ((N : ℝ) ^ q) ^ 2 := pow_le_pow_left₀ (by linarith) hMq 2
  have hM4_le : M ^ 4 ≤ ((N : ℝ) ^ q) ^ 4 := pow_le_pow_left₀ (by linarith) hMq 4
  have hh_ge_M4 : M ^ 4 ≤ h := by
    have hq4 : 2 ≤ ((N : ℝ) ^ q) ^ 4 := by
      have : (1000 : ℝ) ^ 4 ≤ ((N : ℝ) ^ q) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith
    have h1 : (1 / 2 : ℝ) * ((N : ℝ) ^ q) ^ 8 = (((N : ℝ) ^ q) ^ 4 / 2) * ((N : ℝ) ^ q) ^ 4 := by ring
    nlinarith
  have hh_ge1 : 1 ≤ h := by
    have : (1000 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM_ge 4
    linarith
  have hh'_ge : h / 2 ≤ h' := by
    dsimp only [h']
    have h6N : 6 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
    have : (1000 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM_ge 4
    linarith
  have hh'_ge1 : 1 ≤ h' := by
    have : (1000 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM_ge 4
    linarith
  have hh'_le : h' ≤ L / 8 := by dsimp only [h']; linarith [show (0 : ℝ) < 6 / (N : ℝ) by positivity]
  have hh_le_N : h ≤ (N : ℝ) := by linarith
  refine ⟨hh'_ge1, hh'_le, hh_ge1, hh_le_N, ?_⟩
  intro scale hsc1 hsc2 C3 η δ_W r_u Dstar
  have hC3_pos : 0 < C3 := by dsimp only [C3]; linarith [show 0 < scale * cSpecConst by positivity [cSpecConst_pos]]
  have hC3_le : C3 ≤ C3max := by dsimp only [C3, C3max]; nlinarith [cSpecConst_pos]
  have hK_pos : 0 < scale * kDegConst + 1 := by
    have hkD : 0 < kDegConst := by unfold kDegConst; have := bernsteinConst_pos; positivity
    positivity
  have hK_le : scale * kDegConst + 1 ≤ Kmax := by
    have hkD : 0 < kDegConst := by unfold kDegConst; have := bernsteinConst_pos; positivity
    dsimp only [Kmax]; nlinarith
  have hj10 : (10 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10_nat
  have hS_ge1 : 1 ≤ C3max + Kmax + kLocConst + 1 := by
    have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
    linarith [hC3_le, hK_le]
  have hC3_M : 100000 * (j : ℝ) ^ 3 * C3 ≤ M := by
    have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
    have h1 : C3 ≤ (C3max + Kmax + kLocConst + 1) ^ 2 := by
      have h0 : C3 ≤ C3max + Kmax + kLocConst + 1 := by linarith [hC3_le, hK_le]
      calc C3 ≤ (C3max + Kmax + kLocConst + 1) * 1 := by linarith
        _ ≤ (C3max + Kmax + kLocConst + 1) * (C3max + Kmax + kLocConst + 1) :=
            mul_le_mul_of_nonneg_left hS_ge1 (by linarith)
        _ = (C3max + Kmax + kLocConst + 1) ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hM_big
  have hK_M : 100000 * (j : ℝ) ^ 3 * (scale * kDegConst + 1) ≤ M := by
    have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
    have h1 : scale * kDegConst + 1 ≤ (C3max + Kmax + kLocConst + 1) ^ 2 := by
      have h0 : scale * kDegConst + 1 ≤ C3max + Kmax + kLocConst + 1 := by linarith [hC3_le, hK_le]
      calc scale * kDegConst + 1 ≤ (C3max + Kmax + kLocConst + 1) * 1 := by linarith
        _ ≤ (C3max + Kmax + kLocConst + 1) * (C3max + Kmax + kLocConst + 1) :=
            mul_le_mul_of_nonneg_left hS_ge1 (by linarith)
        _ = (C3max + Kmax + kLocConst + 1) ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hM_big
  have hL_M : 100000 * kLocConst ≤ M := by
    have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
    have h1 : kLocConst ≤ (C3max + Kmax + kLocConst + 1) ^ 2 := by
      have h0 : kLocConst ≤ C3max + Kmax + kLocConst + 1 := by linarith [hC3_le, hK_le]
      calc kLocConst ≤ (C3max + Kmax + kLocConst + 1) * 1 := by linarith
        _ ≤ (C3max + Kmax + kLocConst + 1) * (C3max + Kmax + kLocConst + 1) :=
            mul_le_mul_of_nonneg_left hS_ge1 (by linarith)
        _ = (C3max + Kmax + kLocConst + 1) ^ 2 := by ring
    have h2 : (1 : ℝ) ≤ (j : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ (j : ℝ)) 3
      simpa using this
    calc 100000 * kLocConst = 100000 * 1 * kLocConst := by ring
      _ ≤ 100000 * (j : ℝ) ^ 3 * (C3max + Kmax + kLocConst + 1) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 hkL (by positivity)
      _ ≤ M := hM_big
  -- Sharp upper bounds on `1 / √h` and `√(log N / h)` in terms of `N^q`:
  have hinv_sh : 1 / Real.sqrt h ≤ 2 / ((N : ℝ) ^ q) ^ 4 := by
    have h1 : ((N : ℝ) ^ q) ^ 4 / 2 ≤ Real.sqrt h := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((N : ℝ) ^ q) ^ 4 / 2)]
      apply Real.sqrt_le_sqrt
      calc (((N : ℝ) ^ q) ^ 4 / 2) ^ 2 = (1 / 4 : ℝ) * ((N : ℝ) ^ q) ^ 8 := by ring
        _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ q) ^ 8 := by nlinarith [pow_nonneg (le_of_lt hNq_pos) 8]
        _ ≤ h := hh_ge_q8
    have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ hsh_pos (by positivity)]
    linarith
  have hlog_div_h : Real.log (N : ℝ) / h ≤ 2 / ((N : ℝ) ^ q) ^ 7 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    calc Real.log (N : ℝ) * ((N : ℝ) ^ q) ^ 7
        ≤ (N : ℝ) ^ q * ((N : ℝ) ^ q) ^ 7 := mul_le_mul_of_nonneg_right hlogN (by positivity)
      _ = 2 * ((1 / 2 : ℝ) * ((N : ℝ) ^ q) ^ 8) := by ring
      _ ≤ 2 * h := by linarith
  have hsqrt_log_h : Real.sqrt (Real.log (N : ℝ) / h) ≤ 2 / ((N : ℝ) ^ q) ^ 3 := by
    have h1 : Real.log (N : ℝ) / h ≤ (2 / ((N : ℝ) ^ q) ^ 3) ^ 2 := by
      refine hlog_div_h.trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hq1 : (1 : ℝ) ≤ (N : ℝ) ^ q := by linarith
      calc 2 * (((N : ℝ) ^ q) ^ 3) ^ 2 = 2 * ((N : ℝ) ^ q) ^ 6 := by ring
        _ ≤ 4 * ((N : ℝ) ^ q) ^ 6 * (N : ℝ) ^ q := by
            nlinarith [pow_nonneg (le_of_lt hNq_pos) 6]
        _ = 2 ^ 2 * ((N : ℝ) ^ q) ^ 7 := by ring
    calc Real.sqrt (Real.log (N : ℝ) / h)
        ≤ Real.sqrt ((2 / ((N : ℝ) ^ q) ^ 3) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 / ((N : ℝ) ^ q) ^ 3 := Real.sqrt_sq (by positivity)
  -- Key smallness bounds: `η ≤ 1 / (50000 * j^3)`, `C3 / √h ≤ 1 / (50000 * j^3)`, `δ_W ≤ 1 / (N^q)^3`:
  have hη_small : η ≤ 1 / (50000 * (j : ℝ) ^ 3) := by
    dsimp only [η]
    calc (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
        ≤ (scale * kDegConst + 1) * (2 / ((N : ℝ) ^ q) ^ 3) :=
          mul_le_mul_of_nonneg_left hsqrt_log_h (le_of_lt hK_pos)
      _ ≤ (M / (100000 * (j : ℝ) ^ 3)) * (2 / M ^ 3) := by
          have h1 : scale * kDegConst + 1 ≤ M / (100000 * (j : ℝ) ^ 3) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have h2 : 2 / ((N : ℝ) ^ q) ^ 3 ≤ 2 / M ^ 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by linarith) hMq 3)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 / (100000 * (j : ℝ) ^ 3 * M ^ 2) := by
          have hM0 : M ≠ 0 := by linarith
          calc (M / (100000 * (j : ℝ) ^ 3)) * (2 / M ^ 3)
              = (M / M) * (2 / (100000 * (j : ℝ) ^ 3 * M ^ 2)) := by ring
            _ = 2 / (100000 * (j : ℝ) ^ 3 * M ^ 2) := by rw [div_self hM0, one_mul]
      _ ≤ 1 / (50000 * (j : ℝ) ^ 3) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hM2 : (1 : ℝ) ≤ M ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ M) 2
            simpa using this
          have hj3 : (0 : ℝ) < (j : ℝ) ^ 3 := by positivity
          have := mul_le_mul_of_nonneg_left hM2 (show (0 : ℝ) ≤ 100000 * (j : ℝ) ^ 3 by positivity)
          linarith
  have hC3sh_Nq : C3 / Real.sqrt h ≤ 1 / (50 * ((N : ℝ) ^ q) ^ 3) := by
    calc C3 / Real.sqrt h = C3 * (1 / Real.sqrt h) := by ring
      _ ≤ C3 * (2 / ((N : ℝ) ^ q) ^ 4) := mul_le_mul_of_nonneg_left hinv_sh (le_of_lt hC3_pos)
      _ ≤ (M / 100000) * (2 / ((N : ℝ) ^ q) ^ 4) := by
          have h1 : C3 ≤ M / 100000 := by
            have hj3 : (1 : ℝ) ≤ (j : ℝ) ^ 3 := by
              have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ (j : ℝ)) 3
              simpa using this
            have := mul_le_mul_of_nonneg_right hj3 (show (0 : ℝ) ≤ 100000 * C3 by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((N : ℝ) ^ q / 100000) * (2 / ((N : ℝ) ^ q) ^ 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMq (by norm_num)) (by positivity)
      _ = 1 / (50000 * ((N : ℝ) ^ q) ^ 3) := by field_simp [ne_of_gt hNq_pos]; ring
      _ ≤ 1 / (50 * ((N : ℝ) ^ q) ^ 3) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [pow_pos hNq_pos 3])
  have hC3sh_small : C3 / Real.sqrt h ≤ 1 / (50000 * (j : ℝ) ^ 3) := by
    calc C3 / Real.sqrt h = C3 * (1 / Real.sqrt h) := by ring
      _ ≤ C3 * (2 / ((N : ℝ) ^ q) ^ 4) := mul_le_mul_of_nonneg_left hinv_sh (le_of_lt hC3_pos)
      _ ≤ (M / (100000 * (j : ℝ) ^ 3)) * (2 / M ^ 4) := by
          have h1 : C3 ≤ M / (100000 * (j : ℝ) ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith
          have h2 : 2 / ((N : ℝ) ^ q) ^ 4 ≤ 2 / M ^ 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hM4_le
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 / (100000 * (j : ℝ) ^ 3 * M ^ 3) := by
          have hM0 : M ≠ 0 := by linarith
          calc (M / (100000 * (j : ℝ) ^ 3)) * (2 / M ^ 4)
              = (M / M) * (2 / (100000 * (j : ℝ) ^ 3 * M ^ 3)) := by ring
            _ = 2 / (100000 * (j : ℝ) ^ 3 * M ^ 3) := by rw [div_self hM0, one_mul]
      _ ≤ 1 / (50000 * (j : ℝ) ^ 3) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hM3 : (1 : ℝ) ≤ M ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ M) 3
            simpa using this
          have := mul_le_mul_of_nonneg_left hM3 (show (0 : ℝ) ≤ 100000 * (j : ℝ) ^ 3 by positivity)
          linarith
  have hδW_Nq : δ_W ≤ 1 / ((N : ℝ) ^ q) ^ 3 := by
    dsimp only [δ_W]
    calc 28 * C3 / Real.sqrt h = 28 * (C3 / Real.sqrt h) := by ring
      _ ≤ 28 * (1 / (50 * ((N : ℝ) ^ q) ^ 3)) := mul_le_mul_of_nonneg_left hC3sh_Nq (by norm_num)
      _ ≤ 1 / ((N : ℝ) ^ q) ^ 3 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hNq_pos 3]
  -- Precomputed polynomial comparisons for `j ≥ 10` (avoids calling `nlinarith` in large context):
  have hj3_ge : (1000 : ℝ) ≤ (j : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hj10 3
    linarith [show (10 : ℝ) ^ 3 = 1000 by norm_num]
  have hj2_le_j3 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (j : ℝ)) (sq_nonneg (j : ℝ))
    linarith [show (j : ℝ) ^ 2 * (j : ℝ) = (j : ℝ) ^ 3 by ring]
  have hj_le_j3 : (j : ℝ) ≤ (j : ℝ) ^ 3 := by
    have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (j : ℝ)) (by positivity : (0 : ℝ) ≤ (j : ℝ))
      linarith [show (j : ℝ) * (j : ℝ) = (j : ℝ) ^ 2 by ring]
    linarith
  have hsq_heq : Real.sqrt (h * Real.log (N : ℝ)) = h * Real.sqrt (Real.log (N : ℝ) / h) := by
    rw [Real.sqrt_div (Real.log_nonneg hN_ge1), Real.sqrt_mul (by linarith)]
    have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by linarith)
    field_simp [ne_of_gt hsh_pos]
    rw [Real.sq_sqrt (by linarith)]; ring
  -- Now verify all 16 conjuncts cleanly!
  have h1 : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h := by
    rw [hsq_heq]
    have hle1 : (scale * kDegConst) * Real.sqrt (Real.log (N : ℝ) / h) ≤ 1 := by
      have h0 : (scale * kDegConst) * Real.sqrt (Real.log (N : ℝ) / h) ≤ η := by
        dsimp only [η]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      exact h0.trans (hη_small.trans (div_le_one_of_le₀ (by linarith) (by positivity)))
    calc scale * kDegConst * (h * Real.sqrt (Real.log (N : ℝ) / h))
        = h * (scale * kDegConst * Real.sqrt (Real.log (N : ℝ) / h)) := by ring
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left hle1 (by linarith)
      _ = h := mul_one h
  have h2 : kDegConst * Real.sqrt (h' * Real.log (N : ℝ)) ≤ h' := by
    have h1' : kDegConst * Real.sqrt (h' * Real.log (N : ℝ)) ≤
        scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) := by
      have hkD : 0 < kDegConst := by unfold kDegConst; have := bernsteinConst_pos; positivity
      have hsq : Real.sqrt (h' * Real.log (N : ℝ)) ≤ Real.sqrt (h * Real.log (N : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by dsimp only [h']; linarith [show (0 : ℝ) < 6 / (N : ℝ) by positivity])
          (Real.log_nonneg hN_ge1))
      have hk_le : kDegConst ≤ scale * kDegConst := by
        simpa using mul_le_mul_of_nonneg_right hsc1 (le_of_lt hkD)
      exact mul_le_mul hk_le hsq (Real.sqrt_nonneg _) (by positivity)
    have hle2 : (scale * kDegConst) * Real.sqrt (Real.log (N : ℝ) / h) ≤ 1 / 2 := by
      have h0 : (scale * kDegConst) * Real.sqrt (Real.log (N : ℝ) / h) ≤ η := by
        dsimp only [η]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      exact h0.trans (hη_small.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
    have hhalf : scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h / 2 := by
      rw [hsq_heq]
      calc scale * kDegConst * (h * Real.sqrt (Real.log (N : ℝ) / h))
          = h * (scale * kDegConst * Real.sqrt (Real.log (N : ℝ) / h)) := by ring
        _ ≤ h * (1 / 2) := mul_le_mul_of_nonneg_left hle2 (by linarith)
        _ = h / 2 := by ring
    linarith
  have h3 : C3 / Real.sqrt h ≤ 1 / 4 :=
    hC3sh_small.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have h4 : 2 * (j : ℝ) * (η + 2 * (C3 / Real.sqrt h)) ≤ 1 / 2 := by
    have hsum : η + 2 * (C3 / Real.sqrt h) ≤ 3 / (50000 * (j : ℝ) ^ 3) := by
      have h1' : 1 / (50000 * (j : ℝ) ^ 3) + 2 * (1 / (50000 * (j : ℝ) ^ 3)) = 3 / (50000 * (j : ℝ) ^ 3) := by ring
      linarith
    have hbd : 2 * (j : ℝ) * (3 / (50000 * (j : ℝ) ^ 3)) ≤ 1 / 2 := by
      rw [show 2 * (j : ℝ) * (3 / (50000 * (j : ℝ) ^ 3)) = 6 * (j : ℝ) / (50000 * (j : ℝ) ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hbd
  -- Tail powers `(2 * C3 / √h)^(2j)` and `δ_W^(j/5)`:
  have htail_base : 2 * (C3 / Real.sqrt h) ≤ 1 / ((N : ℝ) ^ q) ^ 3 := by
    calc 2 * (C3 / Real.sqrt h) ≤ 2 * (1 / (50 * ((N : ℝ) ^ q) ^ 3)) :=
          mul_le_mul_of_nonneg_left hC3sh_Nq (by norm_num)
      _ ≤ 1 / ((N : ℝ) ^ q) ^ 3 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [pow_pos hNq_pos 3]
  have htailN : Real.sqrt (N : ℝ) * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 := by
    have hexp : 1 ≤ 3 * q * (2 * (j : ℝ)) := by
      have hj_ge : 200 / κ ≤ (j : ℝ) := hj_ge_κ
      dsimp only [q]
      have : 200 ≤ (j : ℝ) * κ := (div_le_iff₀ hκ_pos).mp hj_ge
      linarith
    have hpow_le : (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ (N : ℝ) ^ (- (3 * q * (2 * (j : ℝ)))) := by
      calc (2 * (C3 / Real.sqrt h)) ^ (2 * j)
          ≤ (1 / ((N : ℝ) ^ q) ^ 3) ^ (2 * j) := pow_le_pow_left₀ (by positivity) htail_base (2 * j)
        _ = ((N : ℝ) ^ (3 * q * (2 * (j : ℝ))))⁻¹ := by
            rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
            congr 2; push_cast; ring
        _ = (N : ℝ) ^ (-(3 * q * (2 * (j : ℝ)))) := (Real.rpow_neg (le_of_lt hN_pos) _).symm
    have hrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    calc Real.sqrt (N : ℝ) * (2 * (C3 / Real.sqrt h)) ^ (2 * j)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 * q * (2 * (j : ℝ)))) := by
          rw [hrt]; exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (le_of_lt hN_pos) _)
      _ = (N : ℝ) ^ ((1 / 2 : ℝ) + -(3 * q * (2 * (j : ℝ)))) := (Real.rpow_add hN_pos _ _).symm
      _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have htailL : Real.sqrt L * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hL_le_N) (by positivity)).trans htailN
  have hcontr : 32 * (21 * (j : ℝ)) ^ 2 * η ≤ 1 := by
    calc 32 * (21 * (j : ℝ)) ^ 2 * η
        ≤ 32 * (21 * (j : ℝ)) ^ 2 * (1 / (50000 * (j : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hη_small (by positivity)
      _ = 14112 * (j : ℝ) ^ 2 / (50000 * (j : ℝ) ^ 3) := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hru1 : r_u ≤ 1 := by
    dsimp only [r_u]
    calc 42 * (j : ℝ) * η ≤ 42 * (j : ℝ) * (1 / (50000 * (j : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hη_small (by positivity)
      _ = 42 * (j : ℝ) / (50000 * (j : ℝ) ^ 3) := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hδW_16 : δ_W ≤ 1 / 16 := by
    refine hδW_Nq.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ^ 3 ≤ ((N : ℝ) ^ q) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith
  have hδW_mix : δ_W ^ (j / 5) ≤ 1 / L := by
    have hexp : 2 ≤ 3 * q * ((j / 5 : ℕ) : ℝ) := by
      have hj_ge : 200 / κ ≤ (j : ℝ) := hj_ge_κ
      have hdiv5 : (j : ℝ) / 5 - 1 ≤ ((j / 5 : ℕ) : ℝ) := by
        have h1 : j < 5 * (j / 5) + 5 := by omega
        have h1' : (j : ℝ) < 5 * ((j / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast h1
        linarith
      dsimp only [q]
      have h200 : 200 ≤ (j : ℝ) * κ := (div_le_iff₀ hκ_pos).mp hj_ge
      have hmul := mul_le_mul_of_nonneg_right hdiv5 (le_of_lt hκ_pos)
      have h39 : 39 ≤ ((j / 5 : ℕ) : ℝ) * κ := by linarith
      linarith
    calc δ_W ^ (j / 5)
        ≤ (1 / ((N : ℝ) ^ q) ^ 3) ^ (j / 5) := pow_le_pow_left₀ (by dsimp only [δ_W]; positivity) hδW_Nq (j / 5)
      _ = ((N : ℝ) ^ (3 * q * ((j / 5 : ℕ) : ℝ)))⁻¹ := by
          rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
          congr 2; push_cast; ring
      _ ≤ ((N : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [inv_le_inv₀ (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos hN_pos _)]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp
      _ ≤ 1 / L := by
          rw [one_div, inv_le_inv₀ (Real.rpow_pos_of_pos hN_pos _) hL_pos]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hN_ge1 (le_of_lt hN_pos); linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
          linarith
  have hβ_le : δ_W + 4 / h + 6 * r_u / h ≤ 1 / 8 := by
    have h4h : 4 / h ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have : (1000 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM_ge 4
      linarith
    have h6ru : 6 * r_u / h ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have : (1000 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM_ge 4
      linarith
    linarith
  have hγ_small : 4 * (j : ℝ) * (δ_W * Real.sqrt (2 * h) / Real.sqrt (L / 2)) ^ 2 ≤ 1 / 4 := by
    have hsq : (δ_W * Real.sqrt (2 * h) / Real.sqrt (L / 2)) ^ 2 = δ_W ^ 2 * (2 * h / (L / 2)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    rw [hsq]
    have h2hL : 2 * h / (L / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hδ_sq : δ_W ^ 2 ≤ (1 / (100 * (j : ℝ))) := by
      have hδ_j : δ_W ≤ 1 / (100 * (j : ℝ)) := by
        dsimp only [δ_W]
        calc 28 * C3 / Real.sqrt h = 28 * (C3 / Real.sqrt h) := by ring
          _ ≤ 28 * (1 / (50000 * (j : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hC3sh_small (by norm_num)
          _ ≤ 1 / (100 * (j : ℝ)) := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
      have hδ_nn : 0 ≤ δ_W := by dsimp only [δ_W]; positivity
      calc δ_W ^ 2 = δ_W * δ_W := by ring
        _ ≤ 1 * (1 / (100 * (j : ℝ))) := mul_le_mul (by linarith) hδ_j hδ_nn (by norm_num)
        _ = 1 / (100 * (j : ℝ)) := one_mul _
    calc 4 * (j : ℝ) * (δ_W ^ 2 * (2 * h / (L / 2)))
        ≤ 4 * (j : ℝ) * ((1 / (100 * (j : ℝ))) * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hδ_sq h2hL (by positivity) (by positivity)) (by positivity)
      _ = 4 / 100 := by field_simp [show (j : ℝ) ≠ 0 by linarith]
      _ ≤ 1 / 4 := by norm_num
  have hDstar_le : Dstar / h ≤ 1 + 2 * kLocConst := by
    dsimp only [Dstar]
    have hkL : 0 ≤ kLocConst := by unfold kLocConst; norm_num
    have hterm1 : scale * kLocConst * (Real.log (N : ℝ) / h) ≤ 1 := by
      have hsc_k : scale * kLocConst ≤ 2 * kLocConst := mul_le_mul_of_nonneg_right hsc2 hkL
      have h1 : scale * kLocConst ≤ M / 50000 := by linarith
      calc scale * kLocConst * (Real.log (N : ℝ) / h)
          ≤ (M / 50000) * (2 / ((N : ℝ) ^ q) ^ 7) :=
            mul_le_mul h1 hlog_div_h (by positivity [Real.log_nonneg hN_ge1]) (by positivity)
        _ ≤ (M / 50000) * (2 / M ^ 7) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ (by linarith) hMq 7)) (by positivity)
        _ = 1 / (25000 * M ^ 6) := by field_simp [show M ≠ 0 by linarith]; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ M ^ 6 := by
              have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ M) 6
              simpa using this
            linarith
    have hterm2 : scale * kLocConst * (h / (N : ℝ)) ≤ 2 * kLocConst := by
      have hhN : h / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
      have hsc_k : scale * kLocConst ≤ 2 * kLocConst := mul_le_mul_of_nonneg_right hsc2 hkL
      calc scale * kLocConst * (h / (N : ℝ)) ≤ (2 * kLocConst) * 1 :=
            mul_le_mul hsc_k hhN (by positivity) (by positivity)
        _ = 2 * kLocConst := mul_one _
    have hsp : scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ)) / h =
        scale * kLocConst * (Real.log (N : ℝ) / h) + scale * kLocConst * (h / (N : ℝ)) := by
      field_simp [ne_of_gt (by linarith : 0 < h), ne_of_gt hN_pos]
    rw [hsp]; linarith
  have hjru : (j : ℝ) * r_u ≤ 1 / 8 := by
    dsimp only [r_u]
    calc (j : ℝ) * (42 * (j : ℝ) * η)
        ≤ (j : ℝ) * (42 * (j : ℝ) * (1 / (50000 * (j : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_small (by positivity)) (by positivity)
      _ = 42 * (j : ℝ) ^ 2 / (50000 * (j : ℝ) ^ 3) := by ring
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hβ_pow : (δ_W + 4 / h + 6 * r_u / h) ^ (j - 1) ≤ 1 / L ^ 2 := by
    have h4h_Nq : 4 / h + 6 * r_u / h ≤ 1 / ((N : ℝ) ^ q) ^ 3 := by
      have h10 : 4 / h + 6 * r_u / h ≤ 10 / h := by
        have : 6 * r_u ≤ 6 := by linarith
        have := div_le_div_of_nonneg_right this (le_of_lt (by linarith : 0 < h))
        linarith [show 4 / h + 6 / h = 10 / h by ring]
      refine h10.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have hq5 : 20 ≤ ((N : ℝ) ^ q) ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) (by linarith : (1000 : ℝ) ≤ (N : ℝ) ^ q) 5
        linarith [show (1000 : ℝ) ^ 5 = 1000000000000000 by norm_num]
      calc 10 * ((N : ℝ) ^ q) ^ 3 = (20 * ((N : ℝ) ^ q) ^ 3) / 2 := by ring
        _ ≤ (((N : ℝ) ^ q) ^ 5 * ((N : ℝ) ^ q) ^ 3) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq5 (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * ((N : ℝ) ^ q) ^ 8 := by ring
        _ ≤ h := hh_ge_q8
        _ = 1 * h := (one_mul h).symm
    have hbase : δ_W + 4 / h + 6 * r_u / h ≤ 1 / ((N : ℝ) ^ q) ^ 2 := by
      have h2 : 2 / ((N : ℝ) ^ q) ^ 3 ≤ 1 / ((N : ℝ) ^ q) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hq2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ (N : ℝ) ^ q) (pow_nonneg (le_of_lt hNq_pos) 2)
        linarith [show ((N : ℝ) ^ q) ^ 2 * (N : ℝ) ^ q = ((N : ℝ) ^ q) ^ 3 by ring]
      linarith [show 1 / ((N : ℝ) ^ q) ^ 3 + 1 / ((N : ℝ) ^ q) ^ 3 = 2 / ((N : ℝ) ^ q) ^ 3 by ring]
    have hexp : 4 ≤ 2 * q * ((j - 1 : ℕ) : ℝ) := by
      have h200 : 200 ≤ (j : ℝ) * κ := (div_le_iff₀ hκ_pos).mp hj_ge_κ
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      dsimp only [q]; rw [hj1]; linarith
    calc (δ_W + 4 / h + 6 * r_u / h) ^ (j - 1)
        ≤ (1 / ((N : ℝ) ^ q) ^ 2) ^ (j - 1) :=
          pow_le_pow_left₀ (by dsimp only [δ_W, r_u, η]; positivity [cSpecConst_pos, hK_pos]) hbase (j - 1)
      _ = ((N : ℝ) ^ (2 * q * ((j - 1 : ℕ) : ℝ)))⁻¹ := by
          rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
          congr 2; push_cast; ring
      _ ≤ ((N : ℝ) ^ (4 : ℝ))⁻¹ := by
          rw [inv_le_inv₀ (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos hN_pos _)]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp
      _ ≤ 1 / L ^ 2 := by
          rw [one_div, inv_le_inv₀ (Real.rpow_pos_of_pos hN_pos _) (by positivity)]
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h1 : L ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hL_pos) hL_le_N 2
          have h2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN_ge1 (by norm_num)
          linarith
  have hδr_mix : (δ_W + 6 * r_u / h) ^ (j / 5) ≤ 1 / L := by
    have h6ru_Nq : 6 * r_u / h ≤ 1 / ((N : ℝ) ^ q) ^ 3 := by
      have h6 : 6 * r_u / h ≤ 6 / h := div_le_div_of_nonneg_right (by linarith) (le_of_lt (by linarith : 0 < h))
      refine h6.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have hq5 : 12 ≤ ((N : ℝ) ^ q) ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) (by linarith : (1000 : ℝ) ≤ (N : ℝ) ^ q) 5
        linarith [show (1000 : ℝ) ^ 5 = 1000000000000000 by norm_num]
      calc 6 * ((N : ℝ) ^ q) ^ 3 = (12 * ((N : ℝ) ^ q) ^ 3) / 2 := by ring
        _ ≤ (((N : ℝ) ^ q) ^ 5 * ((N : ℝ) ^ q) ^ 3) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq5 (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * ((N : ℝ) ^ q) ^ 8 := by ring
        _ ≤ h := hh_ge_q8
        _ = 1 * h := (one_mul h).symm
    have hbase : δ_W + 6 * r_u / h ≤ 1 / ((N : ℝ) ^ q) ^ 2 := by
      have h2 : 2 / ((N : ℝ) ^ q) ^ 3 ≤ 1 / ((N : ℝ) ^ q) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hq2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ (N : ℝ) ^ q) (pow_nonneg (le_of_lt hNq_pos) 2)
        linarith [show ((N : ℝ) ^ q) ^ 2 * (N : ℝ) ^ q = ((N : ℝ) ^ q) ^ 3 by ring]
      linarith [show 1 / ((N : ℝ) ^ q) ^ 3 + 1 / ((N : ℝ) ^ q) ^ 3 = 2 / ((N : ℝ) ^ q) ^ 3 by ring]
    have hexp : 2 ≤ 2 * q * ((j / 5 : ℕ) : ℝ) := by
      have hdiv5 : (j : ℝ) / 5 - 1 ≤ ((j / 5 : ℕ) : ℝ) := by
        have h1 : j < 5 * (j / 5) + 5 := by omega
        have h1' : (j : ℝ) < 5 * ((j / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast h1
        linarith
      dsimp only [q]
      have h200 : 200 ≤ (j : ℝ) * κ := (div_le_iff₀ hκ_pos).mp hj_ge_κ
      have hmul := mul_le_mul_of_nonneg_right hdiv5 (le_of_lt hκ_pos)
      have h39 : 39 ≤ ((j / 5 : ℕ) : ℝ) * κ := by linarith
      linarith
    calc (δ_W + 6 * r_u / h) ^ (j / 5)
        ≤ (1 / ((N : ℝ) ^ q) ^ 2) ^ (j / 5) :=
          pow_le_pow_left₀ (by dsimp only [δ_W, r_u, η]; positivity [cSpecConst_pos, hK_pos]) hbase (j / 5)
      _ = ((N : ℝ) ^ (2 * q * ((j / 5 : ℕ) : ℝ)))⁻¹ := by
          rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
          congr 2; push_cast; ring
      _ ≤ ((N : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [inv_le_inv₀ (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos hN_pos _)]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp
      _ ≤ 1 / L := by
          rw [one_div, inv_le_inv₀ (Real.rpow_pos_of_pos hN_pos _) hL_pos]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hN_ge1 (le_of_lt hN_pos); linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
          linarith
  exact ⟨h1, h2, h3, h4, htailN, htailL, hcontr, hru1, hδW_16, hδW_mix, hβ_le, hγ_small, hDstar_le, hjru,
    hβ_pow, hδr_mix⟩

/-- For any fixed `κ₀ > 0`, choosing `j := max 10 ⌈200 / min κ₀ 1⌉₊`, there exists `N₀ ≥ 1000`
    such that for ALL `N ≥ N₀` and ALL `h` in the enlarged range `(1/2) N^{κ₀} ≤ h ≤ (N - 1)/8`,
    EVERY threshold inequality needed by `prop_A13_ambient_sinkhorn`, `lemma_A14_root_free`,
    `prop_A17_*`, `prop_A18_*`, and `prop_4_1_typical_event_tail` holds simultaneously for BOTH
    `scale = 1` and `scale = 2` (and for `h' = h - 6 / N`)! -/
theorem enlarged_regime_params_of_large_N {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    let j : ℕ := max 10 (Nat.ceil (200 / min κ₀ 1))
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := ((N - 1 : ℕ) : ℝ)
      ∀ h : ℝ, (1 / 2 : ℝ) * (N : ℝ) ^ κ₀ ≤ h → h ≤ L / 8 →
        let h' : ℝ := h - 6 / (N : ℝ)
        1 ≤ h' ∧ h' ≤ L / 8 ∧ 1 ≤ h ∧ h ≤ (N : ℝ) ∧
        (∀ scale : ℝ, 1 ≤ scale → scale ≤ 2 →
          let C3 := scale * cSpecConst + 3
          let η := (scale * kDegConst + 1) * Real.sqrt (Real.log (N : ℝ) / h)
          let δ_W := 28 * C3 / Real.sqrt h
          let r_u := 42 * (j : ℝ) * η
          let Dstar := scale * kLocConst * (Real.log (N : ℝ) + h ^ 2 / (N : ℝ))
          scale * kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h ∧
          kDegConst * Real.sqrt (h' * Real.log (N : ℝ)) ≤ h' ∧
          C3 / Real.sqrt h ≤ 1 / 4 ∧
          2 * (j : ℝ) * (η + 2 * (C3 / Real.sqrt h)) ≤ 1 / 2 ∧
          Real.sqrt (N : ℝ) * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 ∧
          Real.sqrt L * (2 * (C3 / Real.sqrt h)) ^ (2 * j) ≤ 1 ∧
          32 * (21 * (j : ℝ)) ^ 2 * η ≤ 1 ∧
          r_u ≤ 1 ∧
          δ_W ≤ 1 / 16 ∧
          δ_W ^ (j / 5) ≤ 1 / L ∧
          δ_W + 4 / h + 6 * r_u / h ≤ 1 / 8 ∧
          4 * (j : ℝ) * (δ_W * Real.sqrt (2 * h) / Real.sqrt (L / 2)) ^ 2 ≤ 1 / 4 ∧
          Dstar / h ≤ 1 + 2 * kLocConst ∧
          (j : ℝ) * r_u ≤ 1 / 8 ∧
          (δ_W + 4 / h + 6 * r_u / h) ^ (j - 1) ≤ 1 / L ^ 2 ∧
          (δ_W + 6 * r_u / h) ^ (j / 5) ≤ 1 / L) :=
  enlarged_regime_params_aux hκ₀ (max 10 (Nat.ceil (200 / min κ₀ 1))) (le_max_left 10 _)
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 10 _))

end StsE2E
