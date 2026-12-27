module

public import StsE2E.PackingMeans

@[expose] public section
namespace StsE2E
open Matrix Finset
/-! ### 3. Prefactor × Power Expansion & Forward / Reverse Simple-Walk Means -/

/-- Clean 4-term algebraic error bound for `E[(P_norm * μ^m - μ_0^m) * 1_E]` using `pow_taylor2_bound`
    and Cauchy–Schwarz over `(ω, x)`:
    `P * μ^m - μ_0^m = (P - 1) * μ_0^m + m * μ_0^{m-1} * (μ - μ_0) + (P - 1) * (μ^m - μ_0^m) + (μ^m - μ_0^m - m * μ_0^{m-1} * (μ - μ_0))`! -/
theorem coarse_prefactor_mul_pow_err {α : Type*} [Fintype α] [Nonempty α] {N : ℕ} (hN : 1 ≤ N)
    (E : α → Prop) [DecidablePred E] (Pnorm μ : α → Fin N → ℝ)
    {μ0 : ℝ} (hμ0_lo : 0 ≤ μ0) (hμ0_hi : μ0 ≤ 1) (m : ℕ)
    (hμ_bd : ∀ a, E a → ∀ x, 0 ≤ μ a x ∧ μ a x ≤ 2)
    {A1 A2 B1 B2 : ℝ} (_hA2 : 0 ≤ A2) (_hB2 : 0 ≤ B2)
    (hP1 : |unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) else 0)| ≤ A1)
    (hP2 : unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0) ≤ A2)
    (hM1 : |unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) else 0)| ≤ B1)
    (hM2 : unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0) ≤ B2) :
    |unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x * (μ a x) ^ m - μ0 ^ m) else 0)| ≤
      A1 + (m : ℝ) * B1 + (m : ℝ) * 2 ^ m * Real.sqrt A2 * Real.sqrt B2 +
      (m : ℝ) ^ 2 * 2 ^ m * B2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsplit : unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x * (μ a x) ^ m - μ0 ^ m) else 0) =
      μ0 ^ m * unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) else 0) +
      ((m : ℝ) * μ0 ^ (m - 1)) * unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) else 0) +
      unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) * ((μ a x) ^ m - μ0 ^ m) else 0) +
      unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N,
        ((μ a x) ^ m - μ0 ^ m - (m : ℝ) * μ0 ^ (m - 1) * (μ a x - μ0)) else 0) := by
    rw [← unifExp_mul_left, ← unifExp_mul_left, ← unifExp_add, ← unifExp_add, ← unifExp_add]
    apply congrArg unifExp; ext a
    by_cases hE : E a
    · simp only [hE, ↓reduceIte]
      have h1 : ∀ x : Fin N, Pnorm a x * (μ a x) ^ m - μ0 ^ m =
          μ0 ^ m * (Pnorm a x - 1) + ((m : ℝ) * μ0 ^ (m - 1)) * (μ a x - μ0) +
          (Pnorm a x - 1) * ((μ a x) ^ m - μ0 ^ m) +
          ((μ a x) ^ m - μ0 ^ m - (m : ℝ) * μ0 ^ (m - 1) * (μ a x - μ0)) := fun x => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    · simp only [hE, ↓reduceIte]; ring
  rw [hsplit]
  have h1 : |μ0 ^ m * unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) else 0)| ≤ A1 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hμ0_lo m)]
    have hpow : μ0 ^ m ≤ 1 := pow_le_one₀ hμ0_lo hμ0_hi
    calc μ0 ^ m * |unifExp _| ≤ 1 * A1 := mul_le_mul hpow hP1 (abs_nonneg _) (by norm_num)
      _ = A1 := one_mul _
  have h2 : |((m : ℝ) * μ0 ^ (m - 1)) * unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) else 0)| ≤
      (m : ℝ) * B1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hpow : μ0 ^ (m - 1) ≤ 1 := pow_le_one₀ hμ0_lo hμ0_hi
    calc (m : ℝ) * μ0 ^ (m - 1) * |unifExp _|
        ≤ ((m : ℝ) * 1) * B1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hM1 (abs_nonneg _) (by positivity)
      _ = (m : ℝ) * B1 := by ring
  have h3 : |unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) * ((μ a x) ^ m - μ0 ^ m) else 0)| ≤
      (m : ℝ) * 2 ^ m * Real.sqrt A2 * Real.sqrt B2 := by
    have hpt : ∀ a, |if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) * ((μ a x) ^ m - μ0 ^ m) else 0| ≤
        (m : ℝ) * 2 ^ m *
          (Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0) *
           Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0)) := fun a => by
      by_cases hE : E a
      · simp only [hE, ↓reduceIte, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        have hsum_le : |∑ x : Fin N, (Pnorm a x - 1) * ((μ a x) ^ m - μ0 ^ m)| ≤
            (m : ℝ) * 2 ^ m * ∑ x : Fin N, |Pnorm a x - 1| * |μ a x - μ0| := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul]
          have hlin := (pow_taylor2_bound (hμ_bd a hE x).1 (hμ_bd a hE x).2 hμ0_lo (by linarith) m).1
          calc |Pnorm a x - 1| * |(μ a x) ^ m - μ0 ^ m|
              ≤ |Pnorm a x - 1| * ((m : ℝ) * 2 ^ m * |μ a x - μ0|) := mul_le_mul_of_nonneg_left hlin (abs_nonneg _)
            _ = (m : ℝ) * 2 ^ m * (|Pnorm a x - 1| * |μ a x - μ0|) := by ring
        have hcs := abs_dotProduct_le_vecL2Norm (fun x : Fin N => |Pnorm a x - 1|) (fun x : Fin N => |μ a x - μ0|)
        have hcs_eq : ∑ x : Fin N, |Pnorm a x - 1| * |μ a x - μ0| ≤
            Real.sqrt (∑ x : Fin N, (Pnorm a x - 1) ^ 2) * Real.sqrt (∑ x : Fin N, (μ a x - μ0) ^ 2) := by
          have hL : ∑ x : Fin N, |Pnorm a x - 1| * |μ a x - μ0| =
              |dotProduct (fun x : Fin N => |Pnorm a x - 1|) (fun x : Fin N => |μ a x - μ0|)| := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]; rfl
          rw [hL]; unfold vecL2Norm at hcs; simp_rw [sq_abs] at hcs; exact hcs
        calc (N : ℝ)⁻¹ * |∑ x : Fin N, (Pnorm a x - 1) * ((μ a x) ^ m - μ0 ^ m)|
            ≤ (N : ℝ)⁻¹ * ((m : ℝ) * 2 ^ m * (Real.sqrt (∑ x : Fin N, (Pnorm a x - 1) ^ 2) *
                Real.sqrt (∑ x : Fin N, (μ a x - μ0) ^ 2))) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hcs_eq (by positivity))) (by positivity)
          _ = (m : ℝ) * 2 ^ m * (Real.sqrt ((N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2) *
                Real.sqrt ((N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2)) := by
              rw [Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hN_pos)),
                  Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hN_pos))]
              have hinv : Real.sqrt (N : ℝ)⁻¹ * Real.sqrt (N : ℝ)⁻¹ = (N : ℝ)⁻¹ :=
                Real.mul_self_sqrt (inv_nonneg.mpr (le_of_lt hN_pos))
              calc (N : ℝ)⁻¹ * ((m : ℝ) * 2 ^ m * (Real.sqrt (∑ x, (Pnorm a x - 1) ^ 2) * Real.sqrt (∑ x, (μ a x - μ0) ^ 2)))
                  = (m : ℝ) * 2 ^ m * ((Real.sqrt (N : ℝ)⁻¹ * Real.sqrt (N : ℝ)⁻¹) *
                      (Real.sqrt (∑ x, (Pnorm a x - 1) ^ 2) * Real.sqrt (∑ x, (μ a x - μ0) ^ 2))) := by rw [hinv]; ring
                _ = _ := by ring
      · simp only [hE, ↓reduceIte, abs_zero, Real.sqrt_zero, mul_zero, le_rfl]
    calc |unifExp _|
        ≤ unifExp (fun a => (m : ℝ) * 2 ^ m *
            (Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0) *
             Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0))) :=
          (abs_unifExp_le _).trans (unifExp_le_of_le hpt)
      _ = (m : ℝ) * 2 ^ m * unifExp (fun a =>
            |Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0) *
             Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0)|) := by
          rw [unifExp_mul_left]; congr 1; apply congrArg unifExp; ext a
          rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      _ ≤ (m : ℝ) * 2 ^ m * (Real.sqrt (unifExp (fun a =>
            (Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0)) ^ 2)) *
            Real.sqrt (unifExp (fun a =>
            (Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0)) ^ 2))) :=
          mul_le_mul_of_nonneg_left (unifExp_cauchy_schwarz _ _) (by positivity)
      _ = (m : ℝ) * 2 ^ m * (Real.sqrt (unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0)) *
            Real.sqrt (unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0))) := by
          have hs1 : ∀ a, (Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0)) ^ 2 =
              if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (Pnorm a x - 1) ^ 2 else 0 := fun a => by
            apply Real.sq_sqrt; by_cases hE : E a
            · simp only [hE, ↓reduceIte]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            · simp only [hE, ↓reduceIte, le_rfl]
          have hs2 : ∀ a, (Real.sqrt (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0)) ^ 2 =
              if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0 := fun a => by
            apply Real.sq_sqrt; by_cases hE : E a
            · simp only [hE, ↓reduceIte]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            · simp only [hE, ↓reduceIte, le_rfl]
          simp_rw [hs1, hs2]
      _ ≤ (m : ℝ) * 2 ^ m * (Real.sqrt A2 * Real.sqrt B2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hP2) (Real.sqrt_le_sqrt hM2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = (m : ℝ) * 2 ^ m * Real.sqrt A2 * Real.sqrt B2 := by ring
  have h4 : |unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N,
        ((μ a x) ^ m - μ0 ^ m - (m : ℝ) * μ0 ^ (m - 1) * (μ a x - μ0)) else 0)| ≤
      (m : ℝ) ^ 2 * 2 ^ m * B2 := by
    calc |unifExp _|
        ≤ unifExp (fun a => (m : ℝ) ^ 2 * 2 ^ m * (if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0)) := by
          refine (abs_unifExp_le _).trans (unifExp_le_of_le fun a => ?_)
          by_cases hE : E a
          · simp only [hE, ↓reduceIte, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
            have hsum : |∑ x : Fin N, ((μ a x) ^ m - μ0 ^ m - (m : ℝ) * μ0 ^ (m - 1) * (μ a x - μ0))| ≤
                (m : ℝ) ^ 2 * 2 ^ m * ∑ x : Fin N, (μ a x - μ0) ^ 2 := by
              rw [Finset.mul_sum]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
                (pow_taylor2_bound (hμ_bd a hE x).1 (hμ_bd a hE x).2 hμ0_lo (by linarith) m).2)
            calc (N : ℝ)⁻¹ * |∑ x : Fin N, _| ≤ (N : ℝ)⁻¹ * ((m : ℝ) ^ 2 * 2 ^ m * ∑ x : Fin N, (μ a x - μ0) ^ 2) :=
                  mul_le_mul_of_nonneg_left hsum (by positivity)
              _ = _ := by ring
          · simp only [hE, ↓reduceIte, abs_zero, mul_zero, le_rfl]
      _ = (m : ℝ) ^ 2 * 2 ^ m * unifExp (fun a => if E a then (N : ℝ)⁻¹ * ∑ x : Fin N, (μ a x - μ0) ^ 2 else 0) :=
          unifExp_mul_left _ _
      _ ≤ (m : ℝ) ^ 2 * 2 ^ m * B2 := mul_le_mul_of_nonneg_left hM2 (by positivity)
  have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    have h1' := abs_add_le (a + b + c) d
    have h2' := abs_add_le (a + b) c
    have h3' := abs_add_le a b
    linarith
  exact (htri _ _ _ _).trans (by linarith)

/-! ### 4. Sharp Mixing-Telescope Replacement for `matTStar - matT` on Forward Walks -/

/-- Entrywise mixing bound for `(matTStar * linkMatOff)^k` via `lemma_A16_entrywise_mixing`! -/
theorem tstar_px_pow_entry_le {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (hδW : 0 ≤ δ_W)
    (hf_lo : ∀ a, 0 ≤ 1 + u a)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P x a)
    (k : ℕ) (a b : Fin (N - 1)) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let r_star : ℝ := 3 * r_u / h
    ((matTStar hN1 P x h f r_star * linkMatOff hN1 P x) ^ k) a b ≤
      (1 + 2 * r_star) ^ k * (1 / ((N - 1 : ℕ) : ℝ) + (δ_W + 2 * r_star) ^ k) := by
  intro hN1 f r_star
  let W := scaledW hN1 P x h f
  let Tx := matT hN1 P x h f
  let Tst := matTStar hN1 P x h f r_star
  let Px := linkMatOff hN1 P x
  let σ : Equiv.Perm (Fin (N - 1)) := linkPerm hN1 P x
  have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
  have hrs_nn : 0 ≤ r_star := by dsimp only [r_star]; positivity
  have hrs := lemma_A16_row_sums hN P x hh u hru hru1 hδW hf_eq hW_spec hs_pos
  have hTst_nn : ∀ c d, 0 ≤ Tst c d := fun c d => by
    dsimp only [Tst, matTStar]
    rw [Matrix.add_apply]
    have h1 : 0 ≤ Tx c d := matT_nonneg hN1 P x (le_of_lt hh) hf_lo c d
    have h2 : 0 ≤ Matrix.diagonal (fun a => indS hN1 P x a * (r_star -
        ((Tx.mulVec (indS hN1 P x)) a - indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)))) c d := by
      by_cases hcd : c = d
      · subst hcd; rw [Matrix.diagonal_apply_eq]
        have hex := abs_le_vecInfNorm _ c |>.trans hrs.2.2
        have hS : 0 ≤ indS hN1 P x c := by unfold indS; split_ifs <;> norm_num
        exact mul_nonneg hS (by linarith [(abs_le.mp hex).2])
      · rw [Matrix.diagonal_apply_ne _ hcd]
    linarith
  have hTst_le : ∀ c d, Tst c d ≤ W c d + (2 * r_star) * (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) c d := fun c d => by
    dsimp only [Tst, matTStar]
    rw [Matrix.add_apply]
    have h1 : Tx c d ≤ W c d := matT_le_scaledW hN1 P x (le_of_lt hh) hf_lo c d
    have h2 : Matrix.diagonal (fun a => indS hN1 P x a * (r_star -
        ((Tx.mulVec (indS hN1 P x)) a - indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)))) c d ≤
        (2 * r_star) * (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) c d := by
      by_cases hcd : c = d
      · subst hcd; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
        have hex := abs_le_vecInfNorm _ c |>.trans hrs.2.2
        have hS : indS hN1 P x c ≤ 1 := by unfold indS; split_ifs <;> norm_num
        have hS_nn : 0 ≤ indS hN1 P x c := by unfold indS; split_ifs <;> norm_num
        have hdiff : r_star - ((Tx.mulVec (indS hN1 P x)) c - indS hN1 P x c * ((1 - 1 / h) - vecC hN1 P x h f c)) ≤
            2 * r_star := by linarith [(abs_le.mp hex).1]
        have hdiff_nn : 0 ≤ r_star - ((Tx.mulVec (indS hN1 P x)) c - indS hN1 P x c * ((1 - 1 / h) - vecC hN1 P x h f c)) := by
          linarith [(abs_le.mp hex).2]
        nlinarith
      · rw [Matrix.diagonal_apply_ne _ hcd, Matrix.one_apply_ne hcd, mul_zero]
    linarith
  have hmix := lemma_A16_entrywise_mixing (L := N - 1) (by omega)
    (scaledW_symm hN1 P x h f) (scaledW_nonneg hN1 P x (le_of_lt hh) hf_lo)
    (scaledW_row_sum hN1 P x hf_eq) hδW hrs_nn hW_spec k (fun _ => Tst) (fun _ => σ)
    (fun _ _ c d => hTst_nn c d) (fun _ _ c d => hTst_le c d) a b
  let prodM : ℕ → Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    Nat.rec 1 (fun _ acc => acc * (Tst * permMat σ))
  have hle : ∀ m : ℕ, ∀ c d : Fin (N - 1),
      0 ≤ ((Tst * Px) ^ m) c d ∧ ((Tst * Px) ^ m) c d ≤ prodM m c d := by
    intro m; induction m with
    | zero =>
      intro c d; simp only [pow_zero, prodM]
      exact ⟨by by_cases h : c = d <;> simp [Matrix.one_apply, h], le_rfl⟩
    | succ m ih =>
      intro c d
      have hstep : ∀ e f0, 0 ≤ (Tst * Px) e f0 ∧ (Tst * Px) e f0 ≤ (Tst * permMat σ) e f0 := fun e f0 => by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact ⟨Finset.sum_nonneg fun g _ => mul_nonneg (hTst_nn e g) (linkMatEntry_nonneg P x _ _),
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (linkMatOff_le_permMat_linkPerm hN1 P x g f0) (hTst_nn e g)⟩
      rw [pow_succ, Matrix.mul_apply]
      change 0 ≤ ∑ e, ((Tst * Px) ^ m) c e * (Tst * Px) e d ∧
        ∑ e, ((Tst * Px) ^ m) c e * (Tst * Px) e d ≤ ∑ e, prodM m c e * (Tst * permMat σ) e d
      exact ⟨Finset.sum_nonneg fun e _ => mul_nonneg (ih c e).1 (hstep e d).1,
        Finset.sum_le_sum fun e _ => mul_le_mul (ih c e).2 (hstep e d).2 (hstep e d).1 (le_trans (ih c e).1 (ih c e).2)⟩
  refine (hle k a b).2.trans (hmix.trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) (by linarith)) k

set_option maxHeartbeats 1500000 in
/-- Sharp mixing-telescope replacement bound for `c^T P_x (T_* P_x)^m c - c^T P_x (T_x P_x)^m c`:
    uses `vecL1Norm c ^ 2 / L` instead of `vecL1Norm c * vecInfNorm c`! -/
theorem matTStar_sub_matT_pow_mixed_bound {N i : ℕ} (hN : 2 ≤ N) (P : PackingLevel N i) (x : Fin N)
    {h : ℝ} (hh : 0 < h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (hδW : 0 ≤ δ_W)
    (hf_lo : ∀ a, 0 ≤ 1 + u a)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P x a)
    (m : ℕ) (hm : 2 ≤ m)
    (hδr_le1 : δ_W + 6 * r_u / h ≤ 1)
    (hδr_mix : (δ_W + 6 * r_u / h) ^ ((m - 1) / 2) ≤ 1 / ((N - 1 : ℕ) : ℝ))
    (c : Fin (N - 1) → ℝ) (hc_nn : ∀ a, 0 ≤ c a) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let r_star : ℝ := 3 * r_u / h
    let Px := linkMatOff hN1 P x
    let Tx := matT hN1 P x h f
    let Tst := matTStar hN1 P x h f r_star
    |dotProduct c ((Px * (Tst * Px) ^ m).mulVec c) - dotProduct c ((Px * (Tx * Px) ^ m).mulVec c)| ≤
      4 * (m : ℝ) * r_star * (1 + 2 * r_star) ^ m * vecL1Norm c ^ 2 / ((N - 1 : ℕ) : ℝ) := by
  intro hN1 f r_star Px Tx Tst
  set L : ℝ := ((N - 1 : ℕ) : ℝ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (by omega)
  have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
  have hrs_nn : 0 ≤ r_star := by dsimp only [r_star]; positivity
  have h2rs_eq : 2 * r_star = 6 * r_u / h := by dsimp only [r_star]; ring
  have hrs := lemma_A16_row_sums hN P x hh u hru hru1 hδW hf_eq hW_spec hs_pos
  let dvec : Fin (N - 1) → ℝ := fun a => indS hN1 P x a * (r_star -
    ((Tx.mulVec (indS hN1 P x)) a - indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)))
  let D : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Matrix.diagonal dvec
  have hTst_eq : Tst = Tx + D := rfl
  have hd_bd : ∀ a, 0 ≤ dvec a ∧ dvec a ≤ 2 * r_star := fun a => by
    have hex := abs_le_vecInfNorm _ a |>.trans hrs.2.2
    have hS_nn : 0 ≤ indS hN1 P x a := by unfold indS; split_ifs <;> norm_num
    have hS_le : indS hN1 P x a ≤ 1 := by unfold indS; split_ifs <;> norm_num
    have h1 : 0 ≤ r_star - ((Tx.mulVec (indS hN1 P x)) a - indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)) := by
      linarith [(abs_le.mp hex).2]
    have h2 : r_star - ((Tx.mulVec (indS hN1 P x)) a - indS hN1 P x a * ((1 - 1 / h) - vecC hN1 P x h f a)) ≤ 2 * r_star := by
      linarith [(abs_le.mp hex).1]
    exact ⟨mul_nonneg hS_nn h1, by nlinarith⟩
  -- Matrix telescoping identity `Px * (Tst * Px)^k - Px * (Tx * Px)^k = ∑_{t < k} (Px * (Tst * Px)^t) * D * (Px * (Tx * Px)^(k-1-t))`:
  have htele : ∀ k : ℕ, Px * (Tst * Px) ^ k - Px * (Tx * Px) ^ k =
      ∑ t ∈ Finset.range k, (Px * (Tst * Px) ^ t) * D * (Px * (Tx * Px) ^ (k - 1 - t)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have h1 : Px * (Tst * Px) ^ (k + 1) - Px * (Tx * Px) ^ (k + 1) =
          (Px * (Tst * Px) ^ k - Px * (Tx * Px) ^ k) * (Tx * Px) + (Px * (Tst * Px) ^ k) * D * Px := by
        rw [pow_succ, pow_succ, hTst_eq, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_add]
        abel
      rw [h1, ih, Finset.sum_mul]
      apply congrArg (· + _); apply Finset.sum_congr rfl; intro t ht
      have htk : t < k := Finset.mem_range.mp ht
      have hidx : k - t = (k - 1 - t) + 1 := by omega
      rw [hidx, pow_succ]; simp only [Matrix.mul_assoc]
  -- Symmetry `(Px * (Tst * Px)^t)ᵀ = Px * (Tst * Px)^t`:
  have hTst_sym : Tstᵀ = Tst := by
    rw [hTst_eq, Matrix.transpose_add, matT_symm, Matrix.diagonal_transpose]
  have hPx_sym : Pxᵀ = Px := linkMatOff_symm hN1 P x
  have hsym_pow : ∀ (M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ), Mᵀ = M → ∀ t : ℕ,
      (Px * (M * Px) ^ t)ᵀ = Px * (M * Px) ^ t := by
    intro M hM t; induction t with
    | zero => simp [hPx_sym]
    | succ t ih =>
      have hrew : Px * (M * Px) ^ (t + 1) = (Px * (M * Px) ^ t) * M * Px := by
        rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hrew, Matrix.transpose_mul, Matrix.transpose_mul, ih, hM, hPx_sym]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M Px, ← pow_succ', ← pow_succ]









  -- Nonnegativity and `ℓ^1` bounds for `vL t = (Px * (Tst * Px)^t) *ᵥ c` and `vR s = (Px * (Tx * Px)^s) *ᵥ c`:
  have hTx_nn : ∀ a b, 0 ≤ Tx a b := matT_nonneg hN1 P x (le_of_lt hh) hf_lo
  have hTst_nn : ∀ a b, 0 ≤ Tst a b := fun a b => by
    rw [hTst_eq, Matrix.add_apply]
    have hD : 0 ≤ D a b := by by_cases h : a = b <;> simp [D, h, (hd_bd b).1]
    linarith [hTx_nn a b]
  have hPx_nn : ∀ a b, 0 ≤ Px a b := fun a b => linkMatEntry_nonneg P x _ _
  have hW_row : ∀ a, ∑ b, scaledW hN1 P x h f a b = 1 := scaledW_row_sum hN1 P x hf_eq
  have hTx_col : ∀ b, ∑ a, Tx a b ≤ 1 := fun b => by
    have hsym : ∀ a, Tx a b = Tx b a := fun a => by
      have := congr_fun (congr_fun (matT_symm hN1 P x h f) b) a; simpa [Matrix.transpose_apply] using this
    simp_rw [hsym]
    exact (Finset.sum_le_sum fun a _ => matT_le_scaledW hN1 P x (le_of_lt hh) hf_lo b a).trans (le_of_eq (hW_row b))
  have hTst_col : ∀ b, ∑ a, Tst a b ≤ 1 + 2 * r_star := fun b => by
    simp_rw [hTst_eq, Matrix.add_apply, Finset.sum_add_distrib]
    have hD : ∑ a, D a b = dvec b := by
      rw [Finset.sum_eq_single b]
      · simp [D]
      · intro a _ hab; simp [D, hab]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hD]; linarith [hTx_col b, (hd_bd b).2]
  have hPx_col : ∀ b, ∑ a, Px a b ≤ 1 := fun b => by
    have hsym : ∀ a, Px a b = Px b a := fun a => by
      have := congr_fun (congr_fun hPx_sym b) a; simpa [Matrix.transpose_apply] using this
    simp_rw [hsym]; dsimp only [Px]; rw [linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num
  have hcol_pow : ∀ (M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) (B : ℝ), 0 ≤ B →
      (∀ a b, 0 ≤ M a b) → (∀ b, ∑ a, M a b ≤ B) →
      ∀ k : ℕ, (∀ a, 0 ≤ ((Px * (M * Px) ^ k).mulVec c) a) ∧
        ∑ a, ((Px * (M * Px) ^ k).mulVec c) a ≤ B ^ k * vecL1Norm c := by
    intro M B hB hM_nn hM_col k
    have hstep : ∀ (X : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) (R : ℝ) (v : Fin (N - 1) → ℝ),
        0 ≤ R → (∀ a b, 0 ≤ X a b) → (∀ b, ∑ a, X a b ≤ R) → (∀ a, 0 ≤ v a) →
        (∀ a, 0 ≤ (X.mulVec v) a) ∧ ∑ a, (X.mulVec v) a ≤ R * ∑ a, v a := fun X R v _hR hX_nn hX_col hv_nn => by
      simp only [Matrix.mulVec, dotProduct]
      refine ⟨fun a => Finset.sum_nonneg fun b _ => mul_nonneg (hX_nn a b) (hv_nn b), ?_⟩
      calc ∑ a, ∑ b, X a b * v b = ∑ b, (∑ a, X a b) * v b := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
        _ ≤ ∑ b, R * v b := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hX_col b) (hv_nn b)
        _ = R * ∑ b, v b := (Finset.mul_sum _ _ _).symm
    have hMP : ∀ m0 : ℕ, (∀ a, 0 ≤ (((M * Px) ^ m0).mulVec c) a) ∧
        ∑ a, (((M * Px) ^ m0).mulVec c) a ≤ B ^ m0 * vecL1Norm c := by
      intro m0; induction m0 with
      | zero =>
        simp only [pow_zero, Matrix.one_mulVec, one_mul]
        refine ⟨hc_nn, le_of_eq ?_⟩
        unfold vecL1Norm; exact Finset.sum_congr rfl fun a _ => (abs_of_nonneg (hc_nn a)).symm
      | succ m0 ih =>
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have h1 := hstep Px 1 _ zero_le_one hPx_nn hPx_col ih.1
        have h2 := hstep M B _ hB hM_nn hM_col h1.1
        refine ⟨h2.1, h2.2.trans ?_⟩
        calc B * ∑ a, (Px.mulVec (((M * Px) ^ m0).mulVec c)) a
            ≤ B * (1 * ∑ a, (((M * Px) ^ m0).mulVec c) a) := mul_le_mul_of_nonneg_left h1.2 hB
          _ ≤ B * (1 * (B ^ m0 * vecL1Norm c)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih.2 zero_le_one) hB
          _ = B ^ (m0 + 1) * vecL1Norm c := by rw [pow_succ']; ring
    rw [← Matrix.mulVec_mulVec]
    have h1 := hstep Px 1 _ zero_le_one hPx_nn hPx_col (hMP k).1
    exact ⟨h1.1, h1.2.trans (by linarith [(hMP k).2])⟩
  -- Pointwise `ℓ^∞` mixing bounds for `k ≥ (m - 1) / 2`:
  have hinf_Tst : ∀ k : ℕ, (m - 1) / 2 ≤ k → ∀ a : Fin (N - 1),
      ((Px * (Tst * Px) ^ k).mulVec c) a ≤ (1 + 2 * r_star) ^ k * (2 / L) * vecL1Norm c := fun k hk a => by
    rw [← Matrix.mulVec_mulVec]
    have hstep : ∀ b, (((Tst * Px) ^ k).mulVec c) b ≤ (1 + 2 * r_star) ^ k * (2 / L) * vecL1Norm c := fun b => by
      have hpow_le : (δ_W + 2 * r_star) ^ k ≤ 1 / L := by
        rw [h2rs_eq]
        exact (pow_le_pow_of_le_one (by positivity) hδr_le1 hk).trans hδr_mix
      calc ∑ e, ((Tst * Px) ^ k) b e * c e
          ≤ ∑ e, ((1 + 2 * r_star) ^ k * (1 / L + (δ_W + 2 * r_star) ^ k)) * c e :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
              (tstar_px_pow_entry_le hN P x hh u hru hru1 hδW hf_lo hf_eq hW_spec hs_pos k b e) (hc_nn e)
        _ ≤ ∑ e, ((1 + 2 * r_star) ^ k * (2 / L)) * c e := by
            apply Finset.sum_le_sum; intro e _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [show 1 / L + 1 / L = 2 / L by ring]) (by positivity)) (hc_nn e)
        _ = (1 + 2 * r_star) ^ k * (2 / L) * vecL1Norm c := by
            rw [← Finset.mul_sum]; congr 1; unfold vecL1Norm
            exact Finset.sum_congr rfl fun e _ => (abs_of_nonneg (hc_nn e)).symm
    calc ∑ b, Px a b * (((Tst * Px) ^ k).mulVec c) b
        ≤ ∑ b, Px a b * ((1 + 2 * r_star) ^ k * (2 / L) * vecL1Norm c) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep b) (hPx_nn a b)
      _ = (∑ b, Px a b) * ((1 + 2 * r_star) ^ k * (2 / L) * vecL1Norm c) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((1 + 2 * r_star) ^ k * (2 / L) * vecL1Norm c) :=
          mul_le_mul_of_nonneg_right (by dsimp only [Px]; rw [linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num)
            (mul_nonneg (by positivity) (vecL1Norm_nonneg c))
      _ = (1 + 2 * r_star) ^ k * (2 / L) * vecL1Norm c := one_mul _
  have hinf_Tx : ∀ k : ℕ, (m - 1) / 2 ≤ k → ∀ a : Fin (N - 1),
      ((Px * (Tx * Px) ^ k).mulVec c) a ≤ (2 / L) * vecL1Norm c := fun k hk a => by
    rw [← Matrix.mulVec_mulVec]
    have hstep : ∀ b, (((Tx * Px) ^ k).mulVec c) b ≤ (2 / L) * vecL1Norm c := fun b => by
      have hpow_le : δ_W ^ k ≤ 1 / L :=
        (pow_le_pow_left₀ hδW (by linarith : δ_W ≤ δ_W + 6 * r_u / h) k).trans
          ((pow_le_pow_of_le_one (by positivity) hδr_le1 hk).trans hδr_mix)
      calc ∑ e, ((Tx * Px) ^ k) b e * c e
          ≤ ∑ e, (1 / L + δ_W ^ k) * c e :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
              (tx_px_pow_entry_le hN P x hh hf_lo hf_eq hδW hW_spec k b e) (hc_nn e)
        _ ≤ ∑ e, (2 / L) * c e :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by linarith [show 1 / L + 1 / L = 2 / L by ring]) (hc_nn e)
        _ = (2 / L) * vecL1Norm c := by
            rw [← Finset.mul_sum]; congr 1; unfold vecL1Norm
            exact Finset.sum_congr rfl fun e _ => (abs_of_nonneg (hc_nn e)).symm
    calc ∑ b, Px a b * (((Tx * Px) ^ k).mulVec c) b
        ≤ ∑ b, Px a b * ((2 / L) * vecL1Norm c) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep b) (hPx_nn a b)
      _ = (∑ b, Px a b) * ((2 / L) * vecL1Norm c) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((2 / L) * vecL1Norm c) :=
          mul_le_mul_of_nonneg_right (by dsimp only [Px]; rw [linkMatOff_row_sum]; unfold indS; split_ifs <;> norm_num)
            (mul_nonneg (by positivity) (vecL1Norm_nonneg c))
      _ = (2 / L) * vecL1Norm c := one_mul _
  -- Rewrite the quadratic form difference using `htele` and bound each term `t < m`:
  have hdiff_eq : dotProduct c ((Px * (Tst * Px) ^ m).mulVec c) - dotProduct c ((Px * (Tx * Px) ^ m).mulVec c) =
      ∑ t ∈ Finset.range m, ∑ a : Fin (N - 1),
        ((Px * (Tst * Px) ^ t).mulVec c) a * dvec a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec, htele m]
    have hsum_mv : (∑ t ∈ Finset.range m, (Px * (Tst * Px) ^ t) * D * (Px * (Tx * Px) ^ (m - 1 - t))).mulVec c =
        ∑ t ∈ Finset.range m, ((Px * (Tst * Px) ^ t) * D * (Px * (Tx * Px) ^ (m - 1 - t))).mulVec c := by
      ext a; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum_mv]
    have hdot_sum : dotProduct c (∑ t ∈ Finset.range m, ((Px * (Tst * Px) ^ t) * D * (Px * (Tx * Px) ^ (m - 1 - t))).mulVec c) =
        ∑ t ∈ Finset.range m, dotProduct c (((Px * (Tst * Px) ^ t) * D * (Px * (Tx * Px) ^ (m - 1 - t))).mulVec c) := by
      unfold dotProduct; simp only [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
    rw [hdot_sum]
    apply Finset.sum_congr rfl; intro t _
    let M1 := Px * (Tst * Px) ^ t
    let vR := (Px * (Tx * Px) ^ (m - 1 - t)).mulVec c
    have hM1_sym : M1ᵀ = M1 := hsym_pow Tst hTst_sym t
    have hrew : dotProduct c ((M1 * D * (Px * (Tx * Px) ^ (m - 1 - t))).mulVec c) =
        dotProduct (M1.mulVec c) (D.mulVec vR) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec c M1, ← Matrix.mulVec_mulVec c D, Matrix.dotProduct_mulVec]
      have hvm : c ᵥ* M1 = M1.mulVec c := by
        conv_lhs => rw [← hM1_sym]
        exact Matrix.vecMul_transpose M1 c
      rw [hvm]
    rw [hrew]; unfold dotProduct; apply Finset.sum_congr rfl; intro a _
    simp only [D, Matrix.mulVec_diagonal]; ring
  rw [hdiff_eq]
  have hterm_nn : ∀ t ∈ Finset.range m, 0 ≤ ∑ a : Fin (N - 1),
      ((Px * (Tst * Px) ^ t).mulVec c) a * dvec a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a := fun t _ =>
    Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg ((hcol_pow Tst (1 + 2 * r_star) (by positivity) hTst_nn hTst_col t).1 a)
      (hd_bd a).1) ((hcol_pow Tx 1 zero_le_one hTx_nn hTx_col (m - 1 - t)).1 a)
  rw [abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
  have hterm_le : ∀ t ∈ Finset.range m, ∑ a : Fin (N - 1),
      ((Px * (Tst * Px) ^ t).mulVec c) a * dvec a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a ≤
      4 * r_star * (1 + 2 * r_star) ^ m * vecL1Norm c ^ 2 / L := fun t ht => by
    have htm : t < m := Finset.mem_range.mp ht
    have hvL := hcol_pow Tst (1 + 2 * r_star) (by positivity) hTst_nn hTst_col t
    have hvR := hcol_pow Tx 1 zero_le_one hTx_nn hTx_col (m - 1 - t)
    have hstep1 : ∑ a : Fin (N - 1), ((Px * (Tst * Px) ^ t).mulVec c) a * dvec a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a ≤
        (2 * r_star) * ∑ a : Fin (N - 1), ((Px * (Tst * Px) ^ t).mulVec c) a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a _
      have h1 := mul_le_mul_of_nonneg_left (hd_bd a).2 (hvL.1 a)
      have h2 := mul_le_mul_of_nonneg_right h1 (hvR.1 a)
      linarith
    refine hstep1.trans ?_
    have hpow_mono : (1 + 2 * r_star) ^ t ≤ (1 + 2 * r_star) ^ m :=
      pow_le_pow_right₀ (by linarith) (le_of_lt htm)
    by_cases hcase : (m - 1) / 2 ≤ t
    · have hsum_le : ∑ a : Fin (N - 1), ((Px * (Tst * Px) ^ t).mulVec c) a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a ≤
          ((1 + 2 * r_star) ^ m * (2 / L) * vecL1Norm c) * vecL1Norm c := by
        calc ∑ a, ((Px * (Tst * Px) ^ t).mulVec c) a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a
            ≤ ∑ a, ((1 + 2 * r_star) ^ t * (2 / L) * vecL1Norm c) * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hinf_Tst t hcase a) (hvR.1 a)
          _ = ((1 + 2 * r_star) ^ t * (2 / L) * vecL1Norm c) * ∑ a, ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((1 + 2 * r_star) ^ m * (2 / L) * vecL1Norm c) * (1 ^ (m - 1 - t) * vecL1Norm c) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_mono (by positivity)) (vecL1Norm_nonneg c))
                hvR.2 (Finset.sum_nonneg fun a _ => hvR.1 a) (mul_nonneg (by positivity) (vecL1Norm_nonneg c))
          _ = ((1 + 2 * r_star) ^ m * (2 / L) * vecL1Norm c) * vecL1Norm c := by rw [one_pow, one_mul]
      calc (2 * r_star) * ∑ a, _ ≤ (2 * r_star) * (((1 + 2 * r_star) ^ m * (2 / L) * vecL1Norm c) * vecL1Norm c) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 4 * r_star * (1 + 2 * r_star) ^ m * vecL1Norm c ^ 2 / L := by ring
    · have hcase2 : (m - 1) / 2 ≤ m - 1 - t := by omega
      have hsum_le : ∑ a : Fin (N - 1), ((Px * (Tst * Px) ^ t).mulVec c) a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a ≤
          ((1 + 2 * r_star) ^ m * vecL1Norm c) * ((2 / L) * vecL1Norm c) := by
        calc ∑ a, ((Px * (Tst * Px) ^ t).mulVec c) a * ((Px * (Tx * Px) ^ (m - 1 - t)).mulVec c) a
            ≤ ∑ a, ((Px * (Tst * Px) ^ t).mulVec c) a * ((2 / L) * vecL1Norm c) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinf_Tx (m - 1 - t) hcase2 a) (hvL.1 a)
          _ = (∑ a, ((Px * (Tst * Px) ^ t).mulVec c) a) * ((2 / L) * vecL1Norm c) := (Finset.sum_mul _ _ _).symm
          _ ≤ ((1 + 2 * r_star) ^ m * vecL1Norm c) * ((2 / L) * vecL1Norm c) :=
              mul_le_mul_of_nonneg_right (hvL.2.trans (mul_le_mul_of_nonneg_right hpow_mono (vecL1Norm_nonneg c)))
                (mul_nonneg (by positivity) (vecL1Norm_nonneg c))
      calc (2 * r_star) * ∑ a, _ ≤ (2 * r_star) * (((1 + 2 * r_star) ^ m * vecL1Norm c) * ((2 / L) * vecL1Norm c)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 4 * r_star * (1 + 2 * r_star) ^ m * vecL1Norm c ^ 2 / L := by ring
  calc ∑ t ∈ Finset.range m, _
      ≤ ∑ _t ∈ Finset.range m, (4 * r_star * (1 + 2 * r_star) ^ m * vecL1Norm c ^ 2 / L) :=
        Finset.sum_le_sum hterm_le
    _ = 4 * (m : ℝ) * r_star * (1 + 2 * r_star) ^ m * vecL1Norm c ^ 2 / L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Sharp forward expansion (`prop_A17_fwd_expansion` with mixing-telescope term 1):
    ALL 6 remainder terms are `O~(F^{fwd}_0 * b_h / h)`! -/
theorem prop_A17_fwd_expansion_sharp {N i j : ℕ} (hN : 2 ≤ N) (hj : 3 ≤ j)
    (P : PackingLevel N i) (x : Fin N) {h : ℝ} (hh : 1 ≤ h) (u : Fin (N - 1) → ℝ)
    {r_u δ_W : ℝ} (hru : vecInfNorm u ≤ r_u) (hru1 : r_u ≤ 1) (hδW : 0 ≤ δ_W)
    (hf_lo : ∀ a, 0 ≤ 1 + u a) (hf_hi : ∀ a, 1 + u a ≤ 2)
    (hf_eq : ∀ a : Fin (N - 1), (1 + u a) * ((ambientKernel (by omega) P x h).mulVec (fun b => 1 + u b)) a = 1)
    (hW_spec : matOpNorm (scaledW (by omega) P x h (fun a => 1 + u a) - uniformProj (N - 1)) ≤ δ_W)
    (hs_pos : 0 < ∑ a : Fin (N - 1), indS (by omega) P x a)
    (hμ_lo : (1 / 2 : ℝ) ≤ 1 - 1 / h - (∑ a, vecC (by omega) P x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P x a))
    (hα_hi : 1 - 1 / h - (∑ a, vecC (by omega) P x h (fun b => 1 + u b) a) /
        (∑ a, indS (by omega) P x a) + 3 * r_u / h ≤ 2)
    (hβ_le : δ_W + 4 / h + 6 * r_u / h ≤ 1 / 8)
    (hγ_small : 4 * (j : ℝ) * (δ_W * Real.sqrt (∑ a, indU (by omega) P x a) /
        Real.sqrt (∑ a, indS (by omega) P x a)) ^ 2 ≤ 1 / 4)
    (hδr_mix : (δ_W + 6 * r_u / h) ^ ((j - 2) / 2) ≤ 1 / ((N - 1 : ℕ) : ℝ)) :
    let hN1 : 1 ≤ N := by omega
    let f : Fin (N - 1) → ℝ := fun a => 1 + u a
    let r_star : ℝ := 3 * r_u / h
    let Px := linkMatOff hN1 P x
    let ℓ : ℝ := ∑ a : Fin (N - 1), indU hN1 P x a
    let sx : ℝ := ∑ a : Fin (N - 1), indS hN1 P x a
    let c := vecC hN1 P x h f
    let Cx : ℝ := ∑ a : Fin (N - 1), c a
    let q : Fin (N - 1) → ℝ := fun a => c a - (Cx / sx) * indS hN1 P x a
    let μ : ℝ := 1 - 1 / h - Cx / sx
    let α : ℝ := μ + r_star
    let γ : ℝ := δ_W * Real.sqrt ℓ / Real.sqrt sx
    let β : ℝ := δ_W + 4 / h + 2 * r_star
    |walkSumFwd hN1 P x h f j -
      ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      4 * ((j - 1 : ℕ) : ℝ) * r_star * (1 + 2 * r_star) ^ (j - 1) * vecL1Norm c ^ 2 / ((N - 1 : ℕ) : ℝ) +
      (4 * ((j - 1 : ℕ) : ℝ) * γ ^ 2 * α ^ (j - 2)) * (Cx ^ 2 / sx) +
      ((8 * γ * β + 8 * ((j - 1 : ℕ) : ℝ) * γ ^ 3) * α ^ (j - 2)) * (2 * Cx / Real.sqrt sx * vecL2Norm q) +
      (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q ^ 2 +
      ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) * (Cx ^ 2 / sx) +
      ((j - 2 : ℕ) : ℝ) * r_star * α ^ (j - 3) * (2 * Cx / sx * |dotProduct q (Px.mulVec q)|) := by
  intro hN1 f r_star Px ℓ sx c Cx q μ α γ β
  have hh_pos : 0 < h := by linarith
  have hru_nn : 0 ≤ r_u := le_trans (vecInfNorm_nonneg u) hru
  have hrs_nn : 0 ≤ r_star := by dsimp only [r_star]; positivity
  have hα_lo : (1 / 2 : ℝ) ≤ α := by dsimp only [α, μ]; linarith
  have hc_supp : ∀ a, indS hN1 P x a = 0 → c a = 0 := fun a ha => by dsimp only [c, vecC]; rw [ha, zero_mul]
  have hc_nn : ∀ a, 0 ≤ c a := fun a => mul_nonneg (by unfold indS; split_ifs <;> norm_num)
    (Finset.sum_nonneg fun b _ => mul_nonneg (scaledW_nonneg hN1 P x (le_of_lt hh_pos) hf_lo a b)
      (by unfold indU; split_ifs <;> norm_num))
  have hCx_nn : 0 ≤ Cx := Finset.sum_nonneg fun a _ => hc_nn a
  have hrep := matTStar_sub_matT_pow_mixed_bound hN P x hh_pos u hru hru1 hδW hf_lo hf_eq hW_spec hs_pos
    (j - 1) (by omega) (by linarith [show 0 < 4 / h by positivity]) (by simpa [show j - 1 - 1 = j - 2 by omega] using hδr_mix) c hc_nn
  have hblk := matTStar_block_expansion hN P x hh u hru hru1 hδW hf_lo hf_hi hf_eq hW_spec hs_pos
    j hα_lo hα_hi hβ_le hγ_small (k := j - 1) (by omega) (by omega) c c hc_supp hc_supp
  have hα1 : |α ^ (j - 1) - μ ^ (j - 1)| ≤ ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by dsimp only [α]; linarith) _))]
    have h1 := pow_add_sub_pow_le (μ := μ) (r := r_star) (by linarith) hrs_nn (j - 1)
    rwa [show j - 1 - 1 = j - 2 by omega] at h1
  have hα2 : |α ^ (j - 2) - μ ^ (j - 2)| ≤ ((j - 2 : ℕ) : ℝ) * r_star * α ^ (j - 3) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by dsimp only [α]; linarith) _))]
    have h1 := pow_add_sub_pow_le (μ := μ) (r := r_star) (by linarith) hrs_nn (j - 2)
    rwa [show j - 2 - 1 = j - 3 by omega] at h1
  let Tst := matTStar hN1 P x h f r_star
  have h1 : |walkSumFwd hN1 P x h f j - dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c)| ≤
      4 * ((j - 1 : ℕ) : ℝ) * r_star * (1 + 2 * r_star) ^ (j - 1) * vecL1Norm c ^ 2 / ((N - 1 : ℕ) : ℝ) := by
    unfold walkSumFwd; rw [abs_sub_comm]; exact hrep
  have hblk_clean : |dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c) -
      ((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      (4 * ((j - 1 : ℕ) : ℝ) * γ ^ 2 * α ^ (j - 2)) * (Cx ^ 2 / sx) +
      ((8 * γ * β + 8 * ((j - 1 : ℕ) : ℝ) * γ ^ 3) * α ^ (j - 2)) * (2 * Cx / Real.sqrt sx * vecL2Norm q) +
      (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q ^ 2 := by
    dsimp only at hblk
    have hidx : j - 1 - 1 = j - 2 := by omega
    rw [hidx, abs_of_nonneg hCx_nn] at hblk
    have heq1 : Cx * Cx / sx * α ^ (j - 1) - α ^ (j - 2) / sx *
        (Cx * dotProduct q (Px.mulVec q) + Cx * dotProduct q (Px.mulVec q)) =
        (Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q) := by ring
    have heq2 : Cx * Cx / sx = Cx ^ 2 / sx := by ring
    have heq3 : Cx / Real.sqrt sx * vecL2Norm q + Cx / Real.sqrt sx * vecL2Norm q =
        2 * Cx / Real.sqrt sx * vecL2Norm q := by ring
    have heq4 : (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q * vecL2Norm q =
        (β ^ (j - 1) + 8 * γ ^ 2 * α ^ (j - 2)) * vecL2Norm q ^ 2 := by ring
    rw [heq1, heq2, heq3, heq4] at hblk; exact hblk
  have h3 : |((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q)) -
      ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      ((j - 1 : ℕ) : ℝ) * r_star * α ^ (j - 2) * (Cx ^ 2 / sx) +
      ((j - 2 : ℕ) : ℝ) * r_star * α ^ (j - 3) * (2 * Cx / sx * |dotProduct q (Px.mulVec q)|) := by
    have hsplit : ((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q)) -
        ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q)) =
        (Cx ^ 2 / sx) * (α ^ (j - 1) - μ ^ (j - 1)) -
        (2 * Cx / sx * dotProduct q (Px.mulVec q)) * (α ^ (j - 2) - μ ^ (j - 2)) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Cx ^ 2 / sx), mul_comm]
      exact mul_le_mul_of_nonneg_right hα1 (by positivity)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Cx / sx), mul_comm]
      exact mul_le_mul_of_nonneg_right hα2 (by positivity)
  have htri : |walkSumFwd hN1 P x h f j -
      ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| ≤
      |walkSumFwd hN1 P x h f j - dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c)| +
      |dotProduct c ((Px * (Tst * Px) ^ (j - 1)).mulVec c) -
        ((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q))| +
      |((Cx ^ 2 / sx) * α ^ (j - 1) - (2 * Cx / sx) * α ^ (j - 2) * dotProduct q (Px.mulVec q)) -
        ((Cx ^ 2 / sx) * μ ^ (j - 1) - (2 * Cx / sx) * μ ^ (j - 2) * dotProduct q (Px.mulVec q))| :=
    (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  linarith
end StsE2E
