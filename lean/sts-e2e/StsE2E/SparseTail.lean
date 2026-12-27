module

public import StsE2E.SparseLevelRatio

/-!
# Section 5. Sparse summation at the exact mesh 6/N

No integral comparison or rounding of the cutoff is needed. The finite
bound below keeps the level count in the density contribution.
-/

@[expose] public section
namespace StsE2E
open Finset Real

theorem abs_log_level_le {q δ : ℝ} (he : |q - 1| ≤ δ) (hd : δ ≤ 1 / 2) :
    |log q| ≤ 2 * δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hq : 0 < q := by linarith
  have hq' : q⁻¹ - 1 ≤ 2 * δ := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hq]
    nlinarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at hl
  exact abs_le.mpr ⟨by linarith, by linarith [log_le_sub_one_of_pos hq]⟩

theorem inv_sqrt_mesh {x y N : ℝ} (hy : 0 < y) (hn : 0 < N) (hd : x - y = 6 / N) :
    1 / (x * √x) ≤ N / 3 * (1 / √y - 1 / √x) := by
  have hxy : y < x := by linarith [show 0 < 6 / N by positivity]
  have hx := hy.trans hxy
  have ha := sqrt_pos.mpr hx
  have hb := sqrt_pos.mpr hy
  have hba := sqrt_le_sqrt hxy.le
  have he : (√x - √y) * (√x + √y) * N = 6 := by
    rw [mul_comm (√x - √y), ← sq_sub_sq, sq_sqrt hx.le, sq_sqrt hy.le, hd, div_mul_cancel₀ _ hn.ne']
  have ht : (√x + √y) * √y ≤ 2 * x := by
    nlinarith [sq_sqrt hx.le, sq_sqrt hy.le]
  have hm := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (sub_nonneg.mpr hba) hn.le)
  field_simp
  nlinarith [congrArg (· * √y) he]

theorem sparse_tail_sum {N L C : ℝ} {K : ℕ} (h q : ℕ → ℝ)
    (hn : 0 < N) (_hl : 0 < L) (hc : 0 ≤ C)
    (hh : ∀ k ≤ K, 0 < h k)
    (step : ∀ k < K, h k - h (k+1) = 6 / N)
    (hsharp : ∀ k < K, |q k - 1| ≤ C * (1 / (h k * √(h k)) + 1 / L))
    (hsmall : ∀ k < K, C * (1 / (h k * √(h k)) + 1 / L) ≤ 1 / 2) :
    ∑ k ∈ range K, |log (q k)| ≤ 2 * C * (N / (3 * √(h K)) + K / L) := by
  calc
    _ ≤ ∑ k ∈ range K, 2 * C * (N / 3 * (1 / √(h (k+1)) - 1 / √(h k)) + 1 / L) := by
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp hk
      refine (abs_log_level_le (hsharp k hk') (hsmall k hk')).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (inv_sqrt_mesh (hh (k+1) hk') hn (step k hk')) le_rfl) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_range_sub (fun k => 1 / √(h k)),
        sum_const, card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h0 : 0 ≤ N / 3 * (1 / √(h 0)) := by positivity
      linarith [show N / (3 * √(h K)) = N / 3 * (1 / √(h K)) by ring,
        show (K : ℝ) / L = K * (1 / L) by ring]

/-- Split the exact count after level J. A moving-cutoff dense estimate and
per-level sparse estimates give the terminal packing count. -/
theorem packing_log_split_bound {N J K : ℕ} (hn : 3 ≤ N)
    (hi : 6 * (J+K) + 2 * N ≤ N * (N - 1))
    {C A D : ℝ} (hc : 0 ≤ C)
    (hdense : |(∑ i ∈ range J, log (levelRatio N i)) - A| ≤ D)
    (hsharp : ∀ k < K, let h := ((N : ℝ) - 1) * packingDensity N (J+k)
                       |levelRatio N (J+k) - 1| ≤ C * (1 / (h * √h) + 1 / ((N : ℝ) - 1)))
    (hsmall : ∀ k < K, let h := ((N : ℝ) - 1) * packingDensity N (J+k)
                       C * (1 / (h * √h) + 1 / ((N : ℝ) - 1)) ≤ 1 / 2) :
    let H := ((N : ℝ) - 1) * packingDensity N (J+K)
    |log (packingCount N (J+K)) - packingBaseline N (J+K) - A| ≤
      D + 2 * C * ((N : ℝ) / (3 * √H) + K / ((N : ℝ) - 1)) := by
  intro H
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hl : 0 < (N : ℝ) - 1 := by linarith
  let h := fun k => ((N : ℝ) - 1) * packingDensity N (J+k)
  have hh (k : ℕ) (hk : k ≤ K) : 0 < h k := by
    unfold h packingDensity
    have : 0 < N * (N - 1) - 6 * (J+k) := by omega
    positivity
  have step (k : ℕ) (hk : k < K) : h k - h (k+1) = 6 / N := by
    unfold h
    rw [packingDensity_eq hn (by omega), packingDensity_eq hn (by omega)]
    unfold packingCapacity
    push_cast
    field_simp
    ring
  rw [packing_log_telescope hn (by omega) (fun _ _ => packingLevel_nonempty_of_leave
      (by omega) (by omega)), sum_range_add, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hdense ((abs_sum_le_sum_abs _ _).trans
    (sparse_tail_sum h (fun k => levelRatio N (J+k)) (by positivity) hl hc hh step hsharp hsmall)))

end StsE2E
