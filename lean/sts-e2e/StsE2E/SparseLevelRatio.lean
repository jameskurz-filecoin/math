module

public import StsE2E.CyclicPacking
public import StsE2E.SparseForward

/-!
# Appendix A.4. Finite four-term cancellation

The two hypotheses about simple path means below are estimates on the actual
packing spaces. The reverse estimate is centred at R(1+1/h). We retain both
finite host-size corrections in the nominal ratio.
-/

@[expose] public section
namespace StsE2E
open Finset Matrix Real

theorem packingLevel_nonempty_enlarged {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧ ∀ (N i : ℕ), N₀ ≤ N → 6 * i ≤ N * (N - 1) →
      (1 / 2 : ℝ) * (N : ℝ) ^ κ₀ ≤ ((N - 1 : ℕ) : ℝ) * packingDensity N i →
      Nonempty (PackingLevel N i) := by
  obtain ⟨R, hr⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hκ₀).eventually (Filter.eventually_ge_atTop (4 : ℝ)))
  refine ⟨max 1000 (Nat.ceil R), le_max_left _ _, ?_⟩
  intro N i hN hi hh
  have hn : 1000 ≤ N := le_trans (le_max_left _ _) hN
  have h := hr N ((Nat.le_ceil R).trans (by exact_mod_cast le_trans (le_max_right _ _) hN))
  have hpos : (0 : ℝ) < N := by positivity
  have hL : 0 < (N : ℝ) - 1 := by linarith [show (1000 : ℝ) ≤ N by exact_mod_cast hn]
  unfold packingDensity at hh
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, ← mul_div_assoc,
    le_div_iff₀ (by positivity)] at hh
  have hd : (2 : ℝ) * N ≤ ((N * (N - 1) - 6 * i : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ hL
    refine le_trans ?_ hh
    nlinarith [mul_le_mul_of_nonneg_right h (mul_pos hpos hL).le]
  have hd' : 2 * N ≤ N * (N - 1) - 6 * i := by exact_mod_cast hd
  exact packingLevel_nonempty_of_leave (by omega) (by omega)

/-- The two factors linear in 1/h cancel exactly. -/
theorem four_term_cancellation {q r x d t ε : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ d) (hr : |r - 1| ≤ 4 * ε)
    (hbal : q * ((1 - d) * ((1 - x) * (1 + x))) = r * (1 + t)) :
    |q - 1| ≤ 16 * ε + 6 * d + 3 * x ^ 2 := by
  let D := (1 - d) * ((1 - x) * (1 + x))
  have hD : 3 / 8 ≤ D := by
    unfold D
    calc
      _ = (1 / 2 : ℝ) * (3 / 4) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
  have hE : 0 ≤ ε := by linarith [abs_nonneg (r - 1)]
  have htail : |1 + t - D| ≤ 2 * d + x ^ 2 := by
    unfold D
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hd (sq_nonneg x),
      mul_nonneg (show 0 ≤ 1 - d by linarith) (sq_nonneg x)]
  have hid : (q - 1) * D = (r - 1) * (1 + t) + (1 + t - D) := by
    change q * D = _ at hbal
    linarith
  have hmain : |q - 1| * D ≤ 6 * ε + (2 * d + x ^ 2) := by
    rw [← abs_of_pos (show 0 < D by linarith), ← abs_mul, hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ htail)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + t)]
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ 1 + t by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hD (abs_nonneg (q - 1))]

/- Use the simple-walk means and the exact nominal ratio, including the two
finite-size corrections, to control q at a single sparse level. -/
open scoped Classical in
theorem sparse_ratio_of_simple_means {N i j : ℕ} (hN : 20 ≤ N) (hj : 1 ≤ j)
    (hi : 6 * i ≤ N * (N - 1))
    (hh : 2 ≤ ((N : ℝ) - 1) * packingDensity N i) (hp : packingDensity N i ≤ 1 / 8)
    {ε : ℝ} (he : ε ≤ 1 / 2)
    (valid : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ → Prop) [DecidablePred valid]
    (f : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ → (Fin (N - 1) → ℝ))
    (hf : ∀ G, valid G → ∀ a, 0 ≤ f G a) :
    let L : ℝ := N - (1 : ℝ)
    let p := packingDensity N i
    let h := L * p
    let F := h ^ 2 / L * (1 - p) ^ j * (1 - 1 / h) ^ (j - 1)
    let R := L / h * (1 - p) ^ (j + 1) * (1 - 1 / h) ^ j
    |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N i =>
        if valid (ambientGraphMat (by omega) P x) then
          simpleFwdWeightSum (j := j) (by omega) P x h (f (ambientGraphMat (by omega) P x))
        else 0) - F| ≤ ε * F →
    |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N (i+1) =>
        if valid (ambientGraphMat (by omega) P x) then
          simpleRevWeightSum (j := j) (by omega) P x h (f (ambientGraphMat (by omega) P x))
        else 0) - R * (1 + 1 / h)| ≤ ε * (R * (1 + 1 / h)) →
    Nonempty (PackingLevel N (i+1)) ∧
      |levelRatio N i - 1| ≤ 16 * ε + 6 * (1 / L) + 3 * (1 / h) ^ 2 := by
  intro L p h F R hF hR
  have hn : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 19 ≤ L := by unfold L; linarith
  have hl' : 0 < L - 1 := by linarith
  have hh' : 2 ≤ h := hh
  have hpos : 0 < h := by linarith
  have hpp : 0 < p := pos_of_mul_pos_right (show 0 < L * p from hpos) (by linarith)
  have hρ : 0 < 1 - p := by change p ≤ _ at hp; linarith
  have hx : 1 / h ≤ 1 / 2 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  have hβ : 0 < 1 - 1 / h := by linarith
  have hfp : 0 < F := by unfold F; positivity
  have hrp : 0 < R := by unfold R; positivity
  have hsrc : Nonempty (PackingLevel N i) := by
    apply packingLevel_nonempty_of_leave (by omega)
    unfold packingDensity at hh
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hh
    have hd : (2 : ℝ) * N ≤ ((N * (N - 1) - 6 * i : ℕ) : ℝ) := by
      apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) - 1 by linarith)
      linarith
    have hd' : 2 * N ≤ N * (N - 1) - 6 * i := by exact_mod_cast hd
    omega
  have hm := prop_A20_ratio_and_nonempty_of_simple_means (i := i) (j := j)
    (by omega : 2 ≤ N) hpos valid f hf hfp (mul_pos hrp (show 0 < 1 + 1 / h by positivity))
    (by linarith : ε < 1) he hF (fun [_] => hR)
  refine ⟨hm.1, ?_⟩
  let r := ((packingCount N (i+1) : ℝ) / packingCount N i) / (F / (R * (1 + 1 / h)))
  have hr : |r - 1| ≤ 4 * ε := hm.2.trans (by linarith)
  have ht : 6 / ((N : ℝ) * L * (1 - p)) ≤ 1 / L := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht' : 6 ≤ (N : ℝ) * (1 - p) := by change p ≤ _ at hp; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht' (show 0 ≤ L by linarith)]
  refine four_term_cancellation (by positivity) hx (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    (by positivity) ht hr ?_
  have hn0 : F / R = tripleScale N * p ^ 3 / ((i + 1 : ℕ) : ℝ) *
      (L / ((L - 1) * (1 - 1 / h))) * (1 + 6 / ((N : ℝ) * L * (1 - p))) := by
    have nom := exact_nominal_ratio_eq (by omega : 3 ≤ N) hj hi hpp
      (show p < 1 by linarith) (show 1 < h by linarith)
    change F / R = ((N : ℝ) * L * (L - 1) / 6 * p ^ 3 / ((i : ℝ) + 1)) * _ * _ at nom
    rw [Nat.cast_add, Nat.cast_one]
    have e : tripleScale N = (N : ℝ) * L * (L - 1) / 6 := by unfold tripleScale L; ring
    rw [e]; exact nom
  have ht0 : 0 < tripleScale N := by
    unfold tripleScale
    have : 0 < (N : ℝ) - 2 := by linarith
    have : 0 < (N : ℝ) - 1 := by linarith
    positivity
  have ha : 0 < (packingCount N i : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hsrc)
  have e : F / (R * (1 + 1 / h)) = F / R / (1 + 1 / h) := by field_simp
  unfold r levelRatio
  rw [e, hn0]
  change ((i + 1 : ℕ) : ℝ) * (packingCount N (i+1) : ℝ) /
    ((packingCount N i : ℝ) * (tripleScale N * p ^ 3)) * _ = _
  field_simp

end StsE2E
