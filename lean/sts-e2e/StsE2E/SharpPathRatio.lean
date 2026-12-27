module

public import StsE2E.SignedLinks
public import StsE2E.SparseTail

/-!
# Theorem 4.3 from two sharp simple-path estimates
The remaining input concerns actual sums under the canonical Sinkhorn rule.
The statement below does not assume a bound on a ratio of packing counts.
-/

@[expose] public section
namespace StsE2E
open Finset Real Filter
noncomputable section

open scoped Classical in
def SharpPathMeans (N i : ℕ) (hn : 1 ≤ N) (ε : ℝ) : Prop :=
  let L : ℝ := N - (1 : ℝ)
  let p := packingDensity N i
  let h := L * p
  ∃ j : ℕ, 1 ≤ j ∧
    let F := h ^ 2 / L * (1 - p) ^ j * (1 - 1 / h) ^ (j - 1)
    let R := L / h * (1 - p) ^ (j + 1) * (1 - 1 / h) ^ j
    |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N i =>
        if sinkhornValidRule h (ambientGraphMat hn P x) then
          simpleFwdWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x))
        else 0) - F| ≤ ε * F ∧
    |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N (i+1) =>
        if sinkhornValidRule h (ambientGraphMat hn P x) then
          simpleRevWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x))
        else 0) - R * (1 + 1 / h)| ≤ ε * (R * (1 + 1 / h))

def sparseScale (L h : ℝ) := 1 / (h * √h) + 1 / L

theorem sparseScale_eq {L p : ℝ} (hl : 0 < L) (hp : 0 < p) :
    sparseScale L (L*p) = (1 / √(L*p) + p) / (L*p) := by
  unfold sparseScale
  field_simp

theorem sparseScale_le {L h : ℝ} (hh : 2 ≤ h) (hL : h ≤ L) :
    sparseScale L h ≤ 2 / h := by
  have h₁ : 1 ≤ √h := Real.one_le_sqrt.mpr (by linarith)
  have h₀ : 0 < h := by linarith
  unfold sparseScale
  rw [show (2 : ℝ) / h = 1/h + 1/h by ring]
  exact add_le_add (one_div_le_one_div_of_le h₀ (by nlinarith))
    (one_div_le_one_div_of_le h₀ hL)

open scoped Classical in
theorem sharp_ratio_at_level {N i : ℕ} (hn : 20 ≤ N) (hi : 6*i ≤ N*(N-1))
    (hh : 2 ≤ ((N : ℝ) - 1) * packingDensity N i) (hp : packingDensity N i ≤ 1/10)
    {W : ℝ} (hw : 1 ≤ W) :
    let L := (N : ℝ) - 1
    let h := L * packingDensity N i
    W * sparseScale L h ≤ 1/2 →
    SharpPathMeans N i (by omega) (W * sparseScale L h) →
    Nonempty (PackingLevel N (i+1)) ∧ |levelRatio N i - 1| ≤ 22 * W * sparseScale L h := by
  intro L h he hm
  obtain ⟨j,hj,hF,hR⟩ := hm
  have hs := sparse_ratio_of_simple_means hn hj hi hh (hp.trans (by norm_num)) he (sinkhornValidRule h) (sinkhornRule h)
    (fun G hv a => by linarith [((sinkhornRule_spec hv).1 a).1]) hF hR
  refine ⟨hs.1, hs.2.trans ?_⟩
  have hl : 0 < L := by unfold L; linarith [show (20 : ℝ) ≤ N by exact_mod_cast hn]
  have hh' : 2 ≤ h := hh
  have hpos : 0 < h := by linarith
  have hsqrt : √h ≤ h := by nlinarith [sq_sqrt hpos.le]
  have hsmall : (1 / h)^2 ≤ 1 / (h * √h) := by
    rw [div_pow, one_pow, sq]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hv : 0 ≤ sparseScale L h := by unfold sparseScale; positivity
  have ht := mul_le_mul_of_nonneg_right hw hv
  change 16 * (W * sparseScale L h) + 6 * (1 / L) + 3 * (1 / h)^2 ≤ _
  unfold sparseScale at *
  linarith [show 0 < 1 / (h * √h) by positivity]

theorem sparse_ratio_of_sharp_paths {κ C : ℝ} {k : ℕ} {n₀ : ℕ}
    (hκ : 0 < κ) (hc : 1 ≤ C)
    (means : ∀ N ≥ n₀, ∀ i : ℕ, ∀ hn : 20 ≤ N, 6*i ≤ N*(N-1) →
      let L := (N : ℝ) - 1
      let h := L * packingDensity N i
      (N : ℝ)^κ ≤ h → h ≤ L/10 →
      SharpPathMeans N i (by omega) (C * log N ^ k * sparseScale L h)) :
    ∃ n₁ : ℕ, ∀ N ≥ n₁, ∀ i : ℕ, 6*i ≤ N*(N-1) →
      let L := (N : ℝ) - 1
      let p := packingDensity N i
      let h := L * p
      (N : ℝ)^κ ≤ h → h ≤ L/10 →
      Nonempty (PackingLevel N i) ∧ Nonempty (PackingLevel N (i+1)) ∧
      |levelRatio N i - 1| ≤ 22 * C * log N ^ k * ((1 / √h + p) / h) ∧
      22 * C * log N ^ k * sparseScale L h ≤ 1/2 := by
  obtain ⟨n₂,_,hne⟩ := packingLevel_nonempty_enlarged hκ
  have hc' : 0 < C := by linarith
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hκ).bound
      (show 0 < 1 / (88 * C) by positivity))
  refine ⟨max (max n₀ n₂) (max 20 (Nat.ceil (max R (exp 1)))), ?_⟩
  intro N hn i hi L p h hlow hhigh
  have hN : 20 ≤ N := by omega
  have hl : 0 < L := by unfold L; linarith [show (20 : ℝ) ≤ N by exact_mod_cast hN]
  have hn' : (0 : ℝ) < N := by positivity
  have hR' : max R (exp 1) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (max R (exp 1)) ≤ N by omega))
  have hlog : 1 ≤ log N := (le_log_iff_exp_le hn').mpr ((le_max_right _ _).trans hR')
  have hW : 1 ≤ C * log N ^ k := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hlog)
  have hbound : 88 * (C * log N ^ k) ≤ h := by
    have hs := hR N ((le_max_left _ _).trans hR')
    rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), rpow_natCast,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hs
    linarith
  have hh : 2 ≤ h := by linarith
  have hp : 0 < p := pos_of_mul_pos_right (show 0 < L * p by change 0 < h; linarith) hl.le
  have hsmall : 22 * C * log N ^ k * sparseScale L h ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (sparseScale_le hh (by linarith : h ≤ L))
      (by positivity : 0 ≤ 22 * C * log N ^ k)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  have he : C * log N ^ k * sparseScale L h ≤ 1/2 := by
    linarith
  have hp' : p ≤ 1/10 := by
    change L*p ≤ L/10 at hhigh
    apply le_of_mul_le_mul_left _ hl
    linarith
  have hm := means N (by omega) i hN hi hlow hhigh
  obtain ⟨hnx,hr⟩ := sharp_ratio_at_level hN hi hh hp' hW he hm
  refine ⟨hne N i (by omega) hi ?_, hnx, ?_, hsmall⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    change _ ≤ h
    linarith
  · change _ ≤ 22 * (C * log N ^ k) * sparseScale L (L*p) at hr
    rw [sparseScale_eq hl hp, ← mul_assoc] at hr
    exact hr

end
end StsE2E
