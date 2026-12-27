module

public import StsE2E.SharpPathRatio

/-!
# Appendix A. Removing the exceptional sets in the two simple walk means

The concentration and deterministic bounds control the contribution outside
the two typical sets. The estimates *inside* the sets are separate inputs.
-/

@[expose] public section
namespace StsE2E
open Finset Real
open scoped Classical
noncomputable section

def simpleForwardMean {N i : ℕ} (hn : 1 ≤ N) (j : ℕ) (h : ℝ) (P : PackingLevel N i) :=
  (N : ℝ)⁻¹ * ∑ x : Fin N, if sinkhornValidRule h (ambientGraphMat hn P x) then
    simpleFwdWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x)) else 0

def simpleReverseMean {N i : ℕ} (hn : 1 ≤ N) (j : ℕ) (h : ℝ) (P : PackingLevel N i) :=
  (N : ℝ)⁻¹ * ∑ x : Fin N, if sinkhornValidRule h (ambientGraphMat hn P x) then
    simpleRevWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x)) else 0

theorem simpleForwardMean_bound {N i j : ℕ} (hn : 2 ≤ N) (hj : 1 ≤ j)
    {h : ℝ} (hh : 0 < h) (P : PackingLevel N i) :
    |simpleForwardMean (by omega) j h P| ≤ (N : ℝ) := by
  have hn1 : 1 ≤ N := by omega
  have hn' : (0 : ℝ) < N := by positivity
  unfold simpleForwardMean
  rw [abs_mul, abs_of_pos (by positivity : 0 < (N : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine le_trans (b := (N : ℝ)⁻¹ * ∑ _ : Fin N, (N : ℝ)) ?_ (by simp [inv_mul_cancel_left₀ hn'.ne'])
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
  split_ifs with hv
  · let f := sinkhornRule h (ambientGraphMat hn1 P x)
    have hs := sinkhornRule_spec hv
    have hf : ∀ a, 0 ≤ f a := fun a => le_trans (by norm_num) (hs.1 a).1
    have hnn : 0 ≤ simpleFwdWeightSum (j := j) hn1 P x h f := by
      unfold simpleFwdWeightSum
      exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => scaledW_nonneg hn1 P x hh.le hf _ _
    rw [abs_of_nonneg hnn]
    have hdet := (lemma_A19_deterministic_bounds (j := j) hn P x hh f hf
      (fun a => (hs.1 a).2) hs.2).2.1
    have hge : 0 ≤ equalEndWalkMass hn1 P x h f j := by
      rw [equalEndWalkMass_eq_sum_walks hn hj P x hh]
      exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => scaledW_nonneg hn1 P x hh.le hf _ _
    have hle := (fwd_simple_sandwich hn hj P x hh f hf).1
    change simpleFwdWeightSum (j := j) hn1 P x h f ≤ _
    linarith
  · simp

theorem simpleReverseMean_bound {N i j : ℕ} (hn : 2 ≤ N)
    {h : ℝ} (hh : 0 < h) (P : PackingLevel N i) :
    |simpleReverseMean (by omega) j h P| ≤ 4 * N / h := by
  have hn' : (0 : ℝ) < N := by positivity
  unfold simpleReverseMean
  rw [abs_mul, abs_of_pos (by positivity : 0 < (N : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine le_trans (b := (N : ℝ)⁻¹ * ∑ _ : Fin N, 4 * (N : ℝ) / h) ?_
    (by simp [inv_mul_cancel_left₀ hn'.ne'])
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
  split_ifs with hv
  · have hs := sinkhornRule_spec hv
    obtain ⟨hl,hu⟩ := simpleRevWeightSum_le_deterministic (j := j) hn P x hh _
      (fun a => le_trans (by norm_num) (hs.1 a).1) (fun a => (hs.1 a).2) hs.2
    rwa [abs_of_nonneg hl]
  · rw [abs_zero]; positivity

theorem restore_typical_mean {N i : ℕ} [Nonempty (PackingLevel N i)]
    (g : PackingLevel N i → ℝ) {μ ε h s : ℝ} (hn : 20 ≤ N)
    (hg : ∀ P, |g P| ≤ 4 * N)
    (ht : unifProb (fun P : PackingLevel N i => ¬TypicalEvent h s P) ≤ 14 * (N : ℝ)^(-30 : ℤ))
    (hμ : 1 / (N : ℝ)^2 ≤ μ)
    (hmean : |unifExp (fun P => if TypicalEvent h s P then g P else 0) - μ| ≤ ε * μ) :
    |unifExp g - μ| ≤ (ε + 1 / (N : ℝ)^2) * μ := by
  have hn' : (20 : ℝ) ≤ N := by exact_mod_cast hn
  have he : unifExp g - μ =
      (unifExp (fun P => if TypicalEvent h s P then g P else 0) - μ) +
      unifExp (fun P => if ¬TypicalEvent h s P then g P else 0) := by
    rw [sub_add_eq_add_sub, ← unifExp_add]
    congr 2
    ext P
    by_cases hp : TypicalEvent h s P <;> simp [hp]
  rw [he, add_mul]
  refine (abs_add_le _ _).trans (add_le_add hmean ?_)
  refine (unifExp_ite_le_mul_prob _ _ (by positivity : 0 ≤ 4 * (N : ℝ))
    (fun P _ => hg P)).trans ?_
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * (N : ℝ))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 1 / (N : ℝ)^2))
  have hpow : (56 : ℝ) ≤ (N : ℝ)^25 := by
    exact le_trans (by norm_num : (56 : ℝ) ≤ 20^25) (by gcongr)
  rw [zpow_neg, zpow_ofNat]
  field_simp
  linarith [hpow]

theorem adjacent_typical_tails {κ : ℝ} (hk : 0 < κ) :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, ∀ i : ℕ, 6*(i+1) + 2*N ≤ N*(N-1) →
      let h := ((N : ℝ)-1) * packingDensity N i
      (1/2 : ℝ) * (N : ℝ)^κ ≤ h → h ≤ ((N : ℝ)-1)/8 →
      unifProb (fun P : PackingLevel N i => ¬TypicalEvent h 1 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) ∧
      unifProb (fun P : PackingLevel N (i+1) => ¬TypicalEvent h 2 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) := by
  obtain ⟨n₀,h₀,hreg⟩ := enlarged_regime_params_of_large_N hk
  refine ⟨n₀,?_⟩
  intro N hn i hi h hlo hhi
  have hs : 100 ≤ N := by omega
  have hi' : 6*(i+1) ≤ N*(N-1) := by omega
  have hne : Nonempty (PackingLevel N i) := packingLevel_nonempty_of_leave (by omega) (by omega)
  have hne' : Nonempty (PackingLevel N (i+1)) := packingLevel_nonempty_of_leave (by omega) hi
  have hh := hreg N hn h hlo (by
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]; exact hhi)
  obtain ⟨h1,h2,h3,_,h4⟩ := hh
  have ht := h4 1 le_rfl (by norm_num)
  have ha := prop_4_1_typical_event_tail hs (by omega : 6*i ≤ N*(N-1)) h3 hhi
    (by have hx := ht.1; rw [one_mul] at hx; exact hx)
  have hb := prop_4_1_typical_event_tail hs hi'
    (by rw [h_succ_eq_sub_six_div_N]; exact h1)
    (by rw [h_succ_eq_sub_six_div_N]; rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at h2; exact h2)
    (by rw [h_succ_eq_sub_six_div_N]; exact ht.2.1)
  rw [h_succ_eq_sub_six_div_N] at hb
  exact ⟨ha, (unifProb_mono fun P hnot hT => hnot (typical_shift_one_to_two hs h1 P hT)).trans hb⟩

theorem coarse_ratio_of_typical_means {N i j : ℕ} (hn : 20 ≤ N) (hj : 1 ≤ j)
    (hi : 6*(i+1) + 2*N ≤ N*(N-1)) {C : ℝ} (hc : 1 ≤ C) :
    let L := (N : ℝ)-1
    let p := packingDensity N i
    let h := L * p
    let F := h^2 / L * (1-p)^j * (1-1/h)^(j-1)
    let R := L / h * (1-p)^(j+1) * (1-1/h)^j
    6*C ≤ h → h ≤ L/8 → 1 / (N : ℝ)^2 ≤ F → 1 / (N : ℝ)^2 ≤ R →
    unifProb (fun P : PackingLevel N i => ¬TypicalEvent h 1 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) →
    unifProb (fun P : PackingLevel N (i+1) => ¬TypicalEvent h 2 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) →
    |unifExp (fun P : PackingLevel N i => if TypicalEvent h 1 P then
      simpleForwardMean (by omega) j h P else 0) - F| ≤ C/h * F →
    |unifExp (fun P : PackingLevel N (i+1) => if TypicalEvent h 2 P then
      simpleReverseMean (by omega) j h P else 0) - R| ≤ C/h * R →
    |levelRatio N i - 1| ≤ 57*C/h := by
  intro L p h F R hlo hhi hF hR ht ht' hf hr
  have hne : Nonempty (PackingLevel N i) := packingLevel_nonempty_of_leave (by omega) (by omega)
  have hne' : Nonempty (PackingLevel N (i+1)) := packingLevel_nonempty_of_leave (by omega) hi
  have hn' : (20 : ℝ) ≤ N := by exact_mod_cast hn
  have hl : 0 < L := by unfold L; linarith
  have hh : 0 < h := by linarith
  have hp : p ≤ 1/8 := le_of_mul_le_mul_left (by change L*p ≤ _ at hhi; linarith) hl
  have h2 : 1 / (N : ℝ)^2 ≤ 1 / h :=
    one_div_le_one_div_of_le hh (by unfold L at hhi; nlinarith)
  have h1 : 1/h ≤ C/h := div_le_div_of_nonneg_right hc hh.le
  have hfp : 0 ≤ F := le_trans (by positivity) hF
  have hrp : 0 ≤ R := le_trans (by positivity) hR
  have hf' := restore_typical_mean _ hn (fun P => (simpleForwardMean_bound
    (by omega : 2 ≤ N) hj hh P).trans (by linarith)) ht hF hf
  have hr' := restore_typical_mean _ hn (fun P => (simpleReverseMean_bound
    (j := j) (by omega : 2 ≤ N) hh P).trans (by rw [div_le_iff₀ hh]; nlinarith)) ht' hR hr
  unfold simpleForwardMean at hf'
  unfold simpleReverseMean at hr'
  rw [unifExp_mul_left, unifExp_sum_comm] at hf' hr'
  have hs := sparse_ratio_of_simple_means hn hj (by omega : 6*i ≤ N*(N-1))
    (by change 2 ≤ h; linarith) hp
    (show 3*C/h ≤ 1/2 by rw [div_le_iff₀ hh]; linarith)
    (sinkhornValidRule h) (sinkhornRule h)
    (fun G hv a => le_trans (by norm_num) ((sinkhornRule_spec hv).1 a).1)
  have heq : 3*C/h = 3*(C/h) := by ring
  have heq' : 57*C/h = 57*(C/h) := by ring
  have hpos : 0 < 1/h := by positivity
  have hf'' : C/h + 1 / (N : ℝ)^2 ≤ 3*C/h := by rw [heq]; linarith only [hpos,h1,h2]
  have hres := hs (hf'.trans (mul_le_mul_of_nonneg_right hf'' hfp))
  have hrev : ∀ X : ℝ, |X - R| ≤ (C/h + 1 / (N : ℝ)^2)*R →
      |X - R * (1+1/h)| ≤ 3*C/h * (R * (1+1/h)) := by
    intro X hX
    rw [show X - R * (1+1/h) = (X-R) - (1/h)*R by ring]
    refine (abs_sub _ _).trans ((add_le_add hX le_rfl).trans ?_)
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/h*R), ← add_mul]
    exact mul_le_mul (by rw [heq]; linarith only [h1,h2]) (by nlinarith [show 0 ≤ R * (1/h) by positivity])
      hrp (by positivity)
  refine (hres (hrev _ hr')).2.trans ?_
  have hlh := one_div_le_one_div_of_le hh (by linarith : h ≤ L)
  have hx : 1/h ≤ 1 := by rw [div_le_iff₀ hh]; linarith
  change 16 * (3*C/h) + 6*(1/L) + 3*(1/h)^2 ≤ _
  rw [heq,heq']
  nlinarith only [hpos,h1,hlh,hx]
end
end StsE2E
