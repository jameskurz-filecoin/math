module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.TriangleBarrier
public import DKPAbsorberBarrier.MultisetTradeQ4
public import DKPAbsorberBarrier.MultisetTradeQ5Close
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# End-to-End Packaging of `d_abs(K_q) ≥ q` for `q = 3, 4, 5` (DKP Definitions 1.8–1.10)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Packages the exact Delcourt–Kelly–Postle Definitions 1.8–1.10 (`DensLe`, `Admissible`, and
`dAbs q := sInf {r | Admissible q r}`) on vertex universe `ℕ` and combines the explicit connected
`(q - 1)`-regular bipartite circulant leave `bipCircEdges q 1` with the end-to-end absorber
density barriers (`k3_absorber_sharp_barrier`, `k4_absorber_strict_gt_four`,
`k5_absorber_strict_gt_five`) to derive:
- Strict non-attainment: `Admissible q r → q < r` for `q = 3, 4, 5`,
- Literal threshold lower bounds: `(∃ r, Admissible q r) → q ≤ dAbs q` for `q = 3, 4, 5`
  (where nonemptiness of `{r | Admissible q r}` is supplied by DKP Theorems 1.14 and 1.15).
-/

@[expose] public section

namespace DKPAbsorberBarrier

open Finset

/-- Delcourt–Kelly–Postle Definitions 1.8–1.9: rooted `2`-density bound `m_2(A, R) ≤ r`
for a finite simple edge set `E` on `ℕ` with root set `R`. -/
def DensLe (E : Finset (Finset ℕ)) (R : Finset ℕ) (r : ℝ) : Prop :=
  (∀ H ⊆ E, (vertsOf H \ R).Nonempty → (H.card : ℝ) / ((vertsOf H \ R).card : ℝ) ≤ r) ∧
  (∀ H ⊆ E, 3 ≤ (vertsOf H).card → ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - 2) ≤ r)

/-- Delcourt–Kelly–Postle Definition 1.10: `r > 0` is admissible for `K_q`-absorbers if for every
bound `C₁` on leave order there exists `C₂` such that every `K_q`-divisible simple graph on at most
`C₁` vertices admits a `K_q`-absorber on at most `C₂` vertices with rooted `2`-density `≤ r`. -/
def Admissible (q : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ, ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
    V_L.card ≤ C₁ → IsSimpleEdgeSet E_L → vertsOf E_L ⊆ V_L →
    (q.choose 2 ∣ E_L.card) → (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) →
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset ℕ)),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
      IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧ DensLe E_A V_L r

/-- Delcourt–Kelly–Postle Definition 1.10: the `K_q`-absorber density threshold `d_abs(K_q)`. -/
noncomputable def dAbs (q : ℕ) : ℝ := sInf {r | Admissible q r}

section TransportToNat

variable {W : Type*}

private def pushEdges (f : W → ℕ) (E : Finset (Finset W)) : Finset (Finset ℕ) :=
  E.image (Finset.image f)

private lemma pushEdges_simple (f : W → ℕ) (hf : Function.Injective f) {E : Finset (Finset W)}
    (h : IsSimpleEdgeSet E) : IsSimpleEdgeSet (pushEdges f E) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
  rw [Finset.card_image_of_injective _ hf]
  exact h _ he'

private lemma pushEdges_card (f : W → ℕ) (hf : Function.Injective f) (E : Finset (Finset W)) :
    (pushEdges f E).card = E.card :=
  Finset.card_image_of_injective _ (Finset.image_injective hf)

private lemma pushEdges_deg [DecidableEq W] (f : W → ℕ) (hf : Function.Injective f)
    (E : Finset (Finset W)) (a : W) : degOf (pushEdges f E) (f a) = degOf E a := by
  unfold degOf pushEdges
  rw [Finset.filter_image, Finset.card_image_of_injective _ (Finset.image_injective hf)]
  congr 1
  ext e
  simp [hf.eq_iff]

private lemma pushEdges_free (f : W → ℕ) (hf : Function.Injective f) {q : ℕ} (hq : 2 ≤ q)
    {E : Finset (Finset W)} (h : IsKqFree q E) : IsKqFree q (pushEdges f E) := by
  classical
  intro Q hQ hsub
  have hr : ∀ x ∈ Q, ∃ a, f a = x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) x
    have hmem : ({x, y} : Finset ℕ) ∈ pushEdges f E := hsub (by
      unfold cliqueEdges
      rw [Finset.mem_powersetCard]
      exact ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption,
        Finset.card_pair (Ne.symm hxy)⟩)
    obtain ⟨e', _, he⟩ := Finset.mem_image.1 hmem
    have hx' : x ∈ e'.image f := by rw [he]; simp
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hx'
    exact ⟨a, ha⟩
  let Q' := Q.preimage f hf.injOn
  have hQ' : Q'.image f = Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_preimage.1 ha
    · intro hx
      obtain ⟨a, rfl⟩ := hr x hx
      exact Finset.mem_image_of_mem _ (Finset.mem_preimage.2 hx)
  refine h Q' (by rw [← hQ, ← hQ', Finset.card_image_of_injective _ hf]) ?_
  intro e he
  unfold cliqueEdges at he
  rw [Finset.mem_powersetCard] at he
  have hmem : e.image f ∈ pushEdges f E := hsub (by
    unfold cliqueEdges
    rw [Finset.mem_powersetCard]
    exact ⟨by rw [← hQ']; exact Finset.image_subset_image he.1,
      by rw [Finset.card_image_of_injective _ hf]; exact he.2⟩)
  obtain ⟨e', he', hee⟩ := Finset.mem_image.1 hmem
  rwa [← Finset.image_injective hf hee]

private lemma pushEdges_conn [DecidableEq W] [Fintype W] (f : W → ℕ) {E : Finset (Finset W)}
    (h : IsGraphConnectedOn E Finset.univ) :
    IsGraphConnectedOn (pushEdges f E) (Finset.univ.image f) := by
  intro u hu v hv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hv
  have key : ∀ x y, edgeAdj E x y → edgeAdj (pushEdges f E) (f x) (f y) := by
    intro x y hxy
    unfold edgeAdj at *
    have hmem := Finset.mem_image_of_mem (Finset.image f) hxy
    simpa [pushEdges] using hmem
  have gen : ∀ c, Relation.ReflTransGen (edgeAdj E) a c →
      Relation.ReflTransGen (edgeAdj (pushEdges f E)) (f a) (f c) := by
    intro c hc
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (key _ _ hbc)
  exact gen b (h a (Finset.mem_univ _) b (Finset.mem_univ _))

private def bipNatEmb (N : ℕ) : Fin N ⊕ Fin N → ℕ :=
  Sum.elim (fun i => i.1) (fun i => N + i.1)

private lemma bipNatEmb_injective (N : ℕ) : Function.Injective (bipNatEmb N) := by
  rintro (a | a) (b | b) h <;> simp [bipNatEmb] at h <;> first | (congr 1; exact Fin.ext h) | omega

end TransportToNat

/-- Explicit connected `(q - 1)`-regular bipartite `K_q`-free `K_q`-divisible leave `L(q, 1)`
embedded on vertex set `ℕ` with `2q` vertices. -/
theorem bipCircLeaveNat_exists (q : ℕ) (hq : 3 ≤ q) :
    ∃ (E : Finset (Finset ℕ)) (V_L : Finset ℕ),
      V_L.card = 2 * q ∧
      IsSimpleEdgeSet E ∧
      vertsOf E ⊆ V_L ∧
      (q.choose 2 ∣ E.card) ∧
      (∀ v ∈ V_L, degOf E v = q - 1) ∧
      IsKqFree q E ∧
      IsGraphConnectedOn E V_L ∧
      E.Nonempty := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bipCircEdges_properties q 1 hq le_rfl
  have hi := bipNatEmb_injective (1 * q)
  refine ⟨pushEdges (bipNatEmb (1 * q)) (bipCircEdges q 1 hq le_rfl),
    Finset.univ.image (bipNatEmb (1 * q)), ?_, pushEdges_simple _ hi h1, ?_, ?_, ?_,
    pushEdges_free _ hi (by omega) h5, pushEdges_conn _ h6, ?_⟩
  · rw [Finset.card_image_of_injective _ hi]
    simp
    ring
  · intro x hx
    unfold vertsOf at hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.1 he
    exact Finset.image_subset_image (Finset.subset_univ _) hxe
  · rw [pushEdges_card _ hi]
    exact h3
  · intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
    rw [pushEdges_deg _ hi]
    exact h4 a
  · rw [← Finset.card_pos, pushEdges_card _ hi, h2]
    exact Nat.mul_pos (by omega) (by omega)

/-- Strict non-attainment at `q = 3`: every admissible `K_3`-absorber density satisfies `r > 3`. -/
theorem admissible_gt_three {r : ℝ} (h : Admissible 3 r) : 3 < r := by
  obtain ⟨E, V_L, hc, hs, hv, hd, hdeg, hfree, _, hne⟩ := bipCircLeaveNat_exists 3 (by norm_num)
  obtain ⟨_, hAdm⟩ := h
  obtain ⟨C₂, hC₂⟩ := hAdm (2 * 3)
  obtain ⟨E_A, V_A, B₁, B₂, _, _, _, hAbs, hDens, _⟩ :=
    hC₂ E V_L hc.le hs hv hd (fun v hvv => by rw [hdeg v hvv])
  obtain ⟨H, hH, hU, _, hb⟩ :=
    k3_absorber_sharp_barrier le_rfl hAbs hne hfree (hasGirthGe_four_of_triangleFree hfree)
  have hp : (0 : ℝ) < ((vertsOf H \ V_L).card : ℝ) := by exact_mod_cast hU.card_pos
  have hle := hDens H hH hU
  have hpos : (0 : ℝ) < ((4 - 3 : ℕ) : ℝ) / ((vertsOf H \ V_L).card : ℝ) := by
    have h1 : (0 : ℝ) < ((4 - 3 : ℕ) : ℝ) := by norm_num
    positivity
  linarith

/-- Strict non-attainment at `q = 4`: every admissible `K_4`-absorber density satisfies `r > 4`. -/
theorem admissible_gt_four {r : ℝ} (h : Admissible 4 r) : 4 < r := by
  obtain ⟨E, V_L, hc, hs, hv, hd, hdeg, hfree, hconn, hne⟩ := bipCircLeaveNat_exists 4 (by norm_num)
  obtain ⟨_, hAdm⟩ := h
  obtain ⟨C₂, hC₂⟩ := hAdm (2 * 4)
  obtain ⟨E_A, V_A, B₁, B₂, _, _, _, hAbs, hDens, _⟩ :=
    hC₂ E V_L hc.le hs hv hd (fun v hvv => by rw [hdeg v hvv])
  obtain ⟨H, hH, hU, _, hb⟩ :=
    MultisetTrade.k4_absorber_strict_gt_four hAbs hne hfree (fun v hvv => hdeg v hvv) hconn (by omega)
  have hp : (0 : ℝ) < ((vertsOf H \ V_L).card : ℝ) := by exact_mod_cast hU.card_pos
  have hle := hDens H hH hU
  have hpos : (0 : ℝ) < (6 : ℝ) / ((vertsOf H \ V_L).card : ℝ) := by positivity
  linarith

/-- Strict non-attainment at `q = 5`: every admissible `K_5`-absorber density satisfies `r > 5`. -/
theorem admissible_gt_five {r : ℝ} (h : Admissible 5 r) : 5 < r := by
  obtain ⟨E, V_L, hc, hs, hv, hd, hdeg, hfree, hconn, hne⟩ := bipCircLeaveNat_exists 5 (by norm_num)
  obtain ⟨_, hAdm⟩ := h
  obtain ⟨C₂, hC₂⟩ := hAdm (2 * 5)
  obtain ⟨E_A, V_A, B₁, B₂, _, _, _, hAbs, hDens, _⟩ :=
    hC₂ E V_L hc.le hs hv hd (fun v hvv => by rw [hdeg v hvv])
  obtain ⟨H, hH, hU, _, hb⟩ :=
    MultisetTrade.k5_absorber_strict_gt_five hAbs hne hfree (fun v hvv => hdeg v hvv) hconn (by omega)
  have hp : (0 : ℝ) < ((vertsOf H \ V_L).card : ℝ) := by exact_mod_cast hU.card_pos
  have hle := hDens H hH hU
  have hpos : (0 : ℝ) < (10 : ℝ) / ((vertsOf H \ V_L).card : ℝ) := by positivity
  linarith

/-- End-to-end literal threshold bound `d_abs(K_3) ≥ 3` (nonemptiness supplied by DKP Thm. 1.14). -/
theorem dAbs_ge_three (h : ∃ r, Admissible 3 r) : 3 ≤ dAbs 3 :=
  le_csInf h fun _ hr => (admissible_gt_three hr).le

/-- End-to-end literal threshold bound `d_abs(K_4) ≥ 4` (nonemptiness supplied by DKP Thm. 1.15). -/
theorem dAbs_ge_four (h : ∃ r, Admissible 4 r) : 4 ≤ dAbs 4 :=
  le_csInf h fun _ hr => (admissible_gt_four hr).le

/-- End-to-end literal threshold bound `d_abs(K_5) ≥ 5` (nonemptiness supplied by DKP Thm. 1.15). -/
theorem dAbs_ge_five (h : ∃ r, Admissible 5 r) : 5 ≤ dAbs 5 :=
  le_csInf h fun _ hr => (admissible_gt_five hr).le

end DKPAbsorberBarrier

end
