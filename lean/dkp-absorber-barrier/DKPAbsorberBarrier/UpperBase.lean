module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.RankAndUpperBound
public import DKPAbsorberBarrier.DAbsEndToEnd
public import Mathlib.Tactic

/-!
# Upper-Bound Gadgets: Anti-Edge Operator, `q = 3` Cylinder Absorber, and Depth-`ℓ` Star Transformers

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Builds the core density-certified building blocks for the all-`q` upper bound `d_abs(K_q) ≤ q`:
1. Transport, monotonicity, and fresh-embedding lemmas for `HasRooted2Density` and `DensLe`.
2. The anti-edge gadget `K_q - e` and iterated anti-edge operator `applyNabla` (`∇_q G`),
   with `HasRooted2Density ≤ q`.
3. For `q = 3`, a self-contained 1-layer triangular-cylinder + `C_3`-cap absorber `D_{3, h}` for
   `∇_3 K_3 ≅ C_6` achieving `HasRooted2Density ≤ (3 * h + 1) / h = 3 + 1 / h` with a purely
   combinatorial (planarity-free!) path-cut and ring-deficit proof.
4. For `q ≥ 4`, the explicit depth-`ℓ` bipartite-line-graph star transformer (Construction 5.1)
   achieving `HasRooted2Density ≤ (2 * q * (ℓ - 1) + 1) / (2 * (ℓ - 1)) = q + 1 / (2 * (ℓ - 1))`.
-/

@[expose] public section

namespace DKPAbsorberBarrier.UpperBase

open Finset RankAndUpperBound

/-! ### Part 1: Transport, Monotonicity, and Fresh Embeddings -/

section Transport

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

lemma pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := by rw [← h]; simp
    have hb : b ∈ ({c, d} : Finset α) := by rw [← h]; simp
    have hc : c ∈ ({a, b} : Finset α) := by rw [h]; simp
    have hd : d ∈ ({a, b} : Finset α) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

lemma image_sdiff_inj (f : V → W) (hf : Function.Injective f) (s t : Finset V) :
    (s \ t).image f = s.image f \ t.image f := by
  ext w
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨has, hat⟩, rfl⟩
    exact ⟨⟨a, has, rfl⟩, fun ⟨b, hbt, hba⟩ => hat ((hf hba) ▸ hbt)⟩
  · rintro ⟨⟨a, has, rfl⟩, hnot⟩
    exact ⟨a, ⟨has, fun hat => hnot ⟨a, hat, rfl⟩⟩, rfl⟩

lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- Push an edge set along a map `f : V → W`. -/
def mapEdges (f : V → W) (E : Finset (Finset V)) : Finset (Finset W) :=
  E.image (Finset.image f)

omit [DecidableEq V] in
lemma mapEdges_simple (f : V → W) (hf : Function.Injective f) {E : Finset (Finset V)}
    (h : IsSimpleEdgeSet E) : IsSimpleEdgeSet (mapEdges f E) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  rw [Finset.card_image_of_injective _ hf]
  exact h e' he'

omit [DecidableEq V] in
lemma mapEdges_card (f : V → W) (hf : Function.Injective f) (E : Finset (Finset V)) :
    (mapEdges f E).card = E.card :=
  Finset.card_image_of_injective _ (Finset.image_injective hf)

lemma mapEdges_union (f : V → W) (E₁ E₂ : Finset (Finset V)) :
    mapEdges f (E₁ ∪ E₂) = mapEdges f E₁ ∪ mapEdges f E₂ :=
  Finset.image_union _ _

lemma mapEdges_vertsOf (f : V → W) (E : Finset (Finset V)) :
    vertsOf (mapEdges f E) = (vertsOf E).image f := by
  ext w
  simp only [vertsOf, mapEdges, Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, hw⟩
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact ⟨v, ⟨e', he', hv⟩, rfl⟩
  · rintro ⟨v, ⟨e', he', hv⟩, rfl⟩
    exact ⟨e'.image f, ⟨e', he', rfl⟩, Finset.mem_image_of_mem f hv⟩

omit [DecidableEq V] in
lemma mapEdges_cliqueEdges (f : V → W) (hf : Function.Injective f) (Q : Finset V) :
    mapEdges f (cliqueEdges Q) = cliqueEdges (Q.image f) := by
  ext e
  simp only [mapEdges, cliqueEdges, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨e', ⟨hsub, hcard⟩, rfl⟩
    exact ⟨Finset.image_subset_image hsub, by rw [Finset.card_image_of_injective _ hf, hcard]⟩
  · rintro ⟨hsub, hcard⟩
    have hpre : ∀ x ∈ e, ∃ a ∈ Q, f a = x := fun x hx => Finset.mem_image.mp (hsub hx)
    let e' := e.preimage f hf.injOn
    have he'_img : e'.image f = e := by
      ext x
      simp only [Finset.mem_image, e', Finset.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; obtain ⟨a, _, rfl⟩ := hpre x hx; exact ⟨a, hx, rfl⟩
    refine ⟨e', ⟨?_, ?_⟩, he'_img⟩
    · intro a ha
      have hfa : f a ∈ e := Finset.mem_preimage.mp ha
      obtain ⟨b, hbQ, hba⟩ := hpre (f a) hfa
      exact (hf hba) ▸ hbQ
    · rw [← hcard, ← he'_img, Finset.card_image_of_injective _ hf]

lemma mapEdges_isKqDecomp (f : V → W) (hf : Function.Injective f) {q : ℕ}
    {E B : Finset (Finset V)} (h : IsKqDecomp q E B) :
    IsKqDecomp q (mapEdges f E) (mapEdges f B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨Q', hQ', rfl⟩
    rw [Finset.card_image_of_injective _ hf]
    exact h.1 Q' hQ'
  · rw [← h.2.1]
    ext e
    simp only [mapEdges, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨Q, ⟨Q', hQ', rfl⟩, heQ⟩
      rw [← mapEdges_cliqueEdges f hf Q'] at heQ
      rcases Finset.mem_image.mp heQ with ⟨e', he', rfl⟩
      exact ⟨e', ⟨Q', hQ', he'⟩, rfl⟩
    · rintro ⟨e', ⟨Q', hQ', he'⟩, rfl⟩
      refine ⟨Q'.image f, ⟨Q', hQ', rfl⟩, ?_⟩
      rw [← mapEdges_cliqueEdges f hf Q']
      exact Finset.mem_image_of_mem _ he'
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_image.mp hQ₁ with ⟨Q₁', hQ₁', rfl⟩
    rcases Finset.mem_image.mp hQ₂ with ⟨Q₂', hQ₂', rfl⟩
    have hne' : Q₁' ≠ Q₂' := fun heq => hne (heq ▸ rfl)
    rw [← mapEdges_cliqueEdges f hf Q₁', ← mapEdges_cliqueEdges f hf Q₂']
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e₂, he₂, heq⟩
    have := Finset.image_injective hf heq
    exact Finset.disjoint_left.mp (h.2.2 Q₁' hQ₁' Q₂' hQ₂' hne') he₁ (this ▸ he₂)

lemma mapEdges_isKqAbsorber (f : V → W) (hf : Function.Injective f) {q : ℕ}
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (h : IsKqAbsorber q E_L E_A V_L B₁ B₂) :
    IsKqAbsorber q (mapEdges f E_L) (mapEdges f E_A) (V_L.image f) (mapEdges f B₁) (mapEdges f B₂) := by
  refine ⟨mapEdges_simple f hf h.1, mapEdges_simple f hf h.2.1, ?_, ?_, ?_,
    mapEdges_isKqDecomp f hf h.2.2.2.2.2.1, ?_⟩
  · rw [mapEdges_vertsOf]; exact Finset.image_subset_image h.2.2.1
  · intro e he hsub
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    refine h.2.2.2.1 e' he' fun x hx => ?_
    obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem f hx))
    exact (hf hfy) ▸ hy
  · rw [Finset.disjoint_left]
    intro e heL heA
    rcases Finset.mem_image.mp heL with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp heA with ⟨e₂, he₂, heq⟩
    exact Finset.disjoint_left.mp h.2.2.2.2.1 he₁ ((Finset.image_injective hf heq) ▸ he₂)
  · rw [← mapEdges_union]
    exact mapEdges_isKqDecomp f hf h.2.2.2.2.2.2

lemma mapEdges_hasRooted2Density (f : V → W) (hf : Function.Injective f)
    {G : Finset (Finset V)} {R : Finset V} {num den : ℕ}
    (h : HasRooted2Density G R num den) :
    HasRooted2Density (mapEdges f G) (R.image f) num den := by
  have hpre : ∀ H ⊆ mapEdges f G, ∃ H' ⊆ G, mapEdges f H' = H := by
    intro H hH
    let H' := G.filter (fun e => e.image f ∈ H)
    refine ⟨H', Finset.filter_subset _ _, ?_⟩
    ext e
    simp only [mapEdges, H', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e', ⟨_, hmem⟩, rfl⟩; exact hmem
    · intro he
      rcases Finset.mem_image.mp (hH he) with ⟨e', he'G, rfl⟩
      exact ⟨e', ⟨he'G, he⟩, rfl⟩
  constructor
  · intro H hH
    obtain ⟨H', hH'sub, rfl⟩ := hpre H hH
    rw [mapEdges_card f hf, mapEdges_vertsOf, ← image_sdiff_inj f hf,
      Finset.card_image_of_injective _ hf]
    exact h.1 H' hH'sub
  · intro H hH hV3
    obtain ⟨H', hH'sub, rfl⟩ := hpre H hH
    rw [mapEdges_vertsOf, Finset.card_image_of_injective _ hf] at hV3 ⊢
    rw [mapEdges_card f hf]
    exact h.2 H' hH'sub hV3

lemma hasRooted2Density_mono_root {G : Finset (Finset V)} {R₁ R₂ : Finset V} {num den : ℕ}
    (hsub : R₁ ⊆ R₂) (h : HasRooted2Density G R₂ num den) :
    HasRooted2Density G R₁ num den := by
  refine ⟨fun H hH => (h.1 H hH).trans ?_, h.2⟩
  exact Nat.mul_le_mul_left num (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub))

lemma hasRooted2Density_extend_root_disj {G : Finset (Finset V)} {R R' : Finset V} {num den : ℕ}
    (hdisj : Disjoint (vertsOf G \ R) R') (h : HasRooted2Density G R num den) :
    HasRooted2Density G (R ∪ R') num den := by
  refine ⟨fun H hH => ?_, h.2⟩
  have heq : vertsOf H \ (R ∪ R') = vertsOf H \ R := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hv, h1, _⟩; exact ⟨hv, h1⟩
    · rintro ⟨hv, h1⟩
      refine ⟨hv, h1, fun h2 => ?_⟩
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_sdiff.mpr ⟨vertsOf_subset_of_subset hH hv, h1⟩) h2
  rw [heq]
  exact h.1 H hH

lemma hasRooted2Density_mono_rate {G : Finset (Finset V)} {R : Finset V}
    {num₁ den₁ num₂ den₂ : ℕ} (hden₁ : 0 < den₁)
    (hrate : num₁ * den₂ ≤ num₂ * den₁)
    (h : HasRooted2Density G R num₁ den₁) :
    HasRooted2Density G R num₂ den₂ := by
  constructor
  · intro H hH
    have h1 := h.1 H hH
    have h2 : den₁ * (den₂ * H.card) ≤ den₁ * (num₂ * (vertsOf H \ R).card) := by
      calc den₁ * (den₂ * H.card) = den₂ * (den₁ * H.card) := by ring
        _ ≤ den₂ * (num₁ * (vertsOf H \ R).card) := Nat.mul_le_mul_left den₂ h1
        _ = (num₁ * den₂) * (vertsOf H \ R).card := by ring
        _ ≤ (num₂ * den₁) * (vertsOf H \ R).card := Nat.mul_le_mul_right _ hrate
        _ = den₁ * (num₂ * (vertsOf H \ R).card) := by ring
    exact Nat.le_of_mul_le_mul_left h2 hden₁
  · intro H hH hV3
    have h1 := h.2 H hH hV3
    have h2 : den₁ * (den₂ * H.card) ≤ den₁ * (num₂ * ((vertsOf H).card - 2) + den₂) := by
      calc den₁ * (den₂ * H.card) = den₂ * (den₁ * H.card) := by ring
        _ ≤ den₂ * (num₁ * ((vertsOf H).card - 2) + den₁) := Nat.mul_le_mul_left den₂ h1
        _ = (num₁ * den₂) * ((vertsOf H).card - 2) + den₁ * den₂ := by ring
        _ ≤ (num₂ * den₁) * ((vertsOf H).card - 2) + den₁ * den₂ :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hrate) _
        _ = den₁ * (num₂ * ((vertsOf H).card - 2) + den₂) := by ring
    exact Nat.le_of_mul_le_mul_left h2 hden₁

lemma hasRooted2Density_to_densLe {G : Finset (Finset ℕ)} {R : Finset ℕ}
    {num den : ℕ} {r : ℝ} (hden : 0 < den)
    (hr : (num : ℝ) / (den : ℝ) ≤ r)
    (h : HasRooted2Density G R num den) :
    DensLe G R r := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  constructor
  · intro H hH hU
    have hUpos : (0 : ℝ) < ((vertsOf H \ R).card : ℝ) := by exact_mod_cast hU.card_pos
    rw [div_le_iff₀ hUpos]
    have h1 : (den : ℝ) * (H.card : ℝ) ≤ (num : ℝ) * ((vertsOf H \ R).card : ℝ) := by
      exact_mod_cast h.1 H hH
    have h2 : (num : ℝ) ≤ r * (den : ℝ) := (div_le_iff₀ hdenR).mp hr
    nlinarith
  · intro H hH hV3
    have hV2 : (0 : ℝ) < ((vertsOf H).card : ℝ) - 2 := by
      have : (3 : ℝ) ≤ ((vertsOf H).card : ℝ) := by exact_mod_cast hV3
      linarith
    rw [div_le_iff₀ hV2]
    have h1 : (den : ℝ) * (H.card : ℝ) ≤
        (num : ℝ) * (((vertsOf H).card - 2 : ℕ) : ℝ) + (den : ℝ) := by
      exact_mod_cast h.2 H hH hV3
    have hsub : (((vertsOf H).card - 2 : ℕ) : ℝ) = ((vertsOf H).card : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ (vertsOf H).card)]; norm_num
    rw [hsub] at h1
    have h2 : (num : ℝ) ≤ r * (den : ℝ) := (div_le_iff₀ hdenR).mp hr
    nlinarith

/-- Extend an injective map on a subset `R ⊆ V_all` to an injective map `f : V_all → ℕ`
sending `V_all \ R` into fresh vertices disjoint from `used`. -/
lemma exists_fresh_extension {W : Type*} [DecidableEq W] (V_all R : Finset W) (_hR : R ⊆ V_all)
    (used : Finset ℕ) (g : W → ℕ) (hg_inj : Set.InjOn g ↑R) (hg_mem : ∀ x ∈ R, g x ∈ used) :
    ∃ f : W → ℕ,
      Set.InjOn f ↑V_all ∧
      (∀ x ∈ R, f x = g x) ∧
      Disjoint ((V_all \ R).image f) used := by
  classical
  let M := used.sup id + 1
  have hM : ∀ n ∈ used, n < M := fun n hn =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let U := V_all \ R
  let eU := U.equivFin
  let f : W → ℕ := fun x =>
    if h : x ∈ R then g x
    else if hU : x ∈ U then M + (eU ⟨x, hU⟩).1
    else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    by_cases hxR : x ∈ R <;> by_cases hyR : y ∈ R
    · simp only [f, hxR, hyR, ↓reduceDIte] at hxy
      exact hg_inj hxR hyR hxy
    · have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨hy, hyR⟩
      simp only [f, hxR, hyR, hyU, ↓reduceDIte] at hxy
      have := hM (g x) (hg_mem x hxR)
      omega
    · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
      simp only [f, hxR, hyR, hxU, ↓reduceDIte] at hxy
      have := hM (g y) (hg_mem y hyR)
      omega
    · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
      have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨hy, hyR⟩
      simp only [f, hxR, hyR, hxU, hyU, ↓reduceDIte] at hxy
      have hval : eU ⟨x, hxU⟩ = eU ⟨y, hyU⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eU.injective hval)
  · intro x hx; simp only [f, hx, ↓reduceDIte]
  · rw [Finset.disjoint_left]
    intro n hn hused
    rcases Finset.mem_image.mp hn with ⟨x, hxU, rfl⟩
    have hxR : x ∉ R := (Finset.mem_sdiff.mp hxU).2
    have hxU' : x ∈ U := hxU
    have hfx : f x = M + (eU ⟨x, hxU'⟩).1 := by simp only [f, hxR, hxU', ↓reduceDIte]
    rw [hfx] at hused
    have := hM _ hused
    omega

/-- Total injective extension of a map on `R` to a finite type `W`, placing `W \ R` outside `used`. -/
lemma exists_fresh_embedding {W : Type*} [Fintype W] [DecidableEq W]
    (R : Finset W) (used : Finset ℕ) (g : W → ℕ)
    (hg_inj : Set.InjOn g ↑R) (hg_mem : ∀ x ∈ R, g x ∈ used) :
    ∃ f : W → ℕ,
      Function.Injective f ∧
      (∀ x ∈ R, f x = g x) ∧
      Disjoint ((Finset.univ \ R).image f) used := by
  obtain ⟨f, hfinj, hfR, hdisj⟩ :=
    exists_fresh_extension Finset.univ R (Finset.subset_univ R) used g hg_inj hg_mem
  exact ⟨f, fun x y hxy => hfinj (Finset.mem_coe.mpr (Finset.mem_univ x))
    (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy, hfR, hdisj⟩

end Transport

/-! ### Part 2: Anti-Edge Gadget and Iterated Operator `∇_q` -/

section AntiEdge

/-- Vertex type of a single anti-edge gadget `K_q - e`: `Sum.inl 0, Sum.inl 1` are the two
endpoints of `e` (roots), and `Sum.inr i` (`i : Fin (q - 2)`) are the `q - 2` fresh vertices. -/
abbrev AntiEdgeVert (q : ℕ) := Fin 2 ⊕ Fin (q - 2)

/-- Edges of `K_q - {inl 0, inl 1}` on `AntiEdgeVert q`. -/
def antiEdgeEdges (q : ℕ) : Finset (Finset (AntiEdgeVert q)) :=
  (cliqueEdges (Finset.univ : Finset (AntiEdgeVert q))).erase {Sum.inl 0, Sum.inl 1}

def antiEdgeRoots (q : ℕ) : Finset (AntiEdgeVert q) :=
  {Sum.inl 0, Sum.inl 1}

lemma antiEdgeEdges_simple (q : ℕ) : IsSimpleEdgeSet (antiEdgeEdges q) := by
  intro e he
  exact (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase he)).2

lemma antiEdgeEdges_no_root_edge (q : ℕ) :
    ∀ e ∈ antiEdgeEdges q, ¬ (e ⊆ antiEdgeRoots q) := by
  intro e he hsub
  have he2 : e.card = 2 := antiEdgeEdges_simple q e he
  have hrcard : (antiEdgeRoots q).card = 2 := by
    simp [antiEdgeRoots]
  have heq : e = antiEdgeRoots q := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact (Finset.mem_erase.mp he).1 heq

lemma antiEdgeEdges_density {q : ℕ} (hq : 3 ≤ q) :
    HasRooted2Density (antiEdgeEdges q) (antiEdgeRoots q) q 1 := by
  constructor
  · intro H hH
    let U := vertsOf H \ antiEdgeRoots q
    have hHsub : H ⊆ (vertsOf H).powersetCard 2 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨e, he, hv⟩,
        antiEdgeEdges_simple q e (hH he)⟩
    -- Every edge of `H` meets `U` (since no edge lies inside `antiEdgeRoots q`).
    -- Actually, every vertex of `U` has degree at most `q - 1` in `H`!
    -- Even simpler: `|H| ≤ 2 * |U| + |U| * (|U| - 1) / 2`, so `2 * |H| ≤ (|U| + 3) * |U| ≤ 2 * q * |U|`!
    have hUle : U.card ≤ q - 2 := by
      have hsub : U ⊆ Finset.univ.image (Sum.inr : Fin (q - 2) → AntiEdgeVert q) := by
        intro v hv
        have hnot : v ∉ antiEdgeRoots q := (Finset.mem_sdiff.mp hv).2
        cases v with
        | inl i =>
          fin_cases i <;> simp [antiEdgeRoots] at hnot
        | inr j => exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp)
    -- Split `H` into edges inside `U` and edges between `U` and `antiEdgeRoots q`:
    let H_in := H.filter (fun e => e ⊆ U)
    let H_cr := H.filter (fun e => ¬ (e ⊆ U))
    have hcard_split : H.card = H_in.card + H_cr.card :=
      (card_filter_add_not H (fun e => e ⊆ U)).symm
    have hHin : 2 * H_in.card ≤ U.card * (U.card - 1) := by
      have hsub : H_in ⊆ U.powersetCard 2 := fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heH, heU⟩
        exact Finset.mem_powersetCard.mpr ⟨heU, antiEdgeEdges_simple q e (hH heH)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
      have hdiv := Nat.mul_le_mul_left 2 hle
      have heven : 2 ∣ U.card * (U.card - 1) := Nat.even_mul_pred_self U.card |>.two_dvd
      omega
    have hHcr : H_cr.card ≤ 2 * U.card := by
      have hsub : H_cr ⊆ (U ×ˢ antiEdgeRoots q).image (fun p => ({p.1, p.2} : Finset (AntiEdgeVert q))) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, hnotU⟩
        obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (antiEdgeEdges_simple q e (hH heH))
        have haV : a ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, heH, by simp⟩
        have hbV : b ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, heH, by simp⟩
        have hnotR := antiEdgeEdges_no_root_edge q {a, b} (hH heH)
        by_cases haR : a ∈ antiEdgeRoots q
        · have hbR : b ∉ antiEdgeRoots q := fun hbR => hnotR fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          refine Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hbV, hbR⟩, haR⟩, ?_⟩
          exact Finset.pair_comm b a
        · have hbR : b ∈ antiEdgeRoots q := by
            by_contra hbR
            exact hnotU fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨haV, haR⟩
              · exact Finset.mem_sdiff.mpr ⟨hbV, hbR⟩
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨haV, haR⟩, hbR⟩, rfl⟩
      calc H_cr.card ≤ ((U ×ˢ antiEdgeRoots q).image (fun p => ({p.1, p.2} : Finset (AntiEdgeVert q)))).card :=
            Finset.card_le_card hsub
        _ ≤ (U ×ˢ antiEdgeRoots q).card := Finset.card_image_le
        _ = U.card * (antiEdgeRoots q).card := Finset.card_product _ _
        _ = 2 * U.card := by simp [antiEdgeRoots]; ring
    have h2H : 2 * H.card ≤ 2 * (q * U.card) := by
      have : U.card - 1 + 4 ≤ 2 * q := by omega
      nlinarith
    change 1 * H.card ≤ q * U.card
    omega
  · intro H hH hV3
    -- `|vertsOf H| ≤ q`, so `2 * |H| ≤ n * (n - 1) ≤ 2 * (q * (n - 2) + 1)`!
    have hn_le : (vertsOf H).card ≤ q := by
      calc (vertsOf H).card ≤ (Finset.univ : Finset (AntiEdgeVert q)).card := Finset.card_le_univ _
        _ = 2 + (q - 2) := by simp [Fintype.card_sum]
        _ = q := by omega
    have hHle : 2 * H.card ≤ (vertsOf H).card * ((vertsOf H).card - 1) := by
      have hsub : H ⊆ (vertsOf H).powersetCard 2 := fun e he =>
        Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨e, he, hv⟩,
          antiEdgeEdges_simple q e (hH he)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
      have heven : 2 ∣ (vertsOf H).card * ((vertsOf H).card - 1) :=
        Nat.even_mul_pred_self (vertsOf H).card |>.two_dvd
      omega
    set n := (vertsOf H).card
    have hquad : n * (n - 1) ≤ 2 * (q * (n - 2) + 1) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hn2 : n = (n - 2) + 2 := by omega
      nlinarith
    omega

/-- Instantiate a single anti-edge `K_q - {u, v}` on `ℕ` using fresh vertices disjoint from `used`. -/
lemma exists_antiEdge_nat {q : ℕ} (hq : 3 ≤ q) {u v : ℕ} (huv : u ≠ v) (used : Finset ℕ)
    (hu : u ∈ used) (hv : v ∈ used) :
    ∃ (E_g : Finset (Finset ℕ)) (W_g : Finset ℕ),
      IsSimpleEdgeSet E_g ∧
      Disjoint W_g used ∧
      W_g.card = q - 2 ∧
      vertsOf E_g = {u, v} ∪ W_g ∧
      E_g = (cliqueEdges ({u, v} ∪ W_g)).erase {u, v} ∧
      HasRooted2Density E_g {u, v} q 1 := by
  let g : AntiEdgeVert q → ℕ := fun x => match x with
    | Sum.inl 0 => u
    | Sum.inl 1 => v
    | Sum.inr _ => 0
  have hg_inj : Set.InjOn g ↑(antiEdgeRoots q) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, antiEdgeRoots, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd hxy huv
    · exact absurd hxy huv.symm
    · rfl
  have hg_mem : ∀ x ∈ antiEdgeRoots q, g x ∈ used := by
    intro x hx
    simp only [antiEdgeRoots, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨f, hfinj, hfR, hdisj⟩ := exists_fresh_embedding (antiEdgeRoots q) used g hg_inj hg_mem
  have hf0 : f (Sum.inl 0) = u := hfR (Sum.inl 0) (by simp [antiEdgeRoots])
  have hf1 : f (Sum.inl 1) = v := hfR (Sum.inl 1) (by simp [antiEdgeRoots])
  let E_g := mapEdges f (antiEdgeEdges q)
  let W_g := (Finset.univ \ antiEdgeRoots q).image f
  have hR_img : (antiEdgeRoots q).image f = {u, v} := by
    simp [antiEdgeRoots, hf0, hf1]
  have huniv_img : (Finset.univ : Finset (AntiEdgeVert q)).image f = {u, v} ∪ W_g := by
    rw [← hR_img, ← Finset.image_union, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hWg_card : W_g.card = q - 2 := by
    rw [Finset.card_image_of_injective _ hfinj,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hcR : (antiEdgeRoots q).card = 2 := by simp [antiEdgeRoots]
    simp [Fintype.card_sum, hcR]
  have hEg_eq : E_g = (cliqueEdges ({u, v} ∪ W_g)).erase {u, v} := by
    dsimp only [E_g, antiEdgeEdges]
    rw [← huniv_img, ← mapEdges_cliqueEdges f hfinj]
    have hpair : ({Sum.inl 0, Sum.inl 1} : Finset (AntiEdgeVert q)).image f = {u, v} := by
      simp [hf0, hf1]
    rw [← hpair]
    exact Finset.image_erase (Finset.image_injective hfinj) _ _
  have hverts : vertsOf E_g = {u, v} ∪ W_g := by
    rw [hEg_eq]
    ext x
    rw [mem_vertsOf_iff]
    constructor
    · rintro ⟨e, he, hxe⟩
      exact (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase he)).1 hxe
    · intro hx
      obtain ⟨w, hw⟩ : W_g.Nonempty := Finset.card_pos.mp (by omega)
      have hw_not_uv : w ∉ ({u, v} : Finset ℕ) := fun h =>
        Finset.disjoint_left.mp hdisj hw (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> assumption)
      by_cases hxw : x = w
      · subst hxw
        refine ⟨{u, x}, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_union_left _ (by simp), Finset.mem_union_right _ hw, fun h => hw_not_uv (h ▸ by simp)⟩⟩,
          by simp⟩
        intro heq
        exact hw_not_uv (heq ▸ (by simp : x ∈ ({u, x} : Finset ℕ)))
      · refine ⟨{x, w}, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
          ⟨hx, Finset.mem_union_right _ hw, hxw⟩⟩, by simp⟩
        intro heq
        exact hw_not_uv (heq ▸ (by simp : w ∈ ({x, w} : Finset ℕ)))
  refine ⟨E_g, W_g, mapEdges_simple f hfinj (antiEdgeEdges_simple q), hdisj, hWg_card, hverts, hEg_eq, ?_⟩
  rw [← hR_img]
  exact mapEdges_hasRooted2Density f hfinj (antiEdgeEdges_density hq)

/-- **Iterated Anti-Edge Operator `∇_q E_F`:**
Given any simple graph `E_F` on `V_F ⊆ used`, constructs `E_N = ∇_q E_F` by replacing every edge
`e ∈ E_F` with a private copy of `K_q - e` on a fresh `(q - 2)`-set `W(e)` disjoint from `used`. -/
theorem exists_nabla_nat {q : ℕ} (hq : 3 ≤ q) (E_F : Finset (Finset ℕ)) (V_F used : Finset ℕ)
    (hSimple : IsSimpleEdgeSet E_F) (hVerts : vertsOf E_F ⊆ V_F) (hVused : V_F ⊆ used) :
    ∃ (E_N : Finset (Finset ℕ)) (W : Finset ℕ → Finset ℕ),
      IsSimpleEdgeSet E_N ∧
      (∀ e ∈ E_F, (W e).card = q - 2 ∧ Disjoint (W e) used) ∧
      (∀ e₁ ∈ E_F, ∀ e₂ ∈ E_F, e₁ ≠ e₂ → Disjoint (W e₁) (W e₂)) ∧
      E_N = E_F.biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e) ∧
      vertsOf E_N ⊆ V_F ∪ E_F.biUnion W ∧
      (∀ e ∈ E_N, ¬ (e ⊆ used)) ∧
      Disjoint E_N E_F ∧
      IsKqDecomp q (E_N ∪ E_F) (E_F.image (fun e => e ∪ W e)) ∧
      HasRooted2Density E_N V_F q 1 := by
  classical
  induction E_F using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun _ => ∅, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp),
      fun _ h => absurd h (by simp), by simp, by simp [vertsOf], fun _ h => absurd h (by simp),
      Finset.disjoint_empty_left _, ⟨by simp, by simp, by simp⟩,
      ⟨fun H hH => by rw [Finset.subset_empty.mp hH]; simp,
       fun H hH hV3 => by rw [Finset.subset_empty.mp hH] at hV3; simp [vertsOf] at hV3⟩⟩
  | @insert e₀ E' he₀ ih =>
    have hSimple' : IsSimpleEdgeSet E' := fun e he => hSimple e (Finset.mem_insert_of_mem he)
    have hVerts' : vertsOf E' ⊆ V_F :=
      (vertsOf_subset_of_subset (Finset.subset_insert e₀ E')).trans hVerts
    obtain ⟨E_N', W', hSimN', hW'spec, hW'disj, hEN'eq, hVN', hNoUsed', hDisj', hDec', hDens'⟩ :=
      ih hSimple' hVerts'
    -- Pick fresh `W₀` for `e₀ = {u, v}` disjoint from `used ∪ E'.biUnion W'`!
    obtain ⟨u, v, huv, he₀_eq⟩ := edge_eq_pair (hSimple e₀ (Finset.mem_insert_self e₀ E'))
    have hu_used : u ∈ used ∪ E'.biUnion W' :=
      Finset.mem_union_left _ (hVused (hVerts (mem_vertsOf_iff.mpr ⟨e₀, Finset.mem_insert_self _ _, he₀_eq ▸ by simp⟩)))
    have hv_used : v ∈ used ∪ E'.biUnion W' :=
      Finset.mem_union_left _ (hVused (hVerts (mem_vertsOf_iff.mpr ⟨e₀, Finset.mem_insert_self _ _, he₀_eq ▸ by simp⟩)))
    obtain ⟨E_g, W₀, hSimG, hDisjW₀, hW₀card, hVertsG, hEg_eq, hDensG⟩ :=
      exists_antiEdge_nat hq huv (used ∪ E'.biUnion W') hu_used hv_used
    let W : Finset ℕ → Finset ℕ := fun e => if e = e₀ then W₀ else W' e
    let E_N := E_N' ∪ E_g
    have hW₀_disj_used : Disjoint W₀ used :=
      Disjoint.mono_right Finset.subset_union_left hDisjW₀
    have hW₀_disj_biW : Disjoint W₀ (E'.biUnion W') :=
      Disjoint.mono_right Finset.subset_union_right hDisjW₀
    have hEg_no_used : ∀ f ∈ E_g, ¬ (f ⊆ used ∪ E'.biUnion W') := by
      intro f hf hsub
      rw [hEg_eq, Finset.mem_erase, mem_cliqueEdges_iff] at hf
      have hfnot : ¬ (f ⊆ {u, v}) := by
        intro hfu
        have hfeq : f = {u, v} := Finset.eq_of_subset_of_card_le hfu (by rw [hf.2.2, Finset.card_pair huv])
        exact hf.1 hfeq
      obtain ⟨x, hxf, hxnot⟩ := Finset.not_subset.mp hfnot
      have hxW₀ : x ∈ W₀ := (Finset.mem_union.mp (hf.2.1 hxf)).resolve_left hxnot
      exact Finset.disjoint_left.mp hDisjW₀ hxW₀ (hsub hxf)
    have hDisj_EN'_Eg : Disjoint E_N' E_g := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      refine hEg_no_used f hf2 (fun x hxf => ?_)
      have hxV : x ∈ V_F ∪ E'.biUnion W' := hVN' (mem_vertsOf_iff.mpr ⟨f, hf1, hxf⟩)
      rcases Finset.mem_union.mp hxV with hx1 | hx2
      · exact Finset.mem_union_left _ (hVused hx1)
      · exact Finset.mem_union_right _ hx2
    have hSimple_EN : IsSimpleEdgeSet E_N := fun f hf => by
      rcases Finset.mem_union.mp hf with h1 | h2
      · exact hSimN' f h1
      · exact hSimG f h2
    have hWspec : ∀ e ∈ insert e₀ E', (W e).card = q - 2 ∧ Disjoint (W e) used := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp only [W, ↓reduceIte]; exact ⟨hW₀card, hW₀_disj_used⟩
      · have hne : e ≠ e₀ := fun h => he₀ (h ▸ he')
        simp only [W, hne, ↓reduceIte]; exact hW'spec e he'
    have hWdisj : ∀ e₁ ∈ insert e₀ E', ∀ e₂ ∈ insert e₀ E', e₁ ≠ e₂ → Disjoint (W e₁) (W e₂) := by
      intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
      · exact absurd rfl hne
      · have hne2 : e₂ ≠ e₁ := hne.symm
        simp only [W, ↓reduceIte, hne2]
        exact Disjoint.mono_right (Finset.subset_biUnion_of_mem W' h2) hW₀_disj_biW
      · have hne1 : e₁ ≠ e₂ := hne
        simp only [W, ↓reduceIte, hne1]
        exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem W' h1) hW₀_disj_biW).symm
      · have hne1 : e₁ ≠ e₀ := fun h => he₀ (h ▸ h1)
        have hne2 : e₂ ≠ e₀ := fun h => he₀ (h ▸ h2)
        simp only [W, hne1, hne2, ↓reduceIte]
        exact hW'disj e₁ h1 e₂ h2 hne
    have hEN_eq : E_N = (insert e₀ E').biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e) := by
      rw [Finset.biUnion_insert, Finset.union_comm]
      dsimp only [E_N]
      congr 1
      · rw [hEN'eq]
        refine Finset.biUnion_congr rfl fun e he => ?_
        have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
        simp only [W, hne, ↓reduceIte]
      · simp only [W, ↓reduceIte, hEg_eq, he₀_eq]
    have hbiW_eq : (insert e₀ E').biUnion W = W₀ ∪ E'.biUnion W' := by
      rw [Finset.biUnion_insert]
      congr 1
      · simp [W]
      · refine Finset.biUnion_congr rfl fun e he => ?_
        have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
        simp only [W, hne, ↓reduceIte]
    have hVN : vertsOf E_N ⊆ V_F ∪ (insert e₀ E').biUnion W := by
      rw [hbiW_eq]
      dsimp only [E_N]
      rw [vertsOf_union, hVertsG]
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_union.mp (hVN' h1) with h1a | h1b
        · exact Finset.mem_union_left _ h1a
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h1b)
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact Finset.mem_union_left _ (hVerts (mem_vertsOf_iff.mpr
            ⟨e₀, Finset.mem_insert_self _ _, he₀_eq ▸ h2a⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2b)
    have hNoUsed : ∀ f ∈ E_N, ¬ (f ⊆ used) := by
      intro f hf
      rcases Finset.mem_union.mp hf with h1 | h2
      · exact hNoUsed' f h1
      · exact fun hsub => hEg_no_used f h2 (hsub.trans Finset.subset_union_left)
    have hDisj_EN_EF : Disjoint E_N (insert e₀ E') := by
      rw [Finset.disjoint_left]
      intro f hfN hfF
      exact hNoUsed f hfN fun x hxf => hVused (hVerts (mem_vertsOf_iff.mpr ⟨f, hfF, hxf⟩))
    -- `IsKqDecomp` on `E_N ∪ insert e₀ E'`:
    have hQ₀_card : (e₀ ∪ W₀).card = q := by
      have hd : Disjoint e₀ W₀ := by
        rw [Finset.disjoint_left]
        intro x hxe hxW
        exact Finset.disjoint_left.mp hW₀_disj_used hxW
          (hVused (hVerts (mem_vertsOf_iff.mpr ⟨e₀, Finset.mem_insert_self _ _, hxe⟩)))
      rw [Finset.card_union_of_disjoint hd, hSimple e₀ (Finset.mem_insert_self _ _), hW₀card]
      omega
    have hQ₀_edges : cliqueEdges (e₀ ∪ W₀) = E_g ∪ {e₀} := by
      rw [hEg_eq, he₀_eq]
      have hmem : ({u, v} : Finset ℕ) ∈ cliqueEdges ({u, v} ∪ W₀) :=
        pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_union_left _ (by simp),
          Finset.mem_union_left _ (by simp), huv⟩
      ext f
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · intro hf; by_cases h : f = {u, v}; exact Or.inr h; exact Or.inl ⟨h, hf⟩
      · rintro (⟨_, hf⟩ | rfl); exact hf; exact hmem
    have hB_img : (insert e₀ E').image (fun e => e ∪ W e) =
        insert (e₀ ∪ W₀) (E'.image (fun e => e ∪ W' e)) := by
      rw [Finset.image_insert]
      congr 1
      · simp [W]
      · refine Finset.image_congr fun e he => ?_
        have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
        simp only [W, hne, ↓reduceIte]
    have hDec : IsKqDecomp q (E_N ∪ insert e₀ E') ((insert e₀ E').image (fun e => e ∪ W e)) := by
      rw [hB_img]
      refine ⟨?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact hQ₀_card
        · exact hDec'.1 Q hQ'
      · rw [Finset.biUnion_insert, hQ₀_edges, hDec'.2.1]
        ext f; simp only [E_N, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        have hDisj_Q₀ : ∀ Q' ∈ E'.image (fun e => e ∪ W' e), Disjoint (cliqueEdges (e₀ ∪ W₀)) (cliqueEdges Q') := by
          intro Q' hQ'
          rw [hQ₀_edges, Finset.disjoint_left]
          intro f hf0 hfQ'
          have hf_prev : f ∈ E_N' ∪ E' := by
            rw [← hDec'.2.1]; exact Finset.mem_biUnion.mpr ⟨Q', hQ', hfQ'⟩
          rcases Finset.mem_union.mp hf0 with hfEg | hf_e0
          · rcases Finset.mem_union.mp hf_prev with hf1 | hf2
            · exact Finset.disjoint_left.mp hDisj_EN'_Eg hf1 hfEg
            · exact hEg_no_used f hfEg fun x hxf => Finset.mem_union_left _
                (hVused (hVerts' (mem_vertsOf_iff.mpr ⟨f, hf2, hxf⟩)))
          · rw [Finset.mem_singleton] at hf_e0; subst hf_e0
            rcases Finset.mem_union.mp hf_prev with hf1 | hf2
            · exact hNoUsed' f hf1 fun x hxf =>
                hVused (hVerts (mem_vertsOf_iff.mpr ⟨f, Finset.mem_insert_self _ _, hxf⟩))
            · exact he₀ hf2
        rcases Finset.mem_insert.mp hQ₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hQ₂ with rfl | h2
        · exact absurd rfl hne
        · exact hDisj_Q₀ Q₂ h2
        · exact (hDisj_Q₀ Q₁ h1).symm
        · exact hDec'.2.2 Q₁ h1 Q₂ h2 hne
    -- Density via `concatenation_preserves_density`!
    have hDens_g_ext : HasRooted2Density E_g (V_F ∪ vertsOf E_N') q 1 := by
      have hsub1 : ({u, v} : Finset ℕ) ⊆ V_F ∪ vertsOf E_N' := fun x hx =>
        Finset.mem_union_left _ (hVerts (mem_vertsOf_iff.mpr ⟨e₀, Finset.mem_insert_self _ _, he₀_eq ▸ hx⟩))
      have hdisj_g : Disjoint (vertsOf E_g \ {u, v}) (V_F ∪ vertsOf E_N') := by
        rw [hVertsG, Finset.union_sdiff_cancel_left (by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact Finset.disjoint_left.mp hW₀_disj_used hx2 (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
            rcases hx1 with rfl | rfl
            · exact hVused (hVerts (mem_vertsOf_iff.mpr ⟨e₀, Finset.mem_insert_self _ _, he₀_eq ▸ by simp⟩))
            · exact hVused (hVerts (mem_vertsOf_iff.mpr ⟨e₀, Finset.mem_insert_self _ _, he₀_eq ▸ by simp⟩))))]
        rw [Finset.disjoint_left]
        intro x hxW hxU
        rcases Finset.mem_union.mp hxU with hxV | hxN'
        · exact Finset.disjoint_left.mp hW₀_disj_used hxW (hVused hxV)
        · rcases Finset.mem_union.mp (hVN' hxN') with hxV | hxbi
          · exact Finset.disjoint_left.mp hW₀_disj_used hxW (hVused hxV)
          · exact Finset.disjoint_left.mp hW₀_disj_biW hxW hxbi
      have hExt := hasRooted2Density_extend_root_disj hdisj_g hDensG
      have hEq : ({u, v} : Finset ℕ) ∪ (V_F ∪ vertsOf E_N') = V_F ∪ vertsOf E_N' :=
        Finset.union_eq_right.mpr hsub1
      rwa [hEq] at hExt
    have hDens : HasRooted2Density E_N V_F q 1 :=
      concatenation_preserves_density hSimN' hDens' hDens_g_ext
    exact ⟨E_N, W, hSimple_EN, hWspec, hWdisj, hEN_eq, hVN, hNoUsed, hDisj_EN_EF, hDec, hDens⟩

end AntiEdge

/-! ### Part 3: Self-Contained `q = 3` Triangular-Cylinder Absorber for `C_6 = ∇_3 K_3` -/

end DKPAbsorberBarrier.UpperBase
