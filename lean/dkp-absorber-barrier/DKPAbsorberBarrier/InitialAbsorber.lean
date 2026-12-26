module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.IntegralDecomp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic

/-!
# Self-Contained Existence of Finite Initial `K_q`-Absorbers (`r = 2`, All `q ≥ 3`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes the short self-contained proof of Delcourt–Kelly–Postle (`arXiv:2412.09710`,
Theorem 1.2 for graphs `r = 2`), establishing unconditionally that for every integer `q ≥ 3`
and every `K_q`-divisible simple graph `(E_L, V_L)` on `ℕ`, there exists a finite `K_q`-absorber
`(E_A, B₁, B₂)` with independent root set `V_L`:

1. **Vandermonde `K_q`-Booster:** Over `ZMod p` for a prime `p > q`, every `(q - 2) × (q - 2)`
   submatrix of the `(q - 2) × q` Vandermonde matrix is invertible (`Matrix.det_vandermonde`),
   yielding two disjoint `K_q`-decompositions of `K_{q * p}` and hence a `K_q`-booster.
2. **Orthogonal `K_q`-Booster:** Finite layering induction maximizing the number of `on`-cliques
   meeting the root clique `S` (DKP `2412.09710` Lemma 2.3).
3. **Independent `K_q`-Hinge:** Gluing two orthogonal boosters across a fresh intermediate clique
   sharing a single edge `e` (DKP `2412.09710` Lemma 2.4).
4. **Initial `K_q`-Absorber:** Combining `IntegralDecomp.exists_integral_kq_decomp` with disjoint
   orthogonal boosters and independent hinges (DKP `2412.09710` Theorem 1.2).
-/

@[expose] public section

namespace DKPAbsorberBarrier.InitialAbsorber

open Finset Matrix

/-! ### Part 1: Transport & Fresh-Vertex Allocation Utilities on `ℕ` -/

section TransportUtils

/-- Push an edge or clique family along a vertex map `f : V → W`. -/
def mapFamily {V W : Type*} [DecidableEq W] (f : V → W) (F : Finset (Finset V)) :
    Finset (Finset W) :=
  F.image (Finset.image f)

lemma mapFamily_cliqueEdges {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (Q : Finset V) :
    mapFamily f (cliqueEdges Q) = cliqueEdges (Q.image f) := by
  ext e
  simp only [mapFamily, Finset.mem_image, mem_cliqueEdges_iff]
  constructor
  · rintro ⟨e', ⟨hsub, hcard⟩, rfl⟩
    exact ⟨Finset.image_subset_image hsub, by rw [Finset.card_image_of_injective _ hf, hcard]⟩
  · rintro ⟨hsub, hcard⟩
    refine ⟨e.preimage f hf.injOn, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have hx' : f x ∈ Q.image f := hsub (Finset.mem_preimage.mp hx)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
      exact hf hyx ▸ hy
    · have himg : (e.preimage f hf.injOn).image f = e := by
        ext w
        simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hw
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hsub hw)
          exact ⟨x, hw, rfl⟩
      rw [← Finset.card_image_of_injective _ hf, himg]; exact hcard
    · ext w
      simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hw
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hsub hw)
        exact ⟨x, hw, rfl⟩

lemma isKqDecomp_mapFamily {V W : Type*} [DecidableEq V] [DecidableEq W]
    {q : ℕ} {E B : Finset (Finset V)} {f : V → W} (hf : Function.Injective f)
    (hB : IsKqDecomp q E B) :
    IsKqDecomp q (mapFamily f E) (mapFamily f B) := by
  rcases hB with ⟨hcard, hcov, hdisj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    rw [Finset.card_image_of_injective _ hf]
    exact hcard Q hQ
  · ext e
    simp only [Finset.mem_biUnion, mapFamily, Finset.mem_image]
    constructor
    · rintro ⟨Q', ⟨Q, hQ, rfl⟩, he⟩
      rw [← mapFamily_cliqueEdges hf] at he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      exact ⟨e', hcov ▸ Finset.mem_biUnion.mpr ⟨Q, hQ, he'⟩, rfl⟩
    · rintro ⟨e', he', rfl⟩
      rw [← hcov, Finset.mem_biUnion] at he'
      obtain ⟨Q, hQ, he'Q⟩ := he'
      refine ⟨Q.image f, ⟨Q, hQ, rfl⟩, ?_⟩
      rw [← mapFamily_cliqueEdges hf]
      exact Finset.mem_image_of_mem _ he'Q
  · intro Q₁' hQ₁' Q₂' hQ₂' hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hQ₁'
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp hQ₂'
    have hQne : Q₁ ≠ Q₂ := fun h => hne (congrArg (Finset.image f) h)
    rw [← mapFamily_cliqueEdges hf, ← mapFamily_cliqueEdges hf, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨e₁, he₁', rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨e₂, he₂', heq⟩ := Finset.mem_image.mp he₂
    have : e₁ = e₂ := Finset.image_injective hf heq.symm
    subst this
    exact Finset.disjoint_left.mp (hdisj Q₁ hQ₁ Q₂ hQ₂ hQne) he₁' he₂'

lemma vertsOf_mapFamily {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (E : Finset (Finset V)) :
    vertsOf (mapFamily f E) = (vertsOf E).image f := by
  ext w
  simp only [mem_vertsOf_iff, mapFamily, Finset.mem_image]
  constructor
  · rintro ⟨e', ⟨e, he, rfl⟩, hw⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact ⟨e.image f, ⟨e, he, rfl⟩, Finset.mem_image_of_mem f hv⟩

lemma isKqDecomp_union {V : Type*} [DecidableEq V] {q : ℕ}
    {E₁ E₂ B₁ B₂ : Finset (Finset V)}
    (h1 : IsKqDecomp q E₁ B₁) (h2 : IsKqDecomp q E₂ B₂) (hdisjE : Disjoint E₁ E₂) :
    IsKqDecomp q (E₁ ∪ E₂) (B₁ ∪ B₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with h | h
    · exact h1.1 Q h
    · exact h2.1 Q h
  · rw [Finset.union_biUnion, h1.2.1, h2.2.1]
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_union.mp hQ₁ with h1a | h2a <;>
    rcases Finset.mem_union.mp hQ₂ with h1b | h2b
    · exact h1.2.2 Q₁ h1a Q₂ h1b hne
    · exact Disjoint.mono (fun e he => h1.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q₁, h1a, he⟩)
        (fun e he => h2.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q₂, h2b, he⟩) hdisjE
    · exact (Disjoint.mono (fun e he => h1.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q₂, h1b, he⟩)
        (fun e he => h2.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q₁, h2a, he⟩) hdisjE).symm
    · exact h2.2.2 Q₁ h2a Q₂ h2b hne

lemma isKqDecomp_erase {V : Type*} [DecidableEq V] {q : ℕ}
    {E B : Finset (Finset V)} {Q₀ : Finset V}
    (hB : IsKqDecomp q E B) (hQ₀ : Q₀ ∈ B) :
    IsKqDecomp q (E \ cliqueEdges Q₀) (B.erase Q₀) := by
  refine ⟨fun Q hQ => hB.1 Q (Finset.mem_of_mem_erase hQ), ?_, ?_⟩
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨Q, ⟨hne, hQB⟩, heQ⟩
      refine ⟨hB.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQB, heQ⟩, fun he0 => ?_⟩
      exact Finset.disjoint_left.mp (hB.2.2 Q hQB Q₀ hQ₀ hne) heQ he0
    · rintro ⟨heE, hnot⟩
      rw [← hB.2.1, Finset.mem_biUnion] at heE
      obtain ⟨Q, hQB, heQ⟩ := heE
      have hne : Q ≠ Q₀ := fun h => hnot (h ▸ heQ)
      exact ⟨Q, ⟨hne, hQB⟩, heQ⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    exact hB.2.2 Q₁ (Finset.mem_of_mem_erase hQ₁) Q₂ (Finset.mem_of_mem_erase hQ₂) hne

/-- Given a finite bijection `g` on a subset `R ⊆ V_src` mapping into `ℕ`, extend `g` injectively
to all of `V_src` sending `V_src \ R` outside `avoid`. -/
lemma exists_fresh_extension {V : Type*} [DecidableEq V]
    (V_src R : Finset V) (avoid : Finset ℕ) (g : V → ℕ)
    (hg_inj : Set.InjOn g R) (hg_sub : ∀ x ∈ R, g x ∈ avoid) :
    ∃ f : V → ℕ, Set.InjOn f V_src ∧ (∀ x ∈ R, f x = g x) ∧
      (∀ x ∈ V_src \ R, f x ∉ avoid) := by
  classical
  let M : ℕ := avoid.sup id + 1
  have hM : ∀ n ∈ avoid, n < M := fun n hn =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let eRem : {x // x ∈ V_src \ R} ≃ Fin (V_src \ R).card := (V_src \ R).equivFin
  let f : V → ℕ := fun x =>
    if hx : x ∈ V_src \ R then M + (eRem ⟨x, hx⟩).1 else g x
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    by_cases hxR : x ∈ R <;> by_cases hyR : y ∈ R
    · have hx' : x ∉ V_src \ R := fun h => (Finset.mem_sdiff.mp h).2 hxR
      have hy' : y ∉ V_src \ R := fun h => (Finset.mem_sdiff.mp h).2 hyR
      simp only [f, hx', hy', ↓reduceDIte] at hxy
      exact hg_inj hxR hyR hxy
    · have hx' : x ∉ V_src \ R := fun h => (Finset.mem_sdiff.mp h).2 hxR
      have hy' : y ∈ V_src \ R := Finset.mem_sdiff.mpr ⟨hy, hyR⟩
      simp only [f, hx', hy', ↓reduceDIte] at hxy
      have hlt := hM (g x) (hg_sub x hxR)
      omega
    · have hx' : x ∈ V_src \ R := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
      have hy' : y ∉ V_src \ R := fun h => (Finset.mem_sdiff.mp h).2 hyR
      simp only [f, hx', hy', ↓reduceDIte] at hxy
      have hlt := hM (g y) (hg_sub y hyR)
      omega
    · have hx' : x ∈ V_src \ R := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
      have hy' : y ∈ V_src \ R := Finset.mem_sdiff.mpr ⟨hy, hyR⟩
      simp only [f, hx', hy', ↓reduceDIte] at hxy
      have heq : (eRem ⟨x, hx'⟩).1 = (eRem ⟨y, hy'⟩).1 := by omega
      have := eRem.injective (Fin.ext heq)
      exact congrArg Subtype.val this
  · intro x hx
    have hx' : x ∉ V_src \ R := fun h => (Finset.mem_sdiff.mp h).2 hx
    simp only [f, hx', ↓reduceDIte]
  · intro x hx hmem
    simp only [f, hx, ↓reduceDIte] at hmem
    have hlt := hM _ hmem
    omega

/-- Given any injective map `f` on `V_src ⊇ vertsOf E` (and all cliques of `B`), `mapFamily`
still preserves `IsKqDecomp`. -/
lemma isKqDecomp_mapFamily_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    {q : ℕ} {E B : Finset (Finset V)} {V_src : Finset V} {f : V → W}
    (hf : Set.InjOn f V_src)
    (hBsub : ∀ Q ∈ B, Q ⊆ V_src)
    (hB : IsKqDecomp q E B) :
    IsKqDecomp q (mapFamily f E) (mapFamily f B) := by
  classical
  have hImgCard : ∀ S : Finset V, S ⊆ V_src → (S.image f).card = S.card := fun S hS =>
    Finset.card_image_of_injOn (hf.mono (by exact_mod_cast hS))
  have hImgCE : ∀ Q ∈ B, mapFamily f (cliqueEdges Q) = cliqueEdges (Q.image f) := by
    intro Q hQ
    ext e
    simp only [mapFamily, Finset.mem_image, mem_cliqueEdges_iff]
    constructor
    · rintro ⟨e', ⟨hsub, hcard⟩, rfl⟩
      exact ⟨Finset.image_subset_image hsub,
        by rw [hImgCard e' (hsub.trans (hBsub Q hQ)), hcard]⟩
    · rintro ⟨hsub, hcard⟩
      let e' := Q.filter (fun x => f x ∈ e)
      have he'img : e'.image f = e := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, e']
        constructor
        · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
        · intro hw
          obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp (hsub hw)
          exact ⟨x, ⟨hxQ, hw⟩, rfl⟩
      refine ⟨e', ⟨Finset.filter_subset _ Q, ?_⟩, he'img⟩
      rw [← hImgCard e' ((Finset.filter_subset _ Q).trans (hBsub Q hQ)), he'img]
      exact hcard
  have hImgInj : ∀ S₁ S₂ : Finset V, S₁ ⊆ V_src → S₂ ⊆ V_src → S₁.image f = S₂.image f → S₁ = S₂ := by
    intro S₁ S₂ h₁ h₂ heq
    ext x
    constructor
    · intro hx
      have : f x ∈ S₂.image f := heq ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      exact (hf (h₂ hy) (h₁ hx) hyx) ▸ hy
    · intro hx
      have : f x ∈ S₁.image f := heq.symm ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      exact (hf (h₁ hy) (h₂ hx) hyx) ▸ hy
  rcases hB with ⟨hcard, hcov, hdisj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    rw [hImgCard Q (hBsub Q hQ)]
    exact hcard Q hQ
  · ext e
    simp only [Finset.mem_biUnion, mapFamily, Finset.mem_image]
    constructor
    · rintro ⟨Q', ⟨Q, hQ, rfl⟩, he⟩
      rw [← hImgCE Q hQ] at he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      exact ⟨e', hcov ▸ Finset.mem_biUnion.mpr ⟨Q, hQ, he'⟩, rfl⟩
    · rintro ⟨e', he', rfl⟩
      rw [← hcov, Finset.mem_biUnion] at he'
      obtain ⟨Q, hQ, he'Q⟩ := he'
      refine ⟨Q.image f, ⟨Q, hQ, rfl⟩, ?_⟩
      rw [← hImgCE Q hQ]
      exact Finset.mem_image_of_mem _ he'Q
  · intro Q₁' hQ₁' Q₂' hQ₂' hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hQ₁'
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp hQ₂'
    have hQne : Q₁ ≠ Q₂ := fun h => hne (congrArg (Finset.image f) h)
    rw [← hImgCE Q₁ hQ₁, ← hImgCE Q₂ hQ₂, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨e₁, he₁', rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨e₂, he₂', heq⟩ := Finset.mem_image.mp he₂
    have he1sub : e₁ ⊆ V_src := (mem_cliqueEdges_iff.mp he₁').1.trans (hBsub Q₁ hQ₁)
    have he2sub : e₂ ⊆ V_src := (mem_cliqueEdges_iff.mp he₂').1.trans (hBsub Q₂ hQ₂)
    have : e₁ = e₂ := hImgInj e₁ e₂ he1sub he2sub heq.symm
    subst this
    exact Finset.disjoint_left.mp (hdisj Q₁ hQ₁ Q₂ hQ₂ hQne) he₁' he₂'

end TransportUtils

/-! ### Part 2: Vandermonde `K_q`-Booster (DKP `2412.09710`, Lemma 2.2) -/

section VandermondeBooster

/-- Definition of a `K_q`-booster for a `q`-clique `S` on `ℕ`:
`S` is independent in `E_B`, `B_off` decomposes `E_B`, `B_on` decomposes `E_B ∪ cliqueEdges S`,
and `S ∉ B_on`. -/
def IsKqBooster (q : ℕ) (S : Finset ℕ) (E_B B_off B_on : Finset (Finset ℕ)) : Prop :=
  S.card = q ∧
  IsSimpleEdgeSet E_B ∧
  (∀ e ∈ E_B, ¬ (e ⊆ S)) ∧
  IsKqDecomp q E_B B_off ∧
  IsKqDecomp q (E_B ∪ cliqueEdges S) B_on ∧
  S ∉ B_on

/-- An orthogonal `K_q`-booster additionally satisfies that every `Q ∈ B_on` shares at most one edge
with `S` (equivalently, distinct edges of `S` lie in distinct cliques of `B_on`). -/
def IsOrthKqBooster (q : ℕ) (S : Finset ℕ) (E_B B_off B_on : Finset (Finset ℕ)) : Prop :=
  IsKqBooster q S E_B B_off B_on ∧
  ∀ Q ∈ B_on, (cliqueEdges Q ∩ cliqueEdges S).card ≤ 1

/-- Existence of a `K_q`-booster for any `q`-clique `S ⊆ avoid` (`q ≥ 3`) with all non-`S` vertices
strictly disjoint from `avoid`, constructed via a `(q - 2) × q` Vandermonde matrix over `ZMod p`. -/
theorem exists_kq_booster {q : ℕ} (hq : 3 ≤ q) (S avoid : Finset ℕ)
    (hScard : S.card = q) (hSub : S ⊆ avoid) :
    ∃ E_B B_off B_on : Finset (Finset ℕ),
      IsKqBooster q S E_B B_off B_on ∧
      vertsOf E_B ∩ avoid ⊆ S := by
  classical
  obtain ⟨p, hqp, hp⟩ := Nat.exists_infinite_primes (q + 1)
  have : Fact p.Prime := ⟨hp⟩
  -- `(q - 2) × q` Vandermonde matrix over `ZMod p`: `M i j = (j : ZMod p) ^ i`.
  let M : Matrix (Fin (q - 2)) (Fin q) (ZMod p) := fun i j => (j.1 : ZMod p) ^ i.1
  -- Complete `q`-partite edge set on `Fin q × ZMod p`:
  let V_all : Finset (Fin q × ZMod p) := Finset.univ
  let E_all : Finset (Finset (Fin q × ZMod p)) :=
    (V_all.powersetCard 2).filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1)
  let cliqueOf (v : Fin q → ZMod p) : Finset (Fin q × ZMod p) :=
    Finset.univ.image (fun j : Fin q => (j, v j))
  have hclique_card : ∀ v : Fin q → ZMod p, (cliqueOf v).card = q := by
    intro v
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => congrArg Prod.fst h), Finset.card_fin]
  have hclique_inj : Function.Injective cliqueOf := by
    intro v₁ v₂ heq
    ext j
    have hmem : (j, v₁ j) ∈ cliqueOf v₂ := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
    have : j' = j := congrArg Prod.fst hj'
    subst this
    exact (congrArg Prod.snd hj').symm
  -- Key Vandermonde uniqueness: fixing any two distinct coordinates `j₁ ≠ j₂` uniquely solves `M *ᵥ v = a`!
  have hunique_sol : ∀ (a : Fin (q - 2) → ZMod p) (j₁ j₂ : Fin q) (h12 : j₁ ≠ j₂) (x₁ x₂ : ZMod p),
      ∃! v : Fin q → ZMod p, M.mulVec v = a ∧ v j₁ = x₁ ∧ v j₂ = x₂ := by
    intro a j₁ j₂ h12 x₁ x₂
    let Rem : Finset (Fin q) := (Finset.univ : Finset (Fin q)).erase j₁ |>.erase j₂
    have hRem_card : Rem.card = q - 2 := by
      have hj2 : j₂ ∈ (Finset.univ : Finset (Fin q)).erase j₁ :=
        Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hj2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    let eRem : Fin (q - 2) ≃ {j : Fin q // j ∈ Rem} :=
      (Fin.castOrderIso hRem_card.symm).toEquiv.trans Rem.equivFin.symm
    let col (k : Fin (q - 2)) : Fin q := (eRem k).1
    have hcol_mem : ∀ k, col k ∈ Rem := fun k => (eRem k).2
    have hcol_inj : Function.Injective col := fun k₁ k₂ h => eRem.injective (Subtype.ext h)
    -- The `(q - 2) × (q - 2)` submatrix `A i k = M i (col k) = (col k)^i` is `(vandermonde g)ᵀ`!
    let g : Fin (q - 2) → ZMod p := fun k => ((col k).1 : ZMod p)
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ h
      apply hcol_inj
      apply Fin.ext
      have h1 : (col k₁).1 < p := lt_of_lt_of_le (col k₁).2 (by omega)
      have h2 : (col k₂).1 < p := lt_of_lt_of_le (col k₂).2 (by omega)
      have hmod := (ZMod.natCast_eq_natCast_iff' (col k₁).1 (col k₂).1 p).mp h
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    let A : Matrix (Fin (q - 2)) (Fin (q - 2)) (ZMod p) := fun i k => M i (col k)
    have hA_eq : A = (Matrix.vandermonde g)ᵀ := by
      ext i k; simp [A, M, g, Matrix.vandermonde]
    have hA_det_ne : A.det ≠ 0 := by
      rw [hA_eq, Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i < j := (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr fun heq => (ne_of_gt hij) (hg_inj heq)
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA_det_ne)
    -- Right-hand side `rhs i = a i - M i j₁ * x₁ - M i j₂ * x₂`:
    let rhs : Fin (q - 2) → ZMod p := fun i => a i - M i j₁ * x₁ - M i j₂ * x₂
    -- Unique solution `y = A⁻¹ *ᵥ rhs` on `Rem`:
    let y : Fin (q - 2) → ZMod p := A⁻¹.mulVec rhs
    have hAy : A.mulVec y = rhs := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det_ne),
        Matrix.one_mulVec]
    -- Helper: sum over `Fin q` splits into `j₁`, `j₂`, and `Rem`!
    have hsplit_sum : ∀ F : Fin q → ZMod p,
        (∑ j : Fin q, F j) = F j₁ + F j₂ + ∑ k : Fin (q - 2), F (col k) := by
      intro F
      have hj2 : j₂ ∈ (Finset.univ : Finset (Fin q)).erase j₁ :=
        Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
      have h1 : (∑ j : Fin q, F j) = F j₁ + ∑ j ∈ (Finset.univ : Finset (Fin q)).erase j₁, F j :=
        (Finset.add_sum_erase Finset.univ F (Finset.mem_univ j₁)).symm
      have h2 : (∑ j ∈ (Finset.univ : Finset (Fin q)).erase j₁, F j) = F j₂ + ∑ j ∈ Rem, F j :=
        (Finset.add_sum_erase _ F hj2).symm
      have h3 : (∑ j ∈ Rem, F j) = ∑ k : Fin (q - 2), F (col k) := by
        rw [← Finset.sum_coe_sort Rem]
        exact (Equiv.sum_comp eRem (fun s : {j : Fin q // j ∈ Rem} => F s.1)).symm
      rw [h1, h2, h3]; ring
    -- Build `v : Fin q → ZMod p` from `x₁, x₂, y`:
    let v : Fin q → ZMod p := fun j =>
      if j = j₁ then x₁
      else if j = j₂ then x₂
      else if hj : j ∈ Rem then y (eRem.symm ⟨j, hj⟩)
      else 0
    have hv1 : v j₁ = x₁ := by simp [v]
    have hv2 : v j₂ = x₂ := by simp [v, h12.symm]
    have hv_col : ∀ k : Fin (q - 2), v (col k) = y k := by
      intro k
      have hmem := hcol_mem k
      have hne1 : col k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
      have hne2 : col k ≠ j₂ := (Finset.mem_erase.mp hmem).1
      have hsymm : eRem.symm ⟨col k, hmem⟩ = k := eRem.symm_apply_apply k
      simp [v, hne1, hne2, hmem, hsymm]
    refine ⟨v, ⟨?_, hv1, hv2⟩, ?_⟩
    · ext i
      change (∑ j : Fin q, M i j * v j) = a i
      rw [hsplit_sum, hv1, hv2]
      have hAeq : (∑ k : Fin (q - 2), M i (col k) * v (col k)) = rhs i := by
        have := congrFun hAy i
        simpa [A, Matrix.mulVec, dotProduct, hv_col] using this
      rw [hAeq]
      dsimp only [rhs]; ring
    · intro v' ⟨hMv', hv'1, hv'2⟩
      have hAy' : A.mulVec (fun k => v' (col k)) = rhs := by
        ext i
        have hi := congrFun hMv' i
        change (∑ j : Fin q, M i j * v' j) = a i at hi
        rw [hsplit_sum, hv'1, hv'2] at hi
        change (∑ k : Fin (q - 2), M i (col k) * v' (col k)) = a i - M i j₁ * x₁ - M i j₂ * x₂
        linear_combination hi
      have hy_eq : (fun k => v' (col k)) = y := by
        calc (fun k => v' (col k))
            = (A⁻¹ * A).mulVec (fun k => v' (col k)) := by
              rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det_ne), Matrix.one_mulVec]
          _ = A⁻¹.mulVec (A.mulVec (fun k => v' (col k))) := (Matrix.mulVec_mulVec ..).symm
          _ = y := by rw [hAy']
      ext j
      by_cases hj1 : j = j₁
      · subst hj1; rw [hv'1, hv1]
      · by_cases hj2 : j = j₂
        · subst hj2; rw [hv'2, hv2]
        · have hmem : j ∈ Rem := Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩⟩
          let k := eRem.symm ⟨j, hmem⟩
          have hk : col k = j := by simp [col, k]
          rw [← hk, hv_col k]
          exact congrFun hy_eq k
  -- For any `a`, the solution cliques `B_of a` form a `K_q`-decomposition of `E_all`!
  let B_of (a : Fin (q - 2) → ZMod p) : Finset (Finset (Fin q × ZMod p)) :=
    (Finset.univ.filter (fun v : Fin q → ZMod p => M.mulVec v = a)).image cliqueOf
  have hB_decomp : ∀ a : Fin (q - 2) → ZMod p, IsKqDecomp q E_all (B_of a) := by
    intro a
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
      exact hclique_card v
    · ext e
      simp only [Finset.mem_biUnion, B_of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, E_all, V_all, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨Q, ⟨v, _, rfl⟩, heQ⟩
        obtain ⟨hsub, hcard⟩ := mem_cliqueEdges_iff.mp heQ
        refine ⟨hcard, fun x hx y hy hxy => ?_⟩
        obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
        obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp (hsub hy)
        intro hjeq; subst hjeq; exact hxy rfl
      · rintro ⟨hcard, hdiff⟩
        obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair hcard
        have h12 : x.1 ≠ y.1 := hdiff x (by simp) y (by simp) hxy
        obtain ⟨v, ⟨hMv, hv1, hv2⟩, _⟩ := hunique_sol a x.1 y.1 h12 x.2 y.2
        refine ⟨cliqueOf v, ⟨v, hMv, rfl⟩, pair_mem_cliqueEdges_iff.mpr ⟨?_, ?_, hxy⟩⟩
        · exact Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, by rw [hv1]⟩
        · exact Finset.mem_image.mpr ⟨y.1, Finset.mem_univ _, by rw [hv2]⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hQ₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hQ₂
      have hv₁' : M.mulVec v₁ = a := (Finset.mem_filter.mp hv₁).2
      have hv₂' : M.mulVec v₂ = a := (Finset.mem_filter.mp hv₂).2
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp he₁).2
      obtain ⟨hx1, hy1, _⟩ := pair_mem_cliqueEdges_iff.mp he₁
      obtain ⟨hx2, hy2, _⟩ := pair_mem_cliqueEdges_iff.mp he₂
      obtain ⟨jx1, _, hjx1⟩ := Finset.mem_image.mp hx1
      obtain ⟨jy1, _, hjy1⟩ := Finset.mem_image.mp hy1
      obtain ⟨jx2, _, hjx2⟩ := Finset.mem_image.mp hx2
      obtain ⟨jy2, _, hjy2⟩ := Finset.mem_image.mp hy2
      have h12 : x.1 ≠ y.1 := by
        intro heq
        have hfx : jx1 = x.1 := congrArg Prod.fst hjx1
        have hfy : jy1 = y.1 := congrArg Prod.fst hjy1
        have hjj : jx1 = jy1 := by rw [hfx, hfy, heq]
        subst hjj
        exact hxy (hjx1.symm.trans hjy1)
      have hv1x : v₁ x.1 = x.2 := by
        have hfx : jx1 = x.1 := congrArg Prod.fst hjx1
        rw [← hfx]; exact congrArg Prod.snd hjx1
      have hv1y : v₁ y.1 = y.2 := by
        have hfy : jy1 = y.1 := congrArg Prod.fst hjy1
        rw [← hfy]; exact congrArg Prod.snd hjy1
      have hv2x : v₂ x.1 = x.2 := by
        have hfx : jx2 = x.1 := congrArg Prod.fst hjx2
        rw [← hfx]; exact congrArg Prod.snd hjx2
      have hv2y : v₂ y.1 = y.2 := by
        have hfy : jy2 = y.1 := congrArg Prod.fst hjy2
        rw [← hfy]; exact congrArg Prod.snd hjy2
      obtain ⟨_, _, huniq⟩ := hunique_sol a x.1 y.1 h12 x.2 y.2
      have hv_eq : v₁ = v₂ := (huniq v₁ ⟨hv₁', hv1x, hv1y⟩).trans (huniq v₂ ⟨hv₂', hv2x, hv2y⟩).symm
      exact hne (congrArg cliqueOf hv_eq)
  -- Pick `a₁ = 0` (contains `S₀ = cliqueOf 0`) and `a₂ = fun _ => 1` (disjoint from `B_of 0`!)
  let a₁ : Fin (q - 2) → ZMod p := 0
  let a₂ : Fin (q - 2) → ZMod p := fun _ => 1
  let S₀ : Finset (Fin q × ZMod p) := cliqueOf 0
  have hS₀_mem : S₀ ∈ B_of a₁ := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp [a₁]
  have hS₀_not_a₂ : S₀ ∉ B_of a₂ := by
    intro hmem
    obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hmem
    have hv0 : v = 0 := hclique_inj hv_eq
    have hMv : M.mulVec 0 = a₂ := hv0 ▸ (Finset.mem_filter.mp hv).2
    have h01 : (0 : ZMod p) = 1 := by simpa [a₂] using congrFun hMv ⟨0, by omega⟩
    exact zero_ne_one h01
  -- Delete `S₀` from `E_all` and `B_of a₁`:
  let E_B0 := E_all \ cliqueEdges S₀
  have hB_off0 : IsKqDecomp q E_B0 ((B_of a₁).erase S₀) := isKqDecomp_erase (hB_decomp a₁) hS₀_mem
  have hE_union0 : E_B0 ∪ cliqueEdges S₀ = E_all := by
    refine Finset.sdiff_union_of_subset fun e he => ?_
    exact (hB_decomp a₁).2.1 ▸ Finset.mem_biUnion.mpr ⟨S₀, hS₀_mem, he⟩
  have hB_on0 : IsKqDecomp q (E_B0 ∪ cliqueEdges S₀) (B_of a₂) := hE_union0 ▸ hB_decomp a₂
  have hS₀_indep : ∀ e ∈ E_B0, ¬ (e ⊆ S₀) := by
    intro e he hsub
    have hcard : e.card = 2 := (isSimpleEdgeSet_of_decomp hB_off0) e he
    exact (Finset.mem_sdiff.mp he).2 (mem_cliqueEdges_iff.mpr ⟨hsub, hcard⟩)
  -- Embed `Fin q × ZMod p` into `ℕ` sending `S₀` onto `S` and all other vertices outside `avoid`!
  let eS : Fin q ≃ {x // x ∈ S} := (Fin.castOrderIso hScard.symm).toEquiv.trans S.equivFin.symm
  let g : Fin q × ZMod p → ℕ := fun pt => (eS pt.1).1
  have hg_inj : Set.InjOn g S₀ := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp hy
    have hjeq : jx = jy := eS.injective (Subtype.ext hxy)
    subst hjeq; rfl
  have hg_sub : ∀ pt ∈ S₀, g pt ∈ avoid := fun pt _ => hSub (eS pt.1).2
  obtain ⟨f, hf_inj, hf_S₀, hf_fresh⟩ := exists_fresh_extension V_all S₀ avoid g hg_inj hg_sub
  have hf_img_S₀ : S₀.image f = S := by
    ext n
    simp only [Finset.mem_image, S₀, cliqueOf, Pi.zero_apply]
    constructor
    · rintro ⟨pt, ⟨j, _, rfl⟩, rfl⟩
      rw [hf_S₀ (j, 0) (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
      exact (eS j).2
    · intro hn
      let j := eS.symm ⟨n, hn⟩
      refine ⟨(j, 0), ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
      rw [hf_S₀ (j, 0) (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
      simp [g, j]
  have hf_inj_all : Function.Injective f := fun x y h =>
    hf_inj (Finset.mem_univ x) (Finset.mem_univ y) h
  refine ⟨mapFamily f E_B0, mapFamily f ((B_of a₁).erase S₀), mapFamily f (B_of a₂),
    ⟨hScard, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ hf_inj_all]
    exact (isSimpleEdgeSet_of_decomp hB_off0) e' he'
  · intro e he hsub
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    apply hS₀_indep e' he'
    intro x hx
    have : f x ∈ S₀.image f := hf_img_S₀.symm ▸ hsub (Finset.mem_image_of_mem f hx)
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
    exact (hf_inj_all hyx) ▸ hy
  · exact isKqDecomp_mapFamily hf_inj_all hB_off0
  · have hunion : mapFamily f (E_B0 ∪ cliqueEdges S₀) = mapFamily f E_B0 ∪ cliqueEdges S := by
      rw [← hf_img_S₀, ← mapFamily_cliqueEdges hf_inj_all]
      simp [mapFamily, Finset.image_union]
    rw [← hunion]
    exact isKqDecomp_mapFamily hf_inj_all hB_on0
  · intro hmem
    obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.mp hmem
    have : Q = S₀ := Finset.image_injective hf_inj_all (hQeq.trans hf_img_S₀.symm)
    exact hS₀_not_a₂ (this ▸ hQ)
  · intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvE, hvAvoid⟩
    rw [vertsOf_mapFamily, Finset.mem_image] at hvE
    obtain ⟨x, _, rfl⟩ := hvE
    by_cases hxS : x ∈ S₀
    · rw [← hf_img_S₀]; exact Finset.mem_image_of_mem f hxS
    · exfalso
      exact hf_fresh x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩) hvAvoid

end VandermondeBooster

/-! ### Part 3: Orthogonal `K_q`-Booster (DKP `2412.09710`, Lemma 2.3) -/

section OrthogonalBooster

/-- Number of `B_on` cliques sharing at least one edge with `S`. -/
def orthCount (S : Finset ℕ) (B_on : Finset (Finset ℕ)) : ℕ :=
  (B_on.filter (fun Q => (cliqueEdges Q ∩ cliqueEdges S).Nonempty)).card

lemma orthCount_le_card_edges {q : ℕ} {S : Finset ℕ} {E_B B_off B_on : Finset (Finset ℕ)}
    (h : IsKqBooster q S E_B B_off B_on) :
    orthCount S B_on ≤ (cliqueEdges S).card := by
  classical
  let hit := B_on.filter (fun Q => (cliqueEdges Q ∩ cliqueEdges S).Nonempty)
  let pick (Q : Finset ℕ) : Finset ℕ :=
    if hp : (cliqueEdges Q ∩ cliqueEdges S).Nonempty then hp.choose else ∅
  have hsub : hit.image pick ⊆ cliqueEdges S := by
    intro e he
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp he
    have hp := (Finset.mem_filter.mp hQ).2
    simp only [pick, hp, ↓reduceDIte]
    exact (Finset.mem_inter.mp hp.choose_spec).2
  have hinj : Set.InjOn pick hit := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    rw [Finset.mem_coe] at hQ₁ hQ₂
    have hp₁ := (Finset.mem_filter.mp hQ₁).2
    have hp₂ := (Finset.mem_filter.mp hQ₂).2
    simp only [pick, hp₁, hp₂, ↓reduceDIte] at heq
    by_contra hne
    have hmem₁ : hp₁.choose ∈ cliqueEdges Q₁ := (Finset.mem_inter.mp hp₁.choose_spec).1
    have hmem₂ : hp₁.choose ∈ cliqueEdges Q₂ := heq ▸ (Finset.mem_inter.mp hp₂.choose_spec).1
    exact Finset.disjoint_left.mp
      (h.2.2.2.2.1.2.2 Q₁ (Finset.mem_filter.mp hQ₁).1 Q₂ (Finset.mem_filter.mp hQ₂).1 hne)
      hmem₁ hmem₂
  calc orthCount S B_on = (hit.image pick).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (cliqueEdges S).card := Finset.card_le_card hsub

/-- Every `K_q`-booster for `S` (`q ≥ 3`) has a `3`-subset `T₀ ⊆ S` NOT contained in any single
clique of `B_on`. -/
lemma exists_triple_not_in_Bon {q : ℕ} (hq : 3 ≤ q) {S : Finset ℕ}
    {E_B B_off B_on : Finset (Finset ℕ)} (h : IsKqBooster q S E_B B_off B_on) :
    ∃ T₀ : Finset ℕ, T₀ ⊆ S ∧ T₀.card = 3 ∧ ∀ Q ∈ B_on, ¬ (T₀ ⊆ Q) := by
  by_contra hall
  push Not at hall
  -- Pick two distinct vertices `x, y ∈ S`, let `Q₀ ∈ B_on` cover `{x, y}`:
  have hS3 : 3 ≤ S.card := h.1.symm ▸ hq
  obtain ⟨x, hxS, y, hyS, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hxyE : ({x, y} : Finset ℕ) ∈ E_B ∪ cliqueEdges S :=
    Finset.mem_union_right _ (pair_mem_cliqueEdges_iff.mpr ⟨hxS, hyS, hxy⟩)
  obtain ⟨Q₀, ⟨hQ₀B, hxyQ₀⟩, hQ₀uniq⟩ := unique_clique_of_mem_edges h.2.2.2.2.1 hxyE
  -- Every `z ∈ S` lies in `Q₀` (for `z ∉ {x, y}`, `{x, y, z}` lies in some `Q ∈ B_on`, forced `Q = Q₀`!)
  have hSsubQ₀ : S ⊆ Q₀ := by
    intro z hzS
    by_cases hzx : z = x
    · subst hzx; exact (pair_mem_cliqueEdges_iff.mp hxyQ₀).1
    · by_cases hzy : z = y
      · subst hzy; exact (pair_mem_cliqueEdges_iff.mp hxyQ₀).2.1
      · let T₀ : Finset ℕ := {x, y, z}
        have hT₀sub : T₀ ⊆ S := by
          intro w hw; simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hT₀card : T₀.card = 3 := by simp [T₀, hxy, Ne.symm hzx, Ne.symm hzy]
        obtain ⟨Q, hQB, hT₀Q⟩ := hall T₀ hT₀sub hT₀card
        have hxyQ : ({x, y} : Finset ℕ) ∈ cliqueEdges Q :=
          pair_mem_cliqueEdges_iff.mpr ⟨hT₀Q (by simp [T₀]), hT₀Q (by simp [T₀]), hxy⟩
        have hQeq : Q = Q₀ := hQ₀uniq Q ⟨hQB, hxyQ⟩
        exact hQeq ▸ hT₀Q (by simp [T₀])
  have hSeqQ₀ : S = Q₀ := Finset.eq_of_subset_of_card_le hSsubQ₀ (by rw [h.2.2.2.2.1.1 Q₀ hQ₀B, h.1])
  exact h.2.2.2.2.2 (hSeqQ₀ ▸ hQ₀B)

/-- Existence of an orthogonal `K_q`-booster for any `q`-clique `S ⊆ avoid` (`q ≥ 3`) with all
non-`S` vertices disjoint from `avoid` (DKP `2412.09710`, Lemma 2.3). -/
theorem exists_orth_kq_booster {q : ℕ} (hq : 3 ≤ q) (S avoid : Finset ℕ)
    (hScard : S.card = q) (hSub : S ⊆ avoid) :
    ∃ E_B B_off B_on : Finset (Finset ℕ),
      IsOrthKqBooster q S E_B B_off B_on ∧
      vertsOf E_B ∩ avoid ⊆ S := by
  -- Strong induction on deficit `k = (cliqueEdges S).card - orthCount S B_on`:
  suffices hstep : ∀ k : ℕ, ∀ E_B B_off B_on : Finset (Finset ℕ),
      IsKqBooster q S E_B B_off B_on → vertsOf E_B ∩ avoid ⊆ S →
      (cliqueEdges S).card - orthCount S B_on ≤ k →
      ∃ E_B' B_off' B_on' : Finset (Finset ℕ),
        IsOrthKqBooster q S E_B' B_off' B_on' ∧ vertsOf E_B' ∩ avoid ⊆ S by
    obtain ⟨E_B, B_off, B_on, hB, hAv⟩ := exists_kq_booster hq S avoid hScard hSub
    exact hstep ((cliqueEdges S).card - orthCount S B_on) E_B B_off B_on hB hAv le_rfl
  intro k
  induction k with
  | zero =>
    intro E_B B_off B_on hB hAv hdef
    refine ⟨E_B, B_off, B_on, ⟨hB, ?_⟩, hAv⟩
    -- `orthCount S B_on = (cliqueEdges S).card`, and sum of `|cliqueEdges Q ∩ cliqueEdges S|` over
    -- `hit` equals `|cliqueEdges S|` with each term `≥ 1`, so every term is `= 1`!
    have hle := orthCount_le_card_edges hB
    have heq_cnt : orthCount S B_on = (cliqueEdges S).card := by omega
    let hit := B_on.filter (fun Q => (cliqueEdges Q ∩ cliqueEdges S).Nonempty)
    have hsum : (∑ Q ∈ hit, (cliqueEdges Q ∩ cliqueEdges S).card) = (cliqueEdges S).card := by
      have hbi : hit.biUnion (fun Q => cliqueEdges Q ∩ cliqueEdges S) = cliqueEdges S := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_inter, hit, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, _, heS⟩; exact heS
        · intro heS
          obtain ⟨Q, ⟨hQB, heQ⟩, _⟩ :=
            unique_clique_of_mem_edges hB.2.2.2.2.1 (Finset.mem_union_right _ heS)
          exact ⟨Q, ⟨hQB, ⟨e, Finset.mem_inter.mpr ⟨heQ, heS⟩⟩⟩, heQ, heS⟩
      have hcard_bi : (hit.biUnion (fun Q => cliqueEdges Q ∩ cliqueEdges S)).card =
          ∑ Q ∈ hit, (cliqueEdges Q ∩ cliqueEdges S).card :=
        Finset.card_biUnion (fun Q₁ hQ₁ Q₂ hQ₂ hne =>
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
            (hB.2.2.2.2.1.2.2 Q₁ (Finset.mem_filter.mp hQ₁).1 Q₂ (Finset.mem_filter.mp hQ₂).1 hne))
      rw [← hcard_bi, hbi]
    intro Q hQB
    by_cases hQhit : Q ∈ hit
    · have hpos : ∀ Q' ∈ hit, 1 ≤ (cliqueEdges Q' ∩ cliqueEdges S).card := fun Q' hQ' =>
        Finset.card_pos.mpr (Finset.mem_filter.mp hQ').2
      have hsum_er : (hit.erase Q).card ≤ ∑ Q' ∈ hit.erase Q, (cliqueEdges Q' ∩ cliqueEdges S).card := by
        calc (hit.erase Q).card = ∑ _Q' ∈ hit.erase Q, 1 := by simp
          _ ≤ ∑ Q' ∈ hit.erase Q, (cliqueEdges Q' ∩ cliqueEdges S).card :=
            Finset.sum_le_sum fun Q' hQ' => hpos Q' (Finset.mem_of_mem_erase hQ')
      have hadd := Finset.add_sum_erase hit (fun Q' => (cliqueEdges Q' ∩ cliqueEdges S).card) hQhit
      have her_card := Finset.card_erase_of_mem hQhit
      change hit.card = (cliqueEdges S).card at heq_cnt
      omega
    · have hempty : cliqueEdges Q ∩ cliqueEdges S = ∅ := by
        by_contra hne
        exact hQhit (Finset.mem_filter.mpr ⟨hQB, Finset.ne_empty_iff_nonempty.mp hne⟩)
      rw [hempty]; simp
  | succ k ih =>
    intro E_B B_off B_on hB hAv hdef
    by_cases hdone : (cliqueEdges S).card - orthCount S B_on ≤ k
    · exact ih E_B B_off B_on hB hAv hdone
    · -- There exists `Q ∈ B_on` with `(cliqueEdges Q ∩ cliqueEdges S).card ≥ 2`!
      let hit := B_on.filter (fun Q => (cliqueEdges Q ∩ cliqueEdges S).Nonempty)
      have hlt : hit.card < (cliqueEdges S).card := by
        change (cliqueEdges S).card - hit.card ≤ k + 1 at hdef
        change ¬ ((cliqueEdges S).card - hit.card ≤ k) at hdone
        omega
      have hsum : (∑ Q ∈ hit, (cliqueEdges Q ∩ cliqueEdges S).card) = (cliqueEdges S).card := by
        have hbi : hit.biUnion (fun Q => cliqueEdges Q ∩ cliqueEdges S) = cliqueEdges S := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_inter, hit, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, _, heS⟩; exact heS
          · intro heS
            obtain ⟨Q, ⟨hQB, heQ⟩, _⟩ :=
              unique_clique_of_mem_edges hB.2.2.2.2.1 (Finset.mem_union_right _ heS)
            exact ⟨Q, ⟨hQB, ⟨e, Finset.mem_inter.mpr ⟨heQ, heS⟩⟩⟩, heQ, heS⟩
        have hcard_bi : (hit.biUnion (fun Q => cliqueEdges Q ∩ cliqueEdges S)).card =
            ∑ Q ∈ hit, (cliqueEdges Q ∩ cliqueEdges S).card :=
          Finset.card_biUnion (fun Q₁ hQ₁ Q₂ hQ₂ hne =>
            Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (hB.2.2.2.2.1.2.2 Q₁ (Finset.mem_filter.mp hQ₁).1 Q₂ (Finset.mem_filter.mp hQ₂).1 hne))
        rw [← hcard_bi, hbi]
      have hexQ : ∃ Q ∈ hit, 2 ≤ (cliqueEdges Q ∩ cliqueEdges S).card := by
        by_contra hno
        push Not at hno
        have hle : (∑ Q ∈ hit, (cliqueEdges Q ∩ cliqueEdges S).card) ≤ hit.card := by
          calc (∑ Q ∈ hit, (cliqueEdges Q ∩ cliqueEdges S).card)
              ≤ ∑ _Q ∈ hit, 1 := Finset.sum_le_sum fun Q hQ => by have := hno Q hQ; omega
            _ = hit.card := by simp
        omega
      obtain ⟨Q, hQhit, hQ2⟩ := hexQ
      have hQB : Q ∈ B_on := (Finset.mem_filter.mp hQhit).1
      have hQcard : Q.card = q := hB.2.2.2.2.1.1 Q hQB
      have hQneS : Q ≠ S := fun h => hB.2.2.2.2.2 (h ▸ hQB)
      -- Since `|cliqueEdges Q ∩ cliqueEdges S| ≥ 2`, `|Q ∩ S| ≥ 3` and `|Q ∩ S| < q`!
      have hQS_ge3 : 3 ≤ (Q ∩ S).card := by
        have hsub : cliqueEdges Q ∩ cliqueEdges S ⊆ (Q ∩ S).powersetCard 2 := by
          intro e he
          rcases Finset.mem_inter.mp he with ⟨heQ, heS⟩
          rcases mem_cliqueEdges_iff.mp heQ with ⟨h1, hc⟩
          rcases mem_cliqueEdges_iff.mp heS with ⟨h2, _⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_inter h1 h2, hc⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_powersetCard] at hle
        by_contra hlt3
        have : (Q ∩ S).card ≤ 2 := by omega
        have : (Q ∩ S).card.choose 2 ≤ 1 := by
          interval_cases (Q ∩ S).card <;> decide
        omega
      have hQS_lt : (Q ∩ S).card < q := by
        by_contra hge
        have hleQ : Q.card ≤ (Q ∩ S).card := by omega
        have hQeq : Q ∩ S = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hleQ
        have hQsubS : Q ⊆ S := hQeq ▸ Finset.inter_subset_right
        exact hQneS (Finset.eq_of_subset_of_card_le hQsubS (by rw [hQcard, hScard]))
      -- Build a fresh booster `(E*, B*_off, B*_on)` for `Q` outside `avoid' = avoid ∪ vertsOf E_B ∪ Q`
      -- such that `Q ∩ S` is NOT contained in any single clique of `B*_on`!
      let avoid' := avoid ∪ vertsOf E_B ∪ Q
      obtain ⟨E0, B0_off, B0_on, hB0, hAv0⟩ := exists_kq_booster hq Q avoid' hQcard
        (Finset.subset_union_right)
      obtain ⟨T₀, hT₀sub, hT₀card, hT₀not⟩ := exists_triple_not_in_Bon hq hB0
      -- Extend `T₀` to a subset `T ⊆ Q` of size `(Q ∩ S).card`:
      have hrem : (Q ∩ S).card - 3 ≤ (Q \ T₀).card := by
        rw [Finset.card_sdiff_of_subset hT₀sub, hQcard, hT₀card]; omega
      obtain ⟨T_add, hT_add_sub, hT_add_card⟩ := Finset.exists_subset_card_eq hrem
      let T := T₀ ∪ T_add
      have hT_disj : Disjoint T₀ T_add :=
        Finset.disjoint_sdiff.mono_right hT_add_sub
      have hTsub : T ⊆ Q := Finset.union_subset hT₀sub (hT_add_sub.trans Finset.sdiff_subset)
      have hTcard : T.card = (Q ∩ S).card := by
        rw [Finset.card_union_of_disjoint hT_disj, hT₀card, hT_add_card]; omega
      -- Permute `Q` so `T ↦ Q ∩ S` and `Q \ T ↦ Q \ (Q ∩ S)`, fixing all vertices outside `Q`!
      have hcomp_card : (Q \ T).card = (Q \ (Q ∩ S)).card := by
        rw [Finset.card_sdiff_of_subset hTsub, Finset.card_sdiff_of_subset Finset.inter_subset_left,
          hTcard]
      let eT : {x // x ∈ T} ≃ {x // x ∈ Q ∩ S} :=
        T.equivFin.trans ((Fin.castOrderIso hTcard).toEquiv.trans (Q ∩ S).equivFin.symm)
      let eC : {x // x ∈ Q \ T} ≃ {x // x ∈ Q \ (Q ∩ S)} :=
        (Q \ T).equivFin.trans ((Fin.castOrderIso hcomp_card).toEquiv.trans (Q \ (Q ∩ S)).equivFin.symm)
      let σ : ℕ → ℕ := fun x =>
        if h1 : x ∈ T then (eT ⟨x, h1⟩).1
        else if h2 : x ∈ Q \ T then (eC ⟨x, h2⟩).1
        else x
      have hσ_memQ : ∀ x, x ∈ Q → σ x ∈ Q := by
        intro x hx
        by_cases h1 : x ∈ T
        · simp only [σ, h1, ↓reduceDIte]; exact Finset.inter_subset_left (eT ⟨x, h1⟩).2
        · have h2 : x ∈ Q \ T := Finset.mem_sdiff.mpr ⟨hx, h1⟩
          simp only [σ, h1, h2, ↓reduceDIte]; exact Finset.sdiff_subset (eC ⟨x, h2⟩).2
      have hσ_notQ : ∀ x, x ∉ Q → σ x = x := by
        intro x hx
        have h1 : x ∉ T := fun h => hx (hTsub h)
        have h2 : x ∉ Q \ T := fun h => hx (Finset.sdiff_subset h)
        simp only [σ, h1, h2, ↓reduceDIte]
      have hσ_inj : Function.Injective σ := by
        intro x y hxy
        by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q
        · by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
          · simp only [σ, hxT, hyT, ↓reduceDIte] at hxy
            exact congrArg Subtype.val (eT.injective (Subtype.ext hxy))
          · have hyC : y ∈ Q \ T := Finset.mem_sdiff.mpr ⟨hyQ, hyT⟩
            simp only [σ, hxT, hyT, hyC, ↓reduceDIte] at hxy
            exfalso
            exact (Finset.mem_sdiff.mp (eC ⟨y, hyC⟩).2).2 (hxy ▸ (eT ⟨x, hxT⟩).2)
          · have hxC : x ∈ Q \ T := Finset.mem_sdiff.mpr ⟨hxQ, hxT⟩
            simp only [σ, hxT, hxC, hyT, ↓reduceDIte] at hxy
            exfalso
            exact (Finset.mem_sdiff.mp (eC ⟨x, hxC⟩).2).2 (hxy.symm ▸ (eT ⟨y, hyT⟩).2)
          · have hxC : x ∈ Q \ T := Finset.mem_sdiff.mpr ⟨hxQ, hxT⟩
            have hyC : y ∈ Q \ T := Finset.mem_sdiff.mpr ⟨hyQ, hyT⟩
            simp only [σ, hxT, hxC, hyT, hyC, ↓reduceDIte] at hxy
            exact congrArg Subtype.val (eC.injective (Subtype.ext hxy))
        · rw [hσ_notQ y hyQ] at hxy
          exact absurd (hxy ▸ hσ_memQ x hxQ) hyQ
        · rw [hσ_notQ x hxQ] at hxy
          exact absurd (hxy.symm ▸ hσ_memQ y hyQ) hxQ
        · rw [hσ_notQ x hxQ, hσ_notQ y hyQ] at hxy; exact hxy
      have hσ_Q : Q.image σ = Q := by
        refine Finset.eq_of_subset_of_card_le (fun y hy => ?_)
          (by rw [Finset.card_image_of_injective _ hσ_inj])
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hσ_memQ x hx
      have hσ_T : T.image σ = Q ∩ S := by
        refine Finset.eq_of_subset_of_card_le (fun y hy => ?_)
          (by rw [Finset.card_image_of_injective _ hσ_inj, hTcard])
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        simp only [σ, hx, ↓reduceDIte]
        exact (eT ⟨x, hx⟩).2
      -- Relabeled booster `(E1, B1_off, B1_on)`:
      let E1 := mapFamily σ E0
      let B1_off := mapFamily σ B0_off
      let B1_on := mapFamily σ B0_on
      have hB1_off : IsKqDecomp q E1 B1_off := isKqDecomp_mapFamily hσ_inj hB0.2.2.2.1
      have hB1_on : IsKqDecomp q (E1 ∪ cliqueEdges Q) B1_on := by
        have hun : mapFamily σ (E0 ∪ cliqueEdges Q) = E1 ∪ cliqueEdges Q := by
          conv_rhs => rw [← hσ_Q]
          rw [← mapFamily_cliqueEdges hσ_inj]
          simp [E1, mapFamily, Finset.image_union]
        rw [← hun]; exact isKqDecomp_mapFamily hσ_inj hB0.2.2.2.2.1
      have hE1_verts : vertsOf E1 ∩ avoid' ⊆ Q := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvE, hvAv⟩
        rw [vertsOf_mapFamily, Finset.mem_image] at hvE
        obtain ⟨x, hxE0, rfl⟩ := hvE
        by_cases hxQ : x ∈ Q
        · exact hσ_memQ x hxQ
        · rw [hσ_notQ x hxQ] at hvAv ⊢
          exact hAv0 (Finset.mem_inter.mpr ⟨hxE0, hvAv⟩)
      have hE1_indepQ : ∀ e ∈ E1, ¬ (e ⊆ Q) := by
        intro e he hsub
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        apply hB0.2.2.1 e' he'
        intro x hx
        have : σ x ∈ Q.image σ := hσ_Q.symm ▸ hsub (Finset.mem_image_of_mem σ hx)
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        exact hσ_inj hyx ▸ hy
      have hE1_disj : Disjoint E_B E1 := by
        rw [Finset.disjoint_left]
        intro e heB he1
        have hsub_av : e ⊆ avoid' := fun v hv =>
          Finset.mem_union_left _ (Finset.mem_union_right _ (mem_vertsOf_iff.mpr ⟨e, heB, hv⟩))
        have hsub_Q : e ⊆ Q := fun v hv =>
          hE1_verts (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he1, hv⟩, hsub_av hv⟩)
        exact hE1_indepQ e he1 hsub_Q
      have hE1_indepS : ∀ e ∈ E1, ¬ (e ⊆ S) := by
        intro e he hsub
        have hsub_Q : e ⊆ Q := fun v hv =>
          hE1_verts (Finset.mem_inter.mpr
            ⟨mem_vertsOf_iff.mpr ⟨e, he, hv⟩,
             Finset.mem_union_left _ (Finset.mem_union_left _ (hSub (hsub hv)))⟩)
        exact hE1_indepQ e he hsub_Q
      -- Merge: `E' = E_B ∪ E1`, `B_off' = B_off ∪ B1_off`, `B_on' = (B_on.erase Q) ∪ B1_on`!
      let E' := E_B ∪ E1
      let B_off' := B_off ∪ B1_off
      let B_on' := B_on.erase Q ∪ B1_on
      have hB_off' : IsKqDecomp q E' B_off' := isKqDecomp_union hB.2.2.2.1 hB1_off hE1_disj
      have hB_on' : IsKqDecomp q (E' ∪ cliqueEdges S) B_on' := by
        have hE_del := isKqDecomp_erase hB.2.2.2.2.1 hQB
        have hdisj2 : Disjoint ((E_B ∪ cliqueEdges S) \ cliqueEdges Q) (E1 ∪ cliqueEdges Q) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_sdiff.mp he1 with ⟨heBS, hnotQ⟩
          rcases Finset.mem_union.mp he2 with heE1 | heQ
          · rcases Finset.mem_union.mp heBS with heB | heS
            · exact Finset.disjoint_left.mp hE1_disj heB heE1
            · exact hE1_indepS e heE1 (mem_cliqueEdges_iff.mp heS).1
          · exact hnotQ heQ
        have hUeq : ((E_B ∪ cliqueEdges S) \ cliqueEdges Q) ∪ (E1 ∪ cliqueEdges Q) =
            E' ∪ cliqueEdges S := by
          have hQsub : cliqueEdges Q ⊆ E_B ∪ cliqueEdges S := fun e he =>
            hB.2.2.2.2.1.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQB, he⟩
          ext e
          simp only [E', Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, _⟩ | h2 | h3)
            · rcases h1 with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr h
            · exact Or.inl (Or.inr h2)
            · rcases Finset.mem_union.mp (hQsub h3) with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr h
          · rintro ((h1 | h2) | h3)
            · by_cases hQ' : e ∈ cliqueEdges Q
              · exact Or.inr (Or.inr hQ')
              · exact Or.inl ⟨Or.inl h1, hQ'⟩
            · exact Or.inr (Or.inl h2)
            · by_cases hQ' : e ∈ cliqueEdges Q
              · exact Or.inr (Or.inr hQ')
              · exact Or.inl ⟨Or.inr h3, hQ'⟩
        rw [← hUeq]
        exact isKqDecomp_union hE_del hB1_on hdisj2
      -- Key: `Q ∩ S` is NOT contained in any clique of `B1_on`!
      have hQS_not_in_B1 : ∀ Q' ∈ B1_on, ¬ (Q ∩ S ⊆ Q') := by
        intro Q' hQ' hsub
        obtain ⟨Q0, hQ0, rfl⟩ := Finset.mem_image.mp hQ'
        apply hT₀not Q0 hQ0
        intro x hx
        have hxT : x ∈ T := Finset.mem_union_left _ hx
        have hσx : σ x ∈ Q0.image σ := hsub (hσ_T ▸ Finset.mem_image_of_mem σ hxT)
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hσx
        exact hσ_inj hyx ▸ hy
      have hS_not_Bon' : S ∉ B_on' := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hB.2.2.2.2.2 (Finset.mem_of_mem_erase h1)
        · exact hQS_not_in_B1 S h2 Finset.inter_subset_right
      have hB' : IsKqBooster q S E' B_off' B_on' := by
        refine ⟨hScard, isSimpleEdgeSet_of_decomp hB_off', ?_, hB_off', hB_on', hS_not_Bon'⟩
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hB.2.2.1 e h1
        · exact hE1_indepS e h2
      have hAv' : vertsOf E' ∩ avoid ⊆ S := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvE, hvA⟩
        rw [vertsOf_union, Finset.mem_union] at hvE
        rcases hvE with h1 | h2
        · exact hAv (Finset.mem_inter.mpr ⟨h1, hvA⟩)
        · have hvQ : v ∈ Q := hE1_verts (Finset.mem_inter.mpr
            ⟨h2, Finset.mem_union_left _ (Finset.mem_union_left _ hvA)⟩)
          -- Wait: `v ∈ Q ∩ avoid`, is `v ∈ S`?
          -- Since `Q ∈ B_on`, `Q ⊆ vertsOf (E_B ∪ cliqueEdges S) = vertsOf E_B ∪ S`!
          have hv_in : v ∈ vertsOf E_B ∨ v ∈ S := by
            obtain ⟨w, hwQ, hvw⟩ := Finset.exists_mem_ne (by rw [hQcard]; omega : 1 < Q.card) v
            have heQ : ({v, w} : Finset ℕ) ∈ E_B ∪ cliqueEdges S :=
              hB.2.2.2.2.1.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQB,
                pair_mem_cliqueEdges_iff.mpr ⟨hvQ, hwQ, Ne.symm hvw⟩⟩
            rcases Finset.mem_union.mp heQ with hEB | hES
            · exact Or.inl (mem_vertsOf_iff.mpr ⟨{v, w}, hEB, by simp⟩)
            · exact Or.inr ((mem_cliqueEdges_iff.mp hES).1 (by simp))
          rcases hv_in with hEB | hS
          · exact hAv (Finset.mem_inter.mpr ⟨hEB, hvA⟩)
          · exact hS
      -- Show `orthCount S B_on' ≥ orthCount S B_on + 1`!
      -- `hit' = (hit.erase Q) ∪ hit₁`, where `hit₁ ⊆ B1_on` has `hit₁.card ≥ 2` and is disjoint from `hit.erase Q`!
      let hit' := B_on'.filter (fun R => (cliqueEdges R ∩ cliqueEdges S).Nonempty)
      let hit₁ := B1_on.filter (fun R => (cliqueEdges R ∩ cliqueEdges S).Nonempty)
      have hhit₁_ge2 : 2 ≤ hit₁.card := by
        -- Pick any edge `e₁ ∈ cliqueEdges (Q ∩ S)` (exists since `|Q ∩ S| ≥ 3`).
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q ∩ S).card)
        have he₁Q : ({a, b} : Finset ℕ) ∈ E1 ∪ cliqueEdges Q :=
          Finset.mem_union_right _ (pair_mem_cliqueEdges_iff.mpr
            ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1, hab⟩)
        obtain ⟨R₁, ⟨hR₁B, he₁R₁⟩, _⟩ := unique_clique_of_mem_edges hB1_on he₁Q
        -- Since `¬ (Q ∩ S ⊆ R₁)`, pick `c ∈ (Q ∩ S) \ R₁`!
        have hex_c : ∃ c ∈ Q ∩ S, c ∉ R₁ := by
          by_contra hno; push Not at hno; exact hQS_not_in_B1 R₁ hR₁B hno
        obtain ⟨c, hcQS, hcnot⟩ := hex_c
        have hac : a ≠ c := fun h => hcnot (h ▸ (pair_mem_cliqueEdges_iff.mp he₁R₁).1)
        have he₂Q : ({a, c} : Finset ℕ) ∈ E1 ∪ cliqueEdges Q :=
          Finset.mem_union_right _ (pair_mem_cliqueEdges_iff.mpr
            ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hcQS).1, hac⟩)
        obtain ⟨R₂, ⟨hR₂B, he₂R₂⟩, _⟩ := unique_clique_of_mem_edges hB1_on he₂Q
        have hRne : R₁ ≠ R₂ := fun h => hcnot (h ▸ (pair_mem_cliqueEdges_iff.mp he₂R₂).2.1)
        have hR₁mem : R₁ ∈ hit₁ := Finset.mem_filter.mpr ⟨hR₁B, ⟨{a, b}, Finset.mem_inter.mpr
          ⟨he₁R₁, pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2, hab⟩⟩⟩⟩
        have hR₂mem : R₂ ∈ hit₁ := Finset.mem_filter.mpr ⟨hR₂B, ⟨{a, c}, Finset.mem_inter.mpr
          ⟨he₂R₂, pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hcQS).2, hac⟩⟩⟩⟩
        have hsub2 : ({R₁, R₂} : Finset (Finset ℕ)) ⊆ hit₁ := by
          intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl <;> assumption
        calc 2 = ({R₁, R₂} : Finset (Finset ℕ)).card := (Finset.card_pair hRne).symm
          _ ≤ hit₁.card := Finset.card_le_card hsub2
      have hdisj_hit : Disjoint (hit.erase Q) hit₁ := by
        rw [Finset.disjoint_left]
        intro R hR1 hR2
        have hRB : R ∈ B_on.erase Q := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hR1).1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hR1)).1⟩
        have hR1B : R ∈ B1_on := (Finset.mem_filter.mp hR2).1
        -- `R` has `q` vertices and `cliqueEdges R` is nonempty (`q ≥ 3`), so `R` cannot be in BOTH
        -- `B_on.erase Q` and `B1_on` since their edge sets are disjoint!
        have hcardR : R.card = q := hB1_on.1 R hR1B
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
        have heR : ({u, v} : Finset ℕ) ∈ cliqueEdges R := pair_mem_cliqueEdges_iff.mpr ⟨hu, hv, huv⟩
        have he_old : ({u, v} : Finset ℕ) ∈ (E_B ∪ cliqueEdges S) \ cliqueEdges Q :=
          (isKqDecomp_erase hB.2.2.2.2.1 hQB).2.1 ▸ Finset.mem_biUnion.mpr ⟨R, hRB, heR⟩
        have he_new : ({u, v} : Finset ℕ) ∈ E1 ∪ cliqueEdges Q :=
          hB1_on.2.1 ▸ Finset.mem_biUnion.mpr ⟨R, hR1B, heR⟩
        rcases Finset.mem_sdiff.mp he_old with ⟨heBS, hnotQ⟩
        rcases Finset.mem_union.mp he_new with heE1 | heQ
        · rcases Finset.mem_union.mp heBS with heB | heS
          · exact Finset.disjoint_left.mp hE1_disj heB heE1
          · exact hE1_indepS _ heE1 (mem_cliqueEdges_iff.mp heS).1
        · exact hnotQ heQ
      have hsub_hit' : hit.erase Q ∪ hit₁ ⊆ hit' := by
        intro R hR
        rcases Finset.mem_union.mp hR with h1 | h2
        · have hne := (Finset.mem_erase.mp h1).1
          rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase h1) with ⟨hRB, hneS⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hRB⟩), hneS⟩
        · rcases Finset.mem_filter.mp h2 with ⟨hRB, hneS⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hRB, hneS⟩
      have horth_inc : orthCount S B_on + 1 ≤ orthCount S B_on' := by
        have hle := Finset.card_le_card hsub_hit'
        rw [Finset.card_union_of_disjoint hdisj_hit, Finset.card_erase_of_mem hQhit] at hle
        have hhit_pos : 1 ≤ hit.card := Finset.card_pos.mpr ⟨Q, hQhit⟩
        change hit.card + 1 ≤ hit'.card
        omega
      exact ih E' B_off' B_on' hB' hAv' (by omega)

end OrthogonalBooster

/-! ### Part 4: Independent `K_q`-Hinge and Initial `K_q`-Absorber (DKP `2412.09710`, Lem. 2.4 & Thm. 1.2) -/

section HingeAndAbsorber

/-- An independent `K_q`-hinge for two `q`-cliques `S₁, S₂` meeting in a single edge `e`:
`S₁ ∪ S₂` is independent in `E_H`, `B_left` decomposes `E_H ∪ (cliqueEdges S₁ \ {e})`,
and `B_right` decomposes `E_H ∪ (cliqueEdges S₂ \ {e})`. -/
def IsIndepKqHinge (q : ℕ) (S₁ S₂ e : Finset ℕ) (E_H B_left B_right : Finset (Finset ℕ)) : Prop :=
  IsSimpleEdgeSet E_H ∧
  (∀ f ∈ E_H, ¬ (f ⊆ S₁ ∪ S₂)) ∧
  IsKqDecomp q (E_H ∪ (cliqueEdges S₁).erase e) B_left ∧
  IsKqDecomp q (E_H ∪ (cliqueEdges S₂).erase e) B_right

/-- Helper: given an orthogonal `K_q`-booster for `S₁`, its unique `on`-clique `S'` covering edge
`e ∈ cliqueEdges S₁` meets `S₁` ONLY in `e`, and deleting `cliqueEdges S' \ {e}` yields a hinge
between `S₁` and `S'` whose non-`S₁` vertices are fresh. We relabel `S'` to a prescribed fresh
clique `S_mid` (`S_mid ∩ avoid = e`). -/
private lemma exists_half_hinge {q : ℕ} (hq : 3 ≤ q) (S₁ S_mid e avoid : Finset ℕ)
    (hS₁ : S₁.card = q) (hSmid : S_mid.card = q) (he : e ∈ cliqueEdges S₁)
    (hS₁_av : S₁ ⊆ avoid) (hMid_av : S_mid ⊆ avoid) (hinter : S₁ ∩ S_mid = e) :
    ∃ E_H B_left B_right : Finset (Finset ℕ),
      IsSimpleEdgeSet E_H ∧
      (∀ f ∈ E_H, ¬ (f ⊆ S₁)) ∧
      (∀ f ∈ E_H, ¬ (f ⊆ S_mid)) ∧
      IsKqDecomp q (E_H ∪ (cliqueEdges S₁).erase e) B_left ∧
      IsKqDecomp q (E_H ∪ (cliqueEdges S_mid).erase e) B_right ∧
      vertsOf E_H ∩ avoid ⊆ S₁ ∪ S_mid := by
  classical
  obtain ⟨E_B, B_off, B_on, ⟨hB, hOrth⟩, hAv⟩ := exists_orth_kq_booster hq S₁ avoid hS₁ hS₁_av
  obtain ⟨S', ⟨hS'B, heS'⟩, _⟩ := unique_clique_of_mem_edges hB.2.2.2.2.1 (Finset.mem_union_right _ he)
  have hS'card : S'.card = q := hB.2.2.2.2.1.1 S' hS'B
  have hS'inter : S' ∩ S₁ = e := by
    have hesub : e ⊆ S' ∩ S₁ := Finset.subset_inter (mem_cliqueEdges_iff.mp heS').1 (mem_cliqueEdges_iff.mp he).1
    have hle1 := hOrth S' hS'B
    have hcard_le2 : (S' ∩ S₁).card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ (S' ∩ S₁).card := by omega
      have hsub : (S' ∩ S₁).powersetCard 2 ⊆ cliqueEdges S' ∩ cliqueEdges S₁ := by
        intro f hf
        rcases Finset.mem_powersetCard.mp hf with ⟨hfsub, hfc⟩
        exact Finset.mem_inter.mpr
          ⟨mem_cliqueEdges_iff.mpr ⟨hfsub.trans Finset.inter_subset_left, hfc⟩,
           mem_cliqueEdges_iff.mpr ⟨hfsub.trans Finset.inter_subset_right, hfc⟩⟩
      have h3 : 3 ≤ (S' ∩ S₁).card.choose 2 := by
        have h1 : (3 : ℕ).choose 2 ≤ (S' ∩ S₁).card.choose 2 := Nat.choose_le_choose 2 hge3
        exact le_trans (by decide : 3 ≤ (3 : ℕ).choose 2) h1
      have := (Finset.card_le_card hsub).trans hle1
      rw [Finset.card_powersetCard] at this
      omega
    exact (Finset.eq_of_subset_of_card_le hesub (by rw [(mem_cliqueEdges_iff.mp he).2]; omega)).symm
  let V_src := vertsOf E_B ∪ S₁ ∪ S'
  have hcard_rem : (S' \ e).card = (S_mid \ e).card := by
    rw [Finset.card_sdiff_of_subset (mem_cliqueEdges_iff.mp heS').1,
        Finset.card_sdiff_of_subset (hinter ▸ Finset.inter_subset_right), hS'card, hSmid]
  let eMap : {x // x ∈ S' \ e} ≃ {x // x ∈ S_mid \ e} :=
    (S' \ e).equivFin.trans ((Fin.castOrderIso hcard_rem).toEquiv.trans (S_mid \ e).equivFin.symm)
  let R := S₁ ∪ S'
  let g : ℕ → ℕ := fun x =>
    if hx : x ∈ S' \ e then (eMap ⟨x, hx⟩).1 else x
  have hg_inj : Set.InjOn g R := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    by_cases hx' : x ∈ S' \ e <;> by_cases hy' : y ∈ S' \ e
    · simp only [g, hx', hy', ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eMap.injective (Subtype.ext hxy))
    · simp only [g, hx', hy', ↓reduceDIte] at hxy
      have hyS₁ : y ∈ S₁ := by
        rcases Finset.mem_union.mp hy with h | h
        · exact h
        · have hye : y ∈ e := by by_contra hnot; exact hy' (Finset.mem_sdiff.mpr ⟨h, hnot⟩)
          exact (mem_cliqueEdges_iff.mp he).1 hye
      exfalso
      have hym : y ∈ S_mid \ e := hxy ▸ (eMap ⟨x, hx'⟩).2
      exact (Finset.mem_sdiff.mp hym).2 (hinter ▸ Finset.mem_inter.mpr ⟨hyS₁, (Finset.mem_sdiff.mp hym).1⟩)
    · simp only [g, hx', hy', ↓reduceDIte] at hxy
      have hxS₁ : x ∈ S₁ := by
        rcases Finset.mem_union.mp hx with h | h
        · exact h
        · have hxe : x ∈ e := by by_contra hnot; exact hx' (Finset.mem_sdiff.mpr ⟨h, hnot⟩)
          exact (mem_cliqueEdges_iff.mp he).1 hxe
      exfalso
      have hxm : x ∈ S_mid \ e := hxy.symm ▸ (eMap ⟨y, hy'⟩).2
      exact (Finset.mem_sdiff.mp hxm).2 (hinter ▸ Finset.mem_inter.mpr ⟨hxS₁, (Finset.mem_sdiff.mp hxm).1⟩)
    · simp only [g, hx', hy', ↓reduceDIte] at hxy; exact hxy
  have hg_sub : ∀ x ∈ R, g x ∈ avoid := by
    intro x hx
    by_cases hx' : x ∈ S' \ e
    · simp only [g, hx', ↓reduceDIte]; exact hMid_av (Finset.sdiff_subset (eMap ⟨x, hx'⟩).2)
    · simp only [g, hx', ↓reduceDIte]
      rcases Finset.mem_union.mp hx with h | h
      · exact hS₁_av h
      · have hxe : x ∈ e := by by_contra hnot; exact hx' (Finset.mem_sdiff.mpr ⟨h, hnot⟩)
        exact hS₁_av ((mem_cliqueEdges_iff.mp he).1 hxe)
  obtain ⟨φ, hφ_inj, hφ_R, hφ_fresh⟩ := exists_fresh_extension V_src R avoid g hg_inj hg_sub
  let E_H0 := E_B \ (cliqueEdges S').erase e
  have hS'sub_EB : (cliqueEdges S').erase e ⊆ E_B := by
    intro f hf
    rcases Finset.mem_erase.mp hf with ⟨hne, hfS'⟩
    have hfU : f ∈ E_B ∪ cliqueEdges S₁ :=
      hB.2.2.2.2.1.2.1 ▸ Finset.mem_biUnion.mpr ⟨S', hS'B, hfS'⟩
    rcases Finset.mem_union.mp hfU with hEB | hES
    · exact hEB
    · exfalso
      have hle1 := hOrth S' hS'B
      have hsub2 : ({e, f} : Finset (Finset ℕ)) ⊆ cliqueEdges S' ∩ cliqueEdges S₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨heS', he⟩
        · exact Finset.mem_inter.mpr ⟨hfS', hES⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne.symm] at h2
      omega
  have hH0_left : IsKqDecomp q (E_H0 ∪ (cliqueEdges S₁).erase e) (B_on.erase S') := by
    have hEq : (E_B ∪ cliqueEdges S₁) \ cliqueEdges S' = E_H0 ∪ (cliqueEdges S₁).erase e := by
      ext f
      simp only [E_H0, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨hEB | hES, hnotS'⟩
        · exact Or.inl ⟨hEB, fun h => hnotS' h.2⟩
        · exact Or.inr ⟨fun h => hnotS' (h ▸ heS'), hES⟩
      · rintro (⟨hEB, hnot⟩ | ⟨hne, hES⟩)
        · refine ⟨Or.inl hEB, fun hS' => ?_⟩
          by_cases hfe : f = e
          · subst hfe; exact hB.2.2.1 f hEB (mem_cliqueEdges_iff.mp he).1
          · exact hnot ⟨hfe, hS'⟩
        · refine ⟨Or.inr hES, fun hS' => ?_⟩
          have hsub2 : ({e, f} : Finset (Finset ℕ)) ⊆ cliqueEdges S' ∩ cliqueEdges S₁ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨heS', he⟩
            · exact Finset.mem_inter.mpr ⟨hS', hES⟩
          have h2 := Finset.card_le_card hsub2
          rw [Finset.card_pair hne.symm] at h2
          have := hOrth S' hS'B; omega
    rw [← hEq]
    exact isKqDecomp_erase hB.2.2.2.2.1 hS'B
  have hH0_right : IsKqDecomp q (E_H0 ∪ (cliqueEdges S').erase e) B_off := by
    have hEq : E_H0 ∪ (cliqueEdges S').erase e = E_B := Finset.sdiff_union_of_subset hS'sub_EB
    rw [hEq]; exact hB.2.2.2.1
  have hφ_S₁ : S₁.image φ = S₁ := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hφ_R x (Finset.mem_union_left _ hx)]
      have hnot : x ∉ S' \ e := fun h => (Finset.mem_sdiff.mp h).2 (hS'inter ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1, hx⟩)
      simp only [g, hnot, ↓reduceDIte]; exact hx
    · intro hv
      refine ⟨v, hv, ?_⟩
      rw [hφ_R v (Finset.mem_union_left _ hv)]
      have hnot : v ∉ S' \ e := fun h => (Finset.mem_sdiff.mp h).2 (hS'inter ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1, hv⟩)
      simp only [g, hnot, ↓reduceDIte]
  have hφ_e : e.image φ = e := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxS₁ : x ∈ S₁ := (mem_cliqueEdges_iff.mp he).1 hx
      rw [hφ_R x (Finset.mem_union_left _ hxS₁)]
      have hnot : x ∉ S' \ e := fun h => (Finset.mem_sdiff.mp h).2 hx
      simp only [g, hnot, ↓reduceDIte]; exact hx
    · intro hv
      have hvS₁ : v ∈ S₁ := (mem_cliqueEdges_iff.mp he).1 hv
      refine ⟨v, hv, ?_⟩
      rw [hφ_R v (Finset.mem_union_left _ hvS₁)]
      have hnot : v ∉ S' \ e := fun h => (Finset.mem_sdiff.mp h).2 hv
      simp only [g, hnot, ↓reduceDIte]
  have hφ_S' : S'.image φ = S_mid := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hφ_R x (Finset.mem_union_right _ hx)]
      by_cases hxe : x ∈ e
      · have hnot : x ∉ S' \ e := fun h => (Finset.mem_sdiff.mp h).2 hxe
        simp only [g, hnot, ↓reduceDIte]
        exact (hinter ▸ Finset.inter_subset_right) hxe
      · have hxs : x ∈ S' \ e := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
        simp only [g, hxs, ↓reduceDIte]
        exact Finset.sdiff_subset (eMap ⟨x, hxs⟩).2
    · intro hv
      by_cases hve : v ∈ e
      · refine ⟨v, (mem_cliqueEdges_iff.mp heS').1 hve, ?_⟩
        rw [hφ_R v (Finset.mem_union_right _ ((mem_cliqueEdges_iff.mp heS').1 hve))]
        have hnot : v ∉ S' \ e := fun h => (Finset.mem_sdiff.mp h).2 hve
        simp only [g, hnot, ↓reduceDIte]
      · have hvm : v ∈ S_mid \ e := Finset.mem_sdiff.mpr ⟨hv, hve⟩
        let x := eMap.symm ⟨v, hvm⟩
        refine ⟨x.1, Finset.sdiff_subset x.2, ?_⟩
        rw [hφ_R x.1 (Finset.mem_union_right _ (Finset.sdiff_subset x.2))]
        simp only [g, x.2, ↓reduceDIte]
        have := eMap.apply_symm_apply ⟨v, hvm⟩
        exact congrArg Subtype.val this
  have hmap_ce_er : ∀ Q : Finset ℕ, Q ⊆ V_src → e ⊆ Q →
      mapFamily φ ((cliqueEdges Q).erase e) = (cliqueEdges (Q.image φ)).erase e := by
    intro Q hQsub heQ
    have hImgCard : ∀ S : Finset ℕ, S ⊆ V_src → (S.image φ).card = S.card := fun S hS =>
      Finset.card_image_of_injOn (hφ_inj.mono (by exact_mod_cast hS))
    have hImgInj : ∀ S₁ S₂ : Finset ℕ, S₁ ⊆ V_src → S₂ ⊆ V_src → S₁.image φ = S₂.image φ → S₁ = S₂ := by
      intro A B hA hB heq
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem φ hx)
        exact (hφ_inj (hB hy) (hA hx) hyx) ▸ hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem φ hx)
        exact (hφ_inj (hA hy) (hB hx) hyx) ▸ hy
    ext f
    simp only [mapFamily, Finset.mem_image, Finset.mem_erase, mem_cliqueEdges_iff]
    constructor
    · rintro ⟨f', ⟨hne, hfsub, hfc⟩, rfl⟩
      refine ⟨fun heq => hne (hImgInj f' e (hfsub.trans hQsub) (heQ.trans hQsub) (heq.trans hφ_e.symm)),
        Finset.image_subset_image hfsub, by rw [hImgCard f' (hfsub.trans hQsub), hfc]⟩
    · rintro ⟨hne, hfsub, hfc⟩
      let f' := Q.filter (fun x => φ x ∈ f)
      have hf'img : f'.image φ = f := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, f']
        constructor
        · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
        · intro hw
          obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp (hfsub hw)
          exact ⟨x, ⟨hxQ, hw⟩, rfl⟩
      refine ⟨f', ⟨fun heq => hne (by rw [← hf'img, heq, hφ_e]), Finset.filter_subset _ Q, ?_⟩, hf'img⟩
      rw [← hImgCard f' ((Finset.filter_subset _ Q).trans hQsub), hf'img]; exact hfc
  have hBoff_sub : ∀ Q ∈ B_off, Q ⊆ V_src := by
    intro Q hQ v hv
    obtain ⟨u, huQ, huv⟩ := Finset.exists_mem_ne (by rw [hB.2.2.2.1.1 Q hQ]; omega : 1 < Q.card) v
    have heuv : ({v, u} : Finset ℕ) ∈ E_B :=
      hB.2.2.2.1.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQ, pair_mem_cliqueEdges_iff.mpr ⟨hv, huQ, Ne.symm huv⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_vertsOf_iff.mpr ⟨{v, u}, heuv, by simp⟩))
  have hBon_sub : ∀ Q ∈ B_on.erase S', Q ⊆ V_src := by
    intro Q hQ v hv
    have hQB := Finset.mem_of_mem_erase hQ
    obtain ⟨u, huQ, huv⟩ := Finset.exists_mem_ne (by rw [hB.2.2.2.2.1.1 Q hQB]; omega : 1 < Q.card) v
    have heuv : ({v, u} : Finset ℕ) ∈ E_B ∪ cliqueEdges S₁ :=
      hB.2.2.2.2.1.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQB, pair_mem_cliqueEdges_iff.mpr ⟨hv, huQ, Ne.symm huv⟩⟩
    rcases Finset.mem_union.mp heuv with hEB | hES
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_vertsOf_iff.mpr ⟨{v, u}, hEB, by simp⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_cliqueEdges_iff.mp hES).1 (by simp)))
  have hLeft := isKqDecomp_mapFamily_injOn hφ_inj hBon_sub hH0_left
  have hRight := isKqDecomp_mapFamily_injOn hφ_inj hBoff_sub hH0_right
  have hun1 : mapFamily φ (E_H0 ∪ (cliqueEdges S₁).erase e) = mapFamily φ E_H0 ∪ (cliqueEdges S₁).erase e := by
    have h1 : mapFamily φ (E_H0 ∪ (cliqueEdges S₁).erase e) =
        mapFamily φ E_H0 ∪ mapFamily φ ((cliqueEdges S₁).erase e) := by
      simp [mapFamily, Finset.image_union]
    rw [h1, hmap_ce_er S₁ (Finset.subset_union_left.trans' Finset.subset_union_right) (mem_cliqueEdges_iff.mp he).1,
      hφ_S₁]
  have hun2 : mapFamily φ (E_H0 ∪ (cliqueEdges S').erase e) = mapFamily φ E_H0 ∪ (cliqueEdges S_mid).erase e := by
    have h2 : mapFamily φ (E_H0 ∪ (cliqueEdges S').erase e) =
        mapFamily φ E_H0 ∪ mapFamily φ ((cliqueEdges S').erase e) := by
      simp [mapFamily, Finset.image_union]
    rw [h2, hmap_ce_er S' Finset.subset_union_right (mem_cliqueEdges_iff.mp heS').1, hφ_S']
  rw [hun1] at hLeft
  rw [hun2] at hRight
  refine ⟨mapFamily φ E_H0, mapFamily φ (B_on.erase S'), mapFamily φ B_off, ?_, ?_, ?_, hLeft, hRight, ?_⟩
  · intro f hf
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    have hf'sub : f' ⊆ V_src := fun v hv =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (mem_vertsOf_iff.mpr ⟨f', (Finset.mem_sdiff.mp hf').1, hv⟩))
    rw [Finset.card_image_of_injOn (hφ_inj.mono (by exact_mod_cast hf'sub))]
    exact hB.2.1 f' (Finset.mem_sdiff.mp hf').1
  · intro f hf hsub
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_sdiff.mp hf' with ⟨hf'B, _⟩
    apply hB.2.2.1 f' hf'B
    intro x hx
    have hxSrc : x ∈ V_src :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (mem_vertsOf_iff.mpr ⟨f', hf'B, hx⟩))
    have hφx : φ x ∈ S₁.image φ := hφ_S₁.symm ▸ hsub (Finset.mem_image_of_mem φ hx)
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hφx
    have hySrc : y ∈ V_src := Finset.mem_union_left _ (Finset.mem_union_right _ hy)
    exact (hφ_inj hySrc hxSrc hyx) ▸ hy
  · intro f hf hsub
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_sdiff.mp hf' with ⟨hf'B, hf'not⟩
    have hf'S' : f' ⊆ S' := by
      intro x hx
      have hxSrc : x ∈ V_src :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (mem_vertsOf_iff.mpr ⟨f', hf'B, hx⟩))
      have hφx : φ x ∈ S'.image φ := hφ_S'.symm ▸ hsub (Finset.mem_image_of_mem φ hx)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hφx
      have hySrc : y ∈ V_src := Finset.mem_union_right _ hy
      exact (hφ_inj hySrc hxSrc hyx) ▸ hy
    have hce : f' ∈ cliqueEdges S' := mem_cliqueEdges_iff.mpr ⟨hf'S', hB.2.1 f' hf'B⟩
    by_cases hfe : f' = e
    · subst hfe; exact hB.2.2.1 f' hf'B (mem_cliqueEdges_iff.mp he).1
    · exact hf'not (Finset.mem_erase.mpr ⟨hfe, hce⟩)
  · intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvE, hvAv⟩
    rw [vertsOf_mapFamily, Finset.mem_image] at hvE
    obtain ⟨x, hxE, rfl⟩ := hvE
    have hxSrc : x ∈ V_src :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (vertsOf_subset_of_subset Finset.sdiff_subset hxE))
    by_cases hxR : x ∈ R
    · rw [hφ_R x hxR]
      by_cases hxs : x ∈ S' \ e
      · simp only [g, hxs, ↓reduceDIte]
        exact Finset.mem_union_right _ (Finset.sdiff_subset (eMap ⟨x, hxs⟩).2)
      · simp only [g, hxs, ↓reduceDIte]
        rcases Finset.mem_union.mp hxR with h1 | h2
        · exact Finset.mem_union_left _ h1
        · have hxe : x ∈ e := by by_contra hnot; exact hxs (Finset.mem_sdiff.mpr ⟨h2, hnot⟩)
          exact Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp he).1 hxe)
    · exfalso
      exact hφ_fresh x (Finset.mem_sdiff.mpr ⟨hxSrc, hxR⟩) hvAv

/-- **Independent `K_q`-Hinge (DKP `2412.09710`, Lemma 2.4):**
Given two `q`-cliques `S₁, S₂ ⊆ avoid` meeting in a single edge `e`, there exists an independent
`K_q`-hinge `(E_H, B_left, B_right)` whose non-`(S₁ ∪ S₂)` vertices are disjoint from `avoid`
(and in particular no edge of `E_H` lies inside `avoid`). -/
theorem exists_indep_kq_hinge {q : ℕ} (hq : 3 ≤ q) (S₁ S₂ e avoid : Finset ℕ)
    (hS₁ : S₁.card = q) (hS₂ : S₂.card = q) (he₁ : e ∈ cliqueEdges S₁) (he₂ : e ∈ cliqueEdges S₂)
    (hS₁₂ : S₁ ∩ S₂ = e) (hS₁_av : S₁ ⊆ avoid) (hS₂_av : S₂ ⊆ avoid) :
    ∃ E_H B_left B_right : Finset (Finset ℕ),
      IsIndepKqHinge q S₁ S₂ e E_H B_left B_right ∧
      (∀ f ∈ E_H, ¬ (f ⊆ avoid)) ∧
      vertsOf E_H ∩ avoid ⊆ S₁ ∪ S₂ := by
  classical
  -- Allocate `q - 2` fresh vertices outside `avoid` to form `S_mid = e ∪ Fresh`:
  let M : ℕ := avoid.sup id + 1
  have hM : ∀ n ∈ avoid, n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let Fresh : Finset ℕ := (Finset.range (q - 2)).image (fun i => M + i)
  have hFresh_card : Fresh.card = q - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hFresh_disj_av : Disjoint Fresh avoid := by
    rw [Finset.disjoint_left]
    intro x hx hxa
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have := hM _ hxa; omega
  let S_mid := e ∪ Fresh
  have he_sub_av : e ⊆ avoid := (mem_cliqueEdges_iff.mp he₁).1.trans hS₁_av
  have hSmid_card : S_mid.card = q := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left he_sub_av hFresh_disj_av.symm),
      (mem_cliqueEdges_iff.mp he₁).2, hFresh_card]; omega
  have hSmid_inter_av : S_mid ∩ avoid = e := by
    ext x; simp only [S_mid, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hav⟩
      · exact h1
      · exact absurd hav (Finset.disjoint_left.mp hFresh_disj_av h2)
    · intro hxe; exact ⟨Or.inl hxe, he_sub_av hxe⟩
  have hS₁_inter_mid : S₁ ∩ S_mid = e := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx1, hxm⟩
      exact hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hxm, hS₁_av hx1⟩
    · intro hxe; exact ⟨(mem_cliqueEdges_iff.mp he₁).1 hxe, Finset.mem_union_left _ hxe⟩
  have hS₂_inter_mid : S₂ ∩ S_mid = e := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx2, hxm⟩
      exact hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hxm, hS₂_av hx2⟩
    · intro hxe; exact ⟨(mem_cliqueEdges_iff.mp he₂).1 hxe, Finset.mem_union_left _ hxe⟩
  -- Build half-hinge 1 between `S₁` and `S_mid`, avoiding `avoid₁ = avoid ∪ S_mid`:
  let avoid₁ := avoid ∪ S_mid
  obtain ⟨E₁, L₁, R₁, hSimp₁, hInd₁S, hInd₁M, hDecL₁, hDecR₁, hAv₁⟩ :=
    exists_half_hinge hq S₁ S_mid e avoid₁ hS₁ hSmid_card he₁
      (hS₁_av.trans Finset.subset_union_left) Finset.subset_union_right hS₁_inter_mid
  -- Build half-hinge 2 between `S₂` and `S_mid`, avoiding `avoid₂ = avoid₁ ∪ vertsOf E₁`:
  let avoid₂ := avoid₁ ∪ vertsOf E₁
  obtain ⟨E₂, L₂, R₂, hSimp₂, hInd₂S, hInd₂M, hDecL₂, hDecR₂, hAv₂⟩ :=
    exists_half_hinge hq S₂ S_mid e avoid₂ hS₂ hSmid_card he₂
      ((hS₂_av.trans Finset.subset_union_left).trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left) hS₂_inter_mid
  -- Glue `E_H = E₁ ∪ (cliqueEdges S_mid).erase e ∪ E₂`:
  let E_mid := (cliqueEdges S_mid).erase e
  let E_H := E₁ ∪ E_mid ∪ E₂
  -- Pairwise disjointness of `E₁`, `E_mid`, `E₂`, `(cliqueEdges S₁).erase e`, `(cliqueEdges S₂).erase e`!
  have hDisj_1_mid : Disjoint E₁ E_mid := by
    rw [Finset.disjoint_left]
    intro f hf1 hfm
    exact hInd₁M f hf1 (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfm)).1
  have hDisj_2_mid : Disjoint E₂ E_mid := by
    rw [Finset.disjoint_left]
    intro f hf2 hfm
    exact hInd₂M f hf2 (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfm)).1
  have hDisj_1_2 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have hf_sub2 : f ⊆ S₂ ∪ S_mid := fun v hv =>
      hAv₂ (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf2, hv⟩,
        Finset.mem_union_right _ (mem_vertsOf_iff.mpr ⟨f, hf1, hv⟩)⟩)
    -- Also every `v ∈ f ∩ (S₂ ∪ S_mid)` lies in `avoid₁`, so by `hAv₁`, `v ∈ S₁ ∪ S_mid`!
    have hf_sub1 : f ⊆ S₁ ∪ S_mid := fun v hv =>
      hAv₁ (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf1, hv⟩, by
        rcases Finset.mem_union.mp (hf_sub2 hv) with h | h
        · exact Finset.mem_union_left _ (hS₂_av h)
        · exact Finset.mem_union_right _ h⟩)
    have hf_mid : f ⊆ S_mid := by
      intro v hv
      rcases Finset.mem_union.mp (hf_sub1 hv) with hv1 | hvm
      · rcases Finset.mem_union.mp (hf_sub2 hv) with hv2 | hvm2
        · have hve : v ∈ e := hS₁₂ ▸ Finset.mem_inter.mpr ⟨hv1, hv2⟩
          exact Finset.mem_union_left _ hve
        · exact hvm2
      · exact hvm
    exact hInd₁M f hf1 hf_mid
  have hDisj_1_S₂ : Disjoint E₁ ((cliqueEdges S₂).erase e) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have hfsub : f ⊆ S₂ := (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf2)).1
    have hf1_sub : f ⊆ S₁ ∪ S_mid := fun v hv =>
      hAv₁ (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf1, hv⟩,
        Finset.mem_union_left _ (hS₂_av (hfsub hv))⟩)
    have hf_in_S₁ : f ⊆ S₁ := by
      intro v hv
      rcases Finset.mem_union.mp (hf1_sub hv) with hv1 | hvm
      · exact hv1
      · have hve : v ∈ e := hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hvm, hS₂_av (hfsub hv)⟩
        exact (mem_cliqueEdges_iff.mp he₁).1 hve
    exact hInd₁S f hf1 hf_in_S₁
  have hDisj_2_S₁ : Disjoint E₂ ((cliqueEdges S₁).erase e) := by
    rw [Finset.disjoint_left]
    intro f hf2 hf1
    have hfsub : f ⊆ S₁ := (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf1)).1
    have hf2_sub : f ⊆ S₂ ∪ S_mid := fun v hv =>
      hAv₂ (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf2, hv⟩,
        Finset.mem_union_left _ (Finset.mem_union_left _ (hS₁_av (hfsub hv)))⟩)
    have hf_in_S₂ : f ⊆ S₂ := by
      intro v hv
      rcases Finset.mem_union.mp (hf2_sub hv) with hv2 | hvm
      · exact hv2
      · have hve : v ∈ e := hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hvm, hS₁_av (hfsub hv)⟩
        exact (mem_cliqueEdges_iff.mp he₂).1 hve
    exact hInd₂S f hf2 hf_in_S₂
  have hDisj_mid_S₁ : Disjoint E_mid ((cliqueEdges S₁).erase e) := by
    rw [Finset.disjoint_left]
    intro f hfm hf1
    have hsub : f ⊆ S₁ ∩ S_mid := Finset.subset_inter
      (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf1)).1
      (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfm)).1
    rw [hS₁_inter_mid] at hsub
    have hfe : f = e := Finset.eq_of_subset_of_card_le hsub
      (by rw [(mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfm)).2, (mem_cliqueEdges_iff.mp he₁).2])
    exact (Finset.mem_erase.mp hfm).1 hfe
  have hDisj_mid_S₂ : Disjoint E_mid ((cliqueEdges S₂).erase e) := by
    rw [Finset.disjoint_left]
    intro f hfm hf2
    have hsub : f ⊆ S₂ ∩ S_mid := Finset.subset_inter
      (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf2)).1
      (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfm)).1
    rw [hS₂_inter_mid] at hsub
    have hfe : f = e := Finset.eq_of_subset_of_card_le hsub
      (by rw [(mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfm)).2, (mem_cliqueEdges_iff.mp he₂).2])
    exact (Finset.mem_erase.mp hfm).1 hfe
  -- Left decomposition: `(E₁ ∪ (cliqueEdges S₁ \ {e})) ∪ (E₂ ∪ E_mid)`!
  have hLeft : IsKqDecomp q (E_H ∪ (cliqueEdges S₁).erase e) (L₁ ∪ R₂) := by
    have hU : (E₁ ∪ (cliqueEdges S₁).erase e) ∪ (E₂ ∪ E_mid) = E_H ∪ (cliqueEdges S₁).erase e := by
      ext f; simp only [E_H, Finset.mem_union]; tauto
    rw [← hU]
    exact isKqDecomp_union hDecL₁ hDecR₂
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hDisj_1_2, hDisj_1_mid⟩,
         Finset.disjoint_union_right.mpr ⟨hDisj_2_S₁.symm, hDisj_mid_S₁.symm⟩⟩)
  -- Right decomposition: `(E₁ ∪ E_mid) ∪ (E₂ ∪ (cliqueEdges S₂ \ {e}))`!
  have hRight : IsKqDecomp q (E_H ∪ (cliqueEdges S₂).erase e) (R₁ ∪ L₂) := by
    have hU : (E₁ ∪ E_mid) ∪ (E₂ ∪ (cliqueEdges S₂).erase e) = E_H ∪ (cliqueEdges S₂).erase e := by
      ext f; simp only [E_H, Finset.mem_union]; tauto
    rw [← hU]
    exact isKqDecomp_union hDecR₁ hDecL₂
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hDisj_1_2, hDisj_1_S₂⟩,
         Finset.disjoint_union_right.mpr ⟨hDisj_2_mid.symm, hDisj_mid_S₂⟩⟩)
  have hAv_H : vertsOf E_H ∩ avoid ⊆ S₁ ∪ S₂ := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvH, hvA⟩
    simp only [E_H, vertsOf_union, Finset.mem_union] at hvH
    rcases hvH with (h1 | hm) | h2
    · have h1m := hAv₁ (Finset.mem_inter.mpr ⟨h1, Finset.mem_union_left _ hvA⟩)
      rcases Finset.mem_union.mp h1m with hv1 | hvm
      · exact Finset.mem_union_left _ hv1
      · have hve : v ∈ e := hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hvm, hvA⟩
        exact Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp he₁).1 hve)
    · have hvm : v ∈ S_mid := by
        obtain ⟨f, hf, hvf⟩ := mem_vertsOf_iff.mp hm
        exact (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hf)).1 hvf
      have hve : v ∈ e := hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hvm, hvA⟩
      exact Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp he₁).1 hve)
    · have h2m := hAv₂ (Finset.mem_inter.mpr ⟨h2, Finset.mem_union_left _ (Finset.mem_union_left _ hvA)⟩)
      rcases Finset.mem_union.mp h2m with hv2 | hvm
      · exact Finset.mem_union_right _ hv2
      · have hve : v ∈ e := hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hvm, hvA⟩
        exact Finset.mem_union_right _ ((mem_cliqueEdges_iff.mp he₂).1 hve)
  have hNoAv : ∀ f ∈ E_H, ¬ (f ⊆ avoid) := by
    intro f hf hsub
    simp only [E_H, Finset.mem_union] at hf
    rcases hf with (h1 | hm) | h2
    · have hf_S₁ : f ⊆ S₁ := by
        intro v hv
        have h1m := hAv₁ (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨f, h1, hv⟩, Finset.mem_union_left _ (hsub hv)⟩)
        rcases Finset.mem_union.mp h1m with hv1 | hvm
        · exact hv1
        · exact (mem_cliqueEdges_iff.mp he₁).1 (hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hvm, hsub hv⟩)
      exact hInd₁S f h1 hf_S₁
    · have hf_e : f ⊆ e := fun v hv =>
        hSmid_inter_av ▸ Finset.mem_inter.mpr
          ⟨(mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hm)).1 hv, hsub hv⟩
      have hfe : f = e := Finset.eq_of_subset_of_card_le hf_e
        (by rw [(mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hm)).2, (mem_cliqueEdges_iff.mp he₁).2])
      exact (Finset.mem_erase.mp hm).1 hfe
    · have hf_S₂ : f ⊆ S₂ := by
        intro v hv
        have h2m := hAv₂ (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨f, h2, hv⟩,
          Finset.mem_union_left _ (Finset.mem_union_left _ (hsub hv))⟩)
        rcases Finset.mem_union.mp h2m with hv2 | hvm
        · exact hv2
        · exact (mem_cliqueEdges_iff.mp he₂).1 (hSmid_inter_av ▸ Finset.mem_inter.mpr ⟨hvm, hsub hv⟩)
      exact hInd₂S f h2 hf_S₂
  have hSimpH : IsSimpleEdgeSet E_H := by
    intro f hf
    simp only [E_H, Finset.mem_union] at hf
    rcases hf with (h1 | hm) | h2
    · exact hSimp₁ f h1
    · exact (mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hm)).2
    · exact hSimp₂ f h2
  refine ⟨E_H, L₁ ∪ R₂, R₁ ∪ L₂,
    ⟨hSimpH, fun f hf hsub => hNoAv f hf (hsub.trans (Finset.union_subset hS₁_av hS₂_av)),
      hLeft, hRight⟩, hNoAv, hAv_H⟩

private lemma isKqDecomp_biUnion {α V : Type*} [DecidableEq α] [DecidableEq V] {q : ℕ}
    (S : Finset α) (EF BF : α → Finset (Finset V))
    (hD : ∀ a ∈ S, IsKqDecomp q (EF a) (BF a))
    (hDisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (EF a) (EF b)) :
    IsKqDecomp q (S.biUnion EF) (S.biUnion BF) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    refine isKqDecomp_union (hD a (Finset.mem_insert_self a S))
      (ih (fun b hb => hD b (Finset.mem_insert_of_mem hb))
          (fun b hb c hc hbc => hDisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)) ?_
    rw [Finset.disjoint_biUnion_right]
    intro b hb
    exact hDisj a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))

set_option maxHeartbeats 800000 in
/-- **Main Theorem of DKP (`arXiv:2412.09710`, Theorem 1.2 for Graphs `r = 2`):**
For every integer `q ≥ 3` and every `K_q`-divisible simple graph `(E_L, V_L)` on `ℕ`, there exists
a finite `K_q`-absorber `(E_A, B₁, B₂)` with independent root set `V_L`. -/
theorem exists_initial_kq_absorber {q : ℕ} (hq : 3 ≤ q)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hSimple : IsSimpleEdgeSet E_L) (hSub : vertsOf E_L ⊆ V_L)
    (hEdgeDiv : q.choose 2 ∣ E_L.card)
    (hDegDiv : ∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) :
    ∃ E_A B₁ B₂ : Finset (Finset ℕ), IsKqAbsorber q E_L E_A V_L B₁ B₂ := by
  classical
  -- Step 1: Pad `V_L` with isolated vertices to `V_pad` of card `≥ q + 2`:
  let M : ℕ := V_L.sup id + 1
  have hM : ∀ n ∈ V_L, n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let Pad : Finset ℕ := (Finset.range (q + 2)).image (fun i => M + i)
  have hPad_disj : Disjoint Pad V_L := by
    rw [Finset.disjoint_left]; intro x hx hxL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have := hM _ hxL; omega
  let V_pad := V_L ∪ Pad
  have hVpad_card : q + 2 ≤ V_pad.card := by
    rw [Finset.card_union_of_disjoint hPad_disj.symm,
      Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    omega
  have hDegPad : ∀ v ∈ V_pad, (q - 1) ∣ degOf E_L v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvL | hvP
    · exact hDegDiv v hvL
    · have h0 : degOf E_L v = 0 := by
        unfold degOf; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hve
        exact Finset.disjoint_left.mp hPad_disj hvP (hSub (mem_vertsOf_iff.mpr ⟨e, he, hve⟩))
      rw [h0]; exact dvd_zero _
  -- Step 2: Obtain integral `K_q`-decomposition `w` of `E_L` on `V_pad`!
  obtain ⟨w, hw⟩ := IntegralDecomp.exists_integral_kq_decomp hq hVpad_card hSimple
    (hSub.trans Finset.subset_union_left) hEdgeDiv hDegPad
  -- Step 3: Build positive and negative indexed clique multisets `Φ⁺, Φ⁻ : Finset (Finset ℕ × ℕ)`!
  let Φ_pos : Finset (Finset ℕ × ℕ) :=
    (V_pad.powersetCard q).biUnion fun Q =>
      (Finset.range (w Q).toNat).image (fun i => (Q, i))
  let Φ_neg : Finset (Finset ℕ × ℕ) :=
    (V_pad.powersetCard q).biUnion fun Q =>
      (Finset.range (-w Q).toNat).image (fun i => (Q, i))
  -- Verify for every pair `f ∈ V_pad.powersetCard 2`,
  -- `|{p ∈ Φ_pos | f ∈ cliqueEdges p.1}| = |{n ∈ Φ_neg | f ∈ cliqueEdges n.1}| + (if f ∈ E_L then 1 else 0)`!
  have hcount_bal : ∀ f ∈ V_pad.powersetCard 2,
      (Φ_pos.filter (fun p => f ∈ cliqueEdges p.1)).card =
      (Φ_neg.filter (fun p => f ∈ cliqueEdges p.1)).card + (if f ∈ E_L then 1 else 0) := by
    intro f hf
    have hcnt : ∀ (g : Finset ℕ → ℕ),
        (((V_pad.powersetCard q).biUnion fun Q => (Finset.range (g Q)).image (fun i => (Q, i))).filter
          (fun p => f ∈ cliqueEdges p.1)).card =
        ∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then g Q else 0 := by
      intro g
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun Q _ => ?_
        by_cases hfQ : f ∈ cliqueEdges Q
        · simp only [hfQ, ↓reduceIte]
          rw [Finset.filter_true_of_mem (fun p hp => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hfQ),
              Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Finset.card_range]
        · simp only [hfQ, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hfQ
      · intro Q₁ _ Q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp1).1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp2).1
        exact hne (congrArg Prod.fst heq).symm
    have hpos_c := hcnt (fun Q => (w Q).toNat)
    have hneg_c := hcnt (fun Q => (-w Q).toNat)
    have hdiff_z :
        ((Φ_pos.filter (fun p => f ∈ cliqueEdges p.1)).card : ℤ) -
        ((Φ_neg.filter (fun p => f ∈ cliqueEdges p.1)).card : ℤ) =
        if f ∈ E_L then 1 else 0 := by
      rw [hpos_c, hneg_c]
      push_cast
      rw [← Finset.sum_sub_distrib, ← hw f hf]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hfQ : f ∈ cliqueEdges Q
      · simp only [hfQ, ↓reduceIte]
        omega
      · simp [hfQ]
    by_cases hfE : f ∈ E_L <;> simp [hfE] at hdiff_z ⊢ <;> omega
  -- Step 4: For each `f ∈ V_pad.powersetCard 2`, pick an injection `matchF f` from `Φ_neg_f` to `Φ_pos_f`!
  -- Specifically, using `equivFin` on both sides:
  -- `matchList : Finset (Finset ℕ × (Finset ℕ × ℕ) × (Finset ℕ × ℕ))` of triples `(f, negIdx, posIdx)`!
  let negOf (f : Finset ℕ) := Φ_neg.filter (fun p => f ∈ cliqueEdges p.1)
  let posOf (f : Finset ℕ) := Φ_pos.filter (fun p => f ∈ cliqueEdges p.1)
  let matchMap (f : Finset ℕ) (hf : f ∈ V_pad.powersetCard 2) :
      {n // n ∈ negOf f} → {p // p ∈ posOf f} := fun n =>
    (posOf f).equivFin.symm ⟨((negOf f).equivFin n).1, by
      have h1 := ((negOf f).equivFin n).2
      have h2 := hcount_bal f hf
      change (posOf f).card = (negOf f).card + (if f ∈ E_L then 1 else 0) at h2
      omega⟩
  have hmatch_inj : ∀ f (hf : f ∈ V_pad.powersetCard 2), Function.Injective (matchMap f hf) := by
    intro f hf n₁ n₂ h
    have h1 := congrArg (fun x => ((posOf f).equivFin x).1) h
    simp only [matchMap, Equiv.apply_symm_apply] at h1
    exact (negOf f).equivFin.injective (Fin.ext h1)
  -- The unmatched positive element for `f ∈ E_L`:
  let unmatchedPos (f : Finset ℕ) (hf : f ∈ V_pad.powersetCard 2) (hfE : f ∈ E_L) :
      {p // p ∈ posOf f} :=
    (posOf f).equivFin.symm ⟨(negOf f).card, by
      have h2 := hcount_bal f hf
      change (posOf f).card = (negOf f).card + (if f ∈ E_L then 1 else 0) at h2
      simp [hfE] at h2; omega⟩
  have hunmatched_spec : ∀ f (hf : f ∈ V_pad.powersetCard 2) (p : {p // p ∈ posOf f}),
      (∃ n : {n // n ∈ negOf f}, matchMap f hf n = p) ↔
      ¬ (∃ hfE : f ∈ E_L, p = unmatchedPos f hf hfE) := by
    intro f hf p
    have h2 := hcount_bal f hf
    change (posOf f).card = (negOf f).card + (if f ∈ E_L then 1 else 0) at h2
    let idx := ((posOf f).equivFin p).1
    have hidx_lt : idx < (posOf f).card := ((posOf f).equivFin p).2
    constructor
    · rintro ⟨n, rfl⟩ ⟨hfE, heq⟩
      have h1 := congrArg (fun x => ((posOf f).equivFin x).1) heq
      simp only [matchMap, unmatchedPos, Equiv.apply_symm_apply] at h1
      have hlt := ((negOf f).equivFin n).2
      omega
    · intro hnot
      have hlt : idx < (negOf f).card := by
        by_cases hfE : f ∈ E_L
        · simp only [hfE, ↓reduceIte] at h2
          by_contra hge
          have heq_idx : idx = (negOf f).card := by omega
          apply hnot ⟨hfE, ?_⟩
          apply (posOf f).equivFin.injective
          apply Fin.ext
          simpa [unmatchedPos, idx] using heq_idx
        · simp only [hfE, ↓reduceIte, add_zero] at h2
          omega
      refine ⟨(negOf f).equivFin.symm ⟨idx, hlt⟩, ?_⟩
      apply (posOf f).equivFin.injective
      apply Fin.ext
      simp [matchMap, idx]
  -- Step 5: Allocate pairwise vertex-disjoint (outside `V_pad`) orthogonal boosters for all
  -- `s ∈ Φ_all := Φ_pos.image Sum.inl ∪ Φ_neg.image Sum.inr`!
  let Φ_all : Finset ((Finset ℕ × ℕ) ⊕ (Finset ℕ × ℕ)) :=
    Φ_pos.image Sum.inl ∪ Φ_neg.image Sum.inr
  let cliqueOfIdx : (Finset ℕ × ℕ) ⊕ (Finset ℕ × ℕ) → Finset ℕ :=
    Sum.elim Prod.fst Prod.fst
  have hcl_mem : ∀ s ∈ Φ_all, (cliqueOfIdx s).card = q ∧ cliqueOfIdx s ⊆ V_pad := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨Q, hQ, hpQ⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpQ
      exact ⟨(Finset.mem_powersetCard.mp hQ).2, (Finset.mem_powersetCard.mp hQ).1⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨Q, hQ, hpQ⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpQ
      exact ⟨(Finset.mem_powersetCard.mp hQ).2, (Finset.mem_powersetCard.mp hQ).1⟩
  -- Build a list of orthogonal boosters inductively over any `Finset` `S_idx ⊆ Φ_all`!
  have hex_boosters : ∀ S_idx : Finset ((Finset ℕ × ℕ) ⊕ (Finset ℕ × ℕ)), S_idx ⊆ Φ_all →
      ∃ (EB Boff Bon : ((Finset ℕ × ℕ) ⊕ (Finset ℕ × ℕ)) → Finset (Finset ℕ)),
        (∀ s ∈ S_idx, IsOrthKqBooster q (cliqueOfIdx s) (EB s) (Boff s) (Bon s)) ∧
        (∀ s ∈ S_idx, vertsOf (EB s) ∩ V_pad ⊆ cliqueOfIdx s) ∧
        (∀ s₁ ∈ S_idx, ∀ s₂ ∈ S_idx, s₁ ≠ s₂ →
          vertsOf (EB s₁) ∩ vertsOf (EB s₂) ⊆ V_pad) := by
    intro S_idx
    induction S_idx using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert s S_idx hs ih =>
      intro hsub
      obtain ⟨EB, Boff, Bon, hOrt, hVp, hDisj⟩ := ih ((Finset.subset_insert s S_idx).trans hsub)
      let avoid := V_pad ∪ S_idx.biUnion (fun t => vertsOf (EB t))
      have hs_cl := hcl_mem s (hsub (Finset.mem_insert_self s S_idx))
      obtain ⟨EBs, Boffs, Bons, hOrts, hAvs⟩ :=
        exists_orth_kq_booster hq (cliqueOfIdx s) avoid hs_cl.1
          (hs_cl.2.trans Finset.subset_union_left)
      let EB' := fun t => if t = s then EBs else EB t
      let Boff' := fun t => if t = s then Boffs else Boff t
      let Bon' := fun t => if t = s then Bons else Bon t
      refine ⟨EB', Boff', Bon', ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · simp [EB', Boff', Bon', hOrts]
        · have hne : t ≠ s := fun h => hs (h ▸ htS)
          simp [EB', Boff', Bon', hne, hOrt t htS]
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · simp only [EB', ↓reduceIte]
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
          exact hAvs (Finset.mem_inter.mpr ⟨hv1, Finset.mem_union_left _ hv2⟩)
        · have hne : t ≠ s := fun h => hs (h ▸ htS)
          simp only [EB', hne, ↓reduceIte]
          exact hVp t htS
      · intro t₁ ht₁ t₂ ht₂ hne
        rcases Finset.mem_insert.mp ht₁ with rfl | ht₁S <;>
        rcases Finset.mem_insert.mp ht₂ with rfl | ht₂S
        · exact absurd rfl hne
        · have hne2 : t₂ ≠ t₁ := Ne.symm hne
          simp only [EB', ↓reduceIte, hne2]
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
          exact hs_cl.2 (hAvs (Finset.mem_inter.mpr
            ⟨hv1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t₂, ht₂S, hv2⟩)⟩))
        · have hne1 : t₁ ≠ t₂ := hne
          simp only [EB', ↓reduceIte, hne1]
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
          exact hs_cl.2 (hAvs (Finset.mem_inter.mpr
            ⟨hv2, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t₁, ht₁S, hv1⟩)⟩))
        · have hne1 : t₁ ≠ s := fun h => hs (h ▸ ht₁S)
          have hne2 : t₂ ≠ s := fun h => hs (h ▸ ht₂S)
          simp only [EB', hne1, hne2, ↓reduceIte]
          exact hDisj t₁ ht₁S t₂ ht₂S hne
  obtain ⟨EB, Boff, Bon, hOrt, hVp, hDisjB⟩ := hex_boosters Φ_all subset_rfl
  -- Note: for any `s ∈ Φ_all` and `f ∈ cliqueEdges (cliqueOfIdx s)`, let `onClique s f` be the
  -- unique clique in `Bon s` containing `f`!
  let onClique (s : (Finset ℕ × ℕ) ⊕ (Finset ℕ × ℕ)) (f : Finset ℕ) : Finset ℕ :=
    if h : s ∈ Φ_all ∧ f ∈ cliqueEdges (cliqueOfIdx s) then
      (unique_clique_of_mem_edges (hOrt s h.1).1.2.2.2.2.1 (Finset.mem_union_right _ h.2)).choose
    else ∅
  have honClique_spec : ∀ s (hs : s ∈ Φ_all) f (hf : f ∈ cliqueEdges (cliqueOfIdx s)),
      onClique s f ∈ Bon s ∧ f ∈ cliqueEdges (onClique s f) ∧
      (onClique s f).card = q ∧
      onClique s f ∩ V_pad = f ∧
      onClique s f ⊆ vertsOf (EB s) ∪ f := by
    intro s hs f hf
    have hspec := (unique_clique_of_mem_edges (hOrt s hs).1.2.2.2.2.1 (Finset.mem_union_right _ hf)).choose_spec.1
    have hceq : onClique s f =
        (unique_clique_of_mem_edges (hOrt s hs).1.2.2.2.2.1 (Finset.mem_union_right _ hf)).choose := by
      simp [onClique, hs, hf]
    rw [hceq]
    set Q := (unique_clique_of_mem_edges (hOrt s hs).1.2.2.2.2.1 (Finset.mem_union_right _ hf)).choose
    have hQcard : Q.card = q := (hOrt s hs).1.2.2.2.2.1.1 Q hspec.1
    have hQ_sub : Q ⊆ vertsOf (EB s) ∪ f := by
      intro v hv
      by_cases hvf : v ∈ f
      · exact Finset.mem_union_right _ hvf
      · -- Pick `u ∈ f` (exists since `f.card = 2`): `{v, u} ∈ cliqueEdges Q` and `{v, u} ≠ f`!
        -- By orthogonality, `{v, u} ∉ cliqueEdges (cliqueOfIdx s)`, so `{v, u} ∈ EB s`!
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [(mem_cliqueEdges_iff.mp hf).2]; omega : 0 < f.card)
        have hvu : v ≠ u := fun h => hvf (h ▸ hu)
        have hevu : ({v, u} : Finset ℕ) ∈ cliqueEdges Q :=
          pair_mem_cliqueEdges_iff.mpr ⟨hv, (mem_cliqueEdges_iff.mp hspec.2).1 hu, hvu⟩
        have hne_f : ({v, u} : Finset ℕ) ≠ f := fun h => hvf (h ▸ by simp)
        have hmem_u : ({v, u} : Finset ℕ) ∈ EB s ∪ cliqueEdges (cliqueOfIdx s) :=
          (hOrt s hs).1.2.2.2.2.1.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hspec.1, hevu⟩
        rcases Finset.mem_union.mp hmem_u with hEB | hS
        · exact Finset.mem_union_left _ (mem_vertsOf_iff.mpr ⟨{v, u}, hEB, by simp⟩)
        · exfalso
          have hsub2 : ({f, ({v, u} : Finset ℕ)} : Finset (Finset ℕ)) ⊆
              cliqueEdges Q ∩ cliqueEdges (cliqueOfIdx s) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hspec.2, hf⟩
            · exact Finset.mem_inter.mpr ⟨hevu, hS⟩
          have h2 := Finset.card_le_card hsub2
          rw [Finset.card_pair hne_f.symm] at h2
          have := (hOrt s hs).2 Q hspec.1; omega
    have hQ_inter_Vp : Q ∩ V_pad = f := by
      have hfsub : f ⊆ Q ∩ V_pad := Finset.subset_inter
        (mem_cliqueEdges_iff.mp hspec.2).1 ((mem_cliqueEdges_iff.mp hf).1.trans (hcl_mem s hs).2)
      refine Finset.Subset.antisymm (fun v hv => ?_) hfsub
      rcases Finset.mem_inter.mp hv with ⟨hvQ, hvVp⟩
      by_contra hvf
      have hvEB : v ∈ vertsOf (EB s) := (Finset.mem_union.mp (hQ_sub hvQ)).resolve_right hvf
      have hvCl : v ∈ cliqueOfIdx s := hVp s hs (Finset.mem_inter.mpr ⟨hvEB, hvVp⟩)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [(mem_cliqueEdges_iff.mp hf).2]; omega : 0 < f.card)
      have hvu : v ≠ u := fun h => hvf (h ▸ hu)
      have hevuQ : ({v, u} : Finset ℕ) ∈ cliqueEdges Q :=
        pair_mem_cliqueEdges_iff.mpr ⟨hvQ, (mem_cliqueEdges_iff.mp hspec.2).1 hu, hvu⟩
      have hevuS : ({v, u} : Finset ℕ) ∈ cliqueEdges (cliqueOfIdx s) :=
        pair_mem_cliqueEdges_iff.mpr ⟨hvCl, (mem_cliqueEdges_iff.mp hf).1 hu, hvu⟩
      have hne_f : ({v, u} : Finset ℕ) ≠ f := fun h => hvf (h ▸ by simp)
      have hsub2 : ({f, ({v, u} : Finset ℕ)} : Finset (Finset ℕ)) ⊆
          cliqueEdges Q ∩ cliqueEdges (cliqueOfIdx s) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hspec.2, hf⟩
        · exact Finset.mem_inter.mpr ⟨hevuQ, hevuS⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne_f.symm] at h2
      have := (hOrt s hs).2 Q hspec.1; omega
    exact ⟨hspec.1, hspec.2, hQcard, hQ_inter_Vp, hQ_sub⟩
  -- For distinct boosters `s₁ ≠ s₂`, `onClique s₁ f ∩ onClique s₂ f = f`!
  have honClique_inter : ∀ s₁ (hs₁ : s₁ ∈ Φ_all) s₂ (hs₂ : s₂ ∈ Φ_all) (hne : s₁ ≠ s₂)
      f (hf₁ : f ∈ cliqueEdges (cliqueOfIdx s₁)) (hf₂ : f ∈ cliqueEdges (cliqueOfIdx s₂)),
      onClique s₁ f ∩ onClique s₂ f = f := by
    intro s₁ hs₁ s₂ hs₂ hne f hf₁ hf₂
    obtain ⟨_, h1f, _, h1V, h1sub⟩ := honClique_spec s₁ hs₁ f hf₁
    obtain ⟨_, h2f, _, h2V, h2sub⟩ := honClique_spec s₂ hs₂ f hf₂
    refine Finset.Subset.antisymm (fun v hv => ?_)
      (Finset.subset_inter (mem_cliqueEdges_iff.mp h1f).1 (mem_cliqueEdges_iff.mp h2f).1)
    rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
    by_contra hvf
    have hvEB1 : v ∈ vertsOf (EB s₁) := (Finset.mem_union.mp (h1sub hv1)).resolve_right hvf
    have hvEB2 : v ∈ vertsOf (EB s₂) := (Finset.mem_union.mp (h2sub hv2)).resolve_right hvf
    have hvVp : v ∈ V_pad := hDisjB s₁ hs₁ s₂ hs₂ hne (Finset.mem_inter.mpr ⟨hvEB1, hvEB2⟩)
    exact hvf (h1V ▸ Finset.mem_inter.mpr ⟨hv1, hvVp⟩)
  -- Step 6: Build the set of matched pairs `MatchSet` and allocate pairwise disjoint independent hinges!
  -- Each element of `MatchSet` is `(f, negIdx)` with `f ∈ V_pad.powersetCard 2` and `negIdx ∈ negOf f`!
  let MatchSet : Finset (Finset ℕ × (Finset ℕ × ℕ)) :=
    (V_pad.powersetCard 2).biUnion fun f => (negOf f).image (fun n => (f, n))
  let posPartner (m : Finset ℕ × (Finset ℕ × ℕ)) : Finset ℕ × ℕ :=
    if hm : m.1 ∈ V_pad.powersetCard 2 ∧ m.2 ∈ negOf m.1 then
      (matchMap m.1 hm.1 ⟨m.2, hm.2⟩).1
    else (∅, 0)
  have hposPartner_eq : ∀ f (hf : f ∈ V_pad.powersetCard 2) n (hn : n ∈ negOf f),
      posPartner (f, n) = (matchMap f hf ⟨n, hn⟩).1 := fun f hf n hn => by
    simp only [posPartner, hf, hn, and_self, ↓reduceDIte]
  let V_boosters : Finset ℕ := V_pad ∪ Φ_all.biUnion (fun s => vertsOf (EB s))
  -- Allocate hinges inductively over any `M_sub ⊆ MatchSet` avoiding `V_boosters` and prior hinges!
  have hex_hinges : ∀ M_sub : Finset (Finset ℕ × (Finset ℕ × ℕ)), M_sub ⊆ MatchSet →
      ∃ (EH HL HR : (Finset ℕ × (Finset ℕ × ℕ)) → Finset (Finset ℕ)),
        (∀ m ∈ M_sub,
          IsIndepKqHinge q (onClique (Sum.inr m.2) m.1) (onClique (Sum.inl (posPartner m)) m.1)
            m.1 (EH m) (HL m) (HR m)) ∧
        (∀ m ∈ M_sub, ∀ e ∈ EH m, ¬ (e ⊆ V_boosters)) ∧
        (∀ m ∈ M_sub, vertsOf (EH m) ∩ V_boosters ⊆
          onClique (Sum.inr m.2) m.1 ∪ onClique (Sum.inl (posPartner m)) m.1) ∧
        (∀ m₁ ∈ M_sub, ∀ m₂ ∈ M_sub, m₁ ≠ m₂ → Disjoint (EH m₁) (EH m₂)) := by
    intro M_sub
    induction M_sub using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert m M_sub hm ih =>
      intro hsub
      obtain ⟨EH, HL, HR, hInd, hNoV, hAvV, hDisjH⟩ :=
        ih ((Finset.subset_insert m M_sub).trans hsub)
      have hmM : m ∈ MatchSet := hsub (Finset.mem_insert_self m M_sub)
      obtain ⟨f, hfVp, hm_img⟩ := Finset.mem_biUnion.mp hmM
      obtain ⟨n, hnNeg, rfl⟩ := Finset.mem_image.mp hm_img
      have hnΦ : n ∈ Φ_neg := (Finset.mem_filter.mp hnNeg).1
      have hfn : f ∈ cliqueEdges n.1 := (Finset.mem_filter.mp hnNeg).2
      have hsn : Sum.inr n ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hnΦ)
      let p := posPartner (f, n)
      have hp_eq : p = (matchMap f hfVp ⟨n, hnNeg⟩).1 := hposPartner_eq f hfVp n hnNeg
      have hpPos : p ∈ posOf f := hp_eq ▸ (matchMap f hfVp ⟨n, hnNeg⟩).2
      have hpΦ : p ∈ Φ_pos := (Finset.mem_filter.mp hpPos).1
      have hfp : f ∈ cliqueEdges p.1 := (Finset.mem_filter.mp hpPos).2
      have hsp : Sum.inl p ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpΦ)
      obtain ⟨_, h1f, h1c, _, h1sub⟩ := honClique_spec (Sum.inr n) hsn f hfn
      obtain ⟨_, h2f, h2c, _, h2sub⟩ := honClique_spec (Sum.inl p) hsp f hfp
      have hinter := honClique_inter (Sum.inr n) hsn (Sum.inl p) hsp (by simp) f hfn hfp
      have hS₁_sub : onClique (Sum.inr n) f ⊆ V_boosters := fun v hv => by
        rcases Finset.mem_union.mp (h1sub hv) with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Sum.inr n, hsn, h1⟩)
        · exact Finset.mem_union_left _ ((Finset.mem_powersetCard.mp hfVp).1 h2)
      have hS₂_sub : onClique (Sum.inl p) f ⊆ V_boosters := fun v hv => by
        rcases Finset.mem_union.mp (h2sub hv) with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Sum.inl p, hsp, h1⟩)
        · exact Finset.mem_union_left _ ((Finset.mem_powersetCard.mp hfVp).1 h2)
      let avoid := V_boosters ∪ M_sub.biUnion (fun m' => vertsOf (EH m'))
      obtain ⟨EHm, HLm, HRm, hIndm, hNoAvm, hAvm⟩ :=
        exists_indep_kq_hinge hq (onClique (Sum.inr n) f) (onClique (Sum.inl p) f) f avoid
          h1c h2c h1f h2f hinter
          (hS₁_sub.trans Finset.subset_union_left) (hS₂_sub.trans Finset.subset_union_left)
      let EH' := fun x => if x = (f, n) then EHm else EH x
      let HL' := fun x => if x = (f, n) then HLm else HL x
      let HR' := fun x => if x = (f, n) then HRm else HR x
      refine ⟨EH', HL', HR', ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxM
        · simpa [EH', HL', HR', p] using hIndm
        · have hne : x ≠ (f, n) := fun h => hm (h ▸ hxM)
          simp [EH', HL', HR', hne, hInd x hxM]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxM
        · simp only [EH', ↓reduceIte]
          exact fun e he hsub => hNoAvm e he (hsub.trans Finset.subset_union_left)
        · have hne : x ≠ (f, n) := fun h => hm (h ▸ hxM)
          simp only [EH', hne, ↓reduceIte]; exact hNoV x hxM
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxM
        · simp only [EH', ↓reduceIte]
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
          exact hAvm (Finset.mem_inter.mpr ⟨hv1, Finset.mem_union_left _ hv2⟩)
        · have hne : x ≠ (f, n) := fun h => hm (h ▸ hxM)
          simp only [EH', hne, ↓reduceIte]; exact hAvV x hxM
      · intro x₁ hx₁ x₂ hx₂ hne
        rcases Finset.mem_insert.mp hx₁ with rfl | hx₁M <;>
        rcases Finset.mem_insert.mp hx₂ with rfl | hx₂M
        · exact absurd rfl hne
        · have hne2 : x₂ ≠ (f, n) := Ne.symm hne
          simp only [EH', ↓reduceIte, hne2, Finset.disjoint_left]
          intro e he1 he2
          exact hNoAvm e he1 (fun v hv =>
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x₂, hx₂M, mem_vertsOf_iff.mpr ⟨e, he2, hv⟩⟩))
        · have hne1 : x₁ ≠ (f, n) := hne
          simp only [EH', ↓reduceIte, hne1, Finset.disjoint_left]
          intro e he1 he2
          exact hNoAvm e he2 (fun v hv =>
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x₁, hx₁M, mem_vertsOf_iff.mpr ⟨e, he1, hv⟩⟩))
        · have hne1 : x₁ ≠ (f, n) := fun h => hm (h ▸ hx₁M)
          have hne2 : x₂ ≠ (f, n) := fun h => hm (h ▸ hx₂M)
          simp only [EH', hne1, hne2, ↓reduceIte]
          exact hDisjH x₁ hx₁M x₂ hx₂M hne
  obtain ⟨EH, HL, HR, hHinge, hNoVb, _, hDisjH⟩ := hex_hinges MatchSet subset_rfl
  -- Step 7: Assemble `E_A`, `B₁`, `B₂` (DKP `2412.09710`, lines 296 & 309-310)!
  let E_boost : Finset (Finset ℕ) := Φ_all.biUnion EB
  let E_hinge : Finset (Finset ℕ) := MatchSet.biUnion EH
  let E_A : Finset (Finset ℕ) := E_boost ∪ E_hinge
  -- Pairwise edge-disjointness of all boosters `EB s`!
  have hDisj_EB : ∀ s₁ ∈ Φ_all, ∀ s₂ ∈ Φ_all, s₁ ≠ s₂ → Disjoint (EB s₁) (EB s₂) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he_Vp : e ⊆ V_pad := fun v hv =>
      hDisjB s₁ hs₁ s₂ hs₂ hne (Finset.mem_inter.mpr
        ⟨mem_vertsOf_iff.mpr ⟨e, he₁, hv⟩, mem_vertsOf_iff.mpr ⟨e, he₂, hv⟩⟩)
    have he_cl : e ⊆ cliqueOfIdx s₁ := fun v hv =>
      hVp s₁ hs₁ (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he₁, hv⟩, he_Vp hv⟩)
    exact (hOrt s₁ hs₁).1.2.2.1 e he₁ he_cl
  -- Every hinge edge set `EH m` is disjoint from `E_boost` and from `cliqueEdges V_pad` (hence `E_L`)!
  have hDisj_boost_hinge : Disjoint E_boost E_hinge := by
    rw [Finset.disjoint_left]
    intro e heB heH
    obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp heB
    obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp heH
    exact hNoVb m hm e hem (fun v hv =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, mem_vertsOf_iff.mpr ⟨e, hes, hv⟩⟩))
  -- No edge of `E_A` lies inside `V_pad` (hence `V_L` is independent in `E_A`, and `Disjoint E_L E_A`)!
  have hNoVpad_EA : ∀ e ∈ E_A, ¬ (e ⊆ V_pad) := by
    intro e he hsub
    rcases Finset.mem_union.mp he with heB | heH
    · obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp heB
      exact (hOrt s hs).1.2.2.1 e hes (fun v hv =>
        hVp s hs (Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨e, hes, hv⟩, hsub hv⟩))
    · obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp heH
      exact hNoVb m hm e hem (hsub.trans Finset.subset_union_left)
  -- For any booster `s ∈ Φ_all` and subset `U ⊆ cliqueEdges (cliqueOfIdx s)` of deleted on-cliques,
  -- removing `{onClique s f | f ∈ U}` from `Bon s` decomposes
  -- `(EB s \ ⋃_{f ∈ U} (cliqueEdges (onClique s f)).erase f) ∪ (cliqueEdges (cliqueOfIdx s) \ U)`!
  have hrem_on : ∀ s (hs : s ∈ Φ_all) (U : Finset (Finset ℕ)), U ⊆ cliqueEdges (cliqueOfIdx s) →
      let delQ := U.image (onClique s)
      IsKqDecomp q
        ((EB s \ U.biUnion (fun f => (cliqueEdges (onClique s f)).erase f)) ∪
          (cliqueEdges (cliqueOfIdx s) \ U))
        (Bon s \ delQ) := by
    intro s hs U hU
    -- First show `delQ ⊆ Bon s` and `onClique s` is injective on `cliqueEdges (cliqueOfIdx s)`!
    have hon_inj : Set.InjOn (onClique s) (cliqueEdges (cliqueOfIdx s)) := by
      intro f₁ hf₁ f₂ hf₂ heq
      rw [Finset.mem_coe] at hf₁ hf₂
      obtain ⟨h1B, h1f, _, _, _⟩ := honClique_spec s hs f₁ hf₁
      obtain ⟨_, h2f, _, _, _⟩ := honClique_spec s hs f₂ hf₂
      by_contra hne
      have hsub2 : ({f₁, f₂} : Finset (Finset ℕ)) ⊆
          cliqueEdges (onClique s f₁) ∩ cliqueEdges (cliqueOfIdx s) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h1f, hf₁⟩
        · exact Finset.mem_inter.mpr ⟨heq ▸ h2f, hf₂⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne] at h2
      have := (hOrt s hs).2 (onClique s f₁) h1B; omega
    have hEq_edges :
        (EB s ∪ cliqueEdges (cliqueOfIdx s)) \ (U.image (onClique s)).biUnion cliqueEdges =
        (EB s \ U.biUnion (fun f => (cliqueEdges (onClique s f)).erase f)) ∪
          (cliqueEdges (cliqueOfIdx s) \ U) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_erase, not_exists, not_and]
      constructor
      · rintro ⟨heEB | heCl, hnot⟩
        · refine Or.inl ⟨heEB, fun f hfU hne heQ => hnot (onClique s f) ⟨f, hfU, rfl⟩ heQ⟩
        · refine Or.inr ⟨heCl, fun hfU => ?_⟩
          exact hnot (onClique s e) ⟨e, hfU, rfl⟩ (honClique_spec s hs e heCl).2.1
      · rintro (⟨heEB, hnot⟩ | ⟨heCl, hnot⟩)
        · refine ⟨Or.inl heEB, fun Q ⟨f, hfU, hQf⟩ heQ => ?_⟩
          subst hQf
          by_cases hef : e = f
          · subst hef
            exact (hOrt s hs).1.2.2.1 e heEB (mem_cliqueEdges_iff.mp (hU hfU)).1
          · exact hnot f hfU hef heQ
        · refine ⟨Or.inr heCl, fun Q ⟨f, hfU, hQf⟩ heQ => ?_⟩
          subst hQf
          have hfe : f = e := by
            by_contra hne
            have h1 := (honClique_spec s hs f (hU hfU))
            have hsub2 : ({f, e} : Finset (Finset ℕ)) ⊆
                cliqueEdges (onClique s f) ∩ cliqueEdges (cliqueOfIdx s) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨h1.2.1, hU hfU⟩
              · exact Finset.mem_inter.mpr ⟨heQ, heCl⟩
            have h2 := Finset.card_le_card hsub2
            rw [Finset.card_pair hne] at h2
            have := (hOrt s hs).2 (onClique s f) h1.1; omega
          exact hnot (hfe ▸ hfU)
    rw [← hEq_edges]
    -- Deleting any subfamily `D ⊆ Bon s` from a `K_q`-decomposition leaves `E \ D.biUnion cliqueEdges`!
    have hdel_sub : ∀ (E B D : Finset (Finset ℕ)), IsKqDecomp q E B → D ⊆ B →
        IsKqDecomp q (E \ D.biUnion cliqueEdges) (B \ D) := by
      intro E B D hB hDB
      refine ⟨fun Q hQ => hB.1 Q (Finset.mem_sdiff.mp hQ).1, ?_, fun Q₁ h1 Q₂ h2 hne =>
        hB.2.2 Q₁ (Finset.mem_sdiff.mp h1).1 Q₂ (Finset.mem_sdiff.mp h2).1 hne⟩
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, not_exists, not_and]
      constructor
      · rintro ⟨Q, ⟨hQB, hQD⟩, heQ⟩
        refine ⟨hB.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQB, heQ⟩, fun Q' hQ'D heQ' => ?_⟩
        have hne : Q ≠ Q' := fun h => hQD (h ▸ hQ'D)
        exact Finset.disjoint_left.mp (hB.2.2 Q hQB Q' (hDB hQ'D) hne) heQ heQ'
      · rintro ⟨heE, hnot⟩
        rw [← hB.2.1, Finset.mem_biUnion] at heE
        obtain ⟨Q, hQB, heQ⟩ := heE
        exact ⟨Q, ⟨hQB, fun hQD => hnot Q hQD heQ⟩, heQ⟩
    refine hdel_sub _ _ _ (hOrt s hs).1.2.2.2.2.1 ?_
    intro Q hQ
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hQ
    exact (honClique_spec s hs f (hU hfU)).1
  have hon_sub_EB : ∀ s (hs : s ∈ Φ_all) f (hf : f ∈ cliqueEdges (cliqueOfIdx s)),
      (cliqueEdges (onClique s f)).erase f ⊆ EB s := by
    intro s hs f hf e he
    rcases Finset.mem_erase.mp he with ⟨hne, heQ⟩
    have hspec := honClique_spec s hs f hf
    have hmem : e ∈ EB s ∪ cliqueEdges (cliqueOfIdx s) :=
      (hOrt s hs).1.2.2.2.2.1.2.1 ▸ Finset.mem_biUnion.mpr ⟨onClique s f, hspec.1, heQ⟩
    rcases Finset.mem_union.mp hmem with hEB | hCl
    · exact hEB
    · exfalso
      have hsub2 : ({f, e} : Finset (Finset ℕ)) ⊆
          cliqueEdges (onClique s f) ∩ cliqueEdges (cliqueOfIdx s) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hspec.2.1, hf⟩
        · exact Finset.mem_inter.mpr ⟨heQ, hCl⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne.symm] at h2
      have := (hOrt s hs).2 (onClique s f) hspec.1; omega
  -- Helper: distinct edges `f₁ ≠ f₂` of `cliqueOfIdx s` have disjoint `onClique s f₁`, `onClique s f₂`!
  have hon_disj_f : ∀ s (hs : s ∈ Φ_all) f₁ (hf₁ : f₁ ∈ cliqueEdges (cliqueOfIdx s))
      f₂ (hf₂ : f₂ ∈ cliqueEdges (cliqueOfIdx s)), f₁ ≠ f₂ →
      Disjoint (cliqueEdges (onClique s f₁)) (cliqueEdges (onClique s f₂)) := by
    intro s hs f₁ hf₁ f₂ hf₂ hne
    have h1 := honClique_spec s hs f₁ hf₁
    have h2 := honClique_spec s hs f₂ hf₂
    have hQne : onClique s f₁ ≠ onClique s f₂ := by
      intro heq
      have hsub2 : ({f₁, f₂} : Finset (Finset ℕ)) ⊆
          cliqueEdges (onClique s f₁) ∩ cliqueEdges (cliqueOfIdx s) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h1.2.1, hf₁⟩
        · exact Finset.mem_inter.mpr ⟨heq ▸ h2.2.1, hf₂⟩
      have hcard2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne] at hcard2
      have := (hOrt s hs).2 (onClique s f₁) h1.1; omega
    exact (hOrt s hs).1.2.2.2.2.1.2.2 _ h1.1 _ h2.1 hQne
  -- DECOMPOSITION `B₁` OF `E_A`:
  -- 1) Negative boosters: `Bon (inr n) \ (cliqueEdges n.1).image (onClique (inr n))`
  --    covers `EB (inr n) \ ⋃_{f ∈ cliqueEdges n.1} (cliqueEdges (onClique (inr n) f)).erase f`!
  -- 2) Hinges: `HL m` covers `EH m ∪ (cliqueEdges (onClique (inr m.2) m.1)).erase m.1`!
  -- 3) Positive boosters: `Boff (inl p)` covers `EB (inl p)`!
  let EF1_neg (n : Finset ℕ × ℕ) : Finset (Finset ℕ) :=
    EB (Sum.inr n) \ (cliqueEdges n.1).biUnion (fun f => (cliqueEdges (onClique (Sum.inr n) f)).erase f)
  let BF1_neg (n : Finset ℕ × ℕ) : Finset (Finset ℕ) :=
    Bon (Sum.inr n) \ (cliqueEdges n.1).image (onClique (Sum.inr n))
  let EF1_hinge (m : Finset ℕ × (Finset ℕ × ℕ)) : Finset (Finset ℕ) :=
    EH m ∪ (cliqueEdges (onClique (Sum.inr m.2) m.1)).erase m.1
  let EF1_pos (p : Finset ℕ × ℕ) : Finset (Finset ℕ) := EB (Sum.inl p)
  let B₁ := Φ_neg.biUnion BF1_neg ∪ MatchSet.biUnion HL ∪ Φ_pos.biUnion (fun p => Boff (Sum.inl p))
  have hB₁_neg : IsKqDecomp q (Φ_neg.biUnion EF1_neg) (Φ_neg.biUnion BF1_neg) := by
    refine isKqDecomp_biUnion Φ_neg EF1_neg BF1_neg (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ hne => ?_)
    · have hsn : Sum.inr n ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
      have hr := hrem_on (Sum.inr n) hsn (cliqueEdges n.1) subset_rfl
      simpa [EF1_neg, BF1_neg, cliqueOfIdx] using hr
    · exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        (hDisj_EB (Sum.inr n₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn₁))
                  (Sum.inr n₂) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn₂))
                  (by simp [hne]))
  have hB₁_hinge : IsKqDecomp q (MatchSet.biUnion EF1_hinge) (MatchSet.biUnion HL) := by
    refine isKqDecomp_biUnion MatchSet EF1_hinge HL (fun m hm => (hHinge m hm).2.2.1)
      (fun m₁ hm₁ m₂ hm₂ hne => ?_)
    have h1 := hDisjH m₁ hm₁ m₂ hm₂ hne
    obtain ⟨f₁, hf₁, hm₁'⟩ := Finset.mem_biUnion.mp hm₁
    obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hm₁'
    obtain ⟨f₂, hf₂, hm₂'⟩ := Finset.mem_biUnion.mp hm₂
    obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.mp hm₂'
    have hsn₁ : Sum.inr n₁ ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hn₁).1)
    have hsn₂ : Sum.inr n₂ ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hn₂).1)
    have hsub₁ := hon_sub_EB (Sum.inr n₁) hsn₁ f₁ (Finset.mem_filter.mp hn₁).2
    have hsub₂ := hon_sub_EB (Sum.inr n₂) hsn₂ f₂ (Finset.mem_filter.mp hn₂).2
    have hDisj_Q : Disjoint ((cliqueEdges (onClique (Sum.inr n₁) f₁)).erase f₁)
        ((cliqueEdges (onClique (Sum.inr n₂) f₂)).erase f₂) := by
      by_cases hneq : n₁ = n₂
      · subst hneq
        have hfne : f₁ ≠ f₂ := fun h => hne (by rw [h])
        exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          (hon_disj_f (Sum.inr n₁) hsn₁ f₁ (Finset.mem_filter.mp hn₁).2 f₂ (Finset.mem_filter.mp hn₂).2 hfne)
      · exact Disjoint.mono hsub₁ hsub₂ (hDisj_EB _ hsn₁ _ hsn₂ (by simp [hneq]))
    have hDisj_H1_Q2 : Disjoint (EH (f₁, n₁)) ((cliqueEdges (onClique (Sum.inr n₂) f₂)).erase f₂) :=
      Disjoint.mono_right (hsub₂.trans (fun e he => Finset.mem_biUnion.mpr ⟨Sum.inr n₂, hsn₂, he⟩))
        (Disjoint.mono_left (fun e he => Finset.mem_biUnion.mpr ⟨(f₁, n₁), hm₁, he⟩) hDisj_boost_hinge.symm)
    have hDisj_H2_Q1 : Disjoint (EH (f₂, n₂)) ((cliqueEdges (onClique (Sum.inr n₁) f₁)).erase f₁) :=
      Disjoint.mono_right (hsub₁.trans (fun e he => Finset.mem_biUnion.mpr ⟨Sum.inr n₁, hsn₁, he⟩))
        (Disjoint.mono_left (fun e he => Finset.mem_biUnion.mpr ⟨(f₂, n₂), hm₂, he⟩) hDisj_boost_hinge.symm)
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨h1, hDisj_H1_Q2⟩,
       Finset.disjoint_union_right.mpr ⟨hDisj_H2_Q1.symm, hDisj_Q⟩⟩
  have hB₁_pos : IsKqDecomp q (Φ_pos.biUnion EF1_pos) (Φ_pos.biUnion (fun p => Boff (Sum.inl p))) := by
    refine isKqDecomp_biUnion Φ_pos EF1_pos (fun p => Boff (Sum.inl p))
      (fun p hp => (hOrt (Sum.inl p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))).1.2.2.2.1)
      (fun p₁ hp₁ p₂ hp₂ hne =>
        hDisj_EB (Sum.inl p₁) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₁))
                 (Sum.inl p₂) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₂))
                 (by simp [hne]))
  have hB₁_decomp : IsKqDecomp q E_A B₁ := by
    have hdisj_nh : Disjoint (Φ_neg.biUnion EF1_neg) (MatchSet.biUnion EF1_hinge) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨n₁, hn₁, hen₁⟩ := Finset.mem_biUnion.mp he1
      obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp he2
      rcases Finset.mem_union.mp hem with heH | heQ
      · exact Finset.disjoint_left.mp hDisj_boost_hinge
          (Finset.mem_biUnion.mpr ⟨Sum.inr n₁, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn₁),
            (Finset.mem_sdiff.mp hen₁).1⟩)
          (Finset.mem_biUnion.mpr ⟨m, hm, heH⟩)
      · obtain ⟨f, hf, hm'⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.mp hm'
        have hsn₁ : Sum.inr n₁ ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn₁)
        have hsn₂ : Sum.inr n₂ ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hn₂).1)
        have heEB₂ : e ∈ EB (Sum.inr n₂) := hon_sub_EB _ hsn₂ f (Finset.mem_filter.mp hn₂).2 heQ
        by_cases hneq : n₁ = n₂
        · subst hneq
          exact (Finset.mem_sdiff.mp hen₁).2 (Finset.mem_biUnion.mpr ⟨f, (Finset.mem_filter.mp hn₂).2, heQ⟩)
        · exact Finset.disjoint_left.mp (hDisj_EB _ hsn₁ _ hsn₂ (by simp [hneq]))
            (Finset.mem_sdiff.mp hen₁).1 heEB₂
    have hdisj_nh_p : Disjoint (Φ_neg.biUnion EF1_neg ∪ MatchSet.biUnion EF1_hinge) (Φ_pos.biUnion EF1_pos) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp he2
      have hsp : Sum.inl p ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      rcases Finset.mem_union.mp he1 with hneg | hh
      · obtain ⟨n, hn, hen⟩ := Finset.mem_biUnion.mp hneg
        have hsn : Sum.inr n ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
        exact Finset.disjoint_left.mp (hDisj_EB _ hsn _ hsp (by simp)) (Finset.mem_sdiff.mp hen).1 hep
      · obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp hh
        rcases Finset.mem_union.mp hem with heH | heQ
        · exact Finset.disjoint_left.mp hDisj_boost_hinge
            (Finset.mem_biUnion.mpr ⟨Sum.inl p, hsp, hep⟩) (Finset.mem_biUnion.mpr ⟨m, hm, heH⟩)
        · obtain ⟨f, _, hm'⟩ := Finset.mem_biUnion.mp hm
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm'
          have hsn : Sum.inr n ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hn).1)
          exact Finset.disjoint_left.mp (hDisj_EB _ hsn _ hsp (by simp))
            (hon_sub_EB _ hsn f (Finset.mem_filter.mp hn).2 heQ) hep
    have hUeq : (Φ_neg.biUnion EF1_neg ∪ MatchSet.biUnion EF1_hinge) ∪ Φ_pos.biUnion EF1_pos = E_A := by
      ext e
      simp only [E_A, E_boost, E_hinge, EF1_neg, EF1_hinge, EF1_pos, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ((⟨n, hn, heEB, _⟩ | ⟨m, hm, heH | heQ⟩) | ⟨p, hp, heEB⟩)
        · exact Or.inl ⟨Sum.inr n, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn), heEB⟩
        · exact Or.inr ⟨m, hm, heH⟩
        · obtain ⟨f, _, hm'⟩ := Finset.mem_biUnion.mp hm
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm'
          have hsn : Sum.inr n ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hn).1)
          exact Or.inl ⟨Sum.inr n, hsn, hon_sub_EB _ hsn f (Finset.mem_filter.mp hn).2 heQ⟩
        · exact Or.inl ⟨Sum.inl p, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), heEB⟩
      · rintro (⟨s, hs, heEB⟩ | ⟨m, hm, heH⟩)
        · rcases Finset.mem_union.mp hs with hL | hR
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
            exact Or.inr ⟨p, hp, heEB⟩
          · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hR
            by_cases hex : ∃ f ∈ cliqueEdges n.1, e ∈ (cliqueEdges (onClique (Sum.inr n) f)).erase f
            · rcases hex with ⟨f, hfn, heQ⟩
              have hfVp : f ∈ V_pad.powersetCard 2 := by
                have hcl := hcl_mem (Sum.inr n) hs
                exact Finset.mem_powersetCard.mpr
                  ⟨(mem_cliqueEdges_iff.mp hfn).1.trans hcl.2, (mem_cliqueEdges_iff.mp hfn).2⟩
              have hmM : (f, n) ∈ MatchSet :=
                Finset.mem_biUnion.mpr ⟨f, hfVp, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hn, hfn⟩)⟩
              exact Or.inl (Or.inr ⟨(f, n), hmM, Or.inr heQ⟩)
            · exact Or.inl (Or.inl ⟨n, hn, heEB, fun h => by
                rcases h with ⟨f, hfn, heQ⟩; exact hex ⟨f, hfn, heQ⟩⟩)
        · exact Or.inl (Or.inr ⟨m, hm, Or.inl heH⟩)
    rw [← hUeq]
    exact isKqDecomp_union (isKqDecomp_union hB₁_neg hB₁_hinge hdisj_nh) hB₁_pos hdisj_nh_p
  -- DECOMPOSITION `B₂` OF `E_A ∪ E_L`:
  -- For each positive booster `p ∈ Φ_pos`, let `matchedEdges p` be the edges `f ∈ cliqueEdges p.1`
  -- that ARE matched in `MatchSet` (i.e., `∃ n ∈ negOf f, posPartner (f, n) = p`)!
  let matchedEdges (p : Finset ℕ × ℕ) : Finset (Finset ℕ) :=
    (cliqueEdges p.1).filter (fun f => ∃ m ∈ MatchSet, m.1 = f ∧ posPartner m = p)
  -- For `p ∈ Φ_pos` and `f ∈ cliqueEdges p.1`, `f ∉ matchedEdges p` iff `f ∈ E_L` and `p = unmatchedPos f`!
  have hnot_matched_iff : ∀ p ∈ Φ_pos, ∀ f ∈ cliqueEdges p.1,
      f ∉ matchedEdges p ↔
        ∃ (hfVp : f ∈ V_pad.powersetCard 2) (hfE : f ∈ E_L), p = (unmatchedPos f hfVp hfE).1 := by
    intro p hp f hfp
    have hsp : Sum.inl p ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    have hfVp : f ∈ V_pad.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨(mem_cliqueEdges_iff.mp hfp).1.trans (hcl_mem _ hsp).2,
        (mem_cliqueEdges_iff.mp hfp).2⟩
    have hpPos : p ∈ posOf f := Finset.mem_filter.mpr ⟨hp, hfp⟩
    have hex_iff : (∃ m ∈ MatchSet, m.1 = f ∧ posPartner m = p) ↔
        ∃ n : {n // n ∈ negOf f}, matchMap f hfVp n = ⟨p, hpPos⟩ := by
      constructor
      · rintro ⟨m, hmM, rfl, hpm⟩
        obtain ⟨f', hf'Vp, hm_img⟩ := Finset.mem_biUnion.mp hmM
        obtain ⟨n, hnNeg, rfl⟩ := Finset.mem_image.mp hm_img
        refine ⟨⟨n, hnNeg⟩, Subtype.ext ?_⟩
        exact (hposPartner_eq f' hf'Vp n hnNeg).symm.trans hpm
      · rintro ⟨⟨n, hnNeg⟩, hmeq⟩
        refine ⟨(f, n), Finset.mem_biUnion.mpr ⟨f, hfVp, Finset.mem_image_of_mem _ hnNeg⟩, rfl, ?_⟩
        exact (hposPartner_eq f hfVp n hnNeg).trans (congrArg Subtype.val hmeq)
    simp only [matchedEdges, Finset.mem_filter, hfp, true_and, hex_iff,
      hunmatched_spec f hfVp ⟨p, hpPos⟩, not_not]
    constructor
    · rintro ⟨hfE, heq⟩; exact ⟨hfVp, hfE, congrArg Subtype.val heq⟩
    · rintro ⟨_, hfE, heq⟩; exact ⟨hfE, Subtype.ext heq⟩
  let EF2_pos (p : Finset ℕ × ℕ) : Finset (Finset ℕ) :=
    (EB (Sum.inl p) \ (matchedEdges p).biUnion (fun f => (cliqueEdges (onClique (Sum.inl p) f)).erase f)) ∪
      (cliqueEdges p.1 \ matchedEdges p)
  let BF2_pos (p : Finset ℕ × ℕ) : Finset (Finset ℕ) :=
    Bon (Sum.inl p) \ (matchedEdges p).image (onClique (Sum.inl p))
  let EF2_hinge (m : Finset ℕ × (Finset ℕ × ℕ)) : Finset (Finset ℕ) :=
    EH m ∪ (cliqueEdges (onClique (Sum.inl (posPartner m)) m.1)).erase m.1
  let EF2_neg (n : Finset ℕ × ℕ) : Finset (Finset ℕ) := EB (Sum.inr n)
  let B₂ := Φ_pos.biUnion BF2_pos ∪ MatchSet.biUnion HR ∪ Φ_neg.biUnion (fun n => Boff (Sum.inr n))
  have hB₂_pos : IsKqDecomp q (Φ_pos.biUnion EF2_pos) (Φ_pos.biUnion BF2_pos) := by
    refine isKqDecomp_biUnion Φ_pos EF2_pos BF2_pos (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hne => ?_)
    · have hsp : Sum.inl p ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      exact hrem_on (Sum.inl p) hsp (matchedEdges p) (Finset.filter_subset _ _)
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hsp₁ : Sum.inl p₁ ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₁)
      have hsp₂ : Sum.inl p₂ ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₂)
      rcases Finset.mem_union.mp he₁ with h1a | h1b <;>
      rcases Finset.mem_union.mp he₂ with h2a | h2b
      · exact Finset.disjoint_left.mp (hDisj_EB _ hsp₁ _ hsp₂ (by simp [hne]))
          (Finset.mem_sdiff.mp h1a).1 (Finset.mem_sdiff.mp h2a).1
      · exact hNoVpad_EA e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inl p₁, hsp₁, (Finset.mem_sdiff.mp h1a).1⟩))
          ((mem_cliqueEdges_iff.mp (Finset.mem_sdiff.mp h2b).1).1.trans (hcl_mem _ hsp₂).2)
      · exact hNoVpad_EA e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inl p₂, hsp₂, (Finset.mem_sdiff.mp h2a).1⟩))
          ((mem_cliqueEdges_iff.mp (Finset.mem_sdiff.mp h1b).1).1.trans (hcl_mem _ hsp₁).2)
      · obtain ⟨_, _, hp₁eq⟩ := (hnot_matched_iff p₁ hp₁ e (Finset.mem_sdiff.mp h1b).1).mp (Finset.mem_sdiff.mp h1b).2
        obtain ⟨_, _, hp₂eq⟩ := (hnot_matched_iff p₂ hp₂ e (Finset.mem_sdiff.mp h2b).1).mp (Finset.mem_sdiff.mp h2b).2
        exact hne (hp₁eq.trans hp₂eq.symm)
  have hB₂_hinge : IsKqDecomp q (MatchSet.biUnion EF2_hinge) (MatchSet.biUnion HR) := by
    refine isKqDecomp_biUnion MatchSet EF2_hinge HR (fun m hm => (hHinge m hm).2.2.2)
      (fun m₁ hm₁ m₂ hm₂ hne => ?_)
    have h1 := hDisjH m₁ hm₁ m₂ hm₂ hne
    obtain ⟨f₁, hf₁, hm₁'⟩ := Finset.mem_biUnion.mp hm₁
    obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hm₁'
    obtain ⟨f₂, hf₂, hm₂'⟩ := Finset.mem_biUnion.mp hm₂
    obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.mp hm₂'
    let p₁ := posPartner (f₁, n₁)
    let p₂ := posPartner (f₂, n₂)
    have hp₁_eq : p₁ = (matchMap f₁ hf₁ ⟨n₁, hn₁⟩).1 := hposPartner_eq f₁ hf₁ n₁ hn₁
    have hp₂_eq : p₂ = (matchMap f₂ hf₂ ⟨n₂, hn₂⟩).1 := hposPartner_eq f₂ hf₂ n₂ hn₂
    have hp₁Pos : p₁ ∈ posOf f₁ := hp₁_eq ▸ (matchMap f₁ hf₁ ⟨n₁, hn₁⟩).2
    have hp₂Pos : p₂ ∈ posOf f₂ := hp₂_eq ▸ (matchMap f₂ hf₂ ⟨n₂, hn₂⟩).2
    have hsp₁ : Sum.inl p₁ ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp₁Pos).1)
    have hsp₂ : Sum.inl p₂ ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp₂Pos).1)
    have hsub₁ := hon_sub_EB (Sum.inl p₁) hsp₁ f₁ (Finset.mem_filter.mp hp₁Pos).2
    have hsub₂ := hon_sub_EB (Sum.inl p₂) hsp₂ f₂ (Finset.mem_filter.mp hp₂Pos).2
    have hDisj_Q : Disjoint ((cliqueEdges (onClique (Sum.inl p₁) f₁)).erase f₁)
        ((cliqueEdges (onClique (Sum.inl p₂) f₂)).erase f₂) := by
      by_cases hpeq : p₁ = p₂
      · have hfne : f₁ ≠ f₂ := by
          intro hfeq; subst hfeq
          have hm_eq : matchMap f₁ hf₁ ⟨n₁, hn₁⟩ = matchMap f₁ hf₁ ⟨n₂, hn₂⟩ :=
            Subtype.ext (hp₁_eq.symm.trans (hpeq.trans hp₂_eq))
          have hn_eq : n₁ = n₂ := congrArg Subtype.val (hmatch_inj f₁ hf₁ hm_eq)
          exact hne (by rw [hn_eq])
        rw [← hpeq]
        exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          (hon_disj_f (Sum.inl p₁) hsp₁ f₁ (Finset.mem_filter.mp hp₁Pos).2 f₂ (hpeq ▸ (Finset.mem_filter.mp hp₂Pos).2) hfne)
      · exact Disjoint.mono hsub₁ hsub₂ (hDisj_EB _ hsp₁ _ hsp₂ (by simp [hpeq]))
    have hDisj_H1_Q2 : Disjoint (EH (f₁, n₁)) ((cliqueEdges (onClique (Sum.inl p₂) f₂)).erase f₂) :=
      Disjoint.mono_right (hsub₂.trans (fun e he => Finset.mem_biUnion.mpr ⟨Sum.inl p₂, hsp₂, he⟩))
        (Disjoint.mono_left (fun e he => Finset.mem_biUnion.mpr ⟨(f₁, n₁), hm₁, he⟩) hDisj_boost_hinge.symm)
    have hDisj_H2_Q1 : Disjoint (EH (f₂, n₂)) ((cliqueEdges (onClique (Sum.inl p₁) f₁)).erase f₁) :=
      Disjoint.mono_right (hsub₁.trans (fun e he => Finset.mem_biUnion.mpr ⟨Sum.inl p₁, hsp₁, he⟩))
        (Disjoint.mono_left (fun e he => Finset.mem_biUnion.mpr ⟨(f₂, n₂), hm₂, he⟩) hDisj_boost_hinge.symm)
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨h1, hDisj_H1_Q2⟩,
       Finset.disjoint_union_right.mpr ⟨hDisj_H2_Q1.symm, hDisj_Q⟩⟩
  have hB₂_neg : IsKqDecomp q (Φ_neg.biUnion EF2_neg) (Φ_neg.biUnion (fun n => Boff (Sum.inr n))) := by
    refine isKqDecomp_biUnion Φ_neg EF2_neg (fun n => Boff (Sum.inr n))
      (fun n hn => (hOrt (Sum.inr n) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))).1.2.2.2.1)
      (fun n₁ hn₁ n₂ hn₂ hne =>
        hDisj_EB (Sum.inr n₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn₁))
                 (Sum.inr n₂) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn₂))
                 (by simp [hne]))
  have hB₂_decomp : IsKqDecomp q (E_A ∪ E_L) B₂ := by
    have hdisj_ph : Disjoint (Φ_pos.biUnion EF2_pos) (MatchSet.biUnion EF2_hinge) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨p₁, hp₁, hep₁⟩ := Finset.mem_biUnion.mp he1
      obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp he2
      have hsp₁ : Sum.inl p₁ ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₁)
      obtain ⟨f, hf, hm'⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm'
      let p₂ := posPartner (f, n)
      have hp₂_eq : p₂ = (matchMap f hf ⟨n, hn⟩).1 := hposPartner_eq f hf n hn
      have hp₂Pos : p₂ ∈ posOf f := hp₂_eq ▸ (matchMap f hf ⟨n, hn⟩).2
      have hsp₂ : Sum.inl p₂ ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp₂Pos).1)
      rcases Finset.mem_union.mp hem with heH | heQ
      · rcases Finset.mem_union.mp hep₁ with h1a | h1b
        · exact Finset.disjoint_left.mp hDisj_boost_hinge
            (Finset.mem_biUnion.mpr ⟨Sum.inl p₁, hsp₁, (Finset.mem_sdiff.mp h1a).1⟩)
            (Finset.mem_biUnion.mpr ⟨(f, n), hm, heH⟩)
        · exact hNoVpad_EA e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(f, n), hm, heH⟩))
            ((mem_cliqueEdges_iff.mp (Finset.mem_sdiff.mp h1b).1).1.trans (hcl_mem _ hsp₁).2)
      · have heEB₂ : e ∈ EB (Sum.inl p₂) := hon_sub_EB _ hsp₂ f (Finset.mem_filter.mp hp₂Pos).2 heQ
        rcases Finset.mem_union.mp hep₁ with h1a | h1b
        · rcases Finset.mem_sdiff.mp h1a with ⟨heEB₁, hnot⟩
          by_cases hpeq : p₁ = p₂
          · subst hpeq
            have hfm : f ∈ matchedEdges p₂ :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp₂Pos).2, ⟨(f, n), hm, rfl, rfl⟩⟩
            exact hnot (Finset.mem_biUnion.mpr ⟨f, hfm, heQ⟩)
          · exact Finset.disjoint_left.mp (hDisj_EB _ hsp₁ _ hsp₂ (by simp [hpeq])) heEB₁ heEB₂
        · exact hNoVpad_EA e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inl p₂, hsp₂, heEB₂⟩))
            ((mem_cliqueEdges_iff.mp (Finset.mem_sdiff.mp h1b).1).1.trans (hcl_mem _ hsp₁).2)
    have hdisj_ph_n : Disjoint (Φ_pos.biUnion EF2_pos ∪ MatchSet.biUnion EF2_hinge) (Φ_neg.biUnion EF2_neg) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨n, hn, hen⟩ := Finset.mem_biUnion.mp he2
      have hsn : Sum.inr n ∈ Φ_all := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
      rcases Finset.mem_union.mp he1 with hpos | hh
      · obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp hpos
        have hsp : Sum.inl p ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
        rcases Finset.mem_union.mp hep with h1a | h1b
        · exact Finset.disjoint_left.mp (hDisj_EB _ hsp _ hsn (by simp)) (Finset.mem_sdiff.mp h1a).1 hen
        · exact hNoVpad_EA e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inr n, hsn, hen⟩))
            ((mem_cliqueEdges_iff.mp (Finset.mem_sdiff.mp h1b).1).1.trans (hcl_mem _ hsp).2)
      · obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp hh
        rcases Finset.mem_union.mp hem with heH | heQ
        · exact Finset.disjoint_left.mp hDisj_boost_hinge
            (Finset.mem_biUnion.mpr ⟨Sum.inr n, hsn, hen⟩) (Finset.mem_biUnion.mpr ⟨m, hm, heH⟩)
        · obtain ⟨f, hf, hm'⟩ := Finset.mem_biUnion.mp hm
          obtain ⟨n', hn', rfl⟩ := Finset.mem_image.mp hm'
          let p := posPartner (f, n')
          have hp_eq : p = (matchMap f hf ⟨n', hn'⟩).1 := hposPartner_eq f hf n' hn'
          have hpPos : p ∈ posOf f := hp_eq ▸ (matchMap f hf ⟨n', hn'⟩).2
          have hsp : Sum.inl p ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hpPos).1)
          exact Finset.disjoint_left.mp (hDisj_EB _ hsp _ hsn (by simp))
            (hon_sub_EB _ hsp f (Finset.mem_filter.mp hpPos).2 heQ) hen
    have hUeq : (Φ_pos.biUnion EF2_pos ∪ MatchSet.biUnion EF2_hinge) ∪ Φ_neg.biUnion EF2_neg = E_A ∪ E_L := by
      ext e
      simp only [E_A, E_boost, E_hinge, EF2_pos, EF2_hinge, EF2_neg, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ((⟨p, hp, ⟨heEB, _⟩ | ⟨heCl, hnot⟩⟩ | ⟨m, hm, heH | heQ⟩) | ⟨n, hn, heEB⟩)
        · exact Or.inl (Or.inl ⟨Sum.inl p, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), heEB⟩)
        · obtain ⟨_, hfE, _⟩ := (hnot_matched_iff p hp e heCl).mp hnot
          exact Or.inr hfE
        · exact Or.inl (Or.inr ⟨m, hm, heH⟩)
        · obtain ⟨f, hf, hm'⟩ := Finset.mem_biUnion.mp hm
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm'
          let p := posPartner (f, n)
          have hp_eq : p = (matchMap f hf ⟨n, hn⟩).1 := hposPartner_eq f hf n hn
          have hpPos : p ∈ posOf f := hp_eq ▸ (matchMap f hf ⟨n, hn⟩).2
          have hsp : Sum.inl p ∈ Φ_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hpPos).1)
          exact Or.inl (Or.inl ⟨Sum.inl p, hsp, hon_sub_EB _ hsp f (Finset.mem_filter.mp hpPos).2 heQ⟩)
        · exact Or.inl (Or.inl ⟨Sum.inr n, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn), heEB⟩)
      · rintro ((⟨s, hs, heEB⟩ | ⟨m, hm, heH⟩) | heL)
        · rcases Finset.mem_union.mp hs with hL | hR
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
            by_cases hex : ∃ f ∈ matchedEdges p, e ∈ (cliqueEdges (onClique (Sum.inl p) f)).erase f
            · rcases hex with ⟨f, hfm, heQ⟩
              obtain ⟨_, m, hmM, rfl, hpm⟩ := Finset.mem_filter.mp hfm
              exact Or.inl (Or.inr ⟨m, hmM, Or.inr (hpm.symm ▸ heQ)⟩)
            · exact Or.inl (Or.inl ⟨p, hp, Or.inl ⟨heEB, fun h => by
                rcases h with ⟨f, hfm, heQ⟩; exact hex ⟨f, hfm, heQ⟩⟩⟩)
          · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hR
            exact Or.inr ⟨n, hn, heEB⟩
        · exact Or.inl (Or.inr ⟨m, hm, Or.inl heH⟩)
        · have heVp : e ∈ V_pad.powersetCard 2 :=
            Finset.mem_powersetCard.mpr
              ⟨fun v hv => Finset.mem_union_left _ (hSub (mem_vertsOf_iff.mpr ⟨e, heL, hv⟩)), hSimple e heL⟩
          let p := (unmatchedPos e heVp heL).1
          have hpPos : p ∈ posOf e := (unmatchedPos e heVp heL).2
          have hpΦ : p ∈ Φ_pos := (Finset.mem_filter.mp hpPos).1
          have hep : e ∈ cliqueEdges p.1 := (Finset.mem_filter.mp hpPos).2
          have hnot : e ∉ matchedEdges p := (hnot_matched_iff p hpΦ e hep).mpr ⟨heVp, heL, rfl⟩
          exact Or.inl (Or.inl ⟨p, hpΦ, Or.inr ⟨hep, hnot⟩⟩)
    rw [← hUeq]
    exact isKqDecomp_union (isKqDecomp_union hB₂_pos hB₂_hinge hdisj_ph) hB₂_neg hdisj_ph_n
  -- Final assembly of `IsKqAbsorber q E_L E_A V_L B₁ B₂`!
  refine ⟨E_A, B₁, B₂, hSimple, isSimpleEdgeSet_of_decomp hB₁_decomp, hSub,
    fun e he hsub => hNoVpad_EA e he (hsub.trans Finset.subset_union_left),
    ?_, hB₁_decomp, hB₂_decomp⟩
  rw [Finset.disjoint_left]
  intro e heL heA
  exact hNoVpad_EA e heA (fun v hv => Finset.mem_union_left _ (hSub (mem_vertsOf_iff.mpr ⟨e, heL, hv⟩)))

end HingeAndAbsorber

end DKPAbsorberBarrier.InitialAbsorber

end
