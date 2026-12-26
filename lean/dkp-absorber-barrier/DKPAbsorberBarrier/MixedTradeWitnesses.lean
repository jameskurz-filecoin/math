module

public import DKPAbsorberBarrier.Basic
public import Mathlib.Tactic

/-!
# Explicit Mixed-Trade Sharpness Witnesses for All `q ≥ 4` (Including `q = 6, 7, 8, 9`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Constructs and formally verifies the parametric two-star-array closed `K_q`-trade family for
every integer `q ≥ 4`:
- `|V(E)| = q + 2 + 2 * (q - 1)^2`,
- `|E| = (4 * q - 1) * q.choose 2`,
- `IsClosedKqTrade q T₁ T₂`, `IsKqDecomp q E T₁`, `IsKqDecomp q E T₂`, `IsEdgeConnected T₁ T₂`,
- Exact residual count `residualCount q T₁ T₂ = 1` (one residual pair `(A₀, B₀)` meeting in
  `q - 2` vertices, all remaining `4q - 2` blocks paired into `(q - 1)`-overlap twins).

In particular:
- **`q = 6` (`mixed_trade_witness_six`):** `v = 58`, `e = 345 = 6 * 58 - 3 < 6v` (sharp for `q = 6`),
- **`q = 7` (`mixed_trade_witness_seven`):** `v = 81`, `e = 567 = 7 * 81 = 7v` (sharp for `q = 7`),
- **`q = 8` (`mixed_trade_witness_eight`):** `v = 108`, `e = 868 = 8 * 108 + 4` (sharp for `q = 8`),
- **`q = 9` (`mixed_trade_witness_nine`):** `v = 139`, `e = 1260 = 9 * 139 + 9` (sharp for `q = 9`),
certifying `q = 8` as the exact threshold where mixed trades satisfy `e > q * v` strictly.
-/

@[expose] public section

namespace DKPAbsorberBarrier.MixedTradeWitnesses

open Finset

/-! ### Part 1: Transporting Trades Along Vertex Embeddings -/

section Transport

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma cliqueEdges_image (f : α ↪ β) (Q : Finset α) :
    cliqueEdges (Q.image f) = (cliqueEdges Q).image (fun e => e.image f) := by
  ext e
  simp only [cliqueEdges, Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hcard
    have ha : a ∈ Q.image f := hsub (by simp)
    have hb : b ∈ Q.image f := hsub (by simp)
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (by rw [h])
    refine ⟨{x, y}, ⟨?_, Finset.card_pair hxy⟩, by simp⟩
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rintro ⟨e', ⟨hsub, hcard⟩, rfl⟩
    refine ⟨Finset.image_subset_image hsub, ?_⟩
    rw [Finset.card_image_of_injective _ f.injective, hcard]

omit [DecidableEq α] in
lemma image_finset_injective (f : α ↪ β) : Function.Injective (fun S : Finset α => S.image f) := by
  intro S₁ S₂ h
  dsimp only at h
  ext x
  have hx : f x ∈ S₁.image f ↔ f x ∈ S₂.image f := by rw [h]
  simpa [f.injective.eq_iff] using hx

lemma isKqDecomp_map (f : α ↪ β) {q : ℕ} {E B : Finset (Finset α)} (hB : IsKqDecomp q E B) :
    IsKqDecomp q (E.image (fun e => e.image f)) (B.image (fun Q => Q.image f)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q' hQ'
    rcases Finset.mem_image.mp hQ' with ⟨Q, hQ, rfl⟩
    rw [Finset.card_image_of_injective _ f.injective, hB.1 Q hQ]
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨Q', ⟨Q, hQ, rfl⟩, he⟩
      rw [cliqueEdges_image] at he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, hB.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQ, he₀⟩, rfl⟩
    · rintro ⟨e₀, he₀, rfl⟩
      rw [← hB.2.1] at he₀
      rcases Finset.mem_biUnion.mp he₀ with ⟨Q, hQ, heQ⟩
      exact ⟨Q.image f, ⟨Q, hQ, rfl⟩, by rw [cliqueEdges_image]; exact Finset.mem_image.mpr ⟨e₀, heQ, rfl⟩⟩
  · intro Q₁' h₁ Q₂' h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨Q₂, hQ₂, rfl⟩
    have hne0 : Q₁ ≠ Q₂ := fun h => hne (by rw [h])
    rw [cliqueEdges_image, cliqueEdges_image, Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e₂, he₂, heq⟩
    have he12 : e₁ = e₂ := image_finset_injective f heq.symm
    exact Finset.disjoint_left.mp (hB.2.2 Q₁ hQ₁ Q₂ hQ₂ hne0) he₁ (he12 ▸ he₂)

lemma vertsOf_map (f : α ↪ β) (E : Finset (Finset α)) :
    vertsOf (E.image (fun e => e.image f)) = (vertsOf E).image f := by
  ext y
  simp only [vertsOf, Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨e', ⟨e, he, rfl⟩, hy⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨e, he, hx⟩, rfl⟩
  · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
    exact ⟨e.image f, ⟨e, he, rfl⟩, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

lemma isEdgeConnected_map (f : α ↪ β) {T₁ T₂ : Finset (Finset α)} (hconn : IsEdgeConnected T₁ T₂) :
    IsEdgeConnected (T₁.image (fun Q => Q.image f)) (T₂.image (fun Q => Q.image f)) := by
  have hlift : ∀ {A B : Finset α}, Relation.ReflTransGen (cliqueAdj T₁ T₂) A B →
      Relation.ReflTransGen (cliqueAdj (T₁.image (fun Q => Q.image f)) (T₂.image (fun Q => Q.image f)))
        (A.image f) (B.image f) := by
    intro A B hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      rcases hstep with ⟨ha, hb, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨e, he1, he2⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← Finset.image_union]; exact Finset.mem_image.mpr ⟨_, ha, rfl⟩
      · rw [← Finset.image_union]; exact Finset.mem_image.mpr ⟨_, hb, rfl⟩
      · rw [Finset.not_disjoint_iff]
        refine ⟨e.image f, ?_, ?_⟩
        · rw [cliqueEdges_image]; exact Finset.mem_image.mpr ⟨e, he1, rfl⟩
        · rw [cliqueEdges_image]; exact Finset.mem_image.mpr ⟨e, he2, rfl⟩
  intro Q₁' h₁ Q₂' h₂
  rw [← Finset.image_union] at h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨Q₁, hQ₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨Q₂, hQ₂, rfl⟩
  exact hlift (hconn Q₁ hQ₁ Q₂ hQ₂)

lemma residualCount_map (f : α ↪ β) (q : ℕ) (T₁ T₂ : Finset (Finset α)) :
    ((T₁.image (fun Q => Q.image f)) \
      (((T₁.image (fun Q => Q.image f)) ×ˢ (T₂.image (fun Q => Q.image f))).filter
        (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card =
    (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card := by
  have hEq :
      (T₁.image (fun Q => Q.image f)) \
        (((T₁.image (fun Q => Q.image f)) ×ˢ (T₂.image (fun Q => Q.image f))).filter
          (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst =
      (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).image
        (fun Q => Q.image f) := by
    ext Q'
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨Q, hQ, rfl⟩, hnot⟩
      refine ⟨Q, ⟨hQ, ?_⟩, rfl⟩
      rintro ⟨Q₁, Q₂, ⟨⟨hQ₁, hQ₂⟩, hcard⟩, rfl⟩
      apply hnot
      refine ⟨Q₁.image f, Q₂.image f, ⟨⟨⟨Q₁, hQ₁, rfl⟩, ⟨Q₂, hQ₂, rfl⟩⟩, ?_⟩, rfl⟩
      rw [← Finset.image_inter (hf := f.injective), Finset.card_image_of_injective _ f.injective, hcard]
    · rintro ⟨Q, ⟨hQ, hnot⟩, rfl⟩
      refine ⟨⟨Q, hQ, rfl⟩, ?_⟩
      rintro ⟨Q₁', Q₂', ⟨⟨⟨Q₁, hQ₁, rfl⟩, ⟨Q₂, hQ₂, rfl⟩⟩, hcard⟩, heq⟩
      have hQeq : Q₁ = Q := image_finset_injective f heq
      subst hQeq
      apply hnot
      refine ⟨Q₁, Q₂, ⟨⟨hQ₁, hQ₂⟩, ?_⟩, rfl⟩
      rw [← Finset.image_inter (hf := f.injective), Finset.card_image_of_injective _ f.injective] at hcard
      exact hcard
  rw [hEq, Finset.card_image_of_injective _ (image_finset_injective f)]

end Transport

/-! ### Part 2: Structured Vertex Type and Parametric Two-Star-Array Construction -/

/-- Vertex universe of the parametric two-star-array mixed-trade witness for `q ≥ 4`:
`q - 2` core vertices, `4` special vertices `x₁, x₂, y₁, y₂`, and two `(q - 1) × (q - 1)` grids. -/
inductive WitnessVert (q : ℕ) where
  | core : Fin (q - 2) → WitnessVert q
  | x1 : WitnessVert q
  | x2 : WitnessVert q
  | y1 : WitnessVert q
  | y2 : WitnessVert q
  | grid : Bool → Fin (q - 1) → Fin (q - 1) → WitnessVert q
  deriving DecidableEq

def witnessEquiv (q : ℕ) :
    WitnessVert q ≃ Fin (q - 2) ⊕ Fin 4 ⊕ (Bool × Fin (q - 1) × Fin (q - 1)) where
  toFun
    | .core i => Sum.inl i
    | .x1 => Sum.inr (Sum.inl 0)
    | .x2 => Sum.inr (Sum.inl 1)
    | .y1 => Sum.inr (Sum.inl 2)
    | .y2 => Sum.inr (Sum.inl 3)
    | .grid a r c => Sum.inr (Sum.inr (a, r, c))
  invFun
    | Sum.inl i => .core i
    | Sum.inr (Sum.inl ⟨0, _⟩) => .x1
    | Sum.inr (Sum.inl ⟨1, _⟩) => .x2
    | Sum.inr (Sum.inl ⟨2, _⟩) => .y1
    | Sum.inr (Sum.inl ⟨3, _⟩) => .y2
    | Sum.inr (Sum.inr (a, r, c)) => .grid a r c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | (⟨k, hk⟩ | ⟨a, r, c⟩)
    · rfl
    · interval_cases k <;> rfl
    · rfl

instance instFintypeWitnessVert (q : ℕ) : Fintype (WitnessVert q) :=
  Fintype.ofEquiv _ (witnessEquiv q).symm

lemma card_witnessVert {q : ℕ} (hq : 2 ≤ q) :
    Fintype.card (WitnessVert q) = q + 2 + 2 * (q - 1) ^ 2 := by
  rw [Fintype.card_congr (witnessEquiv q)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  ring_nf
  omega

/-- Single star-array blocks on grid `a : Bool` with centers `u, v` and leaves `leaf`. -/
def arrCol (q : ℕ) (a : Bool) (c : Fin (q - 1)) (w : WitnessVert q) : Finset (WitnessVert q) :=
  insert w (Finset.univ.image fun r : Fin (q - 1) => WitnessVert.grid a r c)

def arrDiag (q : ℕ) (a : Bool) (w : WitnessVert q) : Finset (WitnessVert q) :=
  insert w (Finset.univ.image fun i : Fin (q - 1) => WitnessVert.grid a i i)

def arrRow (q : ℕ) (a : Bool) (leaf : Fin (q - 1) → WitnessVert q)
    (r : Fin (q - 1)) (w : WitnessVert q) : Finset (WitnessVert q) :=
  insert w (insert (leaf r) ((Finset.univ.erase r).image fun c : Fin (q - 1) => WitnessVert.grid a r c))

/-- Positive block family of a star array (`arrNeg` is identically `arrPos` with `u` and `v` swapped!). -/
def arrPos (q : ℕ) (a : Bool) (u v : WitnessVert q)
    (leaf : Fin (q - 1) → WitnessVert q) : Finset (Finset (WitnessVert q)) :=
  (Finset.univ.image fun c => arrCol q a c v) ∪
  {arrDiag q a u} ∪
  (Finset.univ.image fun r => arrRow q a leaf r u)

/-- Common edges of `arrPos q a u v leaf` and `arrPos q a v u leaf` (symmetric in `u, v`). -/
def arrCommonEdges (q : ℕ) (a : Bool) (u v : WitnessVert q)
    (leaf : Fin (q - 1) → WitnessVert q) : Finset (Finset (WitnessVert q)) :=
  (Finset.univ.biUnion fun c : Fin (q - 1) =>
    cliqueEdges (Finset.univ.image fun r : Fin (q - 1) => WitnessVert.grid a r c)) ∪
  cliqueEdges (Finset.univ.image fun i : Fin (q - 1) => WitnessVert.grid a i i) ∪
  (Finset.univ.biUnion fun r : Fin (q - 1) =>
    cliqueEdges (insert (leaf r) ((Finset.univ.erase r).image fun c : Fin (q - 1) => WitnessVert.grid a r c))) ∪
  (Finset.univ.biUnion fun p : Fin (q - 1) × Fin (q - 1) =>
    ({({WitnessVert.grid a p.1 p.2, u} : Finset (WitnessVert q)),
      ({WitnessVert.grid a p.1 p.2, v} : Finset (WitnessVert q))} : Finset (Finset (WitnessVert q))))

/-- Signed star edges `{u, leaf r}` contributed uniquely by `arrPos q a u v leaf`. -/
def arrStarEdges (q : ℕ) (u : WitnessVert q)
    (leaf : Fin (q - 1) → WitnessVert q) : Finset (Finset (WitnessVert q)) :=
  Finset.univ.image fun r : Fin (q - 1) => ({u, leaf r} : Finset (WitnessVert q))

/-! ### Part 3: General Star-Array Lemmas -/

section StarArray

variable {q : ℕ} {a : Bool} {u v : WitnessVert q} {leaf : Fin (q - 1) → WitnessVert q}

structure ValidArray (q : ℕ) (a : Bool) (u v : WitnessVert q)
    (leaf : Fin (q - 1) → WitnessVert q) : Prop where
  hq : 4 ≤ q
  huv : u ≠ v
  hu_ng : ∀ r c, u ≠ .grid a r c
  hv_ng : ∀ r c, v ≠ .grid a r c
  hleaf_ng : ∀ i r c, leaf i ≠ .grid a r c
  hleaf_nu : ∀ i, leaf i ≠ u
  hleaf_nv : ∀ i, leaf i ≠ v
  hleaf_inj : Function.Injective leaf

lemma ValidArray.swap (h : ValidArray q a u v leaf) : ValidArray q a v u leaf :=
  ⟨h.hq, h.huv.symm, h.hv_ng, h.hu_ng, h.hleaf_ng, h.hleaf_nv, h.hleaf_nu, h.hleaf_inj⟩

lemma arrCommonEdges_swap :
    arrCommonEdges q a v u leaf = arrCommonEdges q a u v leaf := by
  ext e
  simp only [arrCommonEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (((h | h) | h) | ⟨p, h | h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨p, Or.inr h⟩
    · exact Or.inr ⟨p, Or.inl h⟩
  · rintro (((h | h) | h) | ⟨p, h | h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨p, Or.inr h⟩
    · exact Or.inr ⟨p, Or.inl h⟩

lemma arrCol_card (h : ValidArray q a u v leaf) (c : Fin (q - 1)) :
    (arrCol q a c v).card = q := by
  have hvnot : v ∉ Finset.univ.image (fun r : Fin (q - 1) => WitnessVert.grid a r c) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r hr; exact h.hv_ng r c hr.symm
  rw [arrCol, Finset.card_insert_of_notMem hvnot,
    Finset.card_image_of_injective _ (fun _ _ heq => by injection heq),
    Finset.card_univ, Fintype.card_fin]
  have := h.hq; omega

lemma arrDiag_card (h : ValidArray q a u v leaf) :
    (arrDiag q a u).card = q := by
  have hunot : u ∉ Finset.univ.image (fun i : Fin (q - 1) => WitnessVert.grid a i i) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; exact h.hu_ng i i hi.symm
  rw [arrDiag, Finset.card_insert_of_notMem hunot,
    Finset.card_image_of_injective _ (fun _ _ heq => by injection heq),
    Finset.card_univ, Fintype.card_fin]
  have := h.hq; omega

lemma arrRow_card (h : ValidArray q a u v leaf) (r : Fin (q - 1)) :
    (arrRow q a leaf r u).card = q := by
  have hlnot : leaf r ∉ (Finset.univ.erase r).image (fun c : Fin (q - 1) => WitnessVert.grid a r c) := by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
    intro c hc; exact h.hleaf_ng r r c hc.2.symm
  have hunot : u ∉ insert (leaf r) ((Finset.univ.erase r).image (fun c : Fin (q - 1) => WitnessVert.grid a r c)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_or, not_exists]
    exact ⟨(h.hleaf_nu r).symm, fun c hc => h.hu_ng r c hc.2.symm⟩
  rw [arrRow, Finset.card_insert_of_notMem hunot, Finset.card_insert_of_notMem hlnot,
    Finset.card_image_of_injective _ (fun _ _ heq => by injection heq),
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  have := h.hq; omega

lemma arrPos_card_q (h : ValidArray q a u v leaf) :
    ∀ Q ∈ arrPos q a u v leaf, Q.card = q := by
  intro Q hQ
  simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hQ
  rcases hQ with (⟨c, rfl⟩ | rfl) | ⟨r, rfl⟩
  · exact arrCol_card h c
  · exact arrDiag_card h
  · exact arrRow_card h r

lemma arrPos_edge_disj (h : ValidArray q a u v leaf) :
    ∀ Q₁ ∈ arrPos q a u v leaf, ∀ Q₂ ∈ arrPos q a u v leaf, Q₁ ≠ Q₂ →
      Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂) := by
  have hle1 : ∀ Q₁ Q₂ : Finset (WitnessVert q), (Q₁ ∩ Q₂).card ≤ 1 →
      Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂) := by
    intro Q₁ Q₂ h1
    rw [Finset.disjoint_left]; intro e he1 he2
    have hsub : e ⊆ Q₁ ∩ Q₂ := Finset.subset_inter (mem_cliqueEdges_iff.mp he1).1 (mem_cliqueEdges_iff.mp he2).1
    have h2 : 2 ≤ (Q₁ ∩ Q₂).card := (mem_cliqueEdges_iff.mp he1).2 ▸ Finset.card_le_card hsub
    omega
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hQ₁ hQ₂
  have hcol_col : ∀ c₁ c₂ : Fin (q - 1), c₁ ≠ c₂ → (arrCol q a c₁ v ∩ arrCol q a c₂ v).card ≤ 1 := by
    intro c₁ c₂ hcc
    refine (Finset.card_le_card (t := ({v} : Finset (WitnessVert q))) ?_).trans (by simp)
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with rfl | ⟨r₁, rfl⟩
    · simp
    · rcases h2 with hv | ⟨r₂, hgrid⟩
      · exact absurd hv.symm (h.hv_ng r₁ c₁)
      · injection hgrid with _ _ hc; exact absurd hc.symm hcc
  have hcol_diag : ∀ c : Fin (q - 1), (arrCol q a c v ∩ arrDiag q a u).card ≤ 1 := by
    intro c
    refine (Finset.card_le_card (t := ({WitnessVert.grid a c c} : Finset (WitnessVert q))) ?_).trans (by simp)
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    simp only [arrCol, arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with rfl | ⟨r₁, rfl⟩
    · rcases h2 with huv | ⟨i, hi⟩
      · exact absurd huv.symm h.huv
      · exact absurd hi.symm (h.hv_ng i i)
    · rcases h2 with hu | ⟨i, hgrid⟩
      · exact absurd hu.symm (h.hu_ng r₁ c)
      · injection hgrid with _ hr hc; subst hr; subst hc; simp
  have hcol_row : ∀ c r : Fin (q - 1), (arrCol q a c v ∩ arrRow q a leaf r u).card ≤ 1 := by
    intro c r
    refine (Finset.card_le_card (t := ({WitnessVert.grid a r c} : Finset (WitnessVert q))) ?_).trans (by simp)
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    simp only [arrCol, arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true] at h1 h2
    rcases h1 with rfl | ⟨r₁, rfl⟩
    · rcases h2 with huv | hlv | ⟨c₂, _, hc2⟩
      · exact absurd huv.symm h.huv
      · exact absurd hlv.symm (h.hleaf_nv r)
      · exact absurd hc2.symm (h.hv_ng r c₂)
    · rcases h2 with hu | hl | ⟨c₂, _, hgrid⟩
      · exact absurd hu.symm (h.hu_ng r₁ c)
      · exact absurd hl.symm (h.hleaf_ng r r₁ c)
      · injection hgrid with _ hr hc; subst hr; subst hc; simp
  have hdiag_row : ∀ r : Fin (q - 1), (arrDiag q a u ∩ arrRow q a leaf r u).card ≤ 1 := by
    intro r
    refine (Finset.card_le_card (t := ({u} : Finset (WitnessVert q))) ?_).trans (by simp)
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    simp only [arrDiag, arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true] at h1 h2
    rcases h1 with rfl | ⟨i, rfl⟩
    · simp
    · rcases h2 with hu | hl | ⟨c₂, hc2ne, hgrid⟩
      · exact absurd hu.symm (h.hu_ng i i)
      · exact absurd hl.symm (h.hleaf_ng r i i)
      · injection hgrid with _ hr hc; exact absurd (hc.trans hr.symm) hc2ne
  have hrow_row : ∀ r₁ r₂ : Fin (q - 1), r₁ ≠ r₂ →
      (arrRow q a leaf r₁ u ∩ arrRow q a leaf r₂ u).card ≤ 1 := by
    intro r₁ r₂ hrr
    refine (Finset.card_le_card (t := ({u} : Finset (WitnessVert q))) ?_).trans (by simp)
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      Finset.mem_erase, and_true] at h1 h2
    rcases h1 with rfl | rfl | ⟨c₁, _, rfl⟩
    · simp
    · rcases h2 with hu | hl | ⟨c₂, _, hg⟩
      · exact absurd hu (h.hleaf_nu r₁)
      · exact absurd (h.hleaf_inj hl) hrr
      · exact absurd hg.symm (h.hleaf_ng r₁ r₂ c₂)
    · rcases h2 with hu | hl | ⟨c₂, _, hgrid⟩
      · exact absurd hu.symm (h.hu_ng r₁ c₁)
      · exact absurd hl.symm (h.hleaf_ng r₂ r₁ c₁)
      · injection hgrid with _ hr _; exact absurd hr.symm hrr
  rcases hQ₁ with (⟨c₁, rfl⟩ | rfl) | ⟨r₁, rfl⟩ <;>
  rcases hQ₂ with (⟨c₂, rfl⟩ | rfl) | ⟨r₂, rfl⟩
  · exact hle1 _ _ (hcol_col c₁ c₂ fun hc => hne (by rw [hc]))
  · exact hle1 _ _ (hcol_diag c₁)
  · exact hle1 _ _ (hcol_row c₁ r₂)
  · exact hle1 _ _ (by rw [Finset.inter_comm]; exact hcol_diag c₂)
  · exact absurd rfl hne
  · exact hle1 _ _ (hdiag_row r₂)
  · exact hle1 _ _ (by rw [Finset.inter_comm]; exact hcol_row c₂ r₁)
  · exact hle1 _ _ (by rw [Finset.inter_comm]; exact hdiag_row r₁)
  · exact hle1 _ _ (hrow_row r₁ r₂ fun hr => hne (by rw [hr]))

lemma arrPos_biUnion_edges (h : ValidArray q a u v leaf) :
    (arrPos q a u v leaf).biUnion cliqueEdges =
      arrCommonEdges q a u v leaf ∪ arrStarEdges q u leaf := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_biUnion.mp he with ⟨Q, hQ, heQ⟩
    obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heQ).2
    have hxQ : x ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 (by simp)
    have hyQ : y ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 (by simp)
    simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hQ
    rcases hQ with (⟨c, rfl⟩ | rfl) | ⟨r, rfl⟩
    · simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxQ hyQ
      refine Finset.mem_union_left _ ?_
      rcases hxQ with rfl | ⟨r₁, rfl⟩ <;> rcases hyQ with rfl | ⟨r₂, rfl⟩
      · exact absurd rfl hxy
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(r₂, c), Finset.mem_univ _, ?_⟩)
        simp [Finset.pair_comm]
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(r₁, c), Finset.mem_univ _, ?_⟩)
        simp
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, pair_mem_cliqueEdges_iff.mpr ⟨?_, ?_, hxy⟩⟩
        · exact Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, rfl⟩
    · simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxQ hyQ
      refine Finset.mem_union_left _ ?_
      rcases hxQ with rfl | ⟨i₁, rfl⟩ <;> rcases hyQ with rfl | ⟨i₂, rfl⟩
      · exact absurd rfl hxy
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₂, i₂), Finset.mem_univ _, ?_⟩)
        simp [Finset.pair_comm]
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₁, i₁), Finset.mem_univ _, ?_⟩)
        simp
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine pair_mem_cliqueEdges_iff.mpr ⟨?_, ?_, hxy⟩
        · exact Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩
    · simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        Finset.mem_erase, and_true] at hxQ hyQ
      rcases hxQ with rfl | rfl | ⟨c₁, hc₁, rfl⟩ <;> rcases hyQ with rfl | rfl | ⟨c₂, hc₂, rfl⟩
      · exact absurd rfl hxy
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(r, c₂), Finset.mem_univ _, ?_⟩))
        simp [Finset.pair_comm]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Finset.pair_comm _ _⟩)
      · exact absurd rfl hxy
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, pair_mem_cliqueEdges_iff.mpr ⟨by simp, ?_, hxy⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c₂, Finset.mem_erase.mpr ⟨hc₂, Finset.mem_univ _⟩, rfl⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(r, c₁), Finset.mem_univ _, ?_⟩))
        simp
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, pair_mem_cliqueEdges_iff.mpr ⟨?_, by simp, hxy⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hc₁, Finset.mem_univ _⟩, rfl⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, pair_mem_cliqueEdges_iff.mpr ⟨?_, ?_, hxy⟩⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hc₁, Finset.mem_univ _⟩, rfl⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c₂, Finset.mem_erase.mpr ⟨hc₂, Finset.mem_univ _⟩, rfl⟩)
  · intro he
    rcases Finset.mem_union.mp he with hcom | hstar
    · rcases Finset.mem_union.mp hcom with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hec⟩
            refine Finset.mem_biUnion.mpr ⟨arrCol q a c v, ?_, ?_⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
            · exact mem_cliqueEdges_iff.mpr ⟨(mem_cliqueEdges_iff.mp hec).1.trans (Finset.subset_insert _ _), (mem_cliqueEdges_iff.mp hec).2⟩
          · refine Finset.mem_biUnion.mpr ⟨arrDiag q a u, ?_, ?_⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
            · exact mem_cliqueEdges_iff.mpr ⟨(mem_cliqueEdges_iff.mp h2).1.trans (Finset.subset_insert _ _), (mem_cliqueEdges_iff.mp h2).2⟩
        · rcases Finset.mem_biUnion.mp h3 with ⟨r, _, her⟩
          refine Finset.mem_biUnion.mpr ⟨arrRow q a leaf r u, ?_, ?_⟩
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
          · exact mem_cliqueEdges_iff.mpr ⟨(mem_cliqueEdges_iff.mp her).1.trans (Finset.subset_insert _ _), (mem_cliqueEdges_iff.mp her).2⟩
      · rcases Finset.mem_biUnion.mp h4 with ⟨⟨r, c⟩, _, hep⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hep
        rcases hep with rfl | rfl
        · by_cases hrc : r = c
          · subst hrc
            refine Finset.mem_biUnion.mpr ⟨arrDiag q a u, ?_, ?_⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
            · exact pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩),
                Finset.mem_insert_self _ _, (h.hu_ng r r).symm⟩
          · refine Finset.mem_biUnion.mpr ⟨arrRow q a leaf r u, ?_, ?_⟩
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
            · exact pair_mem_cliqueEdges_iff.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨Ne.symm hrc, Finset.mem_univ _⟩, rfl⟩)),
                Finset.mem_insert_self _ _, (h.hu_ng r c).symm⟩
        · refine Finset.mem_biUnion.mpr ⟨arrCol q a c v, ?_, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
          · exact pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩),
              Finset.mem_insert_self _ _, (h.hv_ng r c).symm⟩
    · rcases Finset.mem_image.mp hstar with ⟨r, _, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨arrRow q a leaf r u, ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
      · exact pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (h.hleaf_nu r).symm⟩

lemma arrCommonEdges_has_grid {e : Finset (WitnessVert q)}
    (he : e ∈ arrCommonEdges q a u v leaf) :
    ∃ r c : Fin (q - 1), WitnessVert.grid a r c ∈ e := by
  rcases Finset.mem_union.mp he with h123 | h4
  · rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hec⟩
        obtain ⟨x, _, _, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp hec).2
        rcases Finset.mem_image.mp ((mem_cliqueEdges_iff.mp hec).1 (by simp : x ∈ ({x, _} : Finset _))) with ⟨r, _, rfl⟩
        exact ⟨r, c, by simp⟩
      · obtain ⟨x, _, _, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp h2).2
        rcases Finset.mem_image.mp ((mem_cliqueEdges_iff.mp h2).1 (by simp : x ∈ ({x, _} : Finset _))) with ⟨i, _, rfl⟩
        exact ⟨i, i, by simp⟩
    · rcases Finset.mem_biUnion.mp h3 with ⟨r, _, her⟩
      obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp her).2
      have hx := (mem_cliqueEdges_iff.mp her).1 (by simp : x ∈ ({x, y} : Finset _))
      have hy := (mem_cliqueEdges_iff.mp her).1 (by simp : y ∈ ({x, y} : Finset _))
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
      rcases hx with rfl | ⟨c, _, rfl⟩
      · rcases hy with rfl | ⟨c, _, rfl⟩
        · exact absurd rfl hxy
        · exact ⟨r, c, by simp⟩
      · exact ⟨r, c, by simp⟩
  · rcases Finset.mem_biUnion.mp h4 with ⟨⟨r, c⟩, _, hep⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hep
    rcases hep with rfl | rfl <;> exact ⟨r, c, by simp⟩

lemma arrPos_card (h : ValidArray q a u v leaf) :
    (arrPos q a u v leaf).card = 2 * q - 1 := by
  have hd1 : Disjoint (Finset.univ.image fun c => arrCol q a c v) ({arrDiag q a u} : Finset _) := by
    rw [Finset.disjoint_right]; intro Q hQ hC
    rw [Finset.mem_singleton] at hQ; subst hQ
    rcases Finset.mem_image.mp hC with ⟨c, _, heq⟩
    have hv_in : v ∈ arrDiag q a u := heq ▸ Finset.mem_insert_self _ _
    simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv_in
    rcases hv_in with huv | ⟨i, hi⟩
    · exact h.huv huv.symm
    · exact h.hv_ng i i hi.symm
  have hd2 : Disjoint ((Finset.univ.image fun c => arrCol q a c v) ∪ {arrDiag q a u})
      (Finset.univ.image fun r => arrRow q a leaf r u) := by
    rw [Finset.disjoint_right]; intro Q hR hCD
    rcases Finset.mem_image.mp hR with ⟨r, _, rfl⟩
    have hl_in : leaf r ∈ arrRow q a leaf r u := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_union.mp hCD with hC | hD
    · rcases Finset.mem_image.mp hC with ⟨c, _, heq⟩
      rw [← heq] at hl_in
      simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hl_in
      rcases hl_in with hlv | ⟨r', hr'⟩
      · exact h.hleaf_nv r hlv
      · exact h.hleaf_ng r r' c hr'.symm
    · rw [Finset.mem_singleton] at hD; rw [hD] at hl_in
      simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hl_in
      rcases hl_in with hlu | ⟨i, hi⟩
      · exact h.hleaf_nu r hlu
      · exact h.hleaf_ng r i i hi.symm
  have hinj_col : Function.Injective (fun c : Fin (q - 1) => arrCol q a c v) := by
    intro c₁ c₂ heq
    dsimp only at heq
    have h0 : WitnessVert.grid a ⟨0, by have := h.hq; omega⟩ c₁ ∈ arrCol q a c₂ v :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by have := h.hq; omega⟩, Finset.mem_univ _, rfl⟩)
    simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0
    rcases h0 with hv | ⟨_, hg⟩
    · exact absurd hv.symm (h.hv_ng _ _)
    · injection hg with _ _ hc; exact hc.symm
  have hinj_row : Function.Injective (fun r : Fin (q - 1) => arrRow q a leaf r u) := by
    intro r₁ r₂ heq
    dsimp only at heq
    have hl : leaf r₁ ∈ arrRow q a leaf r₂ u :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hl
    rcases hl with hu | hll | ⟨c, _, hg⟩
    · exact absurd hu (h.hleaf_nu r₁)
    · exact h.hleaf_inj hll
    · exact absurd hg.symm (h.hleaf_ng r₁ r₂ c)
  rw [arrPos, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ hinj_col, Finset.card_singleton,
    Finset.card_image_of_injective _ hinj_row, Finset.card_univ, Fintype.card_fin]
  have := h.hq; omega

lemma arrPos_disjoint_swap (h : ValidArray q a u v leaf) :
    Disjoint (arrPos q a u v leaf) (arrPos q a v u leaf) := by
  rw [Finset.disjoint_left]; intro Q h1 h2
  simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at h1 h2
  have hu_not_col : ∀ c, u ∉ arrCol q a c v := by
    intro c hu; simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with huv | ⟨r, hr⟩; exact h.huv huv; exact h.hu_ng r c hr.symm
  have hv_not_diag : v ∉ arrDiag q a u := by
    intro hv; simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with hvu | ⟨i, hi⟩; exact h.huv hvu.symm; exact h.hv_ng i i hi.symm
  have hv_not_row : ∀ r, v ∉ arrRow q a leaf r u := by
    intro r hv; simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hv
    rcases hv with hvu | hlv | ⟨c, _, hc⟩
    · exact h.huv hvu.symm
    · exact h.hleaf_nv r hlv.symm
    · exact h.hv_ng r c hc.symm
  rcases h1 with (⟨c₁, rfl⟩ | rfl) | ⟨r₁, rfl⟩ <;>
  rcases h2 with (⟨c₂, heq⟩ | heq) | ⟨r₂, heq⟩
  · exact hu_not_col c₁ (heq ▸ Finset.mem_insert_self _ _)
  · exact hu_not_col c₁ (by
      have h0 : WitnessVert.grid a ⟨0, by have := h.hq; omega⟩ c₁ ∈ arrDiag q a v :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by have := h.hq; omega⟩, Finset.mem_univ _, rfl⟩)
      have h1' : WitnessVert.grid a ⟨1, by have := h.hq; omega⟩ c₁ ∈ arrDiag q a v :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨1, by have := h.hq; omega⟩, Finset.mem_univ _, rfl⟩)
      simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0 h1'
      rcases h0 with hv | ⟨i₀, hi₀⟩; · exact absurd hv.symm (h.hv_ng _ _)
      rcases h1' with hv | ⟨i₁, hi₁⟩; · exact absurd hv.symm (h.hv_ng _ _)
      injection hi₀ with _ hr0 hc0; injection hi₁ with _ hr1 hc1
      have hval : (0 : ℕ) = 1 := congrArg Fin.val (show (⟨0, by have := h.hq; omega⟩ : Fin (q - 1)) = ⟨1, by have := h.hq; omega⟩ by
        rw [← hr0, hc0, ← hc1, hr1])
      omega)
  · have hl : leaf r₂ ∈ arrCol q a c₁ v := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hl
    rcases hl with hlv | ⟨r', hr'⟩; exact h.hleaf_nv r₂ hlv; exact h.hleaf_ng r₂ r' c₁ hr'.symm
  · exact hv_not_diag (by
      have h0 : WitnessVert.grid a ⟨0, by have := h.hq; omega⟩ ⟨0, by have := h.hq; omega⟩ ∈ arrCol q a c₂ u :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by have := h.hq; omega⟩, Finset.mem_univ _, rfl⟩)
      have h1' : WitnessVert.grid a ⟨1, by have := h.hq; omega⟩ ⟨1, by have := h.hq; omega⟩ ∈ arrCol q a c₂ u :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨1, by have := h.hq; omega⟩, Finset.mem_univ _, rfl⟩)
      simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0 h1'
      rcases h0 with hu | ⟨_, hi₀⟩; · exact absurd hu.symm (h.hu_ng _ _)
      rcases h1' with hu | ⟨_, hi₁⟩; · exact absurd hu.symm (h.hu_ng _ _)
      injection hi₀ with _ _ hc0; injection hi₁ with _ _ hc1
      have hval : (0 : ℕ) = 1 := congrArg Fin.val (show (⟨0, by have := h.hq; omega⟩ : Fin (q - 1)) = ⟨1, by have := h.hq; omega⟩ from hc0.symm.trans hc1)
      omega)
  · exact hv_not_diag (heq ▸ Finset.mem_insert_self _ _)
  · exact hv_not_diag (heq ▸ Finset.mem_insert_self _ _)
  · have hl : leaf r₁ ∈ arrCol q a c₂ u := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hl
    rcases hl with hlu | ⟨r', hr'⟩; exact h.hleaf_nu r₁ hlu; exact h.hleaf_ng r₁ r' c₂ hr'.symm
  · exact hv_not_row r₁ (heq ▸ Finset.mem_insert_self _ _)
  · exact hv_not_row r₁ (heq ▸ Finset.mem_insert_self _ _)

lemma arrPos_has_twin (h : ValidArray q a u v leaf) {Q : Finset (WitnessVert q)}
    (hQ : Q ∈ arrPos q a u v leaf) :
    ∃ Q' ∈ arrPos q a v u leaf, (Q ∩ Q').card = q - 1 := by
  simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hQ
  rcases hQ with (⟨c, rfl⟩ | rfl) | ⟨r, rfl⟩
  · refine ⟨arrCol q a c u, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)), ?_⟩
    have hinter : arrCol q a c v ∩ arrCol q a c u = Finset.univ.image (fun r : Fin (q - 1) => WitnessVert.grid a r c) := by
      ext x; simp only [arrCol, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | ⟨r, rfl⟩, hu | ⟨r', hr'⟩⟩
        · exact absurd hu.symm h.huv
        · exact absurd hr'.symm (h.hv_ng r' c)
        · exact absurd hu.symm (h.hu_ng r c)
        · exact ⟨r, rfl⟩
      · rintro ⟨r, rfl⟩; exact ⟨Or.inr ⟨r, rfl⟩, Or.inr ⟨r, rfl⟩⟩
    rw [hinter, Finset.card_image_of_injective _ (fun _ _ heq => by injection heq), Finset.card_univ, Fintype.card_fin]
  · refine ⟨arrDiag q a v, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)), ?_⟩
    have hinter : arrDiag q a u ∩ arrDiag q a v = Finset.univ.image (fun i : Fin (q - 1) => WitnessVert.grid a i i) := by
      ext x; simp only [arrDiag, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | ⟨i, rfl⟩, hv | ⟨j, hj⟩⟩
        · exact absurd hv h.huv
        · exact absurd hj.symm (h.hu_ng j j)
        · exact absurd hv.symm (h.hv_ng i i)
        · exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Or.inr ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩⟩
    rw [hinter, Finset.card_image_of_injective _ (fun _ _ heq => by injection heq), Finset.card_univ, Fintype.card_fin]
  · refine ⟨arrRow q a leaf r v, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩), ?_⟩
    have hinter : arrRow q a leaf r u ∩ arrRow q a leaf r v =
        insert (leaf r) ((Finset.univ.erase r).image fun c : Fin (q - 1) => WitnessVert.grid a r c) := by
      ext x; simp only [arrRow, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨rfl | rfl | ⟨c, hc, rfl⟩, hv | hl | ⟨c', hc', hc'eq⟩⟩
        · exact absurd hv h.huv
        · exact absurd hl.symm (h.hleaf_nu r)
        · exact absurd hc'eq.symm (h.hu_ng r c')
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact absurd hv.symm (h.hv_ng r c)
        · exact absurd hl.symm (h.hleaf_ng r r c)
        · exact Or.inr ⟨c, hc, rfl⟩
      · rintro (rfl | ⟨c, hc, rfl⟩)
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inr ⟨c, hc, rfl⟩), Or.inr (Or.inr ⟨c, hc, rfl⟩)⟩
    have hlnot : leaf r ∉ (Finset.univ.erase r).image (fun c : Fin (q - 1) => WitnessVert.grid a r c) := by
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
      intro c hc; exact h.hleaf_ng r r c hc.2.symm
    rw [hinter, Finset.card_insert_of_notMem hlnot,
      Finset.card_image_of_injective _ (fun _ _ heq => by injection heq),
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have := h.hq; omega

lemma arrPos_connected_to_diag (h : ValidArray q a u v leaf) {T₁ T₂ : Finset (Finset (WitnessVert q))}
    (h1 : arrPos q a u v leaf ⊆ T₁) (h2 : arrPos q a v u leaf ⊆ T₂) :
    ∀ Q ∈ arrPos q a u v leaf ∪ arrPos q a v u leaf,
      Relation.ReflTransGen (cliqueAdj T₁ T₂) Q (arrDiag q a u) := by
  have hadj : ∀ {Q₁ Q₂ : Finset (WitnessVert q)}, Q₁ ∈ T₁ ∪ T₂ → Q₂ ∈ T₁ ∪ T₂ →
      ∀ x y : WitnessVert q, x ≠ y → x ∈ Q₁ → y ∈ Q₁ → x ∈ Q₂ → y ∈ Q₂ →
      cliqueAdj T₁ T₂ Q₁ Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂ x y hxy hx1 hy1 hx2 hy2
    exact ⟨hQ₁, hQ₂, Finset.not_disjoint_iff.mpr
      ⟨{x, y}, pair_mem_cliqueEdges_iff.mpr ⟨hx1, hy1, hxy⟩, pair_mem_cliqueEdges_iff.mpr ⟨hx2, hy2, hxy⟩⟩⟩
  have hmem_pos : ∀ {Q}, Q ∈ arrPos q a u v leaf → Q ∈ T₁ ∪ T₂ := fun hQ => Finset.mem_union_left _ (h1 hQ)
  have hmem_neg : ∀ {Q}, Q ∈ arrPos q a v u leaf → Q ∈ T₁ ∪ T₂ := fun hQ => Finset.mem_union_right _ (h2 hQ)
  have hdiag_pos : arrDiag q a u ∈ arrPos q a u v leaf :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hdiag_neg : arrDiag q a v ∈ arrPos q a v u leaf :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hcol_neg_to_diag : ∀ c : Fin (q - 1),
      Relation.ReflTransGen (cliqueAdj T₁ T₂) (arrCol q a c u) (arrDiag q a u) := by
    intro c
    have hcn : arrCol q a c u ∈ arrPos q a v u leaf :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
    exact Relation.ReflTransGen.single (hadj (hmem_neg hcn) (hmem_pos hdiag_pos)
      u (.grid a c c) (h.hu_ng c c)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)))
  have hcol_pos_to_diag : ∀ c : Fin (q - 1),
      Relation.ReflTransGen (cliqueAdj T₁ T₂) (arrCol q a c v) (arrDiag q a u) := by
    intro c
    have hcp : arrCol q a c v ∈ arrPos q a u v leaf :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
    have hcn : arrCol q a c u ∈ arrPos q a v u leaf :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
    let r0 : Fin (q - 1) := ⟨0, by have := h.hq; omega⟩
    let r1 : Fin (q - 1) := ⟨1, by have := h.hq; omega⟩
    have hr01 : WitnessVert.grid a r0 c ≠ WitnessVert.grid a r1 c := by
      intro heq; injection heq with _ hr _
      have hval : (0 : ℕ) = 1 := congrArg Fin.val hr
      omega
    exact (Relation.ReflTransGen.single (hadj (hmem_pos hcp) (hmem_neg hcn)
      (.grid a r0 c) (.grid a r1 c) hr01
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r1, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r1, Finset.mem_univ _, rfl⟩)))).trans (hcol_neg_to_diag c)
  have hrow_pos_to_diag : ∀ r : Fin (q - 1),
      Relation.ReflTransGen (cliqueAdj T₁ T₂) (arrRow q a leaf r u) (arrDiag q a u) := by
    intro r
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; have := h.hq; omega : 0 < (Finset.univ.erase r).card)
    have hrp : arrRow q a leaf r u ∈ arrPos q a u v leaf :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    have hcn : arrCol q a c u ∈ arrPos q a v u leaf :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
    exact (Relation.ReflTransGen.single (hadj (hmem_pos hrp) (hmem_neg hcn)
      u (.grid a r c) (h.hu_ng r c)
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩)))
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)))).trans (hcol_neg_to_diag c)
  have hrow_neg_to_diag : ∀ r : Fin (q - 1),
      Relation.ReflTransGen (cliqueAdj T₁ T₂) (arrRow q a leaf r v) (arrDiag q a u) := by
    intro r
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; have := h.hq; omega : 0 < (Finset.univ.erase r).card)
    have hrn : arrRow q a leaf r v ∈ arrPos q a v u leaf :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    have hrp : arrRow q a leaf r u ∈ arrPos q a u v leaf :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    exact (Relation.ReflTransGen.single (hadj (hmem_neg hrn) (hmem_pos hrp)
      (leaf r) (.grid a r c) (h.hleaf_ng r r c)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))))).trans (hrow_pos_to_diag r)
  have hdiag_neg_to_diag : Relation.ReflTransGen (cliqueAdj T₁ T₂) (arrDiag q a v) (arrDiag q a u) := by
    let i0 : Fin (q - 1) := ⟨0, by have := h.hq; omega⟩
    let i1 : Fin (q - 1) := ⟨1, by have := h.hq; omega⟩
    have hi01 : WitnessVert.grid a i0 i0 ≠ WitnessVert.grid a i1 i1 := by
      intro heq; injection heq with _ hr _
      have hval : (0 : ℕ) = 1 := congrArg Fin.val hr
      omega
    exact Relation.ReflTransGen.single (hadj (hmem_neg hdiag_neg) (hmem_pos hdiag_pos)
      (.grid a i0 i0) (.grid a i1 i1) hi01
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i1, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i1, Finset.mem_univ _, rfl⟩)))
  intro Q hQ
  rcases Finset.mem_union.mp hQ with hp | hn
  · simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hp
    rcases hp with (⟨c, rfl⟩ | rfl) | ⟨r, rfl⟩
    · exact hcol_pos_to_diag c
    · exact Relation.ReflTransGen.refl
    · exact hrow_pos_to_diag r
  · simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hn
    rcases hn with (⟨c, rfl⟩ | rfl) | ⟨r, rfl⟩
    · exact hcol_neg_to_diag c
    · exact hdiag_neg_to_diag
    · exact hrow_neg_to_diag r

end StarArray

/-! ### Part 4: Full Parametric Two-Star-Array Mixed Trade (`q ≥ 4`) -/

def leaf1 (q : ℕ) (i : Fin (q - 1)) : WitnessVert q :=
  if h : i.val < q - 2 then .core ⟨i.val, h⟩ else .y2

def leaf2 (q : ℕ) (i : Fin (q - 1)) : WitnessVert q :=
  if h : i.val < q - 2 then .core ⟨i.val, h⟩ else .x1

def resA0 (q : ℕ) : Finset (WitnessVert q) :=
  insert .x1 (insert .x2 (Finset.univ.image WitnessVert.core))

def resB0 (q : ℕ) : Finset (WitnessVert q) :=
  insert .y1 (insert .y2 (Finset.univ.image WitnessVert.core))

def witnessT1 (q : ℕ) : Finset (Finset (WitnessVert q)) :=
  insert (resA0 q) (arrPos q false .y1 .x1 (leaf1 q) ∪ arrPos q true .y2 .x2 (leaf2 q))

def witnessT2 (q : ℕ) : Finset (Finset (WitnessVert q)) :=
  insert (resB0 q) (arrPos q false .x1 .y1 (leaf1 q) ∪ arrPos q true .x2 .y2 (leaf2 q))

lemma validArray1 {q : ℕ} (hq : 4 ≤ q) : ValidArray q false .y1 .x1 (leaf1 q) := by
  refine ⟨hq, (fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_, ?_, ?_, ?_⟩
  · intro i r c h; unfold leaf1 at h; split_ifs at h
  · intro i h; unfold leaf1 at h; split_ifs at h
  · intro i h; unfold leaf1 at h; split_ifs at h
  · intro i j heq; unfold leaf1 at heq; split_ifs at heq with hi hj
    · injection heq with hfin
      exact Fin.ext (congrArg (fun x : Fin (q - 2) => x.val) hfin)
    · exact Fin.ext (by omega)

lemma validArray2 {q : ℕ} (hq : 4 ≤ q) : ValidArray q true .y2 .x2 (leaf2 q) := by
  refine ⟨hq, (fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_, ?_, ?_, ?_⟩
  · intro i r c h; unfold leaf2 at h; split_ifs at h
  · intro i h; unfold leaf2 at h; split_ifs at h
  · intro i h; unfold leaf2 at h; split_ifs at h
  · intro i j heq; unfold leaf2 at heq; split_ifs at heq with hi hj
    · injection heq with hfin
      exact Fin.ext (congrArg (fun x : Fin (q - 2) => x.val) hfin)
    · exact Fin.ext (by omega)

/-- Parametric mixed-trade witness theorem on `WitnessVert q` for all `q ≥ 4`. -/
theorem witness_trade_properties {q : ℕ} (hq : 4 ≤ q) :
    ∃ E : Finset (Finset (WitnessVert q)),
      IsClosedKqTrade q (witnessT1 q) (witnessT2 q) ∧
      IsKqDecomp q E (witnessT1 q) ∧
      IsKqDecomp q E (witnessT2 q) ∧
      IsEdgeConnected (witnessT1 q) (witnessT2 q) ∧
      (witnessT1 q \ (((witnessT1 q ×ˢ witnessT2 q).filter
        (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst)).card = 1 ∧
      (vertsOf E).card = q + 2 + 2 * (q - 1) ^ 2 ∧
      E.card = (4 * q - 1) * q.choose 2 := by
  have hv1 := validArray1 hq
  have hv2 := validArray2 hq
  set P1 := arrPos q false .y1 .x1 (leaf1 q)
  set N1 := arrPos q false .x1 .y1 (leaf1 q)
  set P2 := arrPos q true .y2 .x2 (leaf2 q)
  set N2 := arrPos q true .x2 .y2 (leaf2 q)
  have hno_grid_A0 : ∀ a r c, WitnessVert.grid a r c ∉ resA0 q := by
    intro a r c h; simp only [resA0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | h | ⟨_, h⟩ <;> cases h
  have hno_grid_B0 : ∀ a r c, WitnessVert.grid a r c ∉ resB0 q := by
    intro a r c h; simp only [resB0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | h | ⟨_, h⟩ <;> cases h
  have hno_grid_star : ∀ (u : WitnessVert q) (leaf : Fin (q - 1) → WitnessVert q),
      (∀ a r c, u ≠ .grid a r c) → (∀ i a r c, leaf i ≠ .grid a r c) →
      ∀ e ∈ arrStarEdges q u leaf, ∀ a r c, WitnessVert.grid a r c ∉ e := by
    intro u leaf hu hl e he a r c hmem
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hu a r c h.symm
    · exact hl i a r c h.symm
  have hno_grid_P1_true : ∀ Q ∈ P1, ∀ r c, WitnessVert.grid true r c ∉ Q := by
    intro Q hQ r c hmem
    simp only [P1, arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hQ
    rcases hQ with (⟨c', rfl⟩ | rfl) | ⟨r', rfl⟩
    · simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rcases hmem with h | h | ⟨_, _, h⟩
      · cases h
      · unfold leaf1 at h; split_ifs at h
      · cases h
  have hno_grid_N1_true : ∀ Q ∈ N1, ∀ r c, WitnessVert.grid true r c ∉ Q := by
    intro Q hQ r c hmem
    simp only [N1, arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hQ
    rcases hQ with (⟨c', rfl⟩ | rfl) | ⟨r', rfl⟩
    · simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rcases hmem with h | h | ⟨_, _, h⟩
      · cases h
      · unfold leaf1 at h; split_ifs at h
      · cases h
  have hno_grid_P2_false : ∀ Q ∈ P2, ∀ r c, WitnessVert.grid false r c ∉ Q := by
    intro Q hQ r c hmem
    simp only [P2, arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hQ
    rcases hQ with (⟨c', rfl⟩ | rfl) | ⟨r', rfl⟩
    · simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rcases hmem with h | h | ⟨_, _, h⟩
      · cases h
      · unfold leaf2 at h; split_ifs at h
      · cases h
  have hno_grid_N2_false : ∀ Q ∈ N2, ∀ r c, WitnessVert.grid false r c ∉ Q := by
    intro Q hQ r c hmem
    simp only [N2, arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hQ
    rcases hQ with (⟨c', rfl⟩ | rfl) | ⟨r', rfl⟩
    · simp only [arrCol, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrDiag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> cases h
    · simp only [arrRow, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rcases hmem with h | h | ⟨_, _, h⟩
      · cases h
      · unfold leaf2 at h; split_ifs at h
      · cases h
  have hhas_grid : ∀ (a : Bool) (u v : WitnessVert q) (leaf : Fin (q - 1) → WitnessVert q),
      ∀ Q ∈ arrPos q a u v leaf, ∃ r c : Fin (q - 1), WitnessVert.grid a r c ∈ Q := by
    intro a u v leaf Q hQ
    simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hQ
    rcases hQ with (⟨c, rfl⟩ | rfl) | ⟨r, rfl⟩
    · exact ⟨⟨0, by omega⟩, c, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)⟩
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega : 0 < (Finset.univ.erase r).card)
      exact ⟨r, c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))⟩
  -- Helper: non-grid edges of `resA0`, `star1`, `star2` (and their `T₂` counterparts)
  have hA0_card : (resA0 q).card = q := by
    have hx2 : WitnessVert.x2 ∉ (Finset.univ.image (WitnessVert.core (q := q))) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro i h; cases h
    have hx1 : WitnessVert.x1 ∉ insert .x2 (Finset.univ.image (WitnessVert.core (q := q))) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨(fun h => by cases h), fun i h => by cases h⟩
    rw [resA0, Finset.card_insert_of_notMem hx1, Finset.card_insert_of_notMem hx2,
      Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
    omega
  have hB0_card : (resB0 q).card = q := by
    have hy2 : WitnessVert.y2 ∉ (Finset.univ.image (WitnessVert.core (q := q))) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro i h; cases h
    have hy1 : WitnessVert.y1 ∉ insert .y2 (Finset.univ.image (WitnessVert.core (q := q))) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨(fun h => by cases h), fun i h => by cases h⟩
    rw [resB0, Finset.card_insert_of_notMem hy1, Finset.card_insert_of_notMem hy2,
      Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]
    omega
  -- Common edge set `E := (witnessT1 q).biUnion cliqueEdges`
  set E := (witnessT1 q).biUnion cliqueEdges
  -- Check pairwise edge-disjointness of `T₁` and `T₂`, and `T₁.biUnion cliqueEdges = T₂.biUnion cliqueEdges`!
  have hE_P1 := arrPos_biUnion_edges hv1
  have hE_N1 : N1.biUnion cliqueEdges = arrCommonEdges q false .y1 .x1 (leaf1 q) ∪ arrStarEdges q .x1 (leaf1 q) := by
    rw [arrPos_biUnion_edges hv1.swap, arrCommonEdges_swap]
  have hE_P2 := arrPos_biUnion_edges hv2
  have hE_N2 : N2.biUnion cliqueEdges = arrCommonEdges q true .y2 .x2 (leaf2 q) ∪ arrStarEdges q .x2 (leaf2 q) := by
    rw [arrPos_biUnion_edges hv2.swap, arrCommonEdges_swap]
  -- Disjointness between the 3 families on `T₁` (and on `T₂`):
  have hdisj_A0_P1 : Disjoint (cliqueEdges (resA0 q)) (P1.biUnion cliqueEdges) := by
    rw [hE_P1, Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      exact hno_grid_A0 false r c ((mem_cliqueEdges_iff.mp he1).1 hrc)
    · rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨i, _, rfl⟩
      have hy1 : WitnessVert.y1 ∈ resA0 q := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      simp only [resA0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy1
      rcases hy1 with h | h | ⟨_, h⟩ <;> cases h
  have hdisj_A0_P2 : Disjoint (cliqueEdges (resA0 q)) (P2.biUnion cliqueEdges) := by
    rw [hE_P2, Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      exact hno_grid_A0 true r c ((mem_cliqueEdges_iff.mp he1).1 hrc)
    · rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨i, _, rfl⟩
      have hy2 : WitnessVert.y2 ∈ resA0 q := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      simp only [resA0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy2
      rcases hy2 with h | h | ⟨_, h⟩ <;> cases h
  have hdisj_P1_P2 : Disjoint (P1.biUnion cliqueEdges) (P2.biUnion cliqueEdges) := by
    rw [hE_P1, hE_P2, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      have he1' : e ∈ P1.biUnion cliqueEdges := by rw [hE_P1]; exact Finset.mem_union_left _ he1
      rcases Finset.mem_biUnion.mp he1' with ⟨Q, hQ, heQ⟩
      exact hno_grid_P1_true Q hQ r c ((mem_cliqueEdges_iff.mp heQ).1 hrc)
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he1
      exact hno_grid_star .y2 (leaf2 q) (fun _ _ _ h => by cases h)
        (fun i _ _ _ h => by unfold leaf2 at h; split_ifs at h) e he2 false r c hrc
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      exact hno_grid_star .y1 (leaf1 q) (fun _ _ _ h => by cases h)
        (fun i _ _ _ h => by unfold leaf1 at h; split_ifs at h) e he1 true r c hrc
    · rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, heq⟩
      have hy1 : WitnessVert.y1 ∈ ({WitnessVert.y2, leaf2 q j} : Finset (WitnessVert q)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hy1 with h | h
      · cases h
      · unfold leaf2 at h; split_ifs at h
  have hdisj_B0_N1 : Disjoint (cliqueEdges (resB0 q)) (N1.biUnion cliqueEdges) := by
    rw [hE_N1, Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      exact hno_grid_B0 false r c ((mem_cliqueEdges_iff.mp he1).1 hrc)
    · rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨i, _, rfl⟩
      have hx1 : WitnessVert.x1 ∈ resB0 q := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      simp only [resB0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx1
      rcases hx1 with h | h | ⟨_, h⟩ <;> cases h
  have hdisj_B0_N2 : Disjoint (cliqueEdges (resB0 q)) (N2.biUnion cliqueEdges) := by
    rw [hE_N2, Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      exact hno_grid_B0 true r c ((mem_cliqueEdges_iff.mp he1).1 hrc)
    · rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨i, _, rfl⟩
      have hx2 : WitnessVert.x2 ∈ resB0 q := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      simp only [resB0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx2
      rcases hx2 with h | h | ⟨_, h⟩ <;> cases h
  have hdisj_N1_N2 : Disjoint (N1.biUnion cliqueEdges) (N2.biUnion cliqueEdges) := by
    rw [hE_N1, hE_N2, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      have he1' : e ∈ N1.biUnion cliqueEdges := by rw [hE_N1]; exact Finset.mem_union_left _ he1
      rcases Finset.mem_biUnion.mp he1' with ⟨Q, hQ, heQ⟩
      exact hno_grid_N1_true Q hQ r c ((mem_cliqueEdges_iff.mp heQ).1 hrc)
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he1
      exact hno_grid_star .x2 (leaf2 q) (fun _ _ _ h => by cases h)
        (fun i _ _ _ h => by unfold leaf2 at h; split_ifs at h) e he2 false r c hrc
    · rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨r, c, hrc⟩ := arrCommonEdges_has_grid he2
      exact hno_grid_star .x1 (leaf1 q) (fun _ _ _ h => by cases h)
        (fun i _ _ _ h => by unfold leaf1 at h; split_ifs at h) e he1 true r c hrc
    · rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, heq⟩
      have hx2 : WitnessVert.x2 ∈ ({WitnessVert.x1, leaf1 q i} : Finset (WitnessVert q)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with h | h
      · cases h
      · unfold leaf1 at h; split_ifs at h
  -- Equality of non-grid edge unions on `T₁` and `T₂`!
  have hnongrid_eq :
      cliqueEdges (resA0 q) ∪ arrStarEdges q .y1 (leaf1 q) ∪ arrStarEdges q .y2 (leaf2 q) =
      cliqueEdges (resB0 q) ∪ arrStarEdges q .x1 (leaf1 q) ∪ arrStarEdges q .x2 (leaf2 q) := by
    have hstar1_y : ∀ x : WitnessVert q, ({WitnessVert.y1, x} : Finset _) ∈ arrStarEdges q .y1 (leaf1 q) ↔
        x = .y2 ∨ ∃ i : Fin (q - 2), x = .core i := by
      intro x; simp only [arrStarEdges, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hmem : leaf1 q i ∈ ({WitnessVert.y1, x} : Finset _) := by rw [← hi]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hne : leaf1 q i ≠ .y1 := hv1.hleaf_nu i
        have hxeq : x = leaf1 q i := (hmem.resolve_left hne).symm
        rw [hxeq]; unfold leaf1; split_ifs with hlt
        · exact Or.inr ⟨⟨i.val, hlt⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨⟨q - 2, by omega⟩, ?_⟩
          unfold leaf1; simp
        · refine ⟨⟨i.val, by omega⟩, ?_⟩
          unfold leaf1; simp [i.isLt]
    have hstar1_x : ∀ x : WitnessVert q, ({WitnessVert.x1, x} : Finset _) ∈ arrStarEdges q .x1 (leaf1 q) ↔
        x = .y2 ∨ ∃ i : Fin (q - 2), x = .core i := by
      intro x; simp only [arrStarEdges, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hmem : leaf1 q i ∈ ({WitnessVert.x1, x} : Finset _) := by rw [← hi]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hne : leaf1 q i ≠ .x1 := hv1.hleaf_nv i
        have hxeq : x = leaf1 q i := (hmem.resolve_left hne).symm
        rw [hxeq]; unfold leaf1; split_ifs with hlt
        · exact Or.inr ⟨⟨i.val, hlt⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨⟨q - 2, by omega⟩, ?_⟩; unfold leaf1; simp
        · refine ⟨⟨i.val, by omega⟩, ?_⟩; unfold leaf1; simp [i.isLt]
    have hstar2_y : ∀ x : WitnessVert q, ({WitnessVert.y2, x} : Finset _) ∈ arrStarEdges q .y2 (leaf2 q) ↔
        x = .x1 ∨ ∃ i : Fin (q - 2), x = .core i := by
      intro x; simp only [arrStarEdges, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hmem : leaf2 q i ∈ ({WitnessVert.y2, x} : Finset _) := by rw [← hi]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hne : leaf2 q i ≠ .y2 := hv2.hleaf_nu i
        have hxeq : x = leaf2 q i := (hmem.resolve_left hne).symm
        rw [hxeq]; unfold leaf2; split_ifs with hlt
        · exact Or.inr ⟨⟨i.val, hlt⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨⟨q - 2, by omega⟩, ?_⟩; unfold leaf2; simp
        · refine ⟨⟨i.val, by omega⟩, ?_⟩; unfold leaf2; simp [i.isLt]
    have hstar2_x : ∀ x : WitnessVert q, ({WitnessVert.x2, x} : Finset _) ∈ arrStarEdges q .x2 (leaf2 q) ↔
        x = .x1 ∨ ∃ i : Fin (q - 2), x = .core i := by
      intro x; simp only [arrStarEdges, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hmem : leaf2 q i ∈ ({WitnessVert.x2, x} : Finset _) := by rw [← hi]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hne : leaf2 q i ≠ .x2 := hv2.hleaf_nv i
        have hxeq : x = leaf2 q i := (hmem.resolve_left hne).symm
        rw [hxeq]; unfold leaf2; split_ifs with hlt
        · exact Or.inr ⟨⟨i.val, hlt⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨⟨q - 2, by omega⟩, ?_⟩; unfold leaf2; simp
        · refine ⟨⟨i.val, by omega⟩, ?_⟩; unfold leaf2; simp [i.isLt]
    ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp he with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp h1).2
          have ha := (mem_cliqueEdges_iff.mp h1).1 (by simp : a ∈ ({a, b} : Finset _))
          have hb := (mem_cliqueEdges_iff.mp h1).1 (by simp : b ∈ ({a, b} : Finset _))
          simp only [resA0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
          rcases ha with rfl | rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | rfl | ⟨j, rfl⟩
          · exact absurd rfl hab
          · exact Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar2_x .x1).mpr (Or.inl rfl))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hstar1_x (.core j)).mpr (Or.inr ⟨j, rfl⟩)))
          · exact Finset.mem_union_right _ ((hstar2_x .x1).mpr (Or.inl rfl))
          · exact absurd rfl hab
          · exact Finset.mem_union_right _ ((hstar2_x (.core j)).mpr (Or.inr ⟨j, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar1_x (.core i)).mpr (Or.inr ⟨i, rfl⟩)))
          · exact Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar2_x (.core i)).mpr (Or.inr ⟨i, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (pair_mem_cliqueEdges_iff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)),
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), hab⟩))
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
          have hmem := (hstar1_y (leaf1 q i)).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rcases hmem with hl | ⟨j, hl⟩ <;> rw [hl]
          · exact pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun h => by cases h⟩
          · exact pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), by intro h; cases h⟩
      · rcases Finset.mem_image.mp h3 with ⟨i, _, rfl⟩
        have hmem := (hstar2_y (leaf2 q i)).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        rcases hmem with hl | ⟨j, hl⟩ <;> rw [hl]
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar1_x .y2).mpr (Or.inl rfl)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (pair_mem_cliqueEdges_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
             Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), by intro h; cases h⟩))
    · intro he
      rcases Finset.mem_union.mp he with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp h1).2
          have ha := (mem_cliqueEdges_iff.mp h1).1 (by simp : a ∈ ({a, b} : Finset _))
          have hb := (mem_cliqueEdges_iff.mp h1).1 (by simp : b ∈ ({a, b} : Finset _))
          simp only [resB0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
          rcases ha with rfl | rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | rfl | ⟨j, rfl⟩
          · exact absurd rfl hab
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hstar1_y .y2).mpr (Or.inl rfl)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hstar1_y (.core j)).mpr (Or.inr ⟨j, rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar1_y .y2).mpr (Or.inl rfl)))
          · exact absurd rfl hab
          · exact Finset.mem_union_right _ ((hstar2_y (.core j)).mpr (Or.inr ⟨j, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar1_y (.core i)).mpr (Or.inr ⟨i, rfl⟩)))
          · exact Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar2_y (.core i)).mpr (Or.inr ⟨i, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (pair_mem_cliqueEdges_iff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)),
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), hab⟩))
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
          have hmem := (hstar1_x (leaf1 q i)).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          rcases hmem with hl | ⟨j, hl⟩ <;> rw [hl]
          · exact Finset.mem_union_right _ (by rw [Finset.pair_comm]; exact (hstar2_y .x1).mpr (Or.inl rfl))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (pair_mem_cliqueEdges_iff.mpr
              ⟨Finset.mem_insert_self _ _,
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), by intro h; cases h⟩))
      · rcases Finset.mem_image.mp h3 with ⟨i, _, rfl⟩
        have hmem := (hstar2_x (leaf2 q i)).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rcases hmem with hl | ⟨j, hl⟩ <;> rw [hl]
        · exact pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _, fun h => by cases h⟩
        · exact pair_mem_cliqueEdges_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), by intro h; cases h⟩
  have hE_eq : (witnessT2 q).biUnion cliqueEdges = E := by
    have hunion5 : ∀ (A B C D F : Finset (Finset (WitnessVert q))),
        A ∪ (B ∪ C ∪ (D ∪ F)) = (A ∪ C ∪ F) ∪ B ∪ D := by
      intro A B C D F; ext x; simp only [Finset.mem_union]; tauto
    have h1 : E = (cliqueEdges (resA0 q) ∪ arrStarEdges q .y1 (leaf1 q) ∪ arrStarEdges q .y2 (leaf2 q)) ∪
        arrCommonEdges q false .y1 .x1 (leaf1 q) ∪ arrCommonEdges q true .y2 .x2 (leaf2 q) := by
      change (insert (resA0 q) (P1 ∪ P2)).biUnion cliqueEdges = _
      rw [Finset.biUnion_insert, Finset.union_biUnion, hE_P1, hE_P2]
      exact hunion5 _ _ _ _ _
    have h2 : (witnessT2 q).biUnion cliqueEdges =
        (cliqueEdges (resB0 q) ∪ arrStarEdges q .x1 (leaf1 q) ∪ arrStarEdges q .x2 (leaf2 q)) ∪
        arrCommonEdges q false .y1 .x1 (leaf1 q) ∪ arrCommonEdges q true .y2 .x2 (leaf2 q) := by
      change (insert (resB0 q) (N1 ∪ N2)).biUnion cliqueEdges = _
      rw [Finset.biUnion_insert, Finset.union_biUnion, hE_N1, hE_N2]
      exact hunion5 _ _ _ _ _
    rw [h2, ← hnongrid_eq, ← h1]
  have hDecomp1 : IsKqDecomp q E (witnessT1 q) := by
    refine ⟨?_, rfl, ?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | h12
      · exact hA0_card
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact arrPos_card_q hv1 Q h1
        · exact arrPos_card_q hv2 Q h2
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_insert.mp hQ₁ with rfl | h12 <;>
      rcases Finset.mem_insert.mp hQ₂ with rfl | h34
      · exact absurd rfl hne
      · rcases Finset.mem_union.mp h34 with h1 | h2
        · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h1) hdisj_A0_P1
        · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h2) hdisj_A0_P2
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h1) hdisj_A0_P1).symm
        · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h2) hdisj_A0_P2).symm
      · rcases Finset.mem_union.mp h12 with h1 | h2 <;> rcases Finset.mem_union.mp h34 with h3 | h4
        · exact arrPos_edge_disj hv1 Q₁ h1 Q₂ h3 hne
        · exact Disjoint.mono (Finset.subset_biUnion_of_mem cliqueEdges h1) (Finset.subset_biUnion_of_mem cliqueEdges h4) hdisj_P1_P2
        · exact (Disjoint.mono (Finset.subset_biUnion_of_mem cliqueEdges h3) (Finset.subset_biUnion_of_mem cliqueEdges h2) hdisj_P1_P2).symm
        · exact arrPos_edge_disj hv2 Q₁ h2 Q₂ h4 hne
  have hDecomp2 : IsKqDecomp q E (witnessT2 q) := by
    refine ⟨?_, hE_eq, ?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | h12
      · exact hB0_card
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact arrPos_card_q hv1.swap Q h1
        · exact arrPos_card_q hv2.swap Q h2
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_insert.mp hQ₁ with rfl | h12 <;>
      rcases Finset.mem_insert.mp hQ₂ with rfl | h34
      · exact absurd rfl hne
      · rcases Finset.mem_union.mp h34 with h1 | h2
        · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h1) hdisj_B0_N1
        · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h2) hdisj_B0_N2
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h1) hdisj_B0_N1).symm
        · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem cliqueEdges h2) hdisj_B0_N2).symm
      · rcases Finset.mem_union.mp h12 with h1 | h2 <;> rcases Finset.mem_union.mp h34 with h3 | h4
        · exact arrPos_edge_disj hv1.swap Q₁ h1 Q₂ h3 hne
        · exact Disjoint.mono (Finset.subset_biUnion_of_mem cliqueEdges h1) (Finset.subset_biUnion_of_mem cliqueEdges h4) hdisj_N1_N2
        · exact (Disjoint.mono (Finset.subset_biUnion_of_mem cliqueEdges h3) (Finset.subset_biUnion_of_mem cliqueEdges h2) hdisj_N1_N2).symm
        · exact arrPos_edge_disj hv2.swap Q₁ h2 Q₂ h4 hne
  have hdisjT : Disjoint (witnessT1 q) (witnessT2 q) := by
    rw [Finset.disjoint_left]; intro Q h1 h2
    rcases Finset.mem_insert.mp h1 with rfl | h12 <;> rcases Finset.mem_insert.mp h2 with heq | h34
    · have hx1 : WitnessVert.x1 ∈ resB0 q := heq ▸ Finset.mem_insert_self _ _
      simp only [resB0, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx1
      rcases hx1 with h | h | ⟨_, h⟩ <;> cases h
    · rcases Finset.mem_union.mp h34 with hN1 | hN2
      · obtain ⟨r, c, hrc⟩ := hhas_grid false .x1 .y1 (leaf1 q) (resA0 q) hN1
        exact hno_grid_A0 false r c hrc
      · obtain ⟨r, c, hrc⟩ := hhas_grid true .x2 .y2 (leaf2 q) (resA0 q) hN2
        exact hno_grid_A0 true r c hrc
    · rcases Finset.mem_union.mp h12 with hP1 | hP2
      · obtain ⟨r, c, hrc⟩ := hhas_grid false .y1 .x1 (leaf1 q) Q hP1
        exact hno_grid_B0 false r c (heq ▸ hrc)
      · obtain ⟨r, c, hrc⟩ := hhas_grid true .y2 .x2 (leaf2 q) Q hP2
        exact hno_grid_B0 true r c (heq ▸ hrc)
    · rcases Finset.mem_union.mp h12 with hP1 | hP2 <;> rcases Finset.mem_union.mp h34 with hN1 | hN2
      · exact Finset.disjoint_left.mp (arrPos_disjoint_swap hv1) hP1 hN1
      · obtain ⟨r, c, hrc⟩ := hhas_grid true .x2 .y2 (leaf2 q) Q hN2
        exact hno_grid_P1_true Q hP1 r c hrc
      · obtain ⟨r, c, hrc⟩ := hhas_grid false .x1 .y1 (leaf1 q) Q hN1
        exact hno_grid_P2_false Q hP2 r c hrc
      · exact Finset.disjoint_left.mp (arrPos_disjoint_swap hv2) hP2 hN2
  have hTrade : IsClosedKqTrade q (witnessT1 q) (witnessT2 q) :=
    ⟨⟨resA0 q, Finset.mem_insert_self _ _⟩, hdisjT, E, hDecomp1, hDecomp2⟩
  -- Edge-connectedness: every block connects to `resA0 q`!
  have hconn : IsEdgeConnected (witnessT1 q) (witnessT2 q) := by
    have hadj : ∀ {Q₁ Q₂ : Finset (WitnessVert q)}, Q₁ ∈ witnessT1 q ∪ witnessT2 q → Q₂ ∈ witnessT1 q ∪ witnessT2 q →
        ∀ x y : WitnessVert q, x ≠ y → x ∈ Q₁ → y ∈ Q₁ → x ∈ Q₂ → y ∈ Q₂ →
        cliqueAdj (witnessT1 q) (witnessT2 q) Q₁ Q₂ := fun hQ₁ hQ₂ x y hxy hx1 hy1 hx2 hy2 =>
      ⟨hQ₁, hQ₂, Finset.not_disjoint_iff.mpr
        ⟨{x, y}, pair_mem_cliqueEdges_iff.mpr ⟨hx1, hy1, hxy⟩, pair_mem_cliqueEdges_iff.mpr ⟨hx2, hy2, hxy⟩⟩⟩
    have hA0_mem : resA0 q ∈ witnessT1 q ∪ witnessT2 q := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hB0_mem : resB0 q ∈ witnessT1 q ∪ witnessT2 q := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hB0_A0 : Relation.ReflTransGen (cliqueAdj (witnessT1 q) (witnessT2 q)) (resB0 q) (resA0 q) := by
      let c0 : Fin (q - 2) := ⟨0, by omega⟩
      let c1 : Fin (q - 2) := ⟨1, by omega⟩
      have hc01 : WitnessVert.core c0 ≠ WitnessVert.core c1 := by
        intro h; injection h with h'; have hval : (0 : ℕ) = 1 := congrArg Fin.val h'; omega
      exact Relation.ReflTransGen.single (hadj hB0_mem hA0_mem (.core c0) (.core c1) hc01
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c0, Finset.mem_univ _, rfl⟩)))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c1, Finset.mem_univ _, rfl⟩)))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c0, Finset.mem_univ _, rfl⟩)))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c1, Finset.mem_univ _, rfl⟩))))
    have hP1_sub : P1 ⊆ witnessT1 q := fun Q hQ => Finset.mem_insert_of_mem (Finset.mem_union_left _ hQ)
    have hN1_sub : N1 ⊆ witnessT2 q := fun Q hQ => Finset.mem_insert_of_mem (Finset.mem_union_left _ hQ)
    have hP2_sub : P2 ⊆ witnessT1 q := fun Q hQ => Finset.mem_insert_of_mem (Finset.mem_union_right _ hQ)
    have hN2_sub : N2 ⊆ witnessT2 q := fun Q hQ => Finset.mem_insert_of_mem (Finset.mem_union_right _ hQ)
    have hsymm : ∀ {Q₁ Q₂}, Relation.ReflTransGen (cliqueAdj (witnessT1 q) (witnessT2 q)) Q₁ Q₂ →
        Relation.ReflTransGen (cliqueAdj (witnessT1 q) (witnessT2 q)) Q₂ Q₁ := by
      intro Q₁ Q₂ h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact (Relation.ReflTransGen.single (cliqueAdj_symm hstep)).trans ih
    have hdiag1_A0 : Relation.ReflTransGen (cliqueAdj (witnessT1 q) (witnessT2 q)) (arrDiag q false .y1) (resA0 q) := by
      let r0 : Fin (q - 1) := ⟨0, by omega⟩
      have hr0_mem : arrRow q false (leaf1 q) r0 .y1 ∈ P1 ∪ N1 :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩))
      have hdiag_to_r0 := hsymm (arrPos_connected_to_diag hv1 hP1_sub hN1_sub _ hr0_mem)
      have hl0 : leaf1 q r0 = .core ⟨0, by omega⟩ := by unfold leaf1; simp [r0, show (0 : ℕ) < q - 2 by omega]
      have hr0_B0 : cliqueAdj (witnessT1 q) (witnessT2 q) (arrRow q false (leaf1 q) r0 .y1) (resB0 q) :=
        hadj (Finset.mem_union_left _ (hP1_sub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩))))
          hB0_mem .y1 (.core ⟨0, by omega⟩) (by intro h; cases h)
          (Finset.mem_insert_self _ _)
          (by rw [← hl0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)))
      exact hdiag_to_r0.trans ((Relation.ReflTransGen.single hr0_B0).trans hB0_A0)
    have hdiag2_A0 : Relation.ReflTransGen (cliqueAdj (witnessT1 q) (witnessT2 q)) (arrDiag q true .y2) (resA0 q) := by
      let r0 : Fin (q - 1) := ⟨0, by omega⟩
      have hr0_mem : arrRow q true (leaf2 q) r0 .x2 ∈ P2 ∪ N2 :=
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩))
      have hdiag_to_r0 := hsymm (arrPos_connected_to_diag hv2 hP2_sub hN2_sub _ hr0_mem)
      have hl0 : leaf2 q r0 = .core ⟨0, by omega⟩ := by unfold leaf2; simp [r0, show (0 : ℕ) < q - 2 by omega]
      have hr0_A0 : cliqueAdj (witnessT1 q) (witnessT2 q) (arrRow q true (leaf2 q) r0 .x2) (resA0 q) :=
        hadj (Finset.mem_union_right _ (hN2_sub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩))))
          hA0_mem .x2 (.core ⟨0, by omega⟩) (by intro h; cases h)
          (Finset.mem_insert_self _ _)
          (by rw [← hl0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)))
      exact hdiag_to_r0.trans (Relation.ReflTransGen.single hr0_A0)
    have hall_to_A0 : ∀ Q ∈ witnessT1 q ∪ witnessT2 q,
        Relation.ReflTransGen (cliqueAdj (witnessT1 q) (witnessT2 q)) Q (resA0 q) := by
      intro Q hQ
      rcases Finset.mem_union.mp hQ with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h12
        · exact Relation.ReflTransGen.refl
        · rcases Finset.mem_union.mp h12 with hP1 | hP2
          · exact (arrPos_connected_to_diag hv1 hP1_sub hN1_sub Q (Finset.mem_union_left _ hP1)).trans hdiag1_A0
          · exact (arrPos_connected_to_diag hv2 hP2_sub hN2_sub Q (Finset.mem_union_left _ hP2)).trans hdiag2_A0
      · rcases Finset.mem_insert.mp h2 with rfl | h12
        · exact hB0_A0
        · rcases Finset.mem_union.mp h12 with hN1 | hN2
          · exact (arrPos_connected_to_diag hv1 hP1_sub hN1_sub Q (Finset.mem_union_right _ hN1)).trans hdiag1_A0
          · exact (arrPos_connected_to_diag hv2 hP2_sub hN2_sub Q (Finset.mem_union_right _ hN2)).trans hdiag2_A0
    intro Q₁ h₁ Q₂ h₂
    exact (hall_to_A0 Q₁ h₁).trans (hsymm (hall_to_A0 Q₂ h₂))
  -- Exact residual count = 1: `resA0 q` is the unique non-twin block in `witnessT1 q`!
  have hres1 : (witnessT1 q \ (((witnessT1 q ×ˢ witnessT2 q).filter
      (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst)).card = 1 := by
    have hEq : witnessT1 q \ (((witnessT1 q ×ˢ witnessT2 q).filter
        (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst) = {resA0 q} := by
      ext Q
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Prod.exists, Finset.mem_singleton]
      constructor
      · rintro ⟨hQ, hnot⟩
        rcases Finset.mem_insert.mp hQ with rfl | h12
        · rfl
        · exfalso; apply hnot
          rcases Finset.mem_union.mp h12 with hP1 | hP2
          · obtain ⟨Q', hQ', hcard⟩ := arrPos_has_twin hv1 hP1
            exact ⟨Q, Q', ⟨⟨hQ, Finset.mem_insert_of_mem (Finset.mem_union_left _ hQ')⟩, hcard⟩, rfl⟩
          · obtain ⟨Q', hQ', hcard⟩ := arrPos_has_twin hv2 hP2
            exact ⟨Q, Q', ⟨⟨hQ, Finset.mem_insert_of_mem (Finset.mem_union_right _ hQ')⟩, hcard⟩, rfl⟩
      · rintro rfl
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        rintro ⟨_, Q₂, ⟨⟨_, hQ₂⟩, hcard⟩, rfl⟩
        rcases Finset.mem_insert.mp hQ₂ with rfl | h12
        · have hinter : resA0 q ∩ resB0 q = Finset.univ.image WitnessVert.core := by
            ext x; simp only [resA0, resB0, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | ⟨i, rfl⟩, h2⟩
              · rcases h2 with h | h | ⟨_, h⟩ <;> cases h
              · rcases h2 with h | h | ⟨_, h⟩ <;> cases h
              · exact ⟨i, rfl⟩
            · rintro ⟨i, rfl⟩; exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨i, rfl⟩)⟩
          rw [hinter, Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin] at hcard
          omega
        · have hgrid_ge : ∀ (a : Bool) (u v : WitnessVert q) (leaf : Fin (q - 1) → WitnessVert q),
              ValidArray q a u v leaf → ∀ Q₂ ∈ arrPos q a u v leaf,
              q - 2 ≤ (Q₂.filter (fun x => x ∉ resA0 q)).card := by
            intro a u v leaf hv Q₂ hQ₂
            simp only [arrPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hQ₂
            rcases hQ₂ with (⟨c, rfl⟩ | rfl) | ⟨r, rfl⟩
            · calc q - 2 ≤ (Finset.univ.image (fun r : Fin (q - 1) => WitnessVert.grid a r c)).card := by
                    rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]; omega
                _ ≤ ((arrCol q a c v).filter (fun x => x ∉ resA0 q)).card := Finset.card_le_card fun x hx => by
                    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hno_grid_A0 a r c⟩
            · calc q - 2 ≤ (Finset.univ.image (fun i : Fin (q - 1) => WitnessVert.grid a i i)).card := by
                    rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ, Fintype.card_fin]; omega
                _ ≤ ((arrDiag q a u).filter (fun x => x ∉ resA0 q)).card := Finset.card_le_card fun x hx => by
                    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hno_grid_A0 a i i⟩
            · calc q - 2 = ((Finset.univ.erase r).image (fun c : Fin (q - 1) => WitnessVert.grid a r c)).card := by
                    rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h),
                      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega
                _ ≤ ((arrRow q a leaf r u).filter (fun x => x ∉ resA0 q)).card := Finset.card_le_card fun x hx => by
                    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx), hno_grid_A0 a r c⟩
          have hle2 : (resA0 q ∩ Q₂).card ≤ 2 := by
            have hQ₂_card : Q₂.card = q := by
              rcases Finset.mem_union.mp h12 with hN1 | hN2
              · exact arrPos_card_q hv1.swap Q₂ hN1
              · exact arrPos_card_q hv2.swap Q₂ hN2
            have hge : q - 2 ≤ (Q₂.filter (fun x => x ∉ resA0 q)).card := by
              rcases Finset.mem_union.mp h12 with hN1 | hN2
              · exact hgrid_ge false .x1 .y1 (leaf1 q) hv1.swap Q₂ hN1
              · exact hgrid_ge true .x2 .y2 (leaf2 q) hv2.swap Q₂ hN2
            have hsp := Finset.card_filter_add_card_filter_not (s := Q₂) (p := fun x => x ∈ resA0 q)
            have hinter_eq : Q₂.filter (fun x => x ∈ resA0 q) = resA0 q ∩ Q₂ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
            rw [hinter_eq, hQ₂_card] at hsp
            omega
          omega
    rw [hEq, Finset.card_singleton]
  -- Exact vertex count: every `x : WitnessVert q` lies in `vertsOf E`!
  have hverts : (vertsOf E).card = q + 2 + 2 * (q - 1) ^ 2 := by
    have huniv : vertsOf E = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      cases x with
      | core i =>
        exact mem_vertsOf_of_mem_clique hDecomp1 (by omega) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      | x1 =>
        exact mem_vertsOf_of_mem_clique hDecomp1 (by omega) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      | x2 =>
        exact mem_vertsOf_of_mem_clique hDecomp1 (by omega) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      | y1 =>
        exact mem_vertsOf_of_mem_clique hDecomp1 (by omega)
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))
          (Finset.mem_insert_self _ _)
      | y2 =>
        exact mem_vertsOf_of_mem_clique hDecomp1 (by omega)
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))
          (Finset.mem_insert_self _ _)
      | grid a r c =>
        cases a
        · exact mem_vertsOf_of_mem_clique hDecomp1 (by omega)
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)))))
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
        · exact mem_vertsOf_of_mem_clique hDecomp1 (by omega)
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)))))
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    rw [huniv, Finset.card_univ, card_witnessVert (by omega)]
  -- Exact edge count: `(witnessT1 q).card = 4 * q - 1`, so `E.card = (4 * q - 1) * q.choose 2`!
  have hedges : E.card = (4 * q - 1) * q.choose 2 := by
    have hA0_not : resA0 q ∉ P1 ∪ P2 := by
      intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨r, c, hrc⟩ := hhas_grid false .y1 .x1 (leaf1 q) (resA0 q) h1
        exact hno_grid_A0 false r c hrc
      · obtain ⟨r, c, hrc⟩ := hhas_grid true .y2 .x2 (leaf2 q) (resA0 q) h2
        exact hno_grid_A0 true r c hrc
    have hd12 : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro Q h1 h2
      obtain ⟨r, c, hrc⟩ := hhas_grid true .y2 .x2 (leaf2 q) Q h2
      exact hno_grid_P1_true Q h1 r c hrc
    have hT1_card : (witnessT1 q).card = 4 * q - 1 := by
      rw [witnessT1, Finset.card_insert_of_notMem hA0_not, Finset.card_union_of_disjoint hd12,
        arrPos_card hv1, arrPos_card hv2]
      omega
    rw [card_edges_of_decomp hDecomp1, hT1_card]
  exact ⟨E, hTrade, hDecomp1, hDecomp2, hconn, hres1, hverts, hedges⟩

/-! ### Part 5: `ℕ`-Valued Parametric Family & Explicit Sharpness Witnesses (`q = 6, 7, 8, 9`) -/

/-- **Parametric Mixed-Trade Sharpness Family (All `q ≥ 4`, Vertex Universe `ℕ`):**
For every `q ≥ 4`, there exists an explicit edge-connected simple closed `K_q`-trade `(T₁, T₂)` on `ℕ`
with exact residual count `1`, `|V(E)| = q + 2 + 2 * (q - 1)^2`, and `|E| = (4 * q - 1) * q.choose 2`. -/
theorem mixed_trade_witness_family (q : ℕ) (hq : 4 ≤ q) :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade q T₁ T₂ ∧
      IsKqDecomp q E T₁ ∧
      IsKqDecomp q E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧
      (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card = 1 ∧
      (vertsOf E).card = q + 2 + 2 * (q - 1) ^ 2 ∧
      E.card = (4 * q - 1) * q.choose 2 := by
  obtain ⟨E, hTrade, hD1, hD2, hconn, hres1, hverts, hedges⟩ := witness_trade_properties hq
  let f : WitnessVert q ↪ ℕ := (Fintype.equivFin (WitnessVert q)).toEmbedding.trans Fin.valEmbedding
  let mapB : Finset (WitnessVert q) → Finset ℕ := fun S => S.image f
  refine ⟨E.image mapB, (witnessT1 q).image mapB, (witnessT2 q).image mapB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hTrade.1.image mapB, ?_, E.image mapB, isKqDecomp_map f hD1, isKqDecomp_map f hD2⟩
    rw [Finset.disjoint_left]; intro Q' h1 h2
    rcases Finset.mem_image.mp h1 with ⟨Q₁, hQ₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨Q₂, hQ₂, heq⟩
    exact Finset.disjoint_left.mp hTrade.2.1 hQ₁ ((image_finset_injective f heq.symm) ▸ hQ₂)
  · exact isKqDecomp_map f hD1
  · exact isKqDecomp_map f hD2
  · exact isEdgeConnected_map f hconn
  · rw [residualCount_map f q (witnessT1 q) (witnessT2 q)]; exact hres1
  · rw [vertsOf_map f E, Finset.card_image_of_injective _ f.injective]; exact hverts
  · rw [Finset.card_image_of_injective _ (image_finset_injective f)]; exact hedges

/-- **Explicit Mixed-Trade Sharpness Witness at `q = 6`:**
`v = 58`, `e = 345 = 6 * 58 - 3 < 6 * v` with residual count `1`, certifying sharpness of `6v ≤ e + 3`. -/
theorem mixed_trade_witness_six :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 6 T₁ T₂ ∧
      IsKqDecomp 6 E T₁ ∧
      IsKqDecomp 6 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧
      (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = 6 - 1)).image Prod.fst).card = 1 ∧
      (vertsOf E).card = 58 ∧
      E.card = 345 := by
  obtain ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv, he⟩ := mixed_trade_witness_family 6 (by omega)
  exact ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv.trans (by decide), he.trans (by decide)⟩

/-- **Explicit Mixed-Trade Sharpness Witness at `q = 7`:**
`v = 81`, `e = 567 = 7 * 81 = 7 * v` with residual count `1`, certifying sharpness of `7v ≤ e`
and exactness of the strict-gap threshold `q = 8`. -/
theorem mixed_trade_witness_seven :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 7 T₁ T₂ ∧
      IsKqDecomp 7 E T₁ ∧
      IsKqDecomp 7 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧
      (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = 7 - 1)).image Prod.fst).card = 1 ∧
      (vertsOf E).card = 81 ∧
      E.card = 567 := by
  obtain ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv, he⟩ := mixed_trade_witness_family 7 (by omega)
  exact ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv.trans (by decide), he.trans (by decide)⟩

/-- **Explicit Mixed-Trade Sharpness Witness at `q = 8`:**
`v = 108`, `e = 868 = 8 * 108 + 4` with residual count `1`, certifying sharpness of `2 * 8v + 8 ≤ 2e`. -/
theorem mixed_trade_witness_eight :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 8 T₁ T₂ ∧
      IsKqDecomp 8 E T₁ ∧
      IsKqDecomp 8 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧
      (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = 8 - 1)).image Prod.fst).card = 1 ∧
      (vertsOf E).card = 108 ∧
      E.card = 868 := by
  obtain ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv, he⟩ := mixed_trade_witness_family 8 (by omega)
  exact ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv.trans (by decide), he.trans (by decide)⟩

/-- **Explicit Mixed-Trade Sharpness Witness at `q = 9`:**
`v = 139`, `e = 1260 = 9 * 139 + 9` with residual count `1`, certifying sharpness of `9v + 9 ≤ e`. -/
theorem mixed_trade_witness_nine :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 9 T₁ T₂ ∧
      IsKqDecomp 9 E T₁ ∧
      IsKqDecomp 9 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧
      (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = 9 - 1)).image Prod.fst).card = 1 ∧
      (vertsOf E).card = 139 ∧
      E.card = 1260 := by
  obtain ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv, he⟩ := mixed_trade_witness_family 9 (by omega)
  exact ⟨E, T₁, T₂, h1, h2, h3, h4, h5, hv.trans (by decide), he.trans (by decide)⟩

end DKPAbsorberBarrier.MixedTradeWitnesses

end
