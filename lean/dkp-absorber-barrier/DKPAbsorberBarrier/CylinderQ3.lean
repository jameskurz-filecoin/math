module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.RankAndUpperBound
public import DKPAbsorberBarrier.UpperBase
public import Mathlib.Tactic

/-!
# Self-Contained `q = 3` Triangular-Cylinder Absorber for `C_6 = ∇_3 K_3`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Constructs the height-`h` triangular cylinder + `C_3`-cap absorber `D_{3, h}` for `C_6 = ∇_3 K_3`
and proves `IsKqAbsorber 3` and `HasRooted2Density ≤ (3 * h + 1) / h = 3 + 1 / h` with a purely
combinatorial (planarity-free) vertical/slanted path-cut and ring-deficit proof.
-/

@[expose] public section

namespace DKPAbsorberBarrier.CylinderQ3

open Finset RankAndUpperBound UpperBase

section CylinderQ3

/-- Vertex type of the height-`h` triangular cylinder `D_{3, h}`:
`r = 0` is the root `C_6`, and `1 ≤ r ≤ h` are the `h` nonroot rings of `6` vertices each. -/
abbrev CylVert (h : ℕ) := Fin (h + 1) × Fin 6

def cylLeave (h : ℕ) : Finset (Finset (CylVert h)) :=
  (Finset.univ : Finset (Fin 6)).image (fun j => ({((0 : Fin (h + 1)), j), ((0 : Fin (h + 1)), j + 1)} : Finset (CylVert h)))

def cylRoots (h : ℕ) : Finset (CylVert h) :=
  (Finset.univ : Finset (Fin 6)).image (fun j => ((0 : Fin (h + 1)), j))

def cylNonroots (h : ℕ) : Finset (CylVert h) :=
  Finset.univ.filter (fun v : CylVert h => 0 < v.1.1)

/-- `B_1` (without `C_6`): `6h` black triangles `{(r, j+1), (r+1, j), (r+1, j+1)}` plus the
central triangle `{(h, 0), (h, 2), (h, 4)}`. -/
def cylB1 (h : ℕ) : Finset (Finset (CylVert h)) :=
  ((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).image
    (fun p => {((Fin.castSucc p.1), p.2 + 1), (p.1.succ, p.2), (p.1.succ, p.2 + 1)}) ∪
  {{(Fin.last h, 0), (Fin.last h, 2), (Fin.last h, 4)}}

/-- `B_2` (with `C_6`): `6h` white triangles `{(r, j), (r, j+1), (r+1, j)}` plus the `3` cap
petal triangles on ring `h`. -/
def cylB2 (h : ℕ) : Finset (Finset (CylVert h)) :=
  ((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).image
    (fun p => {((Fin.castSucc p.1), p.2), ((Fin.castSucc p.1), p.2 + 1), (p.1.succ, p.2)}) ∪
  {{(Fin.last h, 0), (Fin.last h, 1), (Fin.last h, 2)},
   {(Fin.last h, 2), (Fin.last h, 3), (Fin.last h, 4)},
   {(Fin.last h, 4), (Fin.last h, 5), (Fin.last h, 0)}}

/-- Edge set `E_A` of the height-`h` cylinder absorber:
ring edges on `1 ≤ r ≤ h`, vertical edges `(r, j)-(r+1, j)`, slanted edges `(r, j+1)-(r+1, j)`,
and the `3` central chords on ring `h`. -/
def cylRingEdges (h : ℕ) : Finset (Finset (CylVert h)) :=
  ((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).image
    (fun p => {(p.1.succ, p.2), (p.1.succ, p.2 + 1)})

def cylVertEdges (h : ℕ) : Finset (Finset (CylVert h)) :=
  ((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).image
    (fun p => {(Fin.castSucc p.1, p.2), (p.1.succ, p.2)})

def cylSlantEdges (h : ℕ) : Finset (Finset (CylVert h)) :=
  ((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).image
    (fun p => {(Fin.castSucc p.1, p.2 + 1), (p.1.succ, p.2)})

def cylCapChords (h : ℕ) : Finset (Finset (CylVert h)) :=
  {{(Fin.last h, 0), (Fin.last h, 2)},
   {(Fin.last h, 2), (Fin.last h, 4)},
   {(Fin.last h, 4), (Fin.last h, 0)}}

def cylEdges (h : ℕ) : Finset (Finset (CylVert h)) :=
  cylRingEdges h ∪ cylVertEdges h ∪ cylSlantEdges h ∪ cylCapChords h

private lemma fin6_ne_add_one (j : Fin 6) : j ≠ j + 1 := by
  fin_cases j <;> decide

private lemma fin6_no_two_cycle (j₁ j₂ : Fin 6) (h1 : j₁ = j₂ + 1) (h2 : j₁ + 1 = j₂) : False := by
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all

private lemma fin6_eq_sub_one : ∀ {a b : Fin 6}, a = b + 1 → b = a - 1 := by decide

private lemma fin6_sub_add_one : ∀ (a b : Fin 6), (a - (b + 1)) + 1 = a - b := by decide

private lemma fin6_ofNat_succ (n : ℕ) : Fin.ofNat 6 (n + 1) = Fin.ofNat 6 n + 1 := by
  apply Fin.ext
  change (n + 1) % 6 = (n % 6 + 1) % 6
  omega

private lemma fin6_ne_cap_ring (j₁ : Fin 6) (a b : Fin 6)
    (h : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 0))
    (heq : (j₁ = a ∧ j₁ + 1 = b) ∨ (j₁ = b ∧ j₁ + 1 = a)) : False := by
  fin_cases j₁ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

private lemma cyl_ne_snd {h : ℕ} {r : Fin (h + 1)} {a b : Fin 6} (hab : a ≠ b) :
    (r, a) ≠ (r, b) := fun h => hab (congrArg Prod.snd h)

private lemma cyl_pair_ne_fin6 {h : ℕ} {r : Fin (h + 1)} {j : Fin 6} :
    (r, j) ≠ (r, j + 1) :=
  cyl_ne_snd (fin6_ne_add_one j)

private lemma cyl_castSucc_ne_succ {h : ℕ} (r : Fin h) (j₁ j₂ : Fin 6) :
    (Fin.castSucc r, j₁) ≠ (r.succ, j₂) := by
  intro heq
  have h1 : (Fin.castSucc r).1 = r.succ.1 := congrArg (fun x => x.1.1) heq
  simp at h1

private lemma cylEdges_simple (h : ℕ) : IsSimpleEdgeSet (cylEdges h) := by
  intro e he
  simp only [cylEdges, Finset.mem_union] at he
  rcases he with ((h1 | h2) | h3) | h4
  · rcases Finset.mem_image.mp h1 with ⟨⟨r, j⟩, _, rfl⟩
    exact Finset.card_pair cyl_pair_ne_fin6
  · rcases Finset.mem_image.mp h2 with ⟨⟨r, j⟩, _, rfl⟩
    exact Finset.card_pair (cyl_castSucc_ne_succ r j j)
  · rcases Finset.mem_image.mp h3 with ⟨⟨r, j⟩, _, rfl⟩
    exact Finset.card_pair (cyl_castSucc_ne_succ r (j + 1) j)
  · simp only [cylCapChords, Finset.mem_insert, Finset.mem_singleton] at h4
    rcases h4 with rfl | rfl | rfl <;> exact Finset.card_pair (cyl_ne_snd (by decide))

private lemma cylLeave_simple (h : ℕ) : IsSimpleEdgeSet (cylLeave h) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  exact Finset.card_pair cyl_pair_ne_fin6

/-- Characterization of edges in `cylEdges h`: an unordered pair `{a, b}` belongs to `cylEdges h`
iff it is a ring edge (`r > 0`), a vertical edge, a slanted edge, or one of the `3` cap chords. -/
private lemma mem_cylEdges_iff {h : ℕ} {a b : CylVert h} :
    ({a, b} : Finset (CylVert h)) ∈ cylEdges h ↔
      (a.1 = b.1 ∧ 0 < a.1.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) ∨
      (b.1.1 = a.1.1 + 1 ∧ (b.2 = a.2 ∨ a.2 = b.2 + 1)) ∨
      (a.1.1 = b.1.1 + 1 ∧ (a.2 = b.2 ∨ b.2 = a.2 + 1)) ∨
      (a.1 = Fin.last h ∧ b.1 = Fin.last h ∧
        ((a.2 = 0 ∧ b.2 = 2) ∨ (a.2 = 2 ∧ b.2 = 0) ∨
         (a.2 = 2 ∧ b.2 = 4) ∨ (a.2 = 4 ∧ b.2 = 2) ∨
         (a.2 = 4 ∧ b.2 = 0) ∨ (a.2 = 0 ∧ b.2 = 4))) := by
  simp only [cylEdges, cylRingEdges, cylVertEdges, cylSlantEdges, cylCapChords,
    Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, pair_eq_pair_iff]
  constructor
  · rintro (((⟨⟨r, j⟩, heq⟩ | ⟨⟨r, j⟩, heq⟩) | ⟨⟨r, j⟩, heq⟩) | (heq | heq | heq))
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, Nat.succ_pos _, Or.inl rfl⟩
      · left; exact ⟨rfl, Nat.succ_pos _, Or.inr rfl⟩
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; left; exact ⟨rfl, Or.inl rfl⟩
      · right; right; left; exact ⟨rfl, Or.inl rfl⟩
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; left; exact ⟨rfl, Or.inr rfl⟩
      · right; right; left; exact ⟨rfl, Or.inr rfl⟩
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨hr, hpos, hj | hj⟩ | ⟨hr, hj | hj⟩ | ⟨hr, hj | hj⟩ | ⟨ha, hb, hcase⟩)
    · left; left; left
      let r : Fin h := ⟨a.1.1 - 1, by omega⟩
      have hr' : r.succ = a.1 := Fin.ext (by simp [r]; omega)
      refine ⟨(r, a.2), Or.inl ⟨by ext <;> simp [hr'], by ext <;> simp [hr', hr, hj]⟩⟩
    · left; left; left
      let r : Fin h := ⟨a.1.1 - 1, by omega⟩
      have hr' : r.succ = a.1 := Fin.ext (by simp [r]; omega)
      refine ⟨(r, b.2), Or.inr ⟨by ext <;> simp [hr', hr], by ext <;> simp [hr', hj]⟩⟩
    · left; left; right
      let r : Fin h := ⟨a.1.1, by omega⟩
      have ha' : Fin.castSucc r = a.1 := Fin.ext rfl
      have hb' : r.succ = b.1 := Fin.ext (by simp [r, hr])
      refine ⟨(r, a.2), Or.inl ⟨by ext <;> simp [ha'], by ext <;> simp [hb', hj]⟩⟩
    · left; right
      let r : Fin h := ⟨a.1.1, by omega⟩
      have ha' : Fin.castSucc r = a.1 := Fin.ext rfl
      have hb' : r.succ = b.1 := Fin.ext (by simp [r, hr])
      refine ⟨(r, b.2), Or.inl ⟨by ext <;> simp [ha', hj], by ext <;> simp [hb']⟩⟩
    · left; left; right
      let r : Fin h := ⟨b.1.1, by omega⟩
      have hb' : Fin.castSucc r = b.1 := Fin.ext rfl
      have ha' : r.succ = a.1 := Fin.ext (by simp [r, hr])
      refine ⟨(r, b.2), Or.inr ⟨by ext <;> simp [hb'], by ext <;> simp [ha', hj]⟩⟩
    · left; right
      let r : Fin h := ⟨b.1.1, by omega⟩
      have hb' : Fin.castSucc r = b.1 := Fin.ext rfl
      have ha' : r.succ = a.1 := Fin.ext (by simp [r, hr])
      refine ⟨(r, a.2), Or.inr ⟨by ext <;> simp [hb', hj], by ext <;> simp [ha']⟩⟩
    · right
      rcases a with ⟨ar, aj⟩; rcases b with ⟨br, bj⟩
      dsimp only at ha hb hcase; subst ha; subst hb
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact Or.inl ⟨rfl, rfl⟩
      · left; exact Or.inr ⟨rfl, rfl⟩
      · right; left; exact Or.inl ⟨rfl, rfl⟩
      · right; left; exact Or.inr ⟨rfl, rfl⟩
      · right; right; exact Or.inl ⟨rfl, rfl⟩
      · right; right; exact Or.inr ⟨rfl, rfl⟩

/-- `cylEdges h` with `(cylB1 h, cylB2 h)` is a genuine `K_3`-absorber for `cylLeave h` (`C_6`). -/
lemma cyl_isKqAbsorber {h : ℕ} (hh : 1 ≤ h) :
    IsKqAbsorber 3 (cylLeave h) (cylEdges h) (cylRoots h) (cylB1 h) (cylB2 h) := by
  have hL_sim := cylLeave_simple h
  have hA_sim := cylEdges_simple h
  have hL_verts : vertsOf (cylLeave h) ⊆ cylRoots h := by
    intro v hv
    rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hInd : ∀ e ∈ cylEdges h, ¬ (e ⊆ cylRoots h) := by
    intro e he hsub
    obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hA_sim e he)
    have ha0 : a.1 = 0 := by
      rcases Finset.mem_image.mp (hsub (by simp : a ∈ ({a, b} : Finset (CylVert h)))) with ⟨j, _, hj⟩
      exact (congrArg Prod.fst hj).symm
    have hb0 : b.1 = 0 := by
      rcases Finset.mem_image.mp (hsub (by simp : b ∈ ({a, b} : Finset (CylVert h)))) with ⟨j, _, hj⟩
      exact (congrArg Prod.fst hj).symm
    have hmem := mem_cylEdges_iff.mp he
    rw [ha0, hb0] at hmem
    rcases hmem with ⟨_, hpos, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
    · simp at hpos
    · simp at h1
    · simp at h1
    · have : (0 : ℕ) = h := congrArg Fin.val h1
      omega
  have hDisjLA : Disjoint (cylLeave h) (cylEdges h) := by
    rw [Finset.disjoint_left]
    intro e heL heA
    exact hInd e heA fun v hv => hL_verts (mem_vertsOf_iff.mpr ⟨e, heL, hv⟩)
  -- Helper: cliqueEdges of a 3-element set `{x, y, z}` (pairwise distinct) is `{{x, y}, {x, z}, {y, z}}`
  have htri_edges : ∀ {x y z : CylVert h}, x ≠ y → x ≠ z → y ≠ z →
      cliqueEdges ({x, y, z} : Finset (CylVert h)) = {{x, y}, {x, z}, {y, z}} := by
    intro x y z hxy hxz hyz
    ext e
    simp only [mem_cliqueEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hcard
      have ha := hsub (by simp : a ∈ ({a, b} : Finset _))
      have hb := hsub (by simp : b ∈ ({a, b} : Finset _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · left; rfl
      · right; left; rfl
      · left; exact Finset.pair_comm _ _
      · exact absurd rfl hab
      · right; right; rfl
      · right; left; exact Finset.pair_comm _ _
      · right; right; exact Finset.pair_comm _ _
      · exact absurd rfl hab
    · rintro (rfl | rfl | rfl)
      · exact ⟨by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp, Finset.card_pair hxy⟩
      · exact ⟨by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp, Finset.card_pair hxz⟩
      · exact ⟨by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp, Finset.card_pair hyz⟩
  -- Shared helper: tight union cardinality implies pairwise disjointness of `cliqueEdges`!
  have hdisj_of_card : ∀ (B : Finset (Finset (CylVert h))),
      (∀ Q ∈ B, Q.card = 3) →
      3 * B.card ≤ (B.biUnion cliqueEdges).card →
      ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂) := by
    intro B hBc hcard_le Q₁ hQ₁ Q₂ hQ₂ hne
    have hsum_le : (∑ Q ∈ B, (cliqueEdges Q).card) ≤ (B.biUnion cliqueEdges).card := by
      have hsum3 : (∑ Q ∈ B, (cliqueEdges Q).card) = 3 * B.card := by
        calc (∑ Q ∈ B, (cliqueEdges Q).card)
            = ∑ _Q ∈ B, 3 := Finset.sum_congr rfl fun Q hQ => by
                rw [cliqueEdges, Finset.card_powersetCard, hBc Q hQ]; decide
          _ = 3 * B.card := by simp; ring
      omega
    by_contra hnot
    obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnot
    have hstrict : (B.biUnion cliqueEdges).card < ∑ Q ∈ B, (cliqueEdges Q).card := by
      let B' := B.erase Q₁
      have hQ₂B' : Q₂ ∈ B' := Finset.mem_erase.mpr ⟨hne.symm, hQ₂⟩
      have he_in_B' : e ∈ B'.biUnion cliqueEdges := Finset.mem_biUnion.mpr ⟨Q₂, hQ₂B', he2⟩
      have hsplit : B.biUnion cliqueEdges = cliqueEdges Q₁ ∪ B'.biUnion cliqueEdges := by
        rw [← Finset.biUnion_insert, Finset.insert_erase hQ₁]
      have hinter_pos : 0 < (cliqueEdges Q₁ ∩ B'.biUnion cliqueEdges).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he1, he_in_B'⟩⟩
      have hcu := Finset.card_union_add_card_inter (cliqueEdges Q₁) (B'.biUnion cliqueEdges)
      have hB'le := Finset.card_biUnion_le (s := B') (t := cliqueEdges)
      have hsum_split := Finset.add_sum_erase B (fun Q => (cliqueEdges Q).card) hQ₁
      change (cliqueEdges Q₁).card + ∑ Q ∈ B', (cliqueEdges Q).card = ∑ Q ∈ B, (cliqueEdges Q).card at hsum_split
      rw [hsplit]
      omega
    omega
  -- Exact cardinality of `cylEdges h` (`18 * h + 3`):
  have hcard_cylEdges : (cylEdges h).card = 18 * h + 3 := by
    have hcard_R : (cylRingEdges h).card = 6 * h := by
      dsimp only [cylRingEdges]
      rw [Finset.card_image_of_injOn]
      · simp; ring
      · rintro ⟨r₁, j₁⟩ _ ⟨r₂, j₂⟩ _ heq
        dsimp only at heq
        rw [pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h1)) (congrArg Prod.snd h1 : j₁ = j₂)
        · exact absurd (congrArg Prod.snd h1 : j₁ = j₂ + 1) (fun hj1 => fin6_no_two_cycle j₁ j₂ hj1 (congrArg Prod.snd h2))
    have hcard_V : (cylVertEdges h).card = 6 * h := by
      dsimp only [cylVertEdges]
      rw [Finset.card_image_of_injOn]
      · simp; ring
      · rintro ⟨r₁, j₁⟩ _ ⟨r₂, j₂⟩ _ heq
        dsimp only at heq
        rw [pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h1)) (congrArg Prod.snd h1 : j₁ = j₂)
        · exfalso; have := congrArg (fun x : CylVert h => x.1.1) h1; have := congrArg (fun x : CylVert h => x.1.1) h2; simp at *; omega
    have hcard_S : (cylSlantEdges h).card = 6 * h := by
      dsimp only [cylSlantEdges]
      rw [Finset.card_image_of_injOn]
      · simp; ring
      · rintro ⟨r₁, j₁⟩ _ ⟨r₂, j₂⟩ _ heq
        dsimp only at heq
        rw [pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h1)) (congrArg Prod.snd h2 : j₁ = j₂)
        · exfalso; have := congrArg (fun x : CylVert h => x.1.1) h1; have := congrArg (fun x : CylVert h => x.1.1) h2; simp at *; omega
    have hcard_C : (cylCapChords h).card = 3 := by
      dsimp only [cylCapChords]
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro heq; rw [pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
      · simp only [Finset.mem_insert, Finset.mem_singleton, pair_eq_pair_iff]
        rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) <;> simp at h1 h2
    have hdRV : Disjoint (cylRingEdges h) (cylVertEdges h) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨r₁, j₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨r₂, j₂⟩, _, heq⟩
      rw [pair_eq_pair_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (have := congrArg (fun x : CylVert h => x.1.1) ha; have := congrArg (fun x : CylVert h => x.1.1) hb; simp at *; omega)
    have hdRVS : Disjoint (cylRingEdges h ∪ cylVertEdges h) (cylSlantEdges h) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h2 with ⟨⟨r₂, j₂⟩, _, rfl⟩
      rcases Finset.mem_union.mp h1 with hR | hV
      · rcases Finset.mem_image.mp hR with ⟨⟨r₁, j₁⟩, _, heq⟩
        rw [pair_eq_pair_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          (have := congrArg (fun x : CylVert h => x.1.1) ha; have := congrArg (fun x : CylVert h => x.1.1) hb; simp at *; omega)
      · rcases Finset.mem_image.mp hV with ⟨⟨r₁, j₁⟩, _, heq⟩
        rw [pair_eq_pair_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hj1 := congrArg Prod.snd ha; have hj2 := congrArg Prod.snd hb
          exact fin6_ne_add_one j₂ (hj2.symm.trans hj1)
        · have := congrArg (fun x : CylVert h => x.1.1) ha; have := congrArg (fun x : CylVert h => x.1.1) hb; simp at *; omega
    have hdRVSC : Disjoint (cylRingEdges h ∪ cylVertEdges h ∪ cylSlantEdges h) (cylCapChords h) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [cylCapChords, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases Finset.mem_union.mp h1 with hRV | hS
      · rcases Finset.mem_union.mp hRV with hR | hV
        · rcases Finset.mem_image.mp hR with ⟨⟨r₁, j₁⟩, _, rfl⟩
          rcases h2 with h | h | h <;> rw [pair_eq_pair_iff] at h
          · exact fin6_ne_cap_ring j₁ 0 2 (Or.inl ⟨rfl, rfl⟩)
              (h.imp (fun p => ⟨congrArg Prod.snd p.1, congrArg Prod.snd p.2⟩)
                     (fun p => ⟨congrArg Prod.snd p.1, congrArg Prod.snd p.2⟩))
          · exact fin6_ne_cap_ring j₁ 2 4 (Or.inr (Or.inl ⟨rfl, rfl⟩))
              (h.imp (fun p => ⟨congrArg Prod.snd p.1, congrArg Prod.snd p.2⟩)
                     (fun p => ⟨congrArg Prod.snd p.1, congrArg Prod.snd p.2⟩))
          · exact fin6_ne_cap_ring j₁ 4 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))
              (h.imp (fun p => ⟨congrArg Prod.snd p.1, congrArg Prod.snd p.2⟩)
                     (fun p => ⟨congrArg Prod.snd p.1, congrArg Prod.snd p.2⟩))
        · rcases Finset.mem_image.mp hV with ⟨⟨r₁, j₁⟩, _, rfl⟩
          rcases h2 with h | h | h <;> rw [pair_eq_pair_iff] at h <;>
            (rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
              (have := congrArg (fun x : CylVert h => x.1.1) ha; simp at this; omega))
      · rcases Finset.mem_image.mp hS with ⟨⟨r₁, j₁⟩, _, rfl⟩
        rcases h2 with h | h | h <;> rw [pair_eq_pair_iff] at h <;>
          (rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            (have := congrArg (fun x : CylVert h => x.1.1) ha; simp at this; omega))
    dsimp only [cylEdges]
    rw [Finset.card_union_of_disjoint hdRVSC, Finset.card_union_of_disjoint hdRVS,
      Finset.card_union_of_disjoint hdRV, hcard_R, hcard_V, hcard_S, hcard_C]
    ring
  -- Decomposition `B1` of `cylEdges h`:
  have hB1 : IsKqDecomp 3 (cylEdges h) (cylB1 h) := by
    have hB1_card : ∀ Q ∈ cylB1 h, Q.card = 3 := by
      intro Q hQ
      rcases Finset.mem_union.mp hQ with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨r, j⟩, _, rfl⟩
        rw [Finset.card_insert_of_notMem, Finset.card_pair cyl_pair_ne_fin6]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨cyl_castSucc_ne_succ r _ _, cyl_castSucc_ne_succ r _ _⟩
      · rw [Finset.mem_singleton] at h2; subst h2
        rw [Finset.card_insert_of_notMem, Finset.card_pair (cyl_ne_snd (by decide))]
        simp
    have hB1_cov : (cylB1 h).biUnion cliqueEdges = cylEdges h := by
      ext e
      simp only [Finset.mem_biUnion, cylB1, Finset.mem_union, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨Q, (⟨⟨r, j⟩, rfl⟩ | rfl), heQ⟩
        · rw [htri_edges (cyl_castSucc_ne_succ r _ _) (cyl_castSucc_ne_succ r _ _) cyl_pair_ne_fin6] at heQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at heQ
          rcases heQ with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(r, j + 1), Finset.mem_univ _, rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩)))
        · rw [htri_edges (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide))] at heQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at heQ
          rcases heQ with rfl | rfl | rfl
          · exact Finset.mem_union_right _ (by simp [cylCapChords])
          · exact Finset.mem_union_right _ (by simp [cylCapChords, Finset.pair_comm])
          · exact Finset.mem_union_right _ (by simp [cylCapChords])
      · intro he
        simp only [cylEdges, cylRingEdges, cylVertEdges, cylSlantEdges, cylCapChords,
          Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with ((⟨⟨r, j⟩, rfl⟩ | ⟨⟨r, j⟩, rfl⟩) | ⟨⟨r, j⟩, rfl⟩) | (rfl | rfl | rfl)
        · refine ⟨_, Or.inl ⟨(r, j), rfl⟩, pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩⟩
        · refine ⟨_, Or.inl ⟨(r, j - 1), rfl⟩, ?_⟩
          have hj : j - 1 + 1 = j := sub_add_cancel j 1
          rw [hj]
          exact pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_castSucc_ne_succ r j j⟩
        · refine ⟨_, Or.inl ⟨(r, j), rfl⟩, pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_castSucc_ne_succ r _ _⟩⟩
        · exact ⟨_, Or.inr rfl, pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_ne_snd (by decide)⟩⟩
        · exact ⟨_, Or.inr rfl, pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_ne_snd (by decide)⟩⟩
        · exact ⟨_, Or.inr rfl, pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_ne_snd (by decide)⟩⟩
    have hcard_B1 : (cylB1 h).card ≤ 6 * h + 1 := by
      calc (cylB1 h).card
          ≤ (((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).image
              (fun p => {((Fin.castSucc p.1), p.2 + 1), (p.1.succ, p.2), (p.1.succ, p.2 + 1)})).card + 1 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left (by simp) _)
        _ ≤ ((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = 6 * h + 1 := by simp; ring
    exact ⟨hB1_card, hB1_cov, hdisj_of_card (cylB1 h) hB1_card (by rw [hB1_cov, hcard_cylEdges]; omega)⟩
  -- Decomposition `B2` of `cylEdges h ∪ cylLeave h`:
  have hB2 : IsKqDecomp 3 (cylEdges h ∪ cylLeave h) (cylB2 h) := by
    have hB2_card : ∀ Q ∈ cylB2 h, Q.card = 3 := by
      intro Q hQ
      rcases Finset.mem_union.mp hQ with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨r, j⟩, _, rfl⟩
        rw [Finset.card_insert_of_notMem, Finset.card_pair (cyl_castSucc_ne_succ r _ _)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨cyl_pair_ne_fin6, cyl_castSucc_ne_succ r _ _⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl <;>
          (rw [Finset.card_insert_of_notMem, Finset.card_pair (cyl_ne_snd (by decide))]; simp)
    have hB2_cov : (cylB2 h).biUnion cliqueEdges = cylEdges h ∪ cylLeave h := by
      ext e
      simp only [Finset.mem_biUnion, cylB2, Finset.mem_union, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨Q, (⟨⟨r, j⟩, rfl⟩ | (rfl | rfl | rfl)), heQ⟩
        · rw [htri_edges cyl_pair_ne_fin6 (cyl_castSucc_ne_succ r _ _) (cyl_castSucc_ne_succ r _ _)] at heQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at heQ
          rcases heQ with rfl | rfl | rfl
          · by_cases hr0 : r.1 = 0
            · right
              have hr0' : Fin.castSucc r = 0 := Fin.ext hr0
              rw [hr0']; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            · left
              let r' : Fin h := ⟨r.1 - 1, by omega⟩
              have hr' : r'.succ = Fin.castSucc r := Fin.ext (by simp [r']; omega)
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨(r', j), Finset.mem_univ _, by rw [hr']⟩)))
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩)))
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩))
        · rw [htri_edges (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide))] at heQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at heQ
          let rl : Fin h := ⟨h - 1, by omega⟩
          have hrl : rl.succ = Fin.last h := Fin.ext (by simp [rl]; omega)
          rcases heQ with rfl | rfl | rfl
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(rl, 0), Finset.mem_univ _, by rw [hrl]; rfl⟩)))
          · left; exact Finset.mem_union_right _ (by simp [cylCapChords])
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(rl, 1), Finset.mem_univ _, by rw [hrl]; rfl⟩)))
        · rw [htri_edges (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide))] at heQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at heQ
          let rl : Fin h := ⟨h - 1, by omega⟩
          have hrl : rl.succ = Fin.last h := Fin.ext (by simp [rl]; omega)
          rcases heQ with rfl | rfl | rfl
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(rl, 2), Finset.mem_univ _, by rw [hrl]; rfl⟩)))
          · left; exact Finset.mem_union_right _ (by simp [cylCapChords])
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(rl, 3), Finset.mem_univ _, by rw [hrl]; rfl⟩)))
        · rw [htri_edges (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide)) (cyl_ne_snd (by decide))] at heQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at heQ
          let rl : Fin h := ⟨h - 1, by omega⟩
          have hrl : rl.succ = Fin.last h := Fin.ext (by simp [rl]; omega)
          rcases heQ with rfl | rfl | rfl
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(rl, 4), Finset.mem_univ _, by rw [hrl]; rfl⟩)))
          · left; exact Finset.mem_union_right _ (by simp [cylCapChords])
          · left
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(rl, 5), Finset.mem_univ _, by rw [hrl]; rfl⟩)))
      · intro he
        simp only [cylEdges, cylRingEdges, cylVertEdges, cylSlantEdges, cylCapChords, cylLeave,
          Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with (((⟨⟨r, j⟩, rfl⟩ | ⟨⟨r, j⟩, rfl⟩) | ⟨⟨r, j⟩, rfl⟩) | (rfl | rfl | rfl)) | ⟨j, rfl⟩
        · by_cases hrl : r.succ = Fin.last h
          · rw [hrl]
            fin_cases j
            · exact ⟨_, Or.inr (Or.inl rfl), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩⟩
            · exact ⟨_, Or.inr (Or.inl rfl), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩⟩
            · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩⟩
            · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩⟩
            · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩⟩
            · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩⟩
          · have hlt : r.succ.1 < h := by
              have hle := r.succ.2
              have hne : r.succ.1 ≠ h := fun heq => hrl (Fin.ext heq)
              omega
            let r' : Fin h := ⟨r.succ.1, hlt⟩
            have hr' : Fin.castSucc r' = r.succ := Fin.ext rfl
            refine ⟨_, Or.inl ⟨(r', j), rfl⟩, ?_⟩
            rw [hr']
            exact pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩
        · exact ⟨_, Or.inl ⟨(r, j), rfl⟩, pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_castSucc_ne_succ r _ _⟩⟩
        · exact ⟨_, Or.inl ⟨(r, j), rfl⟩, pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_castSucc_ne_succ r _ _⟩⟩
        · exact ⟨_, Or.inr (Or.inl rfl), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_ne_snd (by decide)⟩⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_ne_snd (by decide)⟩⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_ne_snd (by decide)⟩⟩
        · let r0 : Fin h := ⟨0, hh⟩
          have hr0 : Fin.castSucc r0 = 0 := Fin.ext rfl
          refine ⟨_, Or.inl ⟨(r0, j), rfl⟩, ?_⟩
          rw [hr0]
          exact pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, cyl_pair_ne_fin6⟩
    -- Edge-disjointness of `cylB2 h` by exact cardinality counting!
    -- `|(cylB2 h).biUnion cliqueEdges| = |cylEdges h| + |cylLeave h| = (18*h + 3) + 6 = 18*h + 9 = 3 * |cylB2 h|`!
    -- Since every `Q ∈ cylB2 h` has `|cliqueEdges Q| = 3`, `card_biUnion_le` is tight, so pairwise disjoint!
    have hcard_L : (cylLeave h).card = 6 := by
      dsimp only [cylLeave]
      rw [Finset.card_image_of_injOn]
      · simp
      · intro j₁ _ j₂ _ heq
        dsimp only at heq
        rw [pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact congrArg Prod.snd h1
        · exact absurd (congrArg Prod.snd h1) (fun hj1 => fin6_no_two_cycle j₁ j₂ hj1 (congrArg Prod.snd h2))
    have hcard_E : (cylEdges h ∪ cylLeave h).card = 18 * h + 9 := by
      rw [Finset.card_union_of_disjoint hDisjLA.symm, hcard_cylEdges, hcard_L]
    have hcard_B2 : (cylB2 h).card ≤ 6 * h + 3 := by
      calc (cylB2 h).card
          ≤ (((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).image
              (fun p => {((Fin.castSucc p.1), p.2), ((Fin.castSucc p.1), p.2 + 1), (p.1.succ, p.2)})).card +
            ({{(Fin.last h, 0), (Fin.last h, 1), (Fin.last h, 2)},
              {(Fin.last h, 2), (Fin.last h, 3), (Fin.last h, 4)},
              {(Fin.last h, 4), (Fin.last h, 5), (Fin.last h, 0)}} : Finset (Finset (CylVert h))).card :=
            Finset.card_union_le _ _
        _ ≤ ((Finset.univ : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin 6))).card + 3 := by
            gcongr
            · exact Finset.card_image_le
            · exact (Finset.card_insert_le _ _).trans (by
                have := Finset.card_insert_le
                  ({(Fin.last h, 2), (Fin.last h, 3), (Fin.last h, 4)} : Finset (CylVert h))
                  {{(Fin.last h, 4), (Fin.last h, 5), (Fin.last h, 0)}}
                simp at this; omega)
        _ = 6 * h + 3 := by simp; ring
    exact ⟨hB2_card, hB2_cov, hdisj_of_card (cylB2 h) hB2_card (by rw [hB2_cov, hcard_E]; omega)⟩
  exact ⟨hL_sim, hA_sim, hL_verts, hInd, hDisjLA, hB1, hB2⟩

/-- **Exact Rooted & Ordinary `2`-Density of the Height-`h` `K_3` Cylinder Absorber:**
`HasRooted2Density (cylEdges h) (cylRoots h) (3 * h + 1) h` (i.e. `m_2 ≤ 3 + 1 / h`)! -/
theorem cyl_density {h : ℕ} (hh : 1 ≤ h) :
    HasRooted2Density (cylEdges h) (cylRoots h) (3 * h + 1) h := by
  classical
  have hSim := cylEdges_simple h
  -- First prove vertex degree bounds in `cylEdges h`:
  -- Every nonroot vertex has degree `≤ 6` in `cylEdges h`, and every root has degree `2`!
  have hdeg_nonroot : ∀ v : CylVert h, 0 < v.1.1 → degOf (cylEdges h) v ≤ 6 := by
    intro ⟨r, j⟩ hr
    -- Neighbors of `(r, j)` in `cylEdges h` are at most `6` explicit vertices!
    let cand : Finset (CylVert h) :=
      {(r, j + 1), (r, j - 1)} ∪
      (if hr0 : 0 < r.1 then {(⟨r.1 - 1, by omega⟩, j), (⟨r.1 - 1, by omega⟩, j + 1)} else ∅) ∪
      (if hrl : r.1 < h then {(⟨r.1 + 1, by omega⟩, j), (⟨r.1 + 1, by omega⟩, j - 1)}
       else if j = 0 ∨ j = 2 ∨ j = 4 then {(Fin.last h, j + 2), (Fin.last h, j + 4)} else ∅)
    have hcand_le : cand.card ≤ 6 := by
      have h1 : ({(r, j + 1), (r, j - 1)} : Finset (CylVert h)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      have h2 : (if hr0 : 0 < r.1 then ({(⟨r.1 - 1, by omega⟩, j), (⟨r.1 - 1, by omega⟩, j + 1)} : Finset (CylVert h)) else ∅).card ≤ 2 := by
        split_ifs
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · simp
      have h3 : (if hrl : r.1 < h then ({(⟨r.1 + 1, by omega⟩, j), (⟨r.1 + 1, by omega⟩, j - 1)} : Finset (CylVert h))
                 else if j = 0 ∨ j = 2 ∨ j = 4 then {(Fin.last h, j + 2), (Fin.last h, j + 4)} else ∅).card ≤ 2 := by
        split_ifs
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · simp
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    have hsub : (cylEdges h).filter (fun e => (r, j) ∈ e) ⊆ cand.image (fun w => ({(r, j), w} : Finset (CylVert h))) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hSim e heE)
      have hpair : ∃ w, ({a, b} : Finset (CylVert h)) = {(r, j), w} ∧ ({(r, j), w} : Finset (CylVert h)) ∈ cylEdges h := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, rfl, heE⟩
        · exact ⟨a, Finset.pair_comm _ _, by rwa [Finset.pair_comm]⟩
      obtain ⟨w, heq, hwE⟩ := hpair
      rw [heq]
      refine Finset.mem_image_of_mem _ ?_
      have hw := mem_cylEdges_iff.mp hwE
      rcases w with ⟨wr, wj⟩
      simp only [cand, Finset.mem_union]
      rcases hw with ⟨hwr, _, hwj⟩ | ⟨hwr, hwj⟩ | ⟨hwr, hwj⟩ | ⟨hra, hwb, hcase⟩
      · left; left; dsimp only at hwr hwj; subst hwr
        rcases hwj with hwj | hwj
        · subst hwj; simp
        · rw [fin6_eq_sub_one hwj]; simp
      · right
        dsimp only at hwr hwj
        have hrl : r.1 < h := by have := wr.2; omega
        have hwr' : wr = ⟨r.1 + 1, by omega⟩ := Fin.ext hwr
        rw [hwr']
        simp only [hrl, ↓reduceDIte]
        rcases hwj with hwj | hwj
        · subst hwj; simp
        · rw [fin6_eq_sub_one hwj]; simp
      · left; right
        dsimp only at hr hwr hwj
        have hwr' : wr = ⟨r.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hwr']
        simp only [hr, ↓reduceDIte]
        rcases hwj with hwj | hwj
        · rw [hwj]; simp
        · rw [hwj]; simp
      · right
        dsimp only at hra hwb hcase
        have hnotlt : ¬ (r.1 < h) := by
          have : r.1 = h := congrArg Fin.val hra
          omega
        simp only [hnotlt, ↓reduceDIte]
        rw [hwb]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcand_le)
  have hdeg_root : ∀ j : Fin 6, degOf (cylEdges h) (0, j) ≤ 2 := by
    intro j
    let r1 : Fin (h + 1) := ⟨1, by omega⟩
    have hsub : (cylEdges h).filter (fun e => ((0 : Fin (h + 1)), j) ∈ e) ⊆
        {({(0, j), (r1, j)} : Finset (CylVert h)), {(0, j), (r1, j - 1)}} := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
      obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hSim e heE)
      have hpair : ∃ w, ({a, b} : Finset (CylVert h)) = {(0, j), w} ∧ ({(0, j), w} : Finset (CylVert h)) ∈ cylEdges h := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, rfl, heE⟩
        · exact ⟨a, Finset.pair_comm _ _, by rwa [Finset.pair_comm]⟩
      obtain ⟨w, heq, hwE⟩ := hpair
      rw [heq]
      have hw := mem_cylEdges_iff.mp hwE
      rcases w with ⟨wr, wj⟩
      rcases hw with ⟨_, hpos, _⟩ | ⟨hwr, hwj⟩ | ⟨hwr, _⟩ | ⟨h0, _, _⟩
      · simp at hpos
      · dsimp only at hwr hwj
        simp only [Fin.val_zero, zero_add] at hwr
        have hwr' : wr = r1 := Fin.ext (by simp [r1, hwr])
        rw [hwr']
        rcases hwj with hwj | hwj
        · rw [hwj]; simp
        · rw [fin6_eq_sub_one hwj]; simp
      · dsimp only at hwr; simp at hwr
      · dsimp only at h0; have : (0 : ℕ) = h := congrArg Fin.val h0; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  -- Helper: given a set `S ⊆ cylNonroots h`, bound `|H_S| ≤ (3*h + 1)/h * |S|`!
  have hrooted_S : ∀ (S : Finset (CylVert h)), S ⊆ cylNonroots h →
      let H := (cylEdges h).filter (fun e => e ⊆ S ∪ cylRoots h)
      h * H.card ≤ (3 * h + 1) * S.card := by
    intro S hS H
    -- Partition edges of `cylEdges h` touching `S` into:
    -- `H_in` (both endpoints in `S`), `H_root` (one in `S`, one in `cylRoots h`), `H_out` (one in `S`, one in `cylNonroots h \ S`)!
    let H_in := (cylEdges h).filter (fun e => e ⊆ S)
    let H_root := (cylEdges h).filter (fun e => (e ∩ S).card = 1 ∧ (e ∩ cylRoots h).card = 1)
    let H_out := (cylEdges h).filter (fun e => (e ∩ S).card = 1 ∧ (e ∩ (cylNonroots h \ S)).card = 1)
    -- Every edge of `H` lies in `H_in ∪ H_root` (since `cylRoots h` is independent in `cylEdges h`).
    have hH_sub : H ⊆ H_in ∪ H_root := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, heSub⟩
      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hSim e heE)
      have haU := heSub (by simp : a ∈ ({a, b} : Finset _))
      have hbU := heSub (by simp : b ∈ ({a, b} : Finset _))
      have hInd := (cyl_isKqAbsorber hh).2.2.2.1 {a, b} heE
      have hdisjSR : Disjoint S (cylRoots h) := by
        rw [Finset.disjoint_left]; intro v hvS hvR
        have hpos := (Finset.mem_filter.mp (hS hvS)).2
        rcases Finset.mem_image.mp hvR with ⟨j, _, rfl⟩
        simp at hpos
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, fun x hx => ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hbR : b ∈ cylRoots h := (Finset.mem_union.mp hbU).resolve_left hbS
        have haNotR : a ∉ cylRoots h := Finset.disjoint_left.mp hdisjSR haS
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩)
        · have : ({a, b} : Finset _) ∩ S = {a} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · rintro ⟨rfl | rfl, hxS⟩; rfl; exact absurd hxS hbS
            · rintro rfl; exact ⟨Or.inl rfl, haS⟩
          rw [this]; simp
        · have : ({a, b} : Finset _) ∩ cylRoots h = {b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · rintro ⟨rfl | rfl, hxR⟩; exact absurd hxR haNotR; rfl
            · rintro rfl; exact ⟨Or.inr rfl, hbR⟩
          rw [this]; simp
      · have haR : a ∈ cylRoots h := (Finset.mem_union.mp haU).resolve_left haS
        have hbNotR : b ∉ cylRoots h := Finset.disjoint_left.mp hdisjSR hbS
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩)
        · have : ({a, b} : Finset _) ∩ S = {b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · rintro ⟨rfl | rfl, hxS⟩; exact absurd hxS haS; rfl
            · rintro rfl; exact ⟨Or.inr rfl, hbS⟩
          rw [this]; simp
        · have : ({a, b} : Finset _) ∩ cylRoots h = {a} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · rintro ⟨rfl | rfl, hxR⟩; rfl; exact absurd hxR hbNotR
            · rintro rfl; exact ⟨Or.inl rfl, haR⟩
          rw [this]; simp
      · exfalso
        have haR : a ∈ cylRoots h := (Finset.mem_union.mp haU).resolve_left haS
        have hbR : b ∈ cylRoots h := (Finset.mem_union.mp hbU).resolve_left hbS
        exact hInd fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
    have hH_le : H.card ≤ H_in.card + H_root.card :=
      (Finset.card_le_card hH_sub).trans (Finset.card_union_le _ _)
    -- Handshaking on `S`: `2 * H_in.card + H_root.card + H_out.card = ∑ v ∈ S, degOf (cylEdges h) v ≤ 6 * S.card`!
    have hhs_S : 2 * H_in.card + H_root.card + H_out.card ≤ 6 * S.card := by
      have hsum_deg : (∑ v ∈ S, degOf (cylEdges h) v) =
          ∑ e ∈ cylEdges h, (e ∩ S).card := by
        simp only [degOf]
        calc (∑ v ∈ S, ((cylEdges h).filter (fun e => v ∈ e)).card)
            = ∑ v ∈ S, ∑ e ∈ cylEdges h, if v ∈ e then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.card_filter]
          _ = ∑ e ∈ cylEdges h, ∑ v ∈ S, if v ∈ e then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ cylEdges h, (e ∩ S).card := by
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
      have hsum_le : (∑ v ∈ S, degOf (cylEdges h) v) ≤ 6 * S.card := by
        calc (∑ v ∈ S, degOf (cylEdges h) v) ≤ ∑ _v ∈ S, 6 :=
              Finset.sum_le_sum fun v hv => hdeg_nonroot v (Finset.mem_filter.mp (hS hv)).2
          _ = 6 * S.card := by simp; ring
      have hd1 : Disjoint H_in H_root := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have h1' := Finset.mem_filter.mp h1
        have h2' := Finset.mem_filter.mp h2
        have : (e ∩ S).card = 2 := by rw [Finset.inter_eq_left.mpr h1'.2]; exact hSim e h1'.1
        omega
      have hd2 : Disjoint (H_in ∪ H_root) H_out := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have h2' := Finset.mem_filter.mp h2
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · have h1a' := Finset.mem_filter.mp h1a
          have : (e ∩ S).card = 2 := by rw [Finset.inter_eq_left.mpr h1a'.2]; exact hSim e h1a'.1
          omega
        · have h1b' := Finset.mem_filter.mp h1b
          have hdisj_all : Disjoint (e ∩ S) (e ∩ cylRoots h) := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hpos := (Finset.mem_filter.mp (hS (Finset.mem_inter.mp hv1).2)).2
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hv2).2 with ⟨j, _, rfl⟩
            simp at hpos
          have hdisj_3 : Disjoint (e ∩ S ∪ e ∩ cylRoots h) (e ∩ (cylNonroots h \ S)) := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvNS := (Finset.mem_inter.mp hv2).2
            rcases Finset.mem_union.mp hv1 with ha | hb
            · exact (Finset.mem_sdiff.mp hvNS).2 (Finset.mem_inter.mp ha).2
            · rcases Finset.mem_image.mp (Finset.mem_inter.mp hb).2 with ⟨j, _, rfl⟩
              have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvNS).1).2
              simp at this
          have hsub_e : (e ∩ S) ∪ (e ∩ cylRoots h) ∪ (e ∩ (cylNonroots h \ S)) ⊆ e :=
            Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
              Finset.inter_subset_left
          have hcard3 := Finset.card_le_card hsub_e
          rw [Finset.card_union_of_disjoint hdisj_3, Finset.card_union_of_disjoint hdisj_all,
            hSim e h2'.1, h1b'.2.1, h1b'.2.2, h2'.2.2] at hcard3
          omega
      have hsub_tot : H_in ∪ H_root ∪ H_out ⊆ cylEdges h :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      have hsum_ge : 2 * H_in.card + H_root.card + H_out.card ≤ ∑ e ∈ cylEdges h, (e ∩ S).card := by
        calc 2 * H_in.card + H_root.card + H_out.card
            = (∑ e ∈ H_in, (e ∩ S).card) + (∑ e ∈ H_root, (e ∩ S).card) + (∑ e ∈ H_out, (e ∩ S).card) := by
                have s1 : ∑ e ∈ H_in, (e ∩ S).card = 2 * H_in.card := by
                  calc ∑ e ∈ H_in, (e ∩ S).card = ∑ _e ∈ H_in, 2 := Finset.sum_congr rfl fun e he => by
                        have h' := Finset.mem_filter.mp he
                        rw [Finset.inter_eq_left.mpr h'.2]; exact hSim e h'.1
                    _ = 2 * H_in.card := by simp; ring
                have s2 : ∑ e ∈ H_root, (e ∩ S).card = H_root.card := by
                  calc ∑ e ∈ H_root, (e ∩ S).card = ∑ _e ∈ H_root, 1 := Finset.sum_congr rfl fun e he =>
                        (Finset.mem_filter.mp he).2.1
                    _ = H_root.card := by simp
                have s3 : ∑ e ∈ H_out, (e ∩ S).card = H_out.card := by
                  calc ∑ e ∈ H_out, (e ∩ S).card = ∑ _e ∈ H_out, 1 := Finset.sum_congr rfl fun e he =>
                        (Finset.mem_filter.mp he).2.1
                    _ = H_out.card := by simp
                rw [s1, s2, s3]
          _ = ∑ e ∈ H_in ∪ H_root ∪ H_out, (e ∩ S).card := by
                rw [Finset.sum_union hd2, Finset.sum_union hd1]
          _ ≤ ∑ e ∈ cylEdges h, (e ∩ S).card :=
                Finset.sum_le_sum_of_subset hsub_tot
      omega
    -- Now the 2 disjoint path families (vertical + slanted) prove `h * H_root.card ≤ h * H_out.card + 2 * S.card`!
    -- Wait: vertical path `j` is `{(r.succ, j) : r : Fin h}`, slanted path `j` is `{(r.succ, j - r.1) : r : Fin h}`!
    let r0 : Fin h := ⟨0, hh⟩
    let vStart : Finset (Fin 6) := Finset.univ.filter (fun j => (r0.succ, j) ∈ S)
    -- Every edge in `H_root` is either vertical `{(0, j), (1, j)}` (with `j ∈ vStart`) or slanted `{(0, j+1), (1, j)}` (with `j ∈ vStart`)!
    have hHroot_le : H_root.card ≤ 2 * vStart.card := by
      let fV : Fin 6 → Finset (CylVert h) := fun j => {(0, j), (r0.succ, j)}
      let fS : Fin 6 → Finset (CylVert h) := fun j => {(0, j + 1), (r0.succ, j)}
      have hsub : H_root ⊆ vStart.image fV ∪ vStart.image fS := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hS1, hR1⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS1
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hR1
        have hxS : x ∈ S := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
        have hxe : x ∈ e := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
        have hyR : y ∈ cylRoots h := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
        have hye : y ∈ e := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1
        rcases Finset.mem_image.mp hyR with ⟨jy, _, rfl⟩
        have hne : (0, jy) ≠ x := by
          intro h; subst h; have := (Finset.mem_filter.mp (hS hxS)).2; simp at this
        have he_eq : e = {(0, jy), x} := by
          refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hSim e heE, Finset.card_pair hne])).symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [he_eq] at heE ⊢
        rcases x with ⟨xr, xj⟩
        have hw := mem_cylEdges_iff.mp heE
        rcases hw with ⟨_, hpos, _⟩ | ⟨hxr, hxj⟩ | ⟨hxr, _⟩ | ⟨h0, _, _⟩
        · simp at hpos
        · dsimp only at hxr hxj
          simp only [Fin.val_zero, zero_add] at hxr
          have hxr' : xr = r0.succ := Fin.ext (by simp [r0, hxr])
          subst hxr'
          rcases hxj with hxj | hxj
          · subst hxj
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨xj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩)
          · subst hxj
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨xj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩)
        · dsimp only at hxr; simp at hxr
        · dsimp only at h0; have : (0 : ℕ) = h := congrArg Fin.val h0; omega
      calc H_root.card ≤ (vStart.image fV ∪ vStart.image fS).card := Finset.card_le_card hsub
        _ ≤ (vStart.image fV).card + (vStart.image fS).card := Finset.card_union_le _ _
        _ ≤ vStart.card + vStart.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * vStart.card := by ring
    -- Split `vStart` for vertical paths: `vFull` (all `h` vertices of vertical path `j` are in `S`) vs `vExit` (has an exit edge in `H_out ∩ cylVertEdges`)
    let vPath (j : Fin 6) : Finset (CylVert h) := (Finset.univ : Finset (Fin h)).image (fun r => (r.succ, j))
    let sPath (j : Fin 6) : Finset (CylVert h) := (Finset.univ : Finset (Fin h)).image (fun r => (r.succ, j - (Fin.ofNat 6 r.1)))
    let vFull := vStart.filter (fun j => vPath j ⊆ S)
    let vExit := vStart.filter (fun j => ¬ (vPath j ⊆ S))
    let sFull := vStart.filter (fun j => sPath j ⊆ S)
    let sExit := vStart.filter (fun j => ¬ (sPath j ⊆ S))
    have hvFull_bound : h * vFull.card ≤ S.card := by
      have hdisj : Set.PairwiseDisjoint (↑vFull : Set (Fin 6)) vPath := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨r₂, _, heq⟩
        exact hne (congrArg Prod.snd heq).symm
      have hsub : vFull.biUnion vPath ⊆ S := Finset.biUnion_subset.mpr fun j hj => (Finset.mem_filter.mp hj).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj] at hcard
      have hsum : (∑ j ∈ vFull, (vPath j).card) = h * vFull.card := by
        calc (∑ j ∈ vFull, (vPath j).card)
            = ∑ _j ∈ vFull, h := Finset.sum_congr rfl fun j _ => by
                dsimp only [vPath]; rw [Finset.card_image_of_injective _ (fun a b hab => Fin.succ_injective _ (congrArg Prod.fst hab))]
                simp
          _ = h * vFull.card := by simp; ring
      omega
    have hsFull_bound : h * sFull.card ≤ S.card := by
      have hdisj : Set.PairwiseDisjoint (↑sFull : Set (Fin 6)) sPath := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨r₂, _, heq⟩
        have hr : r₂ = r₁ := Fin.succ_injective _ (congrArg Prod.fst heq)
        subst hr
        have hj : j₂ - (Fin.ofNat 6 r₂.1) = j₁ - (Fin.ofNat 6 r₂.1) := congrArg Prod.snd heq
        exact hne (sub_left_inj.mp hj).symm
      have hsub : sFull.biUnion sPath ⊆ S := Finset.biUnion_subset.mpr fun j hj => (Finset.mem_filter.mp hj).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj] at hcard
      have hsum : (∑ j ∈ sFull, (sPath j).card) = h * sFull.card := by
        calc (∑ j ∈ sFull, (sPath j).card)
            = ∑ _j ∈ sFull, h := Finset.sum_congr rfl fun j _ => by
                dsimp only [sPath]; rw [Finset.card_image_of_injective _ (fun a b hab => Fin.succ_injective _ (congrArg Prod.fst hab))]
                simp
          _ = h * sFull.card := by simp; ring
      omega
    -- Every `j ∈ vExit` gives a distinct exit edge in `H_out ∩ cylVertEdges h`, and every `j ∈ sExit`
    -- gives a distinct exit edge in `H_out ∩ cylSlantEdges h`!
    have hexit_vert : vExit.card ≤ (H_out ∩ cylVertEdges h).card := by
      -- For each `j ∈ vExit`, pick the minimum `r : Fin h` with `(r.succ, j) ∉ S` (necessarily `r.1 > 0`).
      have hex : ∀ j ∈ vExit, ∃ r : Fin h, 0 < r.1 ∧
          ((⟨r.1 - 1, by omega⟩ : Fin h).succ, j) ∈ S ∧ (r.succ, j) ∉ S := by
        intro j hj
        have hjStart : (r0.succ, j) ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hnot := (Finset.mem_filter.mp hj).2
        have hne : (Finset.univ.filter (fun r : Fin h => (r.succ, j) ∉ S)).Nonempty := by
          obtain ⟨v, hvP, hvnot⟩ := Finset.not_subset.mp hnot
          rcases Finset.mem_image.mp hvP with ⟨r, _, rfl⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnot⟩⟩
        let k := (Finset.univ.filter (fun r : Fin h => (r.succ, j) ∉ S)).min' hne
        have hk_not : (k.succ, j) ∉ S := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hk_pos : 0 < k.1 := by
          by_contra h0
          have hk0 : k = r0 := Fin.ext (by simp [r0]; omega)
          exact hk_not (hk0 ▸ hjStart)
        have hprev_in : ((⟨k.1 - 1, by omega⟩ : Fin h).succ, j) ∈ S := by
          by_contra hnotp
          have hle := Finset.min'_le (Finset.univ.filter (fun r : Fin h => (r.succ, j) ∉ S))
            (⟨k.1 - 1, by omega⟩ : Fin h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotp⟩)
          change k.1 ≤ k.1 - 1 at hle; omega
        exact ⟨k, hk_pos, hprev_in, hk_not⟩
      let pickE (j : Fin 6) : Finset (CylVert h) :=
        if hj : j ∈ vExit then
          let r := Classical.choose (hex j hj)
          {((Fin.castSucc r), j), (r.succ, j)}
        else ∅
      have hspec : ∀ j ∈ vExit, pickE j ∈ H_out ∩ cylVertEdges h := by
        intro j hj
        simp only [pickE, hj, ↓reduceDIte]
        set r := Classical.choose (hex j hj)
        obtain ⟨hrpos, hin, hout⟩ := Classical.choose_spec (hex j hj)
        have hprev_eq : Fin.castSucc r = (⟨r.1 - 1, by omega⟩ : Fin h).succ := Fin.ext (by simp; omega)
        rw [← hprev_eq] at hin
        have heV : ({(Fin.castSucc r, j), (r.succ, j)} : Finset (CylVert h)) ∈ cylVertEdges h :=
          Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩
        have heE : ({(Fin.castSucc r, j), (r.succ, j)} : Finset (CylVert h)) ∈ cylEdges h :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ heV))
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩, heV⟩
        · have : ({(Fin.castSucc r, j), (r.succ, j)} : Finset _) ∩ S = {(Fin.castSucc r, j)} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hout
            · rintro rfl; exact ⟨Or.inl rfl, hin⟩
          rw [this]; simp
        · have : ({(Fin.castSucc r, j), (r.succ, j)} : Finset _) ∩ (cylNonroots h \ S) = {(r.succ, j)} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            constructor; · rintro ⟨rfl | rfl, _, hxnot⟩; exact absurd hin hxnot; rfl
            · rintro rfl; exact ⟨Or.inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, hout⟩
          rw [this]; simp
      have hinj : Set.InjOn pickE ↑vExit := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe] at hj₁ hj₂
        simp only [pickE, hj₁, hj₂, ↓reduceDIte, pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact congrArg Prod.snd h1
        · exact congrArg Prod.snd h1
      calc vExit.card = (vExit.image pickE).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (H_out ∩ cylVertEdges h).card := Finset.card_le_card (Finset.image_subset_iff.mpr hspec)
    have hexit_slant : sExit.card ≤ (H_out ∩ cylSlantEdges h).card := by
      have hex : ∀ j ∈ sExit, ∃ r : Fin h, 0 < r.1 ∧
          ((⟨r.1 - 1, by omega⟩ : Fin h).succ, j - (Fin.ofNat 6 (r.1 - 1))) ∈ S ∧
          (r.succ, j - (Fin.ofNat 6 r.1)) ∉ S := by
        intro j hj
        have hjStart : (r0.succ, j - (Fin.ofNat 6 r0.1)) ∈ S := by
          simpa [r0] using (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hnot := (Finset.mem_filter.mp hj).2
        have hne : (Finset.univ.filter (fun r : Fin h => (r.succ, j - (Fin.ofNat 6 r.1)) ∉ S)).Nonempty := by
          obtain ⟨v, hvP, hvnot⟩ := Finset.not_subset.mp hnot
          rcases Finset.mem_image.mp hvP with ⟨r, _, rfl⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnot⟩⟩
        let k := (Finset.univ.filter (fun r : Fin h => (r.succ, j - (Fin.ofNat 6 r.1)) ∉ S)).min' hne
        have hk_not : (k.succ, j - (Fin.ofNat 6 k.1)) ∉ S := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hk_pos : 0 < k.1 := by
          by_contra h0
          have hk0 : k = r0 := Fin.ext (by simp [r0]; omega)
          exact hk_not (hk0 ▸ hjStart)
        have hprev_in : ((⟨k.1 - 1, by omega⟩ : Fin h).succ, j - (Fin.ofNat 6 (k.1 - 1))) ∈ S := by
          by_contra hnotp
          have hle := Finset.min'_le (Finset.univ.filter (fun r : Fin h => (r.succ, j - (Fin.ofNat 6 r.1)) ∉ S))
            (⟨k.1 - 1, by omega⟩ : Fin h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotp⟩)
          change k.1 ≤ k.1 - 1 at hle; omega
        exact ⟨k, hk_pos, hprev_in, hk_not⟩
      let pickE (j : Fin 6) : Finset (CylVert h) :=
        if hj : j ∈ sExit then
          let r := Classical.choose (hex j hj)
          {((Fin.castSucc r), (j - (Fin.ofNat 6 r.1)) + 1), (r.succ, j - (Fin.ofNat 6 r.1))}
        else ∅
      have hspec : ∀ j ∈ sExit, pickE j ∈ H_out ∩ cylSlantEdges h := by
        intro j hj
        simp only [pickE, hj, ↓reduceDIte]
        set r := Classical.choose (hex j hj)
        obtain ⟨hrpos, hin, hout⟩ := Classical.choose_spec (hex j hj)
        have hprev_eq : Fin.castSucc r = (⟨r.1 - 1, by omega⟩ : Fin h).succ := Fin.ext (by simp; omega)
        have hj_eq : (j - (Fin.ofNat 6 r.1)) + 1 = j - (Fin.ofNat 6 (r.1 - 1)) := by
          have : (Fin.ofNat 6 r.1) = (Fin.ofNat 6 (r.1 - 1)) + 1 := by
            have hr1 : r.1 = (r.1 - 1) + 1 := by omega
            conv_lhs => rw [hr1]
            exact fin6_ofNat_succ (r.1 - 1)
          rw [this, fin6_sub_add_one]
        rw [← hprev_eq, ← hj_eq] at hin
        have heS : ({(Fin.castSucc r, (j - (Fin.ofNat 6 r.1)) + 1), (r.succ, j - (Fin.ofNat 6 r.1))} : Finset (CylVert h)) ∈
            cylSlantEdges h :=
          Finset.mem_image.mpr ⟨(r, j - (Fin.ofNat 6 r.1)), Finset.mem_univ _, rfl⟩
        have heE : ({(Fin.castSucc r, (j - (Fin.ofNat 6 r.1)) + 1), (r.succ, j - (Fin.ofNat 6 r.1))} : Finset (CylVert h)) ∈
            cylEdges h :=
          Finset.mem_union_left _ (Finset.mem_union_right _ heS)
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩, heS⟩
        · have : ({(Fin.castSucc r, (j - (Fin.ofNat 6 r.1)) + 1), (r.succ, j - (Fin.ofNat 6 r.1))} : Finset _) ∩ S =
              {(Fin.castSucc r, (j - (Fin.ofNat 6 r.1)) + 1)} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hout
            · rintro rfl; exact ⟨Or.inl rfl, hin⟩
          rw [this]; simp
        · have : ({(Fin.castSucc r, (j - (Fin.ofNat 6 r.1)) + 1), (r.succ, j - (Fin.ofNat 6 r.1))} : Finset _) ∩
              (cylNonroots h \ S) = {(r.succ, j - (Fin.ofNat 6 r.1))} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
            constructor; · rintro ⟨rfl | rfl, _, hxnot⟩; exact absurd hin hxnot; rfl
            · rintro rfl; exact ⟨Or.inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, hout⟩
          rw [this]; simp
      have hinj : Set.InjOn pickE ↑sExit := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe] at hj₁ hj₂
        simp only [pickE, hj₁, hj₂, ↓reduceDIte, pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hr : Classical.choose (hex j₁ hj₁) = Classical.choose (hex j₂ hj₂) :=
            Fin.succ_injective _ (congrArg Prod.fst h2)
          have hj := congrArg Prod.snd h2
          rw [hr] at hj
          exact sub_left_inj.mp hj
        · exfalso
          have := congrArg (fun x => x.1.1) h1
          have := congrArg (fun x => x.1.1) h2
          simp at *; omega
      calc sExit.card = (sExit.image pickE).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (H_out ∩ cylSlantEdges h).card := Finset.card_le_card (Finset.image_subset_iff.mpr hspec)
    -- `cylVertEdges h` and `cylSlantEdges h` are disjoint, so `vExit.card + sExit.card ≤ H_out.card`!
    have hdVS : Disjoint (cylVertEdges h) (cylSlantEdges h) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨r₁, j₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨r₂, j₂⟩, _, heq⟩
      rw [pair_eq_pair_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := congrArg Prod.snd ha; have := congrArg Prod.snd hb
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all
      · have := congrArg (fun x => x.1.1) ha; have := congrArg (fun x => x.1.1) hb; simp at *; omega
    have hExit_le : vExit.card + sExit.card ≤ H_out.card := by
      have hd : Disjoint (H_out ∩ cylVertEdges h) (H_out ∩ cylSlantEdges h) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdVS
      have hsub : (H_out ∩ cylVertEdges h) ∪ (H_out ∩ cylSlantEdges h) ⊆ H_out :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hle
      omega
    have hvSplit : vFull.card + vExit.card = vStart.card :=
      card_filter_add_not _ _
    have hsSplit : sFull.card + sExit.card = vStart.card :=
      card_filter_add_not _ _
    -- Combine: `h * H_root.card ≤ 2 * h * vStart.card = h * (vFull + sFull) + h * (vExit + sExit) ≤ 2 * S.card + h * H_out.card`!
    have hpath : h * H_root.card ≤ h * H_out.card + 2 * S.card := by
      have h1 : h * (vFull.card + sFull.card) ≤ 2 * S.card := by nlinarith
      have h2 : h * (vExit.card + sExit.card) ≤ h * H_out.card := Nat.mul_le_mul_left h hExit_le
      have h3 : h * H_root.card ≤ h * (2 * vStart.card) := Nat.mul_le_mul_left h hHroot_le
      nlinarith
    -- Now `2 * h * H.card ≤ 2 * h * (H_in + H_root) = h * (2 * H_in + H_root + H_out) + h * H_root - h * H_out`!
    have h2 : 2 * (h * H.card) ≤ 2 * ((3 * h + 1) * S.card) := by
      have hmul := Nat.mul_le_mul_left h hhs_S
      have hHmul := Nat.mul_le_mul_left (2 * h) hH_le
      nlinarith
    omega
  -- Now prove the ring-deficit ordinary bound on `S ⊆ cylNonroots h`:
  -- For every `S ⊆ cylNonroots h` with `3 ≤ S.card`, `((cylEdges h).filter (· ⊆ S)).card + 5 ≤ 3 * S.card`!
  have hord_S : ∀ (S : Finset (CylVert h)), S ⊆ cylNonroots h → 3 ≤ S.card →
      ((cylEdges h).filter (fun e => e ⊆ S)).card + 5 ≤ 3 * S.card := by
    intro S hS hS3
    let E_S := (cylEdges h).filter (fun e => e ⊆ S)
    -- `2 * E_S.card = ∑ v ∈ S, degOf E_S v`, and `degOf E_S v ≤ 6`, so it suffices to show
    -- `∑ v ∈ S, (6 - degOf E_S v) ≥ 10`!
    have hdeg_le6 : ∀ v ∈ S, degOf E_S v ≤ 6 := fun v hv =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (hdeg_nonroot v (Finset.mem_filter.mp (hS hv)).2)
    have hhs_ES : ∑ v ∈ S, degOf E_S v = 2 * E_S.card := by
      refine handshaking_simple (fun e he => hSim e (Finset.mem_filter.mp he).1) ?_
      intro v hv
      rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
      exact (Finset.mem_filter.mp he).2 hve
    -- Suffices to show `10 ≤ ∑ v ∈ S, (6 - degOf E_S v)`!
    suffices hdef : 10 ≤ ∑ v ∈ S, (6 - degOf E_S v) by
      have hadd : (∑ v ∈ S, (6 - degOf E_S v)) + ∑ v ∈ S, degOf E_S v = 6 * S.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ v ∈ S, ((6 - degOf E_S v) + degOf E_S v)
            = ∑ _v ∈ S, 6 := Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hdeg_le6 v hv)
          _ = 6 * S.card := by simp; ring
      change E_S.card + 5 ≤ 3 * S.card
      omega
    -- Split by `rmin = min ring of S` vs `rmax = max ring of S`!
    let rings := S.image (fun v => v.1.1)
    have hrings_ne : rings.Nonempty := (Finset.card_pos.mp (by omega : 0 < S.card)).image _
    let rmin := rings.min' hrings_ne
    let rmax := rings.max' hrings_ne
    have hrmin_le : ∀ v ∈ S, rmin ≤ v.1.1 := fun v hv =>
      Finset.min'_le rings v.1.1 (Finset.mem_image_of_mem _ hv)
    have hrmax_ge : ∀ v ∈ S, v.1.1 ≤ rmax := fun v hv =>
      Finset.le_max' rings v.1.1 (Finset.mem_image_of_mem _ hv)
    let slice (r : ℕ) : Finset (CylVert h) := S.filter (fun v => v.1.1 = r)
    -- Helper: cap-ring internal degree on any subset `A ⊆ Fin 6`!
    -- For `r = h`, `e_cap(A)` satisfies `4 * |A| - 2 * e_cap(A) ≥ 4` (if `|A| = 1`), `≥ 6` (if `|A| ≥ 2`),
    -- and `6 * |A| - 2 * e_cap(A) ≥ 12` (if `|A| ≥ 3`)!
    let capAdj (j₁ j₂ : Fin 6) : Bool :=
      decide (j₂ = j₁ + 1 ∨ j₁ = j₂ + 1 ∨
        (j₁ = 0 ∧ j₂ = 2) ∨ (j₁ = 2 ∧ j₂ = 0) ∨
        (j₁ = 2 ∧ j₂ = 4) ∨ (j₁ = 4 ∧ j₂ = 2) ∨
        (j₁ = 4 ∧ j₂ = 0) ∨ (j₁ = 0 ∧ j₂ = 4))
    have hcap_fin : ∀ A : Finset (Fin 6),
        (1 ≤ A.card → (∑ j ∈ A, (A.filter (fun k => capAdj j k)).card) + 4 ≤ 4 * A.card) ∧
        (2 ≤ A.card → (∑ j ∈ A, (A.filter (fun k => capAdj j k)).card) + 6 ≤ 4 * A.card) ∧
        (3 ≤ A.card → (∑ j ∈ A, (A.filter (fun k => capAdj j k)).card) + 12 ≤ 6 * A.card) := by
      decide
    let ringAdj (j₁ j₂ : Fin 6) : Bool := decide (j₂ = j₁ + 1 ∨ j₁ = j₂ + 1)
    have hring_fin : ∀ A : Finset (Fin 6),
        (1 ≤ A.card → (∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card) + 4 ≤ 4 * A.card) ∧
        (2 ≤ A.card → (∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card) + 6 ≤ 4 * A.card) ∧
        (3 ≤ A.card → (∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card) + 12 ≤ 6 * A.card) := by
      decide
    -- Helper: bound `degOf E_S v` for `v ∈ slice r` in terms of `up`, `same`, `down`!
    have hdeg_split : ∀ (r : ℕ) (v : CylVert h), v ∈ slice r →
        degOf E_S v ≤
          (if r = h then ((slice r).image Prod.snd |>.filter (fun k => capAdj v.2 k)).card
           else ((slice r).image Prod.snd |>.filter (fun k => ringAdj v.2 k)).card) +
          (if r = rmin then 0 else
            ((slice (r - 1)).filter (fun w => w.2 = v.2 ∨ w.2 = v.2 + 1)).card) +
          (if r = rmax then 0 else 2) := by
      intro r ⟨vr, vj⟩ hv
      have hvS : (vr, vj) ∈ S := (Finset.mem_filter.mp hv).1
      have hvr : vr.1 = r := (Finset.mem_filter.mp hv).2
      have hvr_pos : 0 < vr.1 := (Finset.mem_filter.mp (hS hvS)).2
      let nbrs := S.filter (fun w => ({(vr, vj), w} : Finset (CylVert h)) ∈ E_S)
      have hdeg_eq : degOf E_S (vr, vj) = nbrs.card := by
        have hbij : nbrs.image (fun w => ({(vr, vj), w} : Finset (CylVert h))) =
            E_S.filter (fun e => (vr, vj) ∈ e) := by
          ext e
          simp only [Finset.mem_image, Finset.mem_filter, nbrs]
          constructor
          · rintro ⟨w, ⟨_, he⟩, rfl⟩; exact ⟨he, by simp⟩
          · rintro ⟨he, hmem⟩
            obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hSim e (Finset.mem_filter.mp he).1)
            have habS := (Finset.mem_filter.mp he).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact ⟨b, ⟨habS (by simp), he⟩, rfl⟩
            · exact ⟨a, ⟨habS (by simp), by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩
        rw [degOf, ← hbij, Finset.card_image_of_injOn]
        intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
        have hne1 : (vr, vj) ≠ w₁ := fun h => by
          have := hSim _ (Finset.mem_filter.mp hw₁.2).1; simp [h] at this
        dsimp only at heq
        have hmem : w₁ ∈ ({(vr, vj), w₂} : Finset (CylVert h)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hne1.symm
      rw [hdeg_eq]
      let nSame := nbrs.filter (fun w => w.1.1 = r)
      let nUp := nbrs.filter (fun w => w.1.1 + 1 = r)
      let nDown := nbrs.filter (fun w => w.1.1 = r + 1)
      have hcov : nbrs ⊆ nSame ∪ nUp ∪ nDown := by
        intro w hw
        have hwE := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).2).1
        rcases mem_cylEdges_iff.mp hwE with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hw, by dsimp only at h1; rw [← h1, hvr]⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, by dsimp only at h1; omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, by dsimp only at h1; omega⟩))
        · have hvrh : vr = Fin.last h := by
            have := mem_cylEdges_iff.mp hwE
            rcases this with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨ha, _, _⟩
            · exact h1.trans h2
            · omega
            · omega
            · exact ha
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hw, by rw [h2, ← hvrh, hvr]⟩))
      have hle_sum : nbrs.card ≤ nSame.card + nUp.card + nDown.card :=
        (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hnSame : nSame.card ≤ if r = h then ((slice r).image Prod.snd |>.filter (fun k => capAdj vj k)).card
          else ((slice r).image Prod.snd |>.filter (fun k => ringAdj vj k)).card := by
        have hinj : Set.InjOn (Prod.snd : CylVert h → Fin 6) ↑nSame := by
          intro w₁ hw₁ w₂ hw₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
          exact Prod.ext (Fin.ext (hw₁.2.trans hw₂.2.symm)) heq
        rw [← Finset.card_image_of_injOn hinj]
        split_ifs with hrh
        · refine Finset.card_le_card fun k hk => ?_
          rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨hwn, hwr⟩
          rcases Finset.mem_filter.mp hwn with ⟨hwS, hwE⟩
          have hwmem := mem_cylEdges_iff.mp (Finset.mem_filter.mp hwE).1
          have hwk : w.2 ∈ (slice r).image Prod.snd :=
            Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hwr⟩, rfl⟩
          refine Finset.mem_filter.mpr ⟨hwk, ?_⟩
          rcases hwmem with ⟨_, _, hj | hj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, hcase⟩
          · dsimp only at hj; simp [capAdj, hj]
          · dsimp only at hj; simp [capAdj, hj]
          · dsimp only at h1; omega
          · dsimp only at h1; omega
          · dsimp only at hcase; simp [capAdj, hcase]
        · refine Finset.card_le_card fun k hk => ?_
          rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨hwn, hwr⟩
          rcases Finset.mem_filter.mp hwn with ⟨hwS, hwE⟩
          have hwmem := mem_cylEdges_iff.mp (Finset.mem_filter.mp hwE).1
          have hwk : w.2 ∈ (slice r).image Prod.snd :=
            Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hwr⟩, rfl⟩
          refine Finset.mem_filter.mpr ⟨hwk, ?_⟩
          rcases hwmem with ⟨_, _, hj | hj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨ha, _, _⟩
          · dsimp only at hj; simp [ringAdj, hj]
          · dsimp only at hj; simp [ringAdj, hj]
          · dsimp only at h1; omega
          · dsimp only at h1; omega
          · exfalso; dsimp only at ha; have : vr.1 = h := congrArg Fin.val ha; omega
      have hnUp : nUp.card ≤ if r = rmin then 0 else
          ((slice (r - 1)).filter (fun w => w.2 = vj ∨ w.2 = vj + 1)).card := by
        split_ifs with hrm
        · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwn, hwr⟩
          have := hrmin_le w (Finset.mem_filter.mp hwn).1
          omega
        · refine Finset.card_le_card fun w hw => ?_
          rcases Finset.mem_filter.mp hw with ⟨hwn, hwr⟩
          rcases Finset.mem_filter.mp hwn with ⟨hwS, hwE⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwS, by omega⟩, ?_⟩
          rcases mem_cylEdges_iff.mp (Finset.mem_filter.mp hwE).1 with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, hj | hj⟩ | ⟨ha, hb, _⟩
          · dsimp only at h1; have := congrArg Fin.val h1; omega
          · dsimp only at h1; omega
          · dsimp only at hj; exact Or.inl hj.symm
          · dsimp only at hj; exact Or.inr hj
          · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
      have hnDown : nDown.card ≤ if r = rmax then 0 else 2 := by
        split_ifs with hrm
        · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwn, hwr⟩
          have := hrmax_ge w (Finset.mem_filter.mp hwn).1
          omega
        · have hsub : nDown ⊆ {(⟨r + 1, by
              have : r < rmax := lt_of_le_of_ne (hrmax_ge (vr, vj) hvS |> fun h' => hvr ▸ h') hrm
              have hrm_le : rmax ≤ h := by
                obtain ⟨z, hzS, hzr⟩ := Finset.mem_image.mp (Finset.max'_mem rings hrings_ne)
                have := z.1.2; omega
              omega⟩, vj), (⟨r + 1, by
              have : r < rmax := lt_of_le_of_ne (hrmax_ge (vr, vj) hvS |> fun h' => hvr ▸ h') hrm
              have hrm_le : rmax ≤ h := by
                obtain ⟨z, hzS, hzr⟩ := Finset.mem_image.mp (Finset.max'_mem rings hrings_ne)
                have := z.1.2; omega
              omega⟩, vj - 1)} := by
            intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwn, hwr⟩
            have hwE := (Finset.mem_filter.mp (Finset.mem_filter.mp hwn).2).1
            rcases mem_cylEdges_iff.mp hwE with ⟨h1, _, _⟩ | ⟨_, hj⟩ | ⟨h1, _⟩ | ⟨ha, hb, _⟩
            · dsimp only at h1; have := congrArg Fin.val h1; omega
            · dsimp only at hj
              rcases hj with hj | hj
              · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (Fin.ext hwr) hj))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext (Fin.ext hwr) (fin6_eq_sub_one hj))))
            · dsimp only at h1; omega
            · exfalso; dsimp only at ha hb; have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
      dsimp only
      omega
    -- Slice deficit helper:
    have hslice_inj : ∀ r, Set.InjOn (Prod.snd : CylVert h → Fin 6) ↑(slice r) := fun r w₁ hw₁ w₂ hw₂ heq => by
      rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
      exact Prod.ext (Fin.ext (hw₁.2.trans hw₂.2.symm)) heq
    have hslice_def_top : rmin < rmax →
        (1 ≤ (slice rmin).card → 4 ≤ ∑ v ∈ slice rmin, (6 - degOf E_S v)) ∧
        (2 ≤ (slice rmin).card → 6 ≤ ∑ v ∈ slice rmin, (6 - degOf E_S v)) := by
      intro hlt
      have hrmin_lt_h : rmin < h := by
        obtain ⟨z, _, hzr⟩ := Finset.mem_image.mp (Finset.max'_mem rings hrings_ne)
        have := z.1.2; omega
      let A := (slice rmin).image Prod.snd
      have hAcard : A.card = (slice rmin).card := Finset.card_image_of_injOn (hslice_inj rmin)
      have hsum_deg : ∑ v ∈ slice rmin, degOf E_S v ≤
          (∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card) + 2 * A.card := by
        have hle := Finset.sum_le_sum fun v hv => hdeg_split rmin v hv
        have hrne : rmin ≠ h := by omega
        have hrne2 : rmin ≠ rmax := by omega
        simp only [hrne, hrne2, ↓reduceIte, add_zero] at hle
        rw [Finset.sum_add_distrib] at hle
        have h1 : (∑ v ∈ slice rmin, (A.filter (fun k => ringAdj v.2 k)).card) =
            ∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card :=
          (Finset.sum_image (f := fun j => (A.filter (fun k => ringAdj j k)).card)
            (g := Prod.snd) (hslice_inj rmin)).symm
        have h2 : (∑ _v ∈ slice rmin, 2) = 2 * A.card := by rw [hAcard]; simp; ring
        rw [h1, h2] at hle; exact hle
      have hsum_add : (∑ v ∈ slice rmin, (6 - degOf E_S v)) + ∑ v ∈ slice rmin, degOf E_S v = 6 * A.card := by
        rw [← Finset.sum_add_distrib, hAcard]
        calc ∑ v ∈ slice rmin, ((6 - degOf E_S v) + degOf E_S v)
            = ∑ _v ∈ slice rmin, 6 := Finset.sum_congr rfl fun v hv =>
                Nat.sub_add_cancel (hdeg_le6 v (Finset.mem_filter.mp hv).1)
          _ = 6 * (slice rmin).card := by simp; ring
      constructor
      · intro h1; have := (hring_fin A).1 (by omega); omega
      · intro h2; have := (hring_fin A).2.1 (by omega); omega
    have hslice_def_bot : rmin < rmax →
        (1 ≤ (slice rmax).card → 4 ≤ ∑ v ∈ slice rmax, (6 - degOf E_S v)) ∧
        (2 ≤ (slice rmax).card → 6 ≤ ∑ v ∈ slice rmax, (6 - degOf E_S v)) := by
      intro hlt
      let A := (slice rmax).image Prod.snd
      have hAcard : A.card = (slice rmax).card := Finset.card_image_of_injOn (hslice_inj rmax)
      have hsum_deg : ∑ v ∈ slice rmax, degOf E_S v ≤
          (if rmax = h then ∑ j ∈ A, (A.filter (fun k => capAdj j k)).card
           else ∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card) + 2 * A.card := by
        have hle := Finset.sum_le_sum fun v hv => hdeg_split rmax v hv
        have hrne : rmax ≠ rmin := by omega
        simp only [hrne, ↓reduceIte, add_zero] at hle
        rw [Finset.sum_add_distrib] at hle
        have hup2 : ∑ v ∈ slice rmax,
            ((slice (rmax - 1)).filter (fun w => w.2 = v.2 ∨ w.2 = v.2 + 1)).card ≤ 2 * A.card := by
          calc ∑ v ∈ slice rmax, ((slice (rmax - 1)).filter (fun w => w.2 = v.2 ∨ w.2 = v.2 + 1)).card
              ≤ ∑ _v ∈ slice rmax, 2 := Finset.sum_le_sum fun v _ => by
                  have hsub : ((slice (rmax - 1)).filter (fun w => w.2 = v.2 ∨ w.2 = v.2 + 1)).image Prod.snd ⊆
                      {v.2, v.2 + 1} := by
                    intro k hk
                    rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
                    rcases (Finset.mem_filter.mp hw).2 with h1 | h2
                    · simp [h1]
                    · simp [h2]
                  rw [← Finset.card_image_of_injOn (Set.InjOn.mono (Finset.filter_subset _ _) (hslice_inj (rmax - 1)))]
                  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
            _ = 2 * A.card := by rw [hAcard]; simp; ring
        have h1 : (∑ v ∈ slice rmax,
            if rmax = h then (A.filter (fun k => capAdj v.2 k)).card
            else (A.filter (fun k => ringAdj v.2 k)).card) =
            if rmax = h then ∑ j ∈ A, (A.filter (fun k => capAdj j k)).card
            else ∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card := by
          split_ifs
          · exact (Finset.sum_image (f := fun j => (A.filter (fun k => capAdj j k)).card)
              (g := Prod.snd) (hslice_inj rmax)).symm
          · exact (Finset.sum_image (f := fun j => (A.filter (fun k => ringAdj j k)).card)
              (g := Prod.snd) (hslice_inj rmax)).symm
        rw [h1] at hle
        omega
      have hsum_add : (∑ v ∈ slice rmax, (6 - degOf E_S v)) + ∑ v ∈ slice rmax, degOf E_S v = 6 * A.card := by
        rw [← Finset.sum_add_distrib, hAcard]
        calc ∑ v ∈ slice rmax, ((6 - degOf E_S v) + degOf E_S v)
            = ∑ _v ∈ slice rmax, 6 := Finset.sum_congr rfl fun v hv =>
                Nat.sub_add_cancel (hdeg_le6 v (Finset.mem_filter.mp hv).1)
          _ = 6 * (slice rmax).card := by simp; ring
      constructor
      · intro h1
        split_ifs at hsum_deg
        · have := (hcap_fin A).1 (by omega); omega
        · have := (hring_fin A).1 (by omega); omega
      · intro h2
        split_ifs at hsum_deg
        · have := (hcap_fin A).2.1 (by omega); omega
        · have := (hring_fin A).2.1 (by omega); omega
    -- Now split `rmin = rmax` vs `rmin < rmax`!
    by_cases heq : rmin = rmax
    · -- Single ring: `S = slice rmin`, `3 ≤ A.card`, deficit `≥ 12 ≥ 10`!
      have hSeq : S = slice rmin := by
        ext v; simp only [slice, Finset.mem_filter, iff_self_and]
        intro hv; have h1 := hrmin_le v hv; have h2 := hrmax_ge v hv; omega
      let A := (slice rmin).image Prod.snd
      have hAcard : A.card = S.card := by
        dsimp only [A]; rw [Finset.card_image_of_injOn (hslice_inj rmin), ← hSeq]
      have hsum_deg : ∑ v ∈ S, degOf E_S v ≤
          if rmin = h then ∑ j ∈ A, (A.filter (fun k => capAdj j k)).card
          else ∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card := by
        conv_lhs => rw [hSeq]
        have hle := Finset.sum_le_sum fun v hv => hdeg_split rmin v hv
        simp only [← heq, ↓reduceIte, add_zero] at hle
        have h1 : (∑ v ∈ slice rmin,
            if rmin = h then (A.filter (fun k => capAdj v.2 k)).card
            else (A.filter (fun k => ringAdj v.2 k)).card) =
            if rmin = h then ∑ j ∈ A, (A.filter (fun k => capAdj j k)).card
            else ∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card := by
          split_ifs
          · exact (Finset.sum_image (f := fun j => (A.filter (fun k => capAdj j k)).card)
              (g := Prod.snd) (hslice_inj rmin)).symm
          · exact (Finset.sum_image (f := fun j => (A.filter (fun k => ringAdj j k)).card)
              (g := Prod.snd) (hslice_inj rmin)).symm
        rw [h1] at hle
        exact hle
      have hsum_add : (∑ v ∈ S, (6 - degOf E_S v)) + ∑ v ∈ S, degOf E_S v = 6 * A.card := by
        rw [← Finset.sum_add_distrib, hAcard]
        calc ∑ v ∈ S, ((6 - degOf E_S v) + degOf E_S v)
            = ∑ _v ∈ S, 6 := Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hdeg_le6 v hv)
          _ = 6 * S.card := by simp; ring
      split_ifs at hsum_deg
      · have := (hcap_fin A).2.2 (by omega); omega
      · have := (hring_fin A).2.2 (by omega); omega
    · -- `rmin < rmax`:
      have hlt : rmin < rmax := lt_of_le_of_ne (Finset.min'_le rings rmax (Finset.max'_mem rings hrings_ne)) heq
      have htop_pos : 1 ≤ (slice rmin).card := by
        obtain ⟨v, hvS, hvr⟩ := Finset.mem_image.mp (Finset.min'_mem rings hrings_ne)
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hvr⟩⟩
      have hbot_pos : 1 ≤ (slice rmax).card := by
        obtain ⟨v, hvS, hvr⟩ := Finset.mem_image.mp (Finset.max'_mem rings hrings_ne)
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hvr⟩⟩
      have hdisj_tb : Disjoint (slice rmin) (slice rmax) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have htb_sub : slice rmin ∪ slice rmax ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      by_cases htop2 : 2 ≤ (slice rmin).card
      · have h1 := (hslice_def_top hlt).2 htop2
        have h2 := (hslice_def_bot hlt).1 hbot_pos
        have hle := Finset.sum_le_sum_of_subset (f := fun v => 6 - degOf E_S v) htb_sub
        rw [Finset.sum_union hdisj_tb] at hle; omega
      · by_cases hbot2 : 2 ≤ (slice rmax).card
        · have h1 := (hslice_def_top hlt).1 htop_pos
          have h2 := (hslice_def_bot hlt).2 hbot2
          have hle := Finset.sum_le_sum_of_subset (f := fun v => 6 - degOf E_S v) htb_sub
          rw [Finset.sum_union hdisj_tb] at hle; omega
        · -- Both `|slice rmin| = 1` and `|slice rmax| = 1`, so since `|S| ≥ 3`, pick minimum intermediate ring `rmid`!
          have htop1 : (slice rmin).card = 1 := by omega
          have hbot1 : (slice rmax).card = 1 := by omega
          let midRings := rings.filter (fun r => rmin < r ∧ r < rmax)
          have hmid_ne : midRings.Nonempty := by
            have hcard_tb : (slice rmin ∪ slice rmax).card = 2 := by
              rw [Finset.card_union_of_disjoint hdisj_tb, htop1, hbot1]
            have hne : (S \ (slice rmin ∪ slice rmax)).Nonempty :=
              Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset htb_sub]; omega)
            obtain ⟨v, hv⟩ := hne
            rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvnot⟩
            have h1 := hrmin_le v hvS
            have h2 := hrmax_ge v hvS
            have hne1 : v.1.1 ≠ rmin := fun h => hvnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvS, h⟩))
            have hne2 : v.1.1 ≠ rmax := fun h => hvnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvS, h⟩))
            exact ⟨v.1.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hvS, by omega, by omega⟩⟩
          let rmid := midRings.min' hmid_ne
          have hrmid_mem := Finset.mem_filter.mp (Finset.min'_mem midRings hmid_ne)
          have hrmid_bounds : rmin < rmid ∧ rmid < rmax := hrmid_mem.2
          have hrmid_lt_h : rmid < h := by
            obtain ⟨z, _, hzr⟩ := Finset.mem_image.mp (Finset.max'_mem rings hrings_ne)
            have := z.1.2; omega
          have hmid_pos : 1 ≤ (slice rmid).card := by
            obtain ⟨v, hvS, hvr⟩ := Finset.mem_image.mp hrmid_mem.1
            exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hvr⟩⟩
          -- Prove `2 ≤ ∑ v ∈ slice rmid, (6 - degOf E_S v)`!
          have hmid_def : 2 ≤ ∑ v ∈ slice rmid, (6 - degOf E_S v) := by
            -- Note `|(slice (rmid - 1))| ≤ 1` (either `rmid - 1 = rmin` of size 1, or empty by minimality of `rmid`)!
            have hprev_le1 : (slice (rmid - 1)).card ≤ 1 := by
              by_cases hprev : rmid - 1 = rmin
              · rw [hprev, htop1]
              · have hempty : slice (rmid - 1) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro w hw
                  have hwS := (Finset.mem_filter.mp hw).1
                  have hwr := (Finset.mem_filter.mp hw).2
                  have hmem : rmid - 1 ∈ midRings :=
                    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, hwS, hwr⟩, by omega, by omega⟩
                  have hle := Finset.min'_le midRings (rmid - 1) hmem
                  omega
                rw [hempty]; simp
            let A := (slice rmid).image Prod.snd
            have hAcard : A.card = (slice rmid).card := Finset.card_image_of_injOn (hslice_inj rmid)
            -- Sum of upward degrees from `slice rmid` to `slice (rmid - 1)` is at most `2 * |(slice (rmid - 1))| ≤ 2`!
            have hup_sum : ∑ v ∈ slice rmid,
                ((slice (rmid - 1)).filter (fun w => w.2 = v.2 ∨ w.2 = v.2 + 1)).card ≤ 2 := by
              calc ∑ v ∈ slice rmid, ((slice (rmid - 1)).filter (fun w => w.2 = v.2 ∨ w.2 = v.2 + 1)).card
                  = ∑ v ∈ slice rmid, ∑ w ∈ slice (rmid - 1), if w.2 = v.2 ∨ w.2 = v.2 + 1 then 1 else 0 := by
                      refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.card_filter]
                _ = ∑ w ∈ slice (rmid - 1), ∑ v ∈ slice rmid, if w.2 = v.2 ∨ w.2 = v.2 + 1 then 1 else 0 :=
                      Finset.sum_comm
                _ ≤ ∑ _w ∈ slice (rmid - 1), 2 := Finset.sum_le_sum fun w _ => by
                      rw [← Finset.card_filter]
                      have hsub : ((slice rmid).filter (fun v => w.2 = v.2 ∨ w.2 = v.2 + 1)).image Prod.snd ⊆
                          {w.2, w.2 - 1} := by
                        intro k hk
                        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
                        rcases (Finset.mem_filter.mp hv).2 with h1 | h2
                        · exact Finset.mem_insert.mpr (Or.inl h1.symm)
                        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (fin6_eq_sub_one h2)))
                      rw [← Finset.card_image_of_injOn (Set.InjOn.mono (Finset.filter_subset _ _) (hslice_inj rmid))]
                      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
                _ = 2 * (slice (rmid - 1)).card := by simp; ring
                _ ≤ 2 := by omega
            have hsum_deg : ∑ v ∈ slice rmid, degOf E_S v ≤
                (∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card) + 2 + 2 * A.card := by
              have hle := Finset.sum_le_sum fun v hv => hdeg_split rmid v hv
              have hrne1 : rmid ≠ h := by omega
              have hrne2 : rmid ≠ rmin := by omega
              have hrne3 : rmid ≠ rmax := by omega
              simp only [hrne1, hrne2, hrne3, ↓reduceIte] at hle
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
              have h1 : (∑ v ∈ slice rmid, (A.filter (fun k => ringAdj v.2 k)).card) =
                  ∑ j ∈ A, (A.filter (fun k => ringAdj j k)).card :=
                (Finset.sum_image (f := fun j => (A.filter (fun k => ringAdj j k)).card)
                  (g := Prod.snd) (hslice_inj rmid)).symm
              have h2 : (∑ _v ∈ slice rmid, 2) = 2 * A.card := by rw [hAcard]; simp; ring
              rw [h1, h2] at hle
              omega
            have hsum_add : (∑ v ∈ slice rmid, (6 - degOf E_S v)) + ∑ v ∈ slice rmid, degOf E_S v = 6 * A.card := by
              rw [← Finset.sum_add_distrib, hAcard]
              calc ∑ v ∈ slice rmid, ((6 - degOf E_S v) + degOf E_S v)
                  = ∑ _v ∈ slice rmid, 6 := Finset.sum_congr rfl fun v hv =>
                      Nat.sub_add_cancel (hdeg_le6 v (Finset.mem_filter.mp hv).1)
                _ = 6 * (slice rmid).card := by simp; ring
            have hringA := (hring_fin A).1 (by omega)
            omega
          have hdisj_m : Disjoint (slice rmin ∪ slice rmax) (slice rmid) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            have hm := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with ha | hb
            · have := (Finset.mem_filter.mp ha).2; omega
            · have := (Finset.mem_filter.mp hb).2; omega
          have hall_sub : slice rmin ∪ slice rmax ∪ slice rmid ⊆ S :=
            Finset.union_subset htb_sub (Finset.filter_subset _ _)
          have hle := Finset.sum_le_sum_of_subset (f := fun v => 6 - degOf E_S v) hall_sub
          rw [Finset.sum_union hdisj_m, Finset.sum_union hdisj_tb] at hle
          have h1 := (hslice_def_top hlt).1 htop_pos
          have h2 := (hslice_def_bot hlt).1 hbot_pos
          omega
  -- Now finish `HasRooted2Density (cylEdges h) (cylRoots h) (3 * h + 1) h`!
  constructor
  · intro H hH
    let S := vertsOf H \ cylRoots h
    have hS : S ⊆ cylNonroots h := by
      intro v hv
      have hnotR := (Finset.mem_sdiff.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h0
      have hv0 : v.1 = 0 := Fin.ext (by change v.1.1 = 0; omega)
      exact hnotR (Finset.mem_image.mpr ⟨v.2, Finset.mem_univ _, Prod.ext hv0.symm rfl⟩)
    have hH_sub : H ⊆ (cylEdges h).filter (fun e => e ⊆ S ∪ cylRoots h) := by
      intro e he
      refine Finset.mem_filter.mpr ⟨hH he, fun v hv => ?_⟩
      by_cases hvR : v ∈ cylRoots h
      · exact Finset.mem_union_right _ hvR
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he, hv⟩, hvR⟩)
    exact (Nat.mul_le_mul_left h (Finset.card_le_card hH_sub)).trans (hrooted_S S hS)
  · intro H hH hV3
    let R0 := vertsOf H ∩ cylRoots h
    let S := vertsOf H \ cylRoots h
    have hS : S ⊆ cylNonroots h := by
      intro v hv
      have hnotR := (Finset.mem_sdiff.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h0
      have hv0 : v.1 = 0 := Fin.ext (by change v.1.1 = 0; omega)
      exact hnotR (Finset.mem_image.mpr ⟨v.2, Finset.mem_univ _, Prod.ext hv0.symm rfl⟩)
    have hVsplit : R0.card + S.card = (vertsOf H).card := by
      rw [Nat.add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    by_cases hR2 : 2 ≤ R0.card
    · -- Rooted bound suffices!
      have hH_sub : H ⊆ (cylEdges h).filter (fun e => e ⊆ S ∪ cylRoots h) := by
        intro e he
        refine Finset.mem_filter.mpr ⟨hH he, fun v hv => ?_⟩
        by_cases hvR : v ∈ cylRoots h
        · exact Finset.mem_union_right _ hvR
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he, hv⟩, hvR⟩)
      have hrb := (Nat.mul_le_mul_left h (Finset.card_le_card hH_sub)).trans (hrooted_S S hS)
      have hSle : S.card ≤ (vertsOf H).card - 2 := by omega
      have h1 := Nat.mul_le_mul_left (3 * h + 1) hSle
      omega
    · -- `R0.card ≤ 1`! Every root has degree `≤ 2` in `cylEdges h`!
      have hH_le : H.card ≤ ((cylEdges h).filter (fun e => e ⊆ S)).card + 2 * R0.card := by
        have hcov : H ⊆ (cylEdges h).filter (fun e => e ⊆ S) ∪
            R0.biUnion (fun r => (cylEdges h).filter (fun e => r ∈ e)) := by
          intro e he
          by_cases heS : e ⊆ S
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hH he, heS⟩)
          · obtain ⟨r, hre, hrnotS⟩ := Finset.not_subset.mp heS
            have hrR : r ∈ cylRoots h := by
              by_contra hrnotR
              exact hrnotS (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he, hre⟩, hrnotR⟩)
            have hrR0 : r ∈ R0 := Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he, hre⟩, hrR⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hrR0, Finset.mem_filter.mpr ⟨hH he, hre⟩⟩)
        calc H.card ≤ ((cylEdges h).filter (fun e => e ⊆ S)).card +
              (R0.biUnion (fun r => (cylEdges h).filter (fun e => r ∈ e))).card :=
              (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          _ ≤ ((cylEdges h).filter (fun e => e ⊆ S)).card +
              ∑ r ∈ R0, ((cylEdges h).filter (fun e => r ∈ e)).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ ((cylEdges h).filter (fun e => e ⊆ S)).card + ∑ _r ∈ R0, 2 := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun r hr => ?_) _
              rcases Finset.mem_image.mp (Finset.mem_inter.mp hr).2 with ⟨j, _, rfl⟩
              exact hdeg_root j
          _ = ((cylEdges h).filter (fun e => e ⊆ S)).card + 2 * R0.card := by simp; ring
      by_cases hS3 : 3 ≤ S.card
      · have hos := hord_S S hS hS3
        have h3 : H.card ≤ 3 * ((vertsOf H).card - 2) + 1 := by omega
        have hmul := Nat.mul_le_mul_left h h3
        nlinarith
      · -- `S.card ≤ 2` and `R0.card ≤ 1` and `R0.card + S.card ≥ 3`, so `R0.card = 1, S.card = 2, |V(H)| = 3`!
        have hS2 : S.card = 2 := by omega
        have hR1 : R0.card = 1 := by omega
        have hHin_le1 : ((cylEdges h).filter (fun e => e ⊆ S)).card ≤ 1 := by
          have hsub : (cylEdges h).filter (fun e => e ⊆ S) ⊆ S.powersetCard 2 := fun e he =>
            Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, hSim e (Finset.mem_filter.mp he).1⟩
          calc ((cylEdges h).filter (fun e => e ⊆ S)).card ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
            _ = S.card.choose 2 := Finset.card_powersetCard 2 S
            _ = 1 := by rw [hS2]; decide
        have hH3 : H.card ≤ 3 := by omega
        have hVeq3 : (vertsOf H).card - 2 = 1 := by omega
        rw [hVeq3]
        nlinarith

/-- **Existence of an Arbitrarily Tight Anti-Clique Absorber at `q = 3`:**
Given any `3`-clique `Q = {a, b, c}` on `ℕ` and any `∇_3 Q` (three disjoint singletons `w_{ab}, w_{bc}, w_{ca}`
forming a `C_6` on `{a, w_{ab}, b, w_{bc}, c, w_{ca}}` with edges `E_S1`), for every `h ≥ 1` and
every `used ⊇ V_S1`, there exists a `K_3`-absorber for `(E_S1, V_S1)` using fresh vertices outside `used`
with `HasRooted2Density E_A V_S1 (3 * h + 1) h`. -/
theorem exists_anticlique_absorber_q3 {h : ℕ} (hh : 1 ≤ h)
    {a b c wab wbc wca : ℕ}
    (hDistinct : ([a, wab, b, wbc, c, wca] : List ℕ).Nodup)
    (used : Finset ℕ)
    (hUsed : ({a, wab, b, wbc, c, wca} : Finset ℕ) ⊆ used) :
    let E_S1 : Finset (Finset ℕ) := {{a, wab}, {wab, b}, {b, wbc}, {wbc, c}, {c, wca}, {wca, a}}
    let V_S1 : Finset ℕ := {a, wab, b, wbc, c, wca}
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
      IsKqAbsorber 3 E_S1 E_A V_S1 B₁ B₂ ∧
      Disjoint (vertsOf E_A \ V_S1) used ∧
      HasRooted2Density E_A V_S1 (3 * h + 1) h := by
  intro E_S1 V_S1
  -- Map `Fin 6` to `[a, wab, b, wbc, c, wca]`!
  let ringMap : Fin 6 → ℕ := fun j =>
    match j.1 with
    | 0 => a
    | 1 => wab
    | 2 => b
    | 3 => wbc
    | 4 => c
    | _ => wca
  have hring_inj : Function.Injective ringMap := by
    have hnd := List.nodup_iff_injective_getElem.mp hDistinct
    intro j₁ j₂ heq
    have h1 : ([a, wab, b, wbc, c, wca] : List ℕ)[j₁.1]'(by simp) = ringMap j₁ := by
      fin_cases j₁ <;> rfl
    have h2 : ([a, wab, b, wbc, c, wca] : List ℕ)[j₂.1]'(by simp) = ringMap j₂ := by
      fin_cases j₂ <;> rfl
    have hget := @hnd ⟨j₁.1, by simp⟩ ⟨j₂.1, by simp⟩ (by simpa [h1, h2] using heq)
    exact Fin.ext (congrArg Fin.val hget)
  let g : CylVert h → ℕ := fun v => ringMap v.2
  have hg_inj : Set.InjOn g ↑(cylRoots h) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rcases Finset.mem_image.mp hx with ⟨jx, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨jy, _, rfl⟩
    have := hring_inj hxy
    exact Prod.ext rfl this
  have hg_mem : ∀ x ∈ cylRoots h, g x ∈ used := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    refine hUsed ?_
    fin_cases j <;> simp [g, ringMap]
  obtain ⟨f, hfinj, hfR, hdisj⟩ := exists_fresh_embedding (cylRoots h) used g hg_inj hg_mem
  have hf_root : ∀ j : Fin 6, f (0, j) = ringMap j := fun j =>
    hfR (0, j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hR_img : (cylRoots h).image f = V_S1 := by
    ext x
    simp only [cylRoots, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, hf_root, V_S1, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp [ringMap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have hL_img : mapEdges f (cylLeave h) = E_S1 := by
    ext e
    simp only [mapEdges, cylLeave, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, Finset.image_insert, Finset.image_singleton, hf_root, E_S1,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp [ringMap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  refine ⟨mapEdges f (cylEdges h), mapEdges f (cylB1 h), mapEdges f (cylB2 h), ?_, ?_, ?_⟩
  · have hAbs := mapEdges_isKqAbsorber f hfinj (cyl_isKqAbsorber hh)
    rwa [hL_img, hR_img] at hAbs
  · rw [mapEdges_vertsOf, ← hR_img, ← image_sdiff_inj f hfinj]
    exact Disjoint.mono_left (Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl)) hdisj
  · have hDens := mapEdges_hasRooted2Density f hfinj (cyl_density hh)
    rwa [hR_img] at hDens

end CylinderQ3

/-! ### Part 4: Depth-`ℓ` Bipartite-Line-Graph Star Transformer for All `q ≥ 4` (Construction 5.1) -/


end DKPAbsorberBarrier.CylinderQ3
