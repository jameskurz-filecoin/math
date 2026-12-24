module

public import Vizing.Wave17ItalianVizing

/-!
# Sealed-Partition Italian & Roman Vizing Bounds, Double Stars, and Fractional Roman Vizing

Formalizes:
1. Faithful Roman domination (`IsRomanDom`, `gammaRoman`) and the classical sandwich
   `γ(G) ≤ γ_I(G) ≤ γ_R(G) ≤ 2 * γ(G)`.
2. Sealed minimum dominating partitions (`HasSealedPartition`).
3. **Theorem 1 (`italian_vizing_sealed`, `roman_vizing_sealed`):**
   If `G` has a sealed minimum dominating partition, then for every finite simple graph `H`:
   - `γ(G) * γ_I(H) ≤ γ_I(G □ H)` and `γ_I(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`,
   - `γ(G) * γ_R(H) ≤ γ_R(G □ H)` and `γ_R(G) * γ_R(H) ≤ 2 * γ_R(G □ H)`.
4. **Theorem 2 (`doubleStar_hasSealedPartition`, `italian_vizing_doubleStar`,
   `roman_vizing_doubleStar`):**
   Every double star `DS(a, b)` (`1 ≤ a`, `1 ≤ b`) has `γ(DS(a, b)) = 2` and a sealed
   partition, hence satisfies both strong forms and both `1/2` conjectures against every `H`.
5. **Theorem 3 (`roman_vizing_ge_fracRoman`, `roman_vizing_maxDeg_bound`):**
   For every fractional Roman dual weight `μ : W → ℚ` on `H` (`0 ≤ μ w ≤ 1` and
   `μ w + ∑ u ∈ N_H(w), μ u ≤ 2`) and every finite simple graph `G`:
   `(∑ w, μ w) * γ(G) ≤ γ_R(G □ H)`.
   In particular, if `Δ(H) ≤ d` with `1 ≤ d`, then
   `(2 * |V(H)| / (d + 1)) * γ(G) ≤ γ_R(G □ H)`.
-/

@[expose] public section

namespace Vizing
open Finset

section RomanDomination

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A Roman dominating function assigns values in `{0, 1, 2}` to vertices so that every
vertex labeled `0` has an adjacent vertex labeled `2`. -/
def IsRomanDom (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 2

/-- The Roman domination number `γ_R(G)`: minimum total weight over all Roman dominating
functions of `G`. -/
noncomputable def gammaRoman (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsRomanDom G f ∧ ∑ v, f v = m}

omit [Fintype V] [DecidableEq V] in
lemma isRomanDom_const_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsRomanDom G (fun _ => 1) :=
  ⟨fun _ => Nat.le_succ 1, fun _ h => by cases h⟩

omit [DecidableEq V] in
lemma exists_min_romanDom (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : V → ℕ, IsRomanDom G f ∧ ∑ v, f v = gammaRoman G := by
  apply Nat.sInf_mem (s := {m : ℕ | ∃ f : V → ℕ, IsRomanDom G f ∧ ∑ v, f v = m})
  exact ⟨_, fun _ => 1, isRomanDom_const_one G, rfl⟩

omit [DecidableEq V] in
lemma gammaRoman_le_sum {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    (hf : IsRomanDom G f) : gammaRoman G ≤ ∑ v, f v :=
  Nat.sInf_le ⟨f, hf, rfl⟩

omit [DecidableEq V] in
/-- Every Roman dominating function is an Italian dominating function. -/
lemma IsRomanDom.isItalianDom {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    (hf : IsRomanDom G f) : IsItalianDom G f := by
  refine ⟨hf.1, fun v hv0 => ?_⟩
  obtain ⟨u, hadj, hu2⟩ := hf.2 v hv0
  have hunb : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj
  calc
    2 = f u := hu2.symm
    _ ≤ ∑ w ∈ G.neighborFinset v, f w := single_le_sum (fun _ _ => Nat.zero_le _) hunb

omit [DecidableEq V] in
/-- Classical inequality: `γ_I(G) ≤ γ_R(G)`. -/
lemma gammaItalian_le_gammaRoman (G : SimpleGraph V) [DecidableRel G.Adj] :
    gammaItalian G ≤ gammaRoman G := by
  obtain ⟨f, hf, hsum⟩ := exists_min_romanDom G
  exact (gammaItalian_le_sum hf.isItalianDom).trans_eq hsum

/-- Classical lower sandwich: `γ(G) ≤ γ_R(G)`. -/
lemma gamma_le_gammaRoman (G : SimpleGraph V) [DecidableRel G.Adj] :
    gamma G ≤ gammaRoman G :=
  (gamma_le_gammaItalian G).trans (gammaItalian_le_gammaRoman G)

/-- Classical upper sandwich: `γ_R(G) ≤ 2 * γ(G)`. -/
lemma gammaRoman_le_two_mul_gamma (G : SimpleGraph V) [DecidableRel G.Adj] :
    gammaRoman G ≤ 2 * gamma G := by
  obtain ⟨S, hSdom, hScard⟩ := exists_min_cover G univ
  change S.card = gamma G at hScard
  let f : V → ℕ := fun v => if v ∈ S then 2 else 0
  have hf : IsRomanDom G f := by
    refine ⟨fun v => by dsimp only [f]; split_ifs <;> omega, fun v hv0 => ?_⟩
    have hvS : v ∉ S := by
      intro hmem
      simp [f, hmem] at hv0
    obtain ⟨u, huS, hvu⟩ := mem_closedNbhdSet.mp (hSdom (mem_univ v))
    rcases mem_closedNbhd.mp hvu with rfl | hadj
    · exact absurd huS hvS
    · exact ⟨u, hadj.symm, by simp [f, huS]⟩
  calc
    gammaRoman G ≤ ∑ v : V, f v := gammaRoman_le_sum hf
    _ = ∑ v ∈ S, 2 := by
          dsimp only [f]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = 2 * S.card := by simp [mul_comm]
    _ = 2 * gamma G := by rw [hScard]

end RomanDomination

section SealedPartitions

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A graph `G` has a sealed minimum dominating partition if there is a minimum dominating
set `S` and a cell assignment `cellOf : V → V` partitioning `V` into cells
`Π_u = {x | cellOf x = u}` (`u ∈ S`) such that `u ∈ Π_u ⊆ N[u]` and every cell `Π_u`
contains a sealing vertex `x ∈ Π_u` whose open neighborhood `N(x)` lies entirely inside `Π_u`. -/
def HasSealedPartition (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (S : Finset V) (cellOf : V → V),
    IsDomSet G S ∧ S.card = gamma G ∧
    (∀ x : V, cellOf x ∈ S) ∧
    (∀ u ∈ S, cellOf u = u) ∧
    (∀ x : V, x ∈ closedNbhd G (cellOf x)) ∧
    (∀ u ∈ S, ∃ x : V, cellOf x = u ∧ ∀ y : V, G.Adj x y → cellOf y = u)

/-- **Theorem 1a (Strong Italian Vizing for Sealed Factors).**
If `G` has a sealed minimum dominating partition, then for every finite simple graph `H`,
`γ(G) * γ_I(H) ≤ γ_I(G □ H)`. -/
theorem italian_vizing_sealed (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hseal : HasSealedPartition G) :
    gamma G * gammaItalian H ≤ gammaItalian (G □ H) := by
  classical
  obtain ⟨S, cellOf, _, hScard, hcell_mem, _, _, hsealed⟩ := hseal
  obtain ⟨f, hf, hfsum⟩ := exists_min_italianDom (G □ H)
  let cell (u : V) : Finset V := univ.filter (fun x => cellOf x = u)
  have hcell_bound : ∀ u ∈ S, gammaItalian H ≤ ∑ h : W, ∑ x ∈ cell u, f (x, h) := by
    intro u huS
    obtain ⟨x₀, hx₀u, hx₀seal⟩ := hsealed u huS
    have hx₀C : x₀ ∈ cell u := mem_filter.mpr ⟨mem_univ x₀, hx₀u⟩
    obtain ⟨hψ_dom, hψ_wt⟩ := cell_repair_isItalianDom H f (cell u)
    have hY_empty :
        univ.filter (fun h => min 2 (∑ x ∈ cell u, f (x, h)) = 0 ∧
          ∑ h' ∈ H.neighborFinset h, min 2 (∑ x ∈ cell u, f (x, h')) < 2) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro h hh
      have hfail := (mem_filter.mp hh).2
      obtain ⟨_, y, hy, hypos⟩ :=
        failed_cell_has_horizontal_rescuer hf (cell u) hfail.1 hfail.2 hx₀C
      have hyadj : G.Adj x₀ y := (SimpleGraph.mem_neighborFinset G x₀ y).mp hy
      have hyC : y ∈ cell u := mem_filter.mpr ⟨mem_univ y, hx₀seal y hyadj⟩
      have hsum0 : ∑ x ∈ cell u, f (x, h) = 0 := by omega
      have hyle : f (y, h) ≤ ∑ x ∈ cell u, f (x, h) :=
        single_le_sum (f := fun x => f (x, h)) (fun _ _ => Nat.zero_le _) hyC
      omega
    dsimp only at hψ_dom hψ_wt
    have hY_card :
        (univ.filter (fun h => min 2 (∑ x ∈ cell u, f (x, h)) = 0 ∧
          ∑ h' ∈ H.neighborFinset h, min 2 (∑ x ∈ cell u, f (x, h')) < 2)).card = 0 := by
      rw [hY_empty, card_empty]
    exact (gammaItalian_le_sum hψ_dom).trans (by omega)
  have hW_partition : ∑ u ∈ S, ∑ h : W, ∑ x ∈ cell u, f (x, h) = gammaItalian (G □ H) := by
    rw [sum_comm]
    have hcol : ∀ h : W, ∑ u ∈ S, ∑ x ∈ cell u, f (x, h) = ∑ x : V, f (x, h) := by
      intro h
      exact sum_fiberwise_of_maps_to (fun x _ => hcell_mem x) (fun x => f (x, h))
    simp_rw [hcol]
    rw [← hfsum, Fintype.sum_prod_type, sum_comm]
  calc
    gamma G * gammaItalian H = S.card * gammaItalian H := by rw [hScard]
    _ = ∑ _u ∈ S, gammaItalian H := by simp
    _ ≤ ∑ u ∈ S, ∑ h : W, ∑ x ∈ cell u, f (x, h) := sum_le_sum hcell_bound
    _ = gammaItalian (G □ H) := hW_partition

/-- **Corollary 1a (Full `1/2` Italian Vizing Conjecture for Sealed Factors).**
If `G` has a sealed minimum dominating partition, then
`γ_I(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`. -/
theorem italian_vizing_sealed_half (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hseal : HasSealedPartition G) :
    gammaItalian G * gammaItalian H ≤ 2 * gammaItalian (G □ H) := by
  have h1 := gammaItalian_le_two_mul_gamma G
  have h2 := italian_vizing_sealed G H hseal
  calc
    gammaItalian G * gammaItalian H
        ≤ (2 * gamma G) * gammaItalian H := Nat.mul_le_mul_right _ h1
    _ = 2 * (gamma G * gammaItalian H) := by ring
    _ ≤ 2 * gammaItalian (G □ H) := Nat.mul_le_mul_left 2 h2

omit [DecidableEq W] in
/-- **Theorem 1b (Strong Roman Vizing for Sealed Factors).**
If `G` has a sealed minimum dominating partition, then for every finite simple graph `H`,
`γ(G) * γ_R(H) ≤ γ_R(G □ H)`. -/
theorem roman_vizing_sealed (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hseal : HasSealedPartition G) :
    gamma G * gammaRoman H ≤ gammaRoman (G □ H) := by
  classical
  obtain ⟨S, cellOf, _, hScard, hcell_mem, _, _, hsealed⟩ := hseal
  obtain ⟨f, hf, hfsum⟩ := exists_min_romanDom (G □ H)
  let cell (u : V) : Finset V := univ.filter (fun x => cellOf x = u)
  have hcell_bound : ∀ u ∈ S, gammaRoman H ≤ ∑ h : W, ∑ x ∈ cell u, f (x, h) := by
    intro u huS
    obtain ⟨x₀, hx₀u, hx₀seal⟩ := hsealed u huS
    have hx₀C : x₀ ∈ cell u := mem_filter.mpr ⟨mem_univ x₀, hx₀u⟩
    let φ : W → ℕ := fun h => (cell u).sup (fun x => f (x, h))
    have hφ_dom : IsRomanDom H φ := by
      refine ⟨fun h => Finset.sup_le fun x _ => hf.1 (x, h), fun h hφ0 => ?_⟩
      have hx₀le : f (x₀, h) ≤ φ h := Finset.le_sup (f := fun x => f (x, h)) hx₀C
      have hx₀0 : f (x₀, h) = 0 := by omega
      obtain ⟨⟨y, h'⟩, hadj, hfy2⟩ := hf.2 (x₀, h) hx₀0
      rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hGadj, hheq⟩ | ⟨hHadj, hxeq⟩
      · dsimp at hGadj hheq
        subst hheq
        have hyC : y ∈ cell u := mem_filter.mpr ⟨mem_univ y, hx₀seal y hGadj⟩
        have hyle : f (y, h) ≤ φ h := Finset.le_sup (f := fun x => f (x, h)) hyC
        omega
      · dsimp at hHadj hxeq
        subst hxeq
        have hle2 : φ h' ≤ 2 := Finset.sup_le fun x _ => hf.1 (x, h')
        have hge2 : f (x₀, h') ≤ φ h' := Finset.le_sup (f := fun x => f (x, h')) hx₀C
        exact ⟨h', hHadj, by omega⟩
    have hφ_le_sum : ∀ h : W, φ h ≤ ∑ x ∈ cell u, f (x, h) := fun h =>
      Finset.sup_le fun x hx => single_le_sum (f := fun z => f (z, h)) (fun _ _ => Nat.zero_le _) hx
    calc
      gammaRoman H ≤ ∑ h : W, φ h := gammaRoman_le_sum hφ_dom
      _ ≤ ∑ h : W, ∑ x ∈ cell u, f (x, h) := sum_le_sum fun h _ => hφ_le_sum h
  have hW_partition : ∑ u ∈ S, ∑ h : W, ∑ x ∈ cell u, f (x, h) = gammaRoman (G □ H) := by
    rw [sum_comm]
    have hcol : ∀ h : W, ∑ u ∈ S, ∑ x ∈ cell u, f (x, h) = ∑ x : V, f (x, h) := by
      intro h
      exact sum_fiberwise_of_maps_to (fun x _ => hcell_mem x) (fun x => f (x, h))
    simp_rw [hcol]
    rw [← hfsum, Fintype.sum_prod_type, sum_comm]
  calc
    gamma G * gammaRoman H = S.card * gammaRoman H := by rw [hScard]
    _ = ∑ _u ∈ S, gammaRoman H := by simp
    _ ≤ ∑ u ∈ S, ∑ h : W, ∑ x ∈ cell u, f (x, h) := sum_le_sum hcell_bound
    _ = gammaRoman (G □ H) := hW_partition

omit [DecidableEq W] in
/-- **Corollary 1b (Full `1/2` Roman Vizing Conjecture for Sealed Factors).**
If `G` has a sealed minimum dominating partition, then
`γ_R(G) * γ_R(H) ≤ 2 * γ_R(G □ H)`. -/
theorem roman_vizing_sealed_half (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hseal : HasSealedPartition G) :
    gammaRoman G * gammaRoman H ≤ 2 * gammaRoman (G □ H) := by
  have h1 := gammaRoman_le_two_mul_gamma G
  have h2 := roman_vizing_sealed G H hseal
  calc
    gammaRoman G * gammaRoman H
        ≤ (2 * gamma G) * gammaRoman H := Nat.mul_le_mul_right _ h1
    _ = 2 * (gamma G * gammaRoman H) := by ring
    _ ≤ 2 * gammaRoman (G □ H) := Nat.mul_le_mul_left 2 h2

end SealedPartitions

section DoubleStars

/-- Adjacency relation for the double star `DS(a, b)` on `Option (Fin a) ⊕ Option (Fin b)`:
`Sum.inl none` and `Sum.inr none` are the two adjacent centers; `Sum.inl (some i)` are the
`a` leaves attached to `Sum.inl none`; `Sum.inr (some j)` are the `b` leaves attached to
`Sum.inr none`. -/
def doubleStarAdj (a b : ℕ) :
    (Option (Fin a) ⊕ Option (Fin b)) → (Option (Fin a) ⊕ Option (Fin b)) → Prop
  | .inl none, .inr none => True
  | .inr none, .inl none => True
  | .inl none, .inl (some _) => True
  | .inl (some _), .inl none => True
  | .inr none, .inr (some _) => True
  | .inr (some _), .inr none => True
  | _, _ => False

instance instDecidableRelDoubleStarAdj (a b : ℕ) : DecidableRel (doubleStarAdj a b) := by
  intro x y
  rcases x with (x | x) <;> rcases y with (y | y) <;> cases x <;> cases y <;>
    dsimp [doubleStarAdj] <;> infer_instance

/-- The double star `DS(a, b)` with two adjacent centers and `a`, `b` pendant leaves. -/
def doubleStar (a b : ℕ) : SimpleGraph (Option (Fin a) ⊕ Option (Fin b)) where
  Adj := doubleStarAdj a b
  symm := ⟨by
    rintro (x | x) (y | y) <;> cases x <;> cases y <;> simp [doubleStarAdj]⟩
  loopless := ⟨by
    rintro (x | x) <;> cases x <;> simp [doubleStarAdj]⟩

instance instDecidableRelDoubleStar (a b : ℕ) : DecidableRel (doubleStar a b).Adj :=
  instDecidableRelDoubleStarAdj a b

/-- Every double star `DS(a, b)` with `a ≥ 1, b ≥ 1` has domination number `2`. -/
theorem gamma_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gamma (doubleStar a b) = 2 := by
  let uL : Option (Fin a) ⊕ Option (Fin b) := .inl none
  let uR : Option (Fin a) ⊕ Option (Fin b) := .inr none
  have hne : uL ≠ uR := by simp [uL, uR]
  have hle : gamma (doubleStar a b) ≤ 2 := by
    let S : Finset (Option (Fin a) ⊕ Option (Fin b)) := {uL, uR}
    have hdom : IsDomSet (doubleStar a b) S := by
      intro x _
      rcases x with (x | x)
      · refine mem_closedNbhdSet.mpr ⟨uL, by simp [S], ?_⟩
        cases x
        · exact self_mem_closedNbhd _ _
        · exact mem_closedNbhd.mpr (Or.inr trivial)
      · refine mem_closedNbhdSet.mpr ⟨uR, by simp [S], ?_⟩
        cases x
        · exact self_mem_closedNbhd _ _
        · exact mem_closedNbhd.mpr (Or.inr trivial)
    calc
      gamma (doubleStar a b) ≤ S.card := gammaSet_le_card hdom
      _ = 2 := card_pair hne
  have hge : 2 ≤ gamma (doubleStar a b) := by
    obtain ⟨D, hDdom, hDcard⟩ := exists_min_cover (doubleStar a b) univ
    change D.card = gamma (doubleStar a b) at hDcard
    let lL : Option (Fin a) ⊕ Option (Fin b) := .inl (some ⟨0, ha⟩)
    let lR : Option (Fin a) ⊕ Option (Fin b) := .inr (some ⟨0, hb⟩)
    obtain ⟨x, hxD, hxlL⟩ := mem_closedNbhdSet.mp (hDdom (mem_univ lL))
    obtain ⟨y, hyD, hylR⟩ := mem_closedNbhdSet.mp (hDdom (mem_univ lR))
    have hx_inl : x.isLeft := by
      rcases mem_closedNbhd.mp hxlL with rfl | hadj
      · rfl
      · rcases x with (x | x)
        · rfl
        · cases x <;> simp [doubleStar, doubleStarAdj, lL] at hadj
    have hy_inr : y.isRight := by
      rcases mem_closedNbhd.mp hylR with rfl | hadj
      · rfl
      · rcases y with (y | y)
        · cases y <;> simp [doubleStar, doubleStarAdj, lR] at hadj
        · rfl
    have hxy : x ≠ y := by
      intro heq
      subst heq
      cases x <;> simp at hx_inl hy_inr
    have hsub : ({x, y} : Finset _) ⊆ D := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hxD
      · rcases mem_singleton.mp hz' with rfl
        exact hyD
    calc
      2 = ({x, y} : Finset _).card := (card_pair hxy).symm
      _ ≤ D.card := card_le_card hsub
      _ = gamma (doubleStar a b) := hDcard
  omega

/-- **Theorem 2a:** Every double star `DS(a, b)` (`a ≥ 1, b ≥ 1`) has a sealed minimum
dominating partition. -/
theorem doubleStar_hasSealedPartition {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasSealedPartition (doubleStar a b) := by
  let uL : Option (Fin a) ⊕ Option (Fin b) := .inl none
  let uR : Option (Fin a) ⊕ Option (Fin b) := .inr none
  have hne : uL ≠ uR := by simp [uL, uR]
  let S : Finset (Option (Fin a) ⊕ Option (Fin b)) := {uL, uR}
  let cellOf : (Option (Fin a) ⊕ Option (Fin b)) → (Option (Fin a) ⊕ Option (Fin b))
    | .inl _ => uL
    | .inr _ => uR
  refine ⟨S, cellOf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    rcases x with (x | x)
    · refine mem_closedNbhdSet.mpr ⟨uL, by simp [S], ?_⟩
      cases x
      · exact self_mem_closedNbhd _ _
      · exact mem_closedNbhd.mpr (Or.inr trivial)
    · refine mem_closedNbhdSet.mpr ⟨uR, by simp [S], ?_⟩
      cases x
      · exact self_mem_closedNbhd _ _
      · exact mem_closedNbhd.mpr (Or.inr trivial)
  · rw [card_pair hne, gamma_doubleStar ha hb]
  · intro x
    rcases x with (_ | _) <;> simp [cellOf, S]
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu'
    · rfl
    · rcases mem_singleton.mp hu' with rfl
      rfl
  · intro x
    rcases x with (x | x) <;> cases x
    · exact self_mem_closedNbhd _ _
    · exact mem_closedNbhd.mpr (Or.inr trivial)
    · exact self_mem_closedNbhd _ _
    · exact mem_closedNbhd.mpr (Or.inr trivial)
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu'
    · refine ⟨.inl (some ⟨0, ha⟩), rfl, fun y hy => ?_⟩
      rcases y with (y | y)
      · rfl
      · cases y <;> simp [doubleStar, doubleStarAdj] at hy
    · rcases mem_singleton.mp hu' with rfl
      refine ⟨.inr (some ⟨0, hb⟩), rfl, fun y hy => ?_⟩
      rcases y with (y | y)
      · cases y <;> simp [doubleStar, doubleStarAdj] at hy
      · rfl

/-- **Theorem 2b (Strong Italian Vizing for All Double Stars).** -/
theorem italian_vizing_doubleStar {W : Type*} [Fintype W] [DecidableEq W]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (doubleStar a b □ H).Adj] :
    gamma (doubleStar a b) * gammaItalian H ≤ gammaItalian (doubleStar a b □ H) :=
  italian_vizing_sealed (doubleStar a b) H (doubleStar_hasSealedPartition ha hb)

/-- **Corollary 2b (Full `1/2` Italian Vizing Conjecture for All Double Stars).** -/
theorem italian_vizing_doubleStar_half {W : Type*} [Fintype W] [DecidableEq W]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (doubleStar a b □ H).Adj] :
    gammaItalian (doubleStar a b) * gammaItalian H ≤ 2 * gammaItalian (doubleStar a b □ H) :=
  italian_vizing_sealed_half (doubleStar a b) H (doubleStar_hasSealedPartition ha hb)

/-- **Theorem 2c (Strong Roman Vizing for All Double Stars).** -/
theorem roman_vizing_doubleStar {W : Type*} [Fintype W] [DecidableEq W]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (doubleStar a b □ H).Adj] :
    gamma (doubleStar a b) * gammaRoman H ≤ gammaRoman (doubleStar a b □ H) :=
  roman_vizing_sealed (doubleStar a b) H (doubleStar_hasSealedPartition ha hb)

/-- **Corollary 2c (Full `1/2` Roman Vizing Conjecture for All Double Stars).** -/
theorem roman_vizing_doubleStar_half {W : Type*} [Fintype W] [DecidableEq W]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (doubleStar a b □ H).Adj] :
    gammaRoman (doubleStar a b) * gammaRoman H ≤ 2 * gammaRoman (doubleStar a b □ H) :=
  roman_vizing_sealed_half (doubleStar a b) H (doubleStar_hasSealedPartition ha hb)

end DoubleStars

section FractionalRomanVizing

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A feasible fractional Roman dual weight `μ : W → ℚ` on `H`:
`0 ≤ μ w ≤ 1` for all `w`, and `μ(N[w]) = μ w + ∑ u ∈ N(w), μ u ≤ 2` for all `w`. -/
def IsFracRomanDual (H : SimpleGraph W) [DecidableRel H.Adj] (μ : W → ℚ) : Prop :=
  (∀ w, 0 ≤ μ w ∧ μ w ≤ 1) ∧
  ∀ w, μ w + ∑ u ∈ H.neighborFinset w, μ u ≤ 2

omit [DecidableEq W] in
lemma closedNbhd_eq_insert_neighborFinset (H : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableEq W] (w : W) :
    closedNbhd H w = insert w (H.neighborFinset w) := by
  ext u
  simp [mem_closedNbhd, SimpleGraph.mem_neighborFinset]

/-- **Theorem 3 (Fractional Roman Domination Vizing Bound).**
For ALL finite simple graphs `G, H` and EVERY fractional Roman dual weight `μ` on `H`,
`(∑ w, μ w) * γ(G) ≤ γ_R(G □ H)`. -/
theorem roman_vizing_ge_fracRoman (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {μ : W → ℚ} (hμ : IsFracRomanDual H μ) :
    (∑ w : W, μ w) * (gamma G : ℚ) ≤ (gammaRoman (G □ H) : ℚ) := by
  classical
  obtain ⟨f, hf, hfsum⟩ := exists_min_romanDom (G □ H)
  -- For each `w ∈ W`, let `C w` be the rows `g ∈ V` where `f(g, ·)` Roman-dominates `w`.
  let C : W → Finset V := fun w =>
    univ.filter (fun g => 1 ≤ f (g, w) ∨ ∃ u ∈ H.neighborFinset w, f (g, u) = 2)
  -- Step 1: Every `C w` is a dominating set of `G`.
  have hC_dom : ∀ w : W, IsDomSet G (C w) := by
    intro w g _
    by_cases hg : g ∈ C w
    · exact mem_closedNbhdSet.mpr ⟨g, hg, self_mem_closedNbhd G g⟩
    · have hnot : ¬ (1 ≤ f (g, w) ∨ ∃ u ∈ H.neighborFinset w, f (g, u) = 2) := by
        simpa [C] using hg
      push Not at hnot
      have hfg0 : f (g, w) = 0 := by omega
      obtain ⟨⟨g', w'⟩, hadj, hf2⟩ := hf.2 (g, w) hfg0
      rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hGadj, hweq⟩ | ⟨hHadj, hgeq⟩
      · dsimp at hGadj hweq
        subst hweq
        have hg'C : g' ∈ C w := mem_filter.mpr ⟨mem_univ g', Or.inl (by omega)⟩
        exact mem_closedNbhdSet.mpr ⟨g', hg'C, mem_closedNbhd.mpr (Or.inr hGadj.symm)⟩
      · dsimp at hHadj hgeq
        subst hgeq
        exact absurd hf2 (hnot.2 w' ((SimpleGraph.mem_neighborFinset H w w').mpr hHadj))
  have hγ_le_C : ∀ w : W, (gamma G : ℚ) ≤ ((C w).card : ℚ) := fun w =>
    Nat.cast_le.mpr (gammaSet_le_card (hC_dom w))
  -- Step 2: Row budget: for each `g ∈ V`, `∑_{w : g ∈ C w} μ w ≤ ∑ w, f (g, w)`.
  have hrow : ∀ g : V,
      (∑ w : W, if g ∈ C w then μ w else 0) ≤ ∑ w : W, (f (g, w) : ℚ) := by
    intro g
    let S1 : Finset W := univ.filter (fun w => f (g, w) = 1)
    let S2 : Finset W := univ.filter (fun w => f (g, w) = 2)
    have hpt : ∀ w : W,
        (if g ∈ C w then μ w else 0) ≤
          (if w ∈ S1 then μ w else 0) + ∑ u ∈ S2, if w ∈ closedNbhd H u then μ w else 0 := by
      intro w
      have hμ0 : 0 ≤ μ w := (hμ.1 w).1
      have hsum_nonneg : 0 ≤ ∑ u ∈ S2, if w ∈ closedNbhd H u then μ w else 0 :=
        sum_nonneg fun u _ => by split_ifs <;> linarith
      split_ifs with hgw hS1
      · linarith
      · have hcond := (mem_filter.mp hgw).2
        have hfg_le2 : f (g, w) ≤ 2 := hf.1 (g, w)
        have hfg_ne1 : f (g, w) ≠ 1 := by simpa [S1] using hS1
        have hex : ∃ u ∈ S2, w ∈ closedNbhd H u := by
          rcases hcond with hge1 | ⟨u, hu, hu2⟩
          · have hfg2 : f (g, w) = 2 := by omega
            exact ⟨w, mem_filter.mpr ⟨mem_univ w, hfg2⟩, self_mem_closedNbhd H w⟩
          · have huS2 : u ∈ S2 := mem_filter.mpr ⟨mem_univ u, hu2⟩
            have hwu : w ∈ closedNbhd H u :=
              mem_closedNbhd.mpr (Or.inr ((SimpleGraph.mem_neighborFinset H w u).mp hu).symm)
            exact ⟨u, huS2, hwu⟩
        obtain ⟨u, huS2, hwu⟩ := hex
        have hsingle : μ w ≤ ∑ u' ∈ S2, if w ∈ closedNbhd H u' then μ w else 0 := by
          have hle := single_le_sum (f := fun u' => if w ∈ closedNbhd H u' then μ w else 0)
            (fun u' _ => by split_ifs <;> linarith) huS2
          simpa [hwu] using hle
        linarith
      · linarith
      · linarith
    have hS1_le : (∑ w : W, if w ∈ S1 then μ w else 0) ≤ ∑ w ∈ S1, (f (g, w) : ℚ) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      apply sum_le_sum
      intro w hw
      have h1 : f (g, w) = 1 := (mem_filter.mp hw).2
      rw [h1]
      simpa using (hμ.1 w).2
    have hS2_le :
        (∑ w : W, ∑ u ∈ S2, if w ∈ closedNbhd H u then μ w else 0) ≤
          ∑ u ∈ S2, (f (g, u) : ℚ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro u hu
      have h2 : f (g, u) = 2 := (mem_filter.mp hu).2
      rw [h2, ← sum_filter, filter_mem_eq_inter, univ_inter,
        closedNbhd_eq_insert_neighborFinset H u, sum_insert (SimpleGraph.notMem_neighborFinset_self H u)]
      simpa using hμ.2 u
    have hdisj : Disjoint S1 S2 := by
      rw [disjoint_left]
      intro w hw1 hw2
      have h1 : f (g, w) = 1 := (mem_filter.mp hw1).2
      have h2 : f (g, w) = 2 := (mem_filter.mp hw2).2
      omega
    calc
      (∑ w : W, if g ∈ C w then μ w else 0)
          ≤ ∑ w : W, ((if w ∈ S1 then μ w else 0) +
              ∑ u ∈ S2, if w ∈ closedNbhd H u then μ w else 0) := sum_le_sum fun w _ => hpt w
      _ = (∑ w : W, if w ∈ S1 then μ w else 0) +
            (∑ w : W, ∑ u ∈ S2, if w ∈ closedNbhd H u then μ w else 0) := sum_add_distrib
      _ ≤ (∑ w ∈ S1, (f (g, w) : ℚ)) + (∑ u ∈ S2, (f (g, u) : ℚ)) := add_le_add hS1_le hS2_le
      _ = ∑ w ∈ S1 ∪ S2, (f (g, w) : ℚ) := (sum_union hdisj).symm
      _ ≤ ∑ w : W, (f (g, w) : ℚ) :=
            sum_le_univ_sum_of_nonneg fun w => Nat.cast_nonneg _
  -- Step 3: Double-count `(w, g)`.
  calc
    (∑ w : W, μ w) * (gamma G : ℚ)
        = ∑ w : W, μ w * (gamma G : ℚ) := sum_mul _ _ _
    _ ≤ ∑ w : W, μ w * ((C w).card : ℚ) :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hγ_le_C w) (hμ.1 w).1
    _ = ∑ w : W, ∑ g : V, if g ∈ C w then μ w else 0 := by
          apply sum_congr rfl
          intro w _
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ g : V, ∑ w : W, if g ∈ C w then μ w else 0 := sum_comm
    _ ≤ ∑ g : V, ∑ w : W, (f (g, w) : ℚ) := sum_le_sum fun g _ => hrow g
    _ = ((∑ g : V, ∑ w : W, f (g, w) : ℕ) : ℚ) := by push_cast; rfl
    _ = ((∑ p : V × W, f p : ℕ) : ℚ) := by rw [Fintype.sum_prod_type]
    _ = (gammaRoman (G □ H) : ℚ) := by rw [hfsum]

/-- **Corollary 3 (Maximum-Degree Fractional Roman Bound).**
If `Δ(H) ≤ d` with `1 ≤ d`, then
`(2 * |V(H)| / (d + 1)) * γ(G) ≤ γ_R(G □ H)`. -/
theorem roman_vizing_maxDeg_bound (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {d : ℕ} (hd1 : 1 ≤ d) (hdeg : ∀ w : W, (H.neighborFinset w).card ≤ d) :
    (2 * (Fintype.card W : ℚ) / ((d : ℚ) + 1)) * (gamma G : ℚ) ≤
      (gammaRoman (G □ H) : ℚ) := by
  have hd_pos : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have hd_ge2 : (2 : ℚ) ≤ (d : ℚ) + 1 := by exact_mod_cast (by omega : 2 ≤ d + 1)
  let c : ℚ := 2 / ((d : ℚ) + 1)
  let μ : W → ℚ := fun _ => c
  have hμ : IsFracRomanDual H μ := by
    refine ⟨fun _ => ⟨by positivity, (div_le_one hd_pos).mpr hd_ge2⟩, fun w => ?_⟩
    have hcard : ((H.neighborFinset w).card : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr (hdeg w)
    have hsum : μ w + ∑ u ∈ H.neighborFinset w, μ u =
        (1 + ((H.neighborFinset w).card : ℚ)) * c := by
      simp only [μ, sum_const, nsmul_eq_mul]
      ring
    rw [hsum]
    calc
      (1 + ((H.neighborFinset w).card : ℚ)) * (2 / ((d : ℚ) + 1))
          ≤ (1 + (d : ℚ)) * (2 / ((d : ℚ) + 1)) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 := by field_simp; ring
  have hbound := roman_vizing_ge_fracRoman G H hμ
  have hμsum : (∑ w : W, μ w) = 2 * (Fintype.card W : ℚ) / ((d : ℚ) + 1) := by
    simp only [μ, c, sum_const, card_univ, nsmul_eq_mul]
    ring
  rwa [hμsum] at hbound

end FractionalRomanVizing

end Vizing
