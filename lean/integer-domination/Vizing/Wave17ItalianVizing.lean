module

public import Vizing.Product
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Universal Italian Domination Vizing Bounds

Formalizes:
1. Faithful Italian domination (`IsItalianDom`, `gammaItalian`) and the classical
   sandwich `γ(G) ≤ γ_I(G) ≤ 2 * γ(G)`.
2. `italian_vizing_cell_projection`: for all finite simple graphs `G, H`,
   `γ(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`.
3. `italian_vizing_quarter`: the universal `1/4` Italian Vizing bound
   `γ_I(G) * γ_I(H) ≤ 4 * γ_I(G □ H)`.
4. `italian_vizing_perfectCode`: if `G` has an efficient dominating set (perfect code),
   `γ(G) * γ_I(H) ≤ γ_I(G □ H)` and hence `γ_I(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`.
5. `italian_vizing_of_gammaI_eq_gamma`: if `γ_I(G) = γ(G)`,
   `γ_I(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`.
-/

@[expose] public section

namespace Vizing
open Finset

section ItalianVizing

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- An Italian dominating function (Roman `{2}`-dominating function) assigns values
in `{0, 1, 2}` to vertices so that every vertex labeled `0` has open-neighborhood
label sum at least `2`. -/
def IsItalianDom (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → 2 ≤ ∑ u ∈ G.neighborFinset v, f u

/-- The Italian domination number `γ_I(G)`: minimum total weight over all Italian
dominating functions of `G`. -/
noncomputable def gammaItalian (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsItalianDom G f ∧ ∑ v, f v = m}

omit [DecidableEq V] in
lemma isItalianDom_const_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsItalianDom G (fun _ => 1) :=
  ⟨fun _ => Nat.le_succ 1, fun _ h => by cases h⟩

omit [DecidableEq V] in
lemma exists_min_italianDom (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : V → ℕ, IsItalianDom G f ∧ ∑ v, f v = gammaItalian G := by
  apply Nat.sInf_mem (s := {m : ℕ | ∃ f : V → ℕ, IsItalianDom G f ∧ ∑ v, f v = m})
  exact ⟨_, fun _ => 1, isItalianDom_const_one G, rfl⟩

omit [DecidableEq V] in
lemma gammaItalian_le_sum {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    (hf : IsItalianDom G f) : gammaItalian G ≤ ∑ v, f v :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- Classical lower sandwich: `γ(G) ≤ γ_I(G)`. -/
lemma gamma_le_gammaItalian (G : SimpleGraph V) [DecidableRel G.Adj] :
    gamma G ≤ gammaItalian G := by
  obtain ⟨f, hf, hsum⟩ := exists_min_italianDom G
  let S : Finset V := univ.filter (fun v => 1 ≤ f v)
  have hdom : IsDomSet G S := by
    intro v _
    by_cases hv : 1 ≤ f v
    · exact mem_closedNbhdSet.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩, self_mem_closedNbhd G v⟩
    · have hv0 : f v = 0 := by omega
      have hnbhd : 2 ≤ ∑ u ∈ G.neighborFinset v, f u := hf.2 v hv0
      obtain ⟨u, hu, hupos⟩ := exists_ne_zero_of_sum_ne_zero (by omega :
        (∑ u ∈ G.neighborFinset v, f u) ≠ 0)
      have huS : u ∈ S := mem_filter.mpr ⟨mem_univ u, Nat.pos_of_ne_zero hupos⟩
      have hvu : v ∈ closedNbhd G u :=
        mem_closedNbhd.mpr (Or.inr ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm)
      exact mem_closedNbhdSet.mpr ⟨u, huS, hvu⟩
  calc
    gamma G ≤ S.card := gammaSet_le_card hdom
    _ = ∑ _v ∈ S, 1 := by simp
    _ ≤ ∑ v ∈ S, f v := sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ ∑ v : V, f v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = gammaItalian G := hsum

/-- Classical upper sandwich: `γ_I(G) ≤ 2 * γ(G)`. -/
lemma gammaItalian_le_two_mul_gamma (G : SimpleGraph V) [DecidableRel G.Adj] :
    gammaItalian G ≤ 2 * gamma G := by
  obtain ⟨S, hSdom, hScard⟩ := exists_min_cover G univ
  change S.card = gamma G at hScard
  let f : V → ℕ := fun v => if v ∈ S then 2 else 0
  have hf : IsItalianDom G f := by
    refine ⟨fun v => by dsimp only [f]; split_ifs <;> omega, fun v hv0 => ?_⟩
    have hvS : v ∉ S := by
      intro hmem
      simp [f, hmem] at hv0
    obtain ⟨u, huS, hvu⟩ := mem_closedNbhdSet.mp (hSdom (mem_univ v))
    rcases mem_closedNbhd.mp hvu with rfl | hadj
    · exact absurd huS hvS
    · have hunb : u ∈ G.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm
      calc
        2 = f u := by simp [f, huS]
        _ ≤ ∑ w ∈ G.neighborFinset v, f w :=
            single_le_sum (fun _ _ => Nat.zero_le _) hunb
  calc
    gammaItalian G ≤ ∑ v : V, f v := gammaItalian_le_sum hf
    _ = ∑ v ∈ S, 2 := by
          dsimp only [f]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = 2 * S.card := by simp [mul_comm]
    _ = 2 * gamma G := by rw [hScard]

/-- Open neighborhood sum in the Cartesian product `G □ H` decomposes into horizontal
and vertical open-neighborhood sums. -/
lemma sum_boxProd_neighborFinset (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V × W → ℕ) (x : V) (h : W)
    {instF : Fintype ((G □ H).neighborSet (x, h))} :
    @Finset.sum (V × W) ℕ _ (@SimpleGraph.neighborFinset (V × W) (G □ H) (x, h) instF) f =
      (∑ y ∈ G.neighborFinset x, f (y, h)) + (∑ h' ∈ H.neighborFinset h, f (x, h')) := by
  let _ := instF
  let horiz : Finset (V × W) :=
    (G.neighborFinset x).map ⟨fun y => (y, h), fun _ _ heq => (Prod.mk.inj heq).1⟩
  let vert : Finset (V × W) :=
    (H.neighborFinset h).map ⟨fun h' => (x, h'), fun _ _ heq => (Prod.mk.inj heq).2⟩
  have hdisj : Disjoint horiz vert := by
    rw [disjoint_left]
    intro p hp1 hp2
    simp only [horiz, vert, mem_map, SimpleGraph.mem_neighborFinset] at hp1 hp2
    rcases hp1 with ⟨y, hy, rfl⟩
    rcases hp2 with ⟨h', _, heq⟩
    have hxy : x = y := (Prod.mk.inj heq).1
    exact G.ne_of_adj hy hxy
  have hunion : (G □ H).neighborFinset (x, h) = horiz ∪ vert := by
    ext ⟨y, h'⟩
    simp only [horiz, vert, mem_union, mem_map, SimpleGraph.mem_neighborFinset,
      SimpleGraph.boxProd_adj]
    constructor
    · rintro (⟨hadj, rfl⟩ | ⟨hadj, rfl⟩)
      · exact Or.inl ⟨y, hadj, rfl⟩
      · exact Or.inr ⟨h', hadj, rfl⟩
    · rintro (⟨y', hadj, heq⟩ | ⟨h'', hadj, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨hadj, rfl⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨hadj, rfl⟩
  rw [hunion, sum_union hdisj, sum_map, sum_map]
  rfl

/-- Lemma 2 of cell projection: if `∑ j ∈ A, min 2 (a j) < 2`, then `∑ j ∈ A, a j ≤ 1`. -/
lemma sum_le_one_of_sum_min_two_lt_two {α : Type*} (A : Finset α) (a : α → ℕ)
    (h : ∑ j ∈ A, min 2 (a j) < 2) : ∑ j ∈ A, a j ≤ 1 := by
  have heq : ∑ j ∈ A, a j = ∑ j ∈ A, min 2 (a j) := by
    apply sum_congr rfl
    intro j hj
    have hle : min 2 (a j) ≤ ∑ k ∈ A, min 2 (a k) :=
      single_le_sum (f := fun k => min 2 (a k)) (fun _ _ => Nat.zero_le _) hj
    omega
  omega

omit [Fintype V] [DecidableEq V] in
/-- Helper: given any cell `C : Finset V` and Italian dominating function `f` of `G □ H`,
define the capped projection `φ(h) = min 2 (∑ x ∈ C, f(x, h))` and repair set `Y`.
The repaired function `ψ` is an Italian dominating function of `H` of weight at most
`(∑ h, ∑ x ∈ C, f(x, h)) + |Y|`. -/
lemma cell_repair_isItalianDom (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : V × W → ℕ) (C : Finset V) :
    let m : W → ℕ := fun h => ∑ x ∈ C, f (x, h)
    let φ : W → ℕ := fun h => min 2 (m h)
    let Y : Finset W := univ.filter (fun h => φ h = 0 ∧ ∑ h' ∈ H.neighborFinset h, φ h' < 2)
    let ψ : W → ℕ := fun h => if h ∈ Y then 1 else φ h
    IsItalianDom H ψ ∧ ∑ h : W, ψ h ≤ (∑ h : W, m h) + Y.card := by
  intro m φ Y ψ
  have hφ_le_ψ : ∀ h : W, φ h ≤ ψ h := by
    intro h
    dsimp only [ψ]
    split_ifs with hh
    · have h0 : φ h = 0 := ((mem_filter.mp hh).2).1
      omega
    · exact le_rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    dsimp only [ψ, φ]
    split_ifs <;> omega
  · intro h hψ0
    have hhY : h ∉ Y := by
      intro hh
      simp [ψ, hh] at hψ0
    have hφ0 : φ h = 0 := by
      simpa [ψ, hhY] using hψ0
    have hge2 : 2 ≤ ∑ h' ∈ H.neighborFinset h, φ h' := by
      by_contra hlt
      push Not at hlt
      exact hhY (mem_filter.mpr ⟨mem_univ h, hφ0, hlt⟩)
    exact hge2.trans (sum_le_sum fun h' _ => hφ_le_ψ h')
  · calc
      ∑ h : W, ψ h
          ≤ ∑ h : W, (m h + if h ∈ Y then 1 else 0) := by
            apply sum_le_sum
            intro h _
            dsimp only [ψ, φ]
            split_ifs <;> omega
      _ = (∑ h : W, m h) + Y.card := by
            rw [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]

/-- Helper (Lemma 3): if a cell `C` fails at column `h` under an Italian dominating
function `f` of `G □ H`, then every `x ∈ C` has `f (x, h) = 0` and has a `G`-neighbor `y`
with `1 ≤ f (y, h)`. -/
lemma failed_cell_has_horizontal_rescuer {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {f : V × W → ℕ} (hf : IsItalianDom (G □ H) f) (C : Finset V) {h : W}
    (hm0 : min 2 (∑ x ∈ C, f (x, h)) = 0)
    (hnb : ∑ h' ∈ H.neighborFinset h, min 2 (∑ x ∈ C, f (x, h')) < 2)
    {x : V} (hxC : x ∈ C) :
    f (x, h) = 0 ∧ ∃ y ∈ G.neighborFinset x, 1 ≤ f (y, h) := by
  have hsum0 : ∑ z ∈ C, f (z, h) = 0 := by omega
  have hfx0 : f (x, h) = 0 := by
    have hle := single_le_sum (f := fun z => f (z, h)) (fun _ _ => Nat.zero_le _) hxC
    omega
  refine ⟨hfx0, ?_⟩
  have hmsum : ∑ h' ∈ H.neighborFinset h, ∑ z ∈ C, f (z, h') ≤ 1 :=
    sum_le_one_of_sum_min_two_lt_two (H.neighborFinset h) (fun h' => ∑ z ∈ C, f (z, h')) hnb
  have hvert : ∑ h' ∈ H.neighborFinset h, f (x, h') ≤ 1 := by
    refine le_trans ?_ hmsum
    exact sum_le_sum fun h' _ =>
      single_le_sum (f := fun z => f (z, h')) (fun _ _ => Nat.zero_le _) hxC
  have hdom : 2 ≤ (∑ y ∈ G.neighborFinset x, f (y, h)) +
      (∑ h' ∈ H.neighborFinset h, f (x, h')) :=
    (hf.2 (x, h) hfx0).trans_eq (sum_boxProd_neighborFinset G H f x h)
  have hhoriz : 1 ≤ ∑ y ∈ G.neighborFinset x, f (y, h) := by omega
  obtain ⟨y, hy, hypos⟩ := exists_ne_zero_of_sum_ne_zero (by omega :
    (∑ y ∈ G.neighborFinset x, f (y, h)) ≠ 0)
  exact ⟨y, hy, Nat.pos_of_ne_zero hypos⟩

/-- **Theorem 3 (Italian Cell Projection).** For all finite simple graphs `G, H`,
`γ(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`. -/
theorem italian_vizing_cell_projection (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    gamma G * gammaItalian H ≤ 2 * gammaItalian (G □ H) := by
  classical
  obtain ⟨f, hf, hfsum⟩ := exists_min_italianDom (G □ H)
  obtain ⟨S, hSdom, hScard⟩ := exists_min_cover G univ
  change S.card = gamma G at hScard
  -- Assign every vertex `x : V` to a dominating center `cellOf x ∈ S` with `x ∈ N[cellOf x]`.
  let cellOf : V → V := fun x =>
    if hx : x ∈ S then x
    else Classical.choose (mem_closedNbhdSet.mp (hSdom (mem_univ x)))
  have hcellOf_mem : ∀ x : V, cellOf x ∈ S := by
    intro x
    dsimp only [cellOf]
    split_ifs with hx
    · exact hx
    · exact (Classical.choose_spec (mem_closedNbhdSet.mp (hSdom (mem_univ x)))).1
  have hcellOf_nbhd : ∀ x : V, x ∈ closedNbhd G (cellOf x) := by
    intro x
    dsimp only [cellOf]
    split_ifs with hx
    · exact self_mem_closedNbhd G x
    · exact (Classical.choose_spec (mem_closedNbhdSet.mp (hSdom (mem_univ x)))).2
  let cell (u : V) : Finset V := univ.filter (fun x => cellOf x = u)
  let m (u : V) (h : W) : ℕ := ∑ x ∈ cell u, f (x, h)
  let φ (u : V) (h : W) : ℕ := min 2 (m u h)
  let Y (u : V) : Finset W :=
    univ.filter (fun h => φ u h = 0 ∧ ∑ h' ∈ H.neighborFinset h, φ u h' < 2)
  -- Step 1: Sum Lemma 1 over all cells `u ∈ S`.
  have hcell_bound : ∀ u ∈ S, gammaItalian H ≤ (∑ h : W, m u h) + (Y u).card := by
    intro u _
    obtain ⟨hψ_dom, hψ_wt⟩ := cell_repair_isItalianDom H f (cell u)
    exact (gammaItalian_le_sum hψ_dom).trans hψ_wt
  have hW_partition : ∑ u ∈ S, ∑ h : W, m u h = gammaItalian (G □ H) := by
    rw [sum_comm]
    have hcol : ∀ h : W, ∑ u ∈ S, m u h = ∑ x : V, f (x, h) := by
      intro h
      exact sum_fiberwise_of_maps_to (fun x _ => hcellOf_mem x) (fun x => f (x, h))
    simp_rw [hcol]
    rw [← hfsum, Fintype.sum_prod_type, sum_comm]
  have hstep1 : gamma G * gammaItalian H ≤ gammaItalian (G □ H) + ∑ u ∈ S, (Y u).card := by
    calc
      gamma G * gammaItalian H = S.card * gammaItalian H := by rw [hScard]
      _ = ∑ _u ∈ S, gammaItalian H := by simp
      _ ≤ ∑ u ∈ S, ((∑ h : W, m u h) + (Y u).card) := sum_le_sum hcell_bound
      _ = (∑ u ∈ S, ∑ h : W, m u h) + ∑ u ∈ S, (Y u).card := sum_add_distrib
      _ = gammaItalian (G □ H) + ∑ u ∈ S, (Y u).card := by rw [hW_partition]
  -- Step 2: Bound total defects `T = ∑ u ∈ S, |Y u| ≤ ∑ h, |P_h| ≤ γ_I(G □ H)`.
  let Fset (h : W) : Finset V := S.filter (fun u => h ∈ Y u)
  let Pset (h : W) : Finset V := univ.filter (fun y => 1 ≤ f (y, h))
  have hFP : ∀ h : W, (Fset h).card ≤ (Pset h).card := by
    intro h
    have hdom : IsDomSet G ((S \ Fset h) ∪ Pset h) := by
      intro x _
      set u := cellOf x
      have huS : u ∈ S := hcellOf_mem x
      have hxC : x ∈ cell u := mem_filter.mpr ⟨mem_univ x, rfl⟩
      by_cases hh : h ∈ Y u
      · have hfail := (mem_filter.mp hh).2
        obtain ⟨_, y, hy, hypos⟩ :=
          failed_cell_has_horizontal_rescuer hf (cell u) hfail.1 hfail.2 hxC
        have hyP : y ∈ (S \ Fset h) ∪ Pset h :=
          mem_union_right _ (mem_filter.mpr ⟨mem_univ y, hypos⟩)
        have hxy : x ∈ closedNbhd G y :=
          mem_closedNbhd.mpr (Or.inr ((SimpleGraph.mem_neighborFinset G x y).mp hy).symm)
        exact mem_closedNbhdSet.mpr ⟨y, hyP, hxy⟩
      · have huKeep : u ∈ (S \ Fset h) ∪ Pset h :=
          mem_union_left _ (mem_sdiff.mpr ⟨huS, fun hmem => hh (mem_filter.mp hmem).2⟩)
        exact mem_closedNbhdSet.mpr ⟨u, huKeep, hcellOf_nbhd x⟩
    have hcard_dom : gamma G ≤ ((S \ Fset h) ∪ Pset h).card := gammaSet_le_card hdom
    have hsub : Fset h ⊆ S := filter_subset _ S
    have hcard_le : ((S \ Fset h) ∪ Pset h).card ≤ (S \ Fset h).card + (Pset h).card :=
      card_union_le _ _
    have hsdiff : (S \ Fset h).card = S.card - (Fset h).card := card_sdiff_of_subset hsub
    have hFle : (Fset h).card ≤ S.card := card_le_card hsub
    omega
  have hT_le_W : ∑ u ∈ S, (Y u).card ≤ gammaItalian (G □ H) := by
    have hswap : ∑ u ∈ S, (Y u).card = ∑ h : W, (Fset h).card := by
      calc
        ∑ u ∈ S, (Y u).card
            = ∑ u ∈ S, ∑ h : W, if h ∈ Y u then 1 else 0 := by
              apply sum_congr rfl
              intro u _
              rw [sum_boole, Nat.cast_id]
              congr 1
              ext h
              simp
        _ = ∑ h : W, ∑ u ∈ S, if h ∈ Y u then 1 else 0 := sum_comm
        _ = ∑ h : W, (Fset h).card := by
              apply sum_congr rfl
              intro h _
              rw [sum_boole, Nat.cast_id]
    have hP_le : ∀ h : W, (Pset h).card ≤ ∑ y : V, f (y, h) := by
      intro h
      calc
        (Pset h).card = ∑ _y ∈ Pset h, 1 := by simp
        _ ≤ ∑ y ∈ Pset h, f (y, h) := sum_le_sum fun y hy => (mem_filter.mp hy).2
        _ ≤ ∑ y : V, f (y, h) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc
      ∑ u ∈ S, (Y u).card = ∑ h : W, (Fset h).card := hswap
      _ ≤ ∑ h : W, (Pset h).card := sum_le_sum fun h _ => hFP h
      _ ≤ ∑ h : W, ∑ y : V, f (y, h) := sum_le_sum fun h _ => hP_le h
      _ = ∑ p : V × W, f p := by rw [Fintype.sum_prod_type, sum_comm]
      _ = gammaItalian (G □ H) := hfsum
  omega

/-- **Theorem 4 (Universal `1/4` Italian Vizing Bound).**
For all finite simple graphs `G, H`,
`γ_I(G) * γ_I(H) ≤ 4 * γ_I(G □ H)`. -/
theorem italian_vizing_quarter (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    gammaItalian G * gammaItalian H ≤ 4 * gammaItalian (G □ H) := by
  have h1 := gammaItalian_le_two_mul_gamma G
  have h2 := italian_vizing_cell_projection G H
  calc
    gammaItalian G * gammaItalian H
        ≤ (2 * gamma G) * gammaItalian H := Nat.mul_le_mul_right _ h1
    _ = 2 * (gamma G * gammaItalian H) := by ring
    _ ≤ 2 * (2 * gammaItalian (G □ H)) := Nat.mul_le_mul_left 2 h2
    _ = 4 * gammaItalian (G □ H) := by ring

/-- An efficient dominating set (perfect code) of `G`: every vertex lies in the closed
neighborhood of a unique vertex of `S`. -/
def IsPerfectCode (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ v : V, ∃! u : V, u ∈ S ∧ (v = u ∨ G.Adj u v)

/-- **Theorem 5a (Strong Italian Projection for Perfect-Code Factors).**
If `G` has an efficient dominating set (perfect code), then
`γ(G) * γ_I(H) ≤ γ_I(G □ H)`. -/
theorem italian_vizing_perfectCode_strong (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hcode : ∃ S : Finset V, IsPerfectCode G S) :
    gamma G * gammaItalian H ≤ gammaItalian (G □ H) := by
  classical
  obtain ⟨S, hS⟩ := hcode
  obtain ⟨f, hf, hfsum⟩ := exists_min_italianDom (G □ H)
  have hSdom : IsDomSet G S := by
    intro v _
    obtain ⟨u, ⟨huS, huv⟩, _⟩ := hS v
    exact mem_closedNbhdSet.mpr ⟨u, huS, mem_closedNbhd.mpr huv⟩
  have hγ_le_S : gamma G ≤ S.card := gammaSet_le_card hSdom
  -- Partition `V` into the pairwise disjoint closed neighborhoods `N[u]` for `u ∈ S`.
  let cellOf : V → V := fun v => Classical.choose (hS v)
  have hcellOf_spec : ∀ v : V, (cellOf v ∈ S ∧ v ∈ closedNbhd G (cellOf v)) ∧
      ∀ u : V, u ∈ S → v ∈ closedNbhd G u → u = cellOf v := by
    intro v
    have hsp := Classical.choose_spec (hS v)
    refine ⟨⟨hsp.1.1, mem_closedNbhd.mpr hsp.1.2⟩, fun u huS hvu => ?_⟩
    exact hsp.2 u ⟨huS, mem_closedNbhd.mp hvu⟩
  have hcell_eq : ∀ u ∈ S, univ.filter (fun v => cellOf v = u) = closedNbhd G u := by
    intro u huS
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl
      exact (hcellOf_spec v).1.2
    · intro hvu
      exact ((hcellOf_spec v).2 u huS hvu).symm
  -- No cell `N[u]` can fail at any column `h`.
  have hcell_bound : ∀ u ∈ S, gammaItalian H ≤ ∑ h : W, ∑ x ∈ closedNbhd G u, f (x, h) := by
    intro u huS
    obtain ⟨hψ_dom, hψ_wt⟩ := cell_repair_isItalianDom H f (closedNbhd G u)
    have hY_empty :
        univ.filter (fun h => min 2 (∑ x ∈ closedNbhd G u, f (x, h)) = 0 ∧
          ∑ h' ∈ H.neighborFinset h, min 2 (∑ x ∈ closedNbhd G u, f (x, h')) < 2) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro h hh
      have hfail := (mem_filter.mp hh).2
      obtain ⟨_, y, hy, hypos⟩ :=
        failed_cell_has_horizontal_rescuer hf (closedNbhd G u) hfail.1 hfail.2
          (self_mem_closedNbhd G u)
      have hyN : y ∈ closedNbhd G u :=
        mem_closedNbhd.mpr (Or.inr ((SimpleGraph.mem_neighborFinset G u y).mp hy))
      have hsum0 : ∑ x ∈ closedNbhd G u, f (x, h) = 0 := by omega
      have hyle : f (y, h) ≤ ∑ x ∈ closedNbhd G u, f (x, h) :=
        single_le_sum (f := fun x => f (x, h)) (fun _ _ => Nat.zero_le _) hyN
      omega
    dsimp only at hψ_dom hψ_wt
    have hY_card :
        (univ.filter (fun h => min 2 (∑ x ∈ closedNbhd G u, f (x, h)) = 0 ∧
          ∑ h' ∈ H.neighborFinset h, min 2 (∑ x ∈ closedNbhd G u, f (x, h')) < 2)).card = 0 := by
      rw [hY_empty, card_empty]
    exact (gammaItalian_le_sum hψ_dom).trans (by omega)
  have hW_partition :
      ∑ u ∈ S, ∑ h : W, ∑ x ∈ closedNbhd G u, f (x, h) = gammaItalian (G □ H) := by
    rw [sum_comm]
    have hcol : ∀ h : W, ∑ u ∈ S, ∑ x ∈ closedNbhd G u, f (x, h) = ∑ x : V, f (x, h) := by
      intro h
      calc
        ∑ u ∈ S, ∑ x ∈ closedNbhd G u, f (x, h)
            = ∑ u ∈ S, ∑ x ∈ univ.filter (fun v => cellOf v = u), f (x, h) :=
              sum_congr rfl fun u hu => by rw [hcell_eq u hu]
        _ = ∑ x : V, f (x, h) :=
              sum_fiberwise_of_maps_to (fun v _ => (hcellOf_spec v).1.1) (fun x => f (x, h))
    simp_rw [hcol]
    rw [← hfsum, Fintype.sum_prod_type, sum_comm]
  calc
    gamma G * gammaItalian H
        ≤ S.card * gammaItalian H := Nat.mul_le_mul_right _ hγ_le_S
    _ = ∑ _u ∈ S, gammaItalian H := by simp
    _ ≤ ∑ u ∈ S, ∑ h : W, ∑ x ∈ closedNbhd G u, f (x, h) := sum_le_sum hcell_bound
    _ = gammaItalian (G □ H) := hW_partition

/-- **Theorem 5b (Full `1/2` Italian Vizing Conjecture for Perfect-Code Factors).**
If `G` has an efficient dominating set (perfect code), then
`γ_I(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`. -/
theorem italian_vizing_perfectCode (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hcode : ∃ S : Finset V, IsPerfectCode G S) :
    gammaItalian G * gammaItalian H ≤ 2 * gammaItalian (G □ H) := by
  have h1 := gammaItalian_le_two_mul_gamma G
  have h2 := italian_vizing_perfectCode_strong G H hcode
  calc
    gammaItalian G * gammaItalian H
        ≤ (2 * gamma G) * gammaItalian H := Nat.mul_le_mul_right _ h1
    _ = 2 * (gamma G * gammaItalian H) := by ring
    _ ≤ 2 * gammaItalian (G □ H) := Nat.mul_le_mul_left 2 h2

/-- **Corollary 6 (Full `1/2` Italian Vizing Conjecture when `γ_I(G) = γ(G)`).**
If `γ_I(G) = γ(G)`, then `γ_I(G) * γ_I(H) ≤ 2 * γ_I(G □ H)`. -/
theorem italian_vizing_of_gammaI_eq_gamma (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (heq : gammaItalian G = gamma G) :
    gammaItalian G * gammaItalian H ≤ 2 * gammaItalian (G □ H) := by
  rw [heq]
  exact italian_vizing_cell_projection G H

end ItalianVizing

end Vizing
