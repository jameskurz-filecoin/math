module

public import Vizing.CactusAndKneser3

@[expose] public section

/-!
# Two-terminal results for exact Vizing

Parallel paths can be recognized by a numbering strictly increasing along each
branch. The paths may have different lengths and the direct edge is optional.
-/

open Finset
namespace Vizing.FairCert

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W} {u v : W} {r : W → ℕ}

/-- The internal vertices of a bundle of paths each have exactly two
neighbors, one earlier and one later. Numbering ties across paths are allowed. -/
def ParallelPaths (H : SimpleGraph W) (B : Finset W) (u v : W) (r : W → ℕ) : Prop :=
  u ∈ B ∧ v ∈ B ∧ ∀ x ∈ B, x ≠ u → x ≠ v →
    ∃ l ∈ B, ∃ h ∈ B, r l < r x ∧ r x < r h ∧
      ∀ y ∈ B, H.Adj x y ↔ y = l ∨ y = h

namespace ParallelPaths

omit [Fintype W] in
private lemma shorten (p : ParallelPaths H B u v r) {d e f g a : W}
    (hd : d ∈ B) (he : e ∈ B) (hf : f ∈ B) (hg : g ∈ B) (ha : a ∈ B)
    (de : r d < r e) (ef : r e < r f) (fg : r f < r g) (ga : r g < r a)
    (ae : ∀ y ∈ B, H.Adj e y ↔ y = d ∨ y = f)
    (af : ∀ y ∈ B, H.Adj f y ↔ y = e ∨ y = g)
    (ag : ∀ y ∈ B, H.Adj g y ↔ y = f ∨ y = a)
    (su : u ∉ ({e,f,g} : Finset W)) (sv : v ∉ ({e,f,g} : Finset W))
    :
    ∃ (K : SimpleGraph W) (_ : DecidableRel K.Adj) (A : Finset W),
      A ⊂ B ∧ ParallelPaths K A u v r ∧ Thread K H A B d e f g a := by
  let A := B \ {e,f,g}
  let K := H ⊔ SimpleGraph.edge d a
  let _ : DecidableRel K.Adj := by unfold K; infer_instance
  have old (x y : W) : K.Adj x y ↔ H.Adj x y ∨ x = d ∧ y = a ∨ x = a ∧ y = d := by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    grind
  have mem (y : W) : y ∈ A ↔ y ∈ B ∧ y ≠ e ∧ y ≠ f ∧ y ≠ g := by
    simp [A]
  have ad : d ∈ A := (mem _).mpr (by grind)
  have aa : a ∈ A := (mem _).mpr (by grind)
  have step (x : W) (hx : x ∈ A) (y : W) (hy : y ∈ B) (h : H.Adj x y) :
      y ∈ A ∨ x = d ∧ y = e ∨ x = a ∧ y = g := by
    have := h.symm
    obtain ⟨hb, hn⟩ := (mem x).mp hx
    rw [mem]
    have := ae x hb
    have := af x hb
    have := ag x hb
    grind
  refine ⟨K, inferInstance, A, (ssubset_iff_of_subset sdiff_subset).mpr
    ⟨f, hf, by simp⟩, ⟨mem_sdiff.mpr ⟨p.1, su⟩, mem_sdiff.mpr ⟨p.2.1, sv⟩, ?_⟩,
    ad, aa, (old _ _).mpr (.inr (.inl ⟨rfl, rfl⟩)), ?_, ?_, ?_,
    fun x _ y _ => old x y, ae, af, ag⟩
  · intro x hx xu xv
    obtain ⟨l, hl, h, hh, lo, hi, sides⟩ := p.2.2 x (sdiff_subset hx) xu xv
    have L := step x hx l hl ((sides l hl).mpr (.inl rfl))
    have R := step x hx h hh ((sides h hh).mpr (.inr rfl))
    by_cases xd : x = d
    · subst x
      have hE := (sides e he).mp ((ae d hd).mpr (.inl rfl)).symm
      refine ⟨l, by grind, a, aa, lo, by omega, fun y hy => ?_⟩
      rw [old, sides y (sdiff_subset hy)]
      have := (mem y).mp hy
      grind
    by_cases xa : x = a
    · subst x
      have hG := (sides g hg).mp ((ag a ha).mpr (.inr rfl)).symm
      refine ⟨d, ad, h, by grind, by omega, hi, fun y hy => ?_⟩
      rw [old, sides y (sdiff_subset hy)]
      have := (mem y).mp hy
      grind
    refine ⟨l, by grind, h, by grind, lo, hi, fun y hy => ?_⟩
    simp [old, sides y (sdiff_subset hy), xd, xa]
  · exact (sdiff_union_of_subset (insert_subset he
      (insert_subset hf (singleton_subset_iff.mpr hg)))).symm
  · simp [A]
  · grind

/-- A full certificate for any number of parallel paths of arbitrary lengths. -/
theorem tight (p : ParallelPaths H B u v r) : ∃ n, Tight H B n := by
  induction B using Finset.strongInductionOn generalizing H with
  | _ B ih =>
    by_cases h : B ⊆ closedNbhdSet H {u,v}
    · exact (good_of_two (A := B) ⟨{u,v}, insert_subset p.1 (singleton_subset_iff.mpr p.2.1),
        (card_insert_le _ _).trans (by simp), h⟩).tight
    obtain ⟨f, hf, hn⟩ := not_subset.mp h
    have far (x : W) (hx : x = u ∨ x = v) : f ∉ closedNbhd H x := fun h =>
      hn (mem_closedNbhdSet.mpr ⟨x, by simpa using hx, h⟩)
    have fu := far u (.inl rfl)
    have fv := far v (.inr rfl)
    simp only [mem_closedNbhd, not_or] at fu fv
    obtain ⟨e, he, g, hg, ef, fg, af⟩ := p.2.2 f hf fu.1 fv.1
    have fe := ((af e he).mpr (.inl rfl)).symm
    have gf := ((af g hg).mpr (.inr rfl)).symm
    obtain ⟨d, hd, b, hb, de, eb, ae⟩ := p.2.2 e he (by grind) (by grind)
    obtain ⟨c, hc, a, ha, cg, ga, ag⟩ := p.2.2 g hg (by grind) (by grind)
    have bf := (ae f hf).mp fe
    have cf := (ag f hf).mp gf
    have : b = f := by grind
    subst b
    have : c = f := by grind
    subst c
    obtain ⟨K, inst, A, hs, hK, t⟩ := shorten p hd he hf hg ha de ef fg ga ae af ag
      (by simp only [mem_insert, mem_singleton]; grind)
      (by simp only [mem_insert, mem_singleton]; grind)
    obtain ⟨n, h⟩ := ih A hs hK
    exact ⟨n+1, t.tight h⟩

end ParallelPaths

theorem vizing_parallelPaths (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] (h : ParallelPaths H univ u v r) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := by
  obtain ⟨n, t⟩ := h.tight
  have eq := t.gamma_eq
  obtain ⟨-, ι, hi, k, S, w, hk, hw, hs⟩ := t
  refine vizing_of_fair G H hk (S := S) (w := w) (fun D => hw.2 D (subset_univ _)) ?_
  rw [eq, hs]

end Vizing.FairCert
#print axioms Vizing.FairCert.vizing_parallelPaths

namespace Vizing.FairCert

/-- An integer dual bound. Each candidate target set is satisfied at least
b times by the chosen rows. This also bounds fractional families. -/
theorem fair_dual {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    {H : SimpleGraph W} [DecidableRel H.Adj] {X : Finset W}
    {R : Finset (Finset W)} {b k : ℕ} {S : ι → Finset W} {w : ι → ℕ}
    (rows : ∀ Y ∈ X.powerset, b ≤ (R.filter fun D => Sat H D Y).card)
    (sub : ∀ i, S i ⊆ X) (hf : Fair H k S w) :
    b * ∑ i, w i ≤ k * ∑ D ∈ R, D.card := by
  calc
    _ = ∑ i, b * w i := mul_sum ..
    _ ≤ ∑ i, ∑ D ∈ R, if Sat H D (S i) then w i else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (rows _ (mem_powerset.mpr (sub i)))
    _ = ∑ D ∈ R, ∑ i, if Sat H D (S i) then w i else 0 := sum_comm
    _ ≤ ∑ D ∈ R, k * D.card := sum_le_sum fun D _ => hf D
    _ = _ := (mul_sum ..).symm

namespace DegreeTwo

def adj (i j : Fin 8) : Bool :=
  let rows : List ℕ := [177,214,30,92,31,97,106,131]
  i != j && (rows.getD i.val 0).testBit j.val

def graph : SimpleGraph (Fin 8) where
  Adj i j := adj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun _ _ => by unfold graph; infer_instance

def base : Finset (Fin 8) := univ.erase 7
def target : Finset (Fin 8) := univ.erase 4
def rows : Finset (Finset (Fin 8)) :=
  {{0,1},{2},{0,3},{0,4},{1,4},{5},{0,6},{1,6},{4,6},{3,7},{6,7}}

theorem base_good : Good graph base :=
  good_of_two ⟨{2,5}, by decide, by decide, by decide⟩

theorem cost {n : ℕ} (h : Cov graph univ n target) : 3 ≤ n := by
  obtain ⟨D, hd, hc, ht⟩ := h
  by_contra! hn
  obtain ⟨E, hde, he, hcard⟩ := exists_subsuperset_card_eq hd (show D.card ≤ 2 by omega)
    (by decide)
  have test : ∀ E ∈ (univ : Finset (Fin 8)).powersetCard 2,
      ¬target ⊆ closedNbhdSet graph E := by decide +kernel
  exact test E (mem_powersetCard.mpr ⟨he, hcard⟩) (ht.trans (nbhd_mono hde))

set_option maxHeartbeats 4000000 in
private theorem checkRows :
    ∀ Y ∈ target.powerset, 7 ≤ (rows.filter fun D => Sat graph D Y).card := by
  decide +kernel

theorem dual {ι : Type*} [Fintype ι] {S : ι → Finset (Fin 8)} {w : ι → ℕ} {k : ℕ}
    (sub : ∀ i, S i ⊆ target) (hf : Fair graph k S w) :
    7 * ∑ i, w i ≤ k * 20 := by
  have h := fair_dual checkRows sub hf
  rwa [show ∑ D ∈ rows, D.card = 20 by decide] at h

private theorem bound_family {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {X : Finset W} {F : Finset (Finset W)}
    (hF : FairIn H univ X F) {R : Finset (Finset W)} {b : ℕ}
    (r : ∀ Y ∈ X.powerset, b ≤ (R.filter fun D => Sat H D Y).card) :
    b * F.card ≤ ∑ D ∈ R, D.card := by
  have hf : Fair H 1 (fun i : F => i.val) (fun _ => 1) := by
    intro D
    have h := hF.2 D (subset_univ _)
    rw [card_filter] at h
    rw [one_mul]
    refine le_trans (le_of_eq ?_) h
    exact sum_coe_sort F fun S => if Sat H D S then 1 else 0
  have h := fair_dual (S := fun i : F => i.val) (w := fun _ => 1) r
    (fun i => (hF.1 i.val i.property).2) hf
  simpa using h

theorem not_good : ¬ Good graph univ := by
  intro h
  obtain ⟨F, hF, hc⟩ := h target (subset_univ _)
  have le := bound_family hF checkRows
  rw [show ∑ D ∈ rows, D.card = 20 by decide] at le
  have hl : 3 ≤ F.card := cost hc
  omega

/-- A degree-two extension of an integer-Good graph need not be Good.
The new target has cost three, even though its fair weight is at most 20/7. -/
theorem counterexample :
    Good graph base ∧ 7 ∉ base ∧ (∀ i, graph.Adj 7 i ↔ i = 0 ∨ i = 1) ∧
    Cov graph (insert 7 base) 3 target ∧ ¬Good graph (insert 7 base) := by
  rw [show insert 7 base = univ by decide]
  exact ⟨base_good, by decide, by decide, ⟨{0,1,2}, by decide, by decide, by decide⟩, not_good⟩

end DegreeTwo
end Vizing.FairCert

#print axioms Vizing.FairCert.DegreeTwo.dual
#print axioms Vizing.FairCert.DegreeTwo.counterexample

namespace Vizing.FairCert

/-- A width-two elimination certificate, in the given vertex order.
Each list names the later neighbors in a chordal completion. -/
def WidthTwoOrder {n : ℕ} (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, (L i).card ≤ 2) ∧
  (∀ i j, i < j → H.Adj i j → j ∈ L i) ∧
  (∀ i, ∀ j ∈ L i, i < j ∧ ∀ k ∈ L i, j < k → k ∈ L j)

/-- A bounded hitting-set search. Branch on the first remaining constraint. -/
private def noHit {W : Type*} [DecidableEq W] : ℕ → List (List W) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | n+1, L :: rest => L.all fun x => noHit n (rest.filter fun T => !(T.contains x))

private lemma noHit_sound {W : Type*} [DecidableEq W] {n : ℕ} {rows : List (List W)}
    (h : noHit n rows = true) (D : Finset W)
    (hits : ∀ T ∈ rows, ∃ x ∈ D, x ∈ T) : n < D.card := by
  induction n generalizing rows D with
  | zero =>
    cases rows with
    | nil => simp [noHit] at h
    | cons L rest =>
      obtain ⟨x, hx, -⟩ := hits L (by simp)
      exact card_pos.mpr ⟨x, hx⟩
  | succ n ih =>
    cases rows with
    | nil => simp [noHit] at h
    | cons L rest =>
      obtain ⟨x, hx, hxL⟩ := hits L (by simp)
      rw [noHit, List.all_eq_true] at h
      have lt := ih (h x hxL) (D.erase x) (by
        intro T ht
        simp at ht
        obtain ⟨y, hy, hyT⟩ := hits T (List.mem_cons_of_mem _ ht.1)
        exact ⟨y, mem_erase.mpr ⟨fun e => ht.2 (e ▸ hyT), hy⟩, hyT⟩)
      rw [card_erase_of_mem hx] at lt
      omega

namespace WidthTwoExample

def neighbors : List ℕ :=
  [273,274,28,8204,8215,224,352,4256,4419,3584,5632,18944,21888,
   155672,96256,229376,114688,172032]

def graph : SimpleGraph (Fin 18) where
  Adj i j := i ≠ j ∧ (neighbors.getD i.val 0).testBit j.val
  symm := ⟨by decide +kernel⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun _ _ => by unfold graph; infer_instance

def target : Finset (Fin 18) := {0,1,2,3,4,5,8,10,11,12,13,14,15}

def later (i : Fin 18) : Finset (Fin 18) :=
  let L : List (Finset (Fin 18)) :=
    [{4,8},{4,8},{3,4},{4,13},{8,13},{6,7},{7,8},{8,12},{12,13},
     {10,11},{11,12},{12,14},{13,14},{14,17},{16,17},{16,17},{17},∅]
  L.getD i.val ∅

theorem width : WidthTwoOrder graph later := by
  unfold WidthTwoOrder
  decide +kernel

private def constraints : List (List (Fin 18)) :=
  [[0,4,8],[9,10,12],[5,6,7],[2,3,13],[1,4,8],[9,11,14],[15,16,17],
   [0,1,6,8,12],[3,4,13,14,17],[11,12,13,14,16],[0,1,2,4,13],[2,3,4],
   [7,8,10,12,14]]

set_option maxHeartbeats 4000000 in
private theorem lower : noHit 5 constraints = true := by decide +kernel

private theorem valid : ∀ T ∈ constraints,
    ∃ x ∈ target, ∀ y : Fin 18, (x = y ∨ graph.Adj y x) → y ∈ T := by decide +kernel

theorem cost {n : ℕ} (h : Cov graph univ n target) : 6 ≤ n := by
  obtain ⟨D, -, hc, hd⟩ := h
  apply le_trans _ hc
  refine noHit_sound lower D fun T ht => ?_
  obtain ⟨x, hx, h⟩ := valid T ht
  obtain ⟨y, hy, he⟩ := mem_closedNbhdSet.mp (hd hx)
  exact ⟨y, hy, h y (mem_closedNbhd.mp he)⟩

theorem upper : Cov graph univ 6 target :=
  ⟨{4,5,8,9,13,15}, subset_univ _, by decide, by decide +kernel⟩

def row (i : Fin 17) : Finset (Fin 18) :=
  let L : List (Finset (Fin 18)) :=
    [{4,5,8,9,13},{2,5,8,14,15},{2,4,6,10,15},{4,8,9,13,15},
     {4,5,8,9,16},{3,5,8,9,16},{4,7,9,13,15},{2,5,8,12,17},
     {2,5,8,9,17},{2,4,6,14,17},{4,6,10,14,15},{4,6,10,11,17},
     {11},{14},{10},{3},{3}]
  L.getD i.val ∅

private def core : Finset (Fin 18) := {3,4,5,8,10,11,14,15}

private def missed (i : Fin 17) : Finset (Fin 18) :=
  let L : List (Finset (Fin 18)) :=
    [{15},{10},{11,14},{5},{3},{4},{8},{11},{14},{10},{3},{3}]
  L.getD i.val ∅

private def sufficient (Y : Finset (Fin 18)) (i : Fin 17) : Prop :=
  (∃ j ∈ row i, j ∈ Y) ∨ (i.val < 12 ∧ ∀ j ∈ missed i, j ∉ Y)

private instance (Y : Finset (Fin 18)) (i : Fin 17) : Decidable (sufficient Y i) := by
  unfold sufficient; infer_instance

private theorem exterior :
    ∀ i : Fin 17, i.val < 12 → missed i ⊆ core ∧
      target \ missed i ⊆ closedNbhdSet graph (row i) := by
  decide +kernel

private def flags (b3 b4 b5 b8 b10 b11 b14 b15 : Bool) (i : Fin 17) : Bool :=
  let l := [
    b4 || b5 || b8 || (!b15),
    b5 || b8 || b14 || b15 || (!b10),
    b4 || b10 || b15 || (!b11 && !b14),
    b4 || b8 || b15 || (!b5),
    b4 || b5 || b8 || (!b3),
    b3 || b5 || b8 || (!b4),
    b4 || b15 || (!b8),
    b5 || b8 || (!b11),
    b5 || b8 || (!b14),
    b4 || b14 || (!b10),
    b4 || b10 || b14 || b15 || (!b3),
    b4 || b10 || b11 || (!b3),
    b11,
    b14,
    b10,
    b3,
    b3]
  l.getD i.val false

private theorem flagBound : ∀ b3 b4 b5 b8 b10 b11 b14 b15 : Bool,
    11 ≤ (univ.filter fun i => flags b3 b4 b5 b8 b10 b11 b14 b15 i = true).card := by
  decide +kernel

private def flagsOn (Y : Finset (Fin 18)) := flags
    (decide (3 ∈ Y))
    (decide (4 ∈ Y))
    (decide (5 ∈ Y))
    (decide (8 ∈ Y))
    (decide (10 ∈ Y))
    (decide (11 ∈ Y))
    (decide (14 ∈ Y))
    (decide (15 ∈ Y))

set_option maxHeartbeats 1000000 in
private theorem flagSound (Y : Finset (Fin 18)) (i : Fin 17) :
    flagsOn Y i = true → sufficient Y i := by
  fin_cases i <;>
    norm_num [flagsOn, flags, sufficient, row, missed, List.getD] <;> tauto

private theorem reducedCheck :
    ∀ Y ∈ core.powerset, 11 ≤ (univ.filter (sufficient Y)).card := by
  intro Y _
  have le : 11 ≤ (univ.filter fun i => flagsOn Y i = true).card := flagBound _ _ _ _ _ _ _ _
  exact le.trans (card_le_card fun i h => mem_filter.mpr
    ⟨mem_univ _, flagSound Y i (mem_filter.mp h).2⟩)

private theorem total : ∑ i, (row i).card = 65 := by decide +kernel


private theorem checkRows (S : Finset (Fin 18)) (hs : S ⊆ target) :
    11 ≤ (univ.filter fun i => Sat graph (row i) S).card := by
  apply (reducedCheck (S ∩ core) (mem_powerset.mpr inter_subset_right)).trans
  refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp hi).2 with ⟨y, hy, hy'⟩ | ⟨lt, h⟩
  · exact Or.inl ⟨y, mem_inter.mpr ⟨hy, (mem_inter.mp hy').1⟩⟩
  · obtain ⟨hc, hd⟩ := exterior i lt
    exact Or.inr fun y hy => hd (mem_sdiff.mpr ⟨hs hy,
      fun hm => h y hm (mem_inter.mpr ⟨hy,hc hm⟩)⟩)

/-- Even rational weights cannot attain the target cost of six. -/
theorem dual {ι : Type*} [Fintype ι] {S : ι → Finset (Fin 18)} {w : ι → ℕ} {k : ℕ}
    (sub : ∀ i, S i ⊆ target) (hf : Fair graph k S w) :
    11 * ∑ i, w i ≤ k * 65 := by
  calc
    _ = ∑ i, 11 * w i := mul_sum ..
    _ ≤ ∑ i, ∑ j, if Sat graph (row j) (S i) then w i else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (checkRows _ (sub i))
    _ = ∑ j, ∑ i, if Sat graph (row j) (S i) then w i else 0 := sum_comm
    _ ≤ ∑ j, k * (row j).card := sum_le_sum fun j _ => hf _
    _ = _ := by rw [← mul_sum, total]

end WidthTwoExample

private lemma familyFair {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {X : Finset W} {F : Finset (Finset W)}
    (hF : FairIn H univ X F) : Fair H 1 (fun i : F => i.val) (fun _ => 1) := by
  intro D
  have h := hF.2 D (subset_univ _)
  rw [card_filter] at h
  rw [one_mul]
  refine le_trans (le_of_eq ?_) h
  exact sum_coe_sort F fun S => if Sat H D S then 1 else 0

namespace WidthTwoExample

theorem not_good : ¬Good graph univ := by
  intro h
  obtain ⟨F,hF,hc⟩ := h target (subset_univ _)
  have le := dual (S := fun i : F => i.val) (w := fun _ => 1)
    (fun i => (hF.1 i.val i.property).2) (familyFair hF)
  have hl : 6 ≤ F.card := cost hc
  simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one, one_mul] at le
  omega

/-- Both the old and enlarged active sets are suffixes of the same
width-two ordering. In particular the extension stays within width two. -/
theorem sharp_failure :
    WidthTwoOrder graph later ∧ ∃ i : Fin 18, ∃ A : Finset (Fin 18),
      A = univ.filter (i < ·) ∧ i ∉ A ∧ (A.filter (graph.Adj i)).card ≤ 2 ∧
      Good graph A ∧ ¬Good graph (insert i A) := by
  refine ⟨width, ?_⟩
  by_contra! h
  apply not_good
  suffices ∀ A : Finset (Fin 18), (∀ x ∈ A, ∀ y, x < y → y ∈ A) → Good graph A from
    this univ (by simp)
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro up
    rcases A.eq_empty_or_nonempty with rfl | ne
    · exact good_of_two ⟨∅, by simp, by simp, by simp⟩
    let i := A.min' ne
    have hi : i ∈ A := min'_mem _ _
    have e : A.erase i = univ.filter (i < ·) := by
      ext j
      simp only [mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hne, hj⟩ => lt_of_le_of_ne (min'_le A j hj) (Ne.symm hne),
        fun lt => ⟨lt.ne', up i hi j lt⟩⟩
    have small : ((A.erase i).filter (graph.Adj i)).card ≤ 2 := by
      refine (card_le_card ?_).trans (width.1 i)
      intro j hj
      rw [e] at hj
      obtain ⟨hm, ha⟩ := mem_filter.mp hj
      exact width.2.1 i j (mem_filter.mp hm).2 ha
    have sub := ih (A.erase i) (erase_ssubset hi) (by
      rw [e]
      simp only [mem_filter, mem_univ, true_and]
      exact fun x hx y hy => lt_trans hx hy)
    simpa [insert_erase hi] using h i (A.erase i) e (notMem_erase _ _) small sub

end WidthTwoExample
end Vizing.FairCert

#print axioms Vizing.FairCert.WidthTwoExample.width
#print axioms Vizing.FairCert.WidthTwoExample.cost
#print axioms Vizing.FairCert.WidthTwoExample.upper
#print axioms Vizing.FairCert.WidthTwoExample.dual
#print axioms Vizing.FairCert.WidthTwoExample.not_good
#print axioms Vizing.FairCert.WidthTwoExample.sharp_failure

namespace Vizing.FairCert

/-- A violation could be completed to satisfy all sets by spending one
more center on each missed set. -/
theorem fair_of_min_sat {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    {H : SimpleGraph W} [DecidableRel H.Adj] {S : ι → Finset W}
    (ne : ∀ i, (S i).Nonempty)
    (h : ∀ D, (∀ i, Sat H D (S i)) → Fintype.card ι ≤ D.card) :
    Fair H 1 S (fun _ => 1) := by
  classical
  choose r hr using ne
  intro D
  let F := univ.filter fun i => Sat H D (S i)
  let E := D ∪ (univ \ F).image r
  have hh : ∀ i, Sat H E (S i) := by
    intro i
    by_cases hi : i ∈ F
    · rcases (mem_filter.mp hi).2 with ⟨x, hx⟩ | hd
      · obtain ⟨a,b⟩ := mem_inter.mp hx
        exact .inl ⟨x, mem_inter.mpr ⟨mem_union_left _ a,b⟩⟩
      · exact .inr (hd.trans (nbhd_mono subset_union_left))
    · exact .inl ⟨r i, mem_inter.mpr ⟨mem_union_right _ (mem_image_of_mem r
        (mem_sdiff.mpr ⟨mem_univ _,hi⟩)), hr i⟩⟩
  have bound := (h E hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have sz := card_sdiff_add_card_eq_card (subset_univ F)
  rw [card_univ] at sz
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, one_mul]
  change F.card ≤ _
  omega

namespace WidthTwoExample

def family (i : Fin 6) : Finset (Fin 18) :=
  let L : List (Finset (Fin 18)) := [{7,8,11,12},{0,4,13},{1,2,3},{5,6},{9,10},{15,16}]
  L.getD i.val ∅

private def clauses : List (List (Fin 18)) :=
  [[5,6,7],[5,6,8],[9,10,11],[9,10,12],[14,15,16],[15,16,17],[0,4,8,13],
   [1,2,3,4],[1,2,3,13],[5,7,8,11,12],[0,1,2,4,13],[7,8,9,11,12,14],
   [7,8,10,11,12,14],[0,3,4,13,14,17],[0,1,6,7,8,11,12]]

private theorem clause_check : ∀ T ∈ clauses, ∃ i, ∃ x ∈ family i,
    ∀ y : Fin 18, y ∈ family i ∨ x = y ∨ graph.Adj y x → y ∈ T := by
  decide +kernel

private theorem search : noHit 5 clauses = true := by decide +kernel

theorem full_fair : Fair graph 1 family (fun _ => 1) := by
  apply fair_of_min_sat (by decide +kernel)
  intro D h
  rw [Fintype.card_fin]
  refine noHit_sound search D fun T ht => ?_
  obtain ⟨i,x,hx,sub⟩ := clause_check T ht
  rcases h i with ⟨y,hy⟩ | hd
  · obtain ⟨a,b⟩ := mem_inter.mp hy
    exact ⟨y,a,sub _ (.inl b)⟩
  · obtain ⟨y,hy,e⟩ := mem_closedNbhdSet.mp (hd hx)
    exact ⟨y,hy,sub _ (.inr (mem_closedNbhd.mp e))⟩

theorem vizing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (SimpleGraph.boxProd G graph).Adj] :
    gamma G * gamma graph ≤ gamma (SimpleGraph.boxProd G graph) := by
  have hc : IsDomSet graph {4,5,8,9,13,15} := by
    unfold IsDomSet Covers
    decide +kernel
  refine vizing_of_fair G graph one_pos full_fair ?_
  exact (one_mul _).le.trans ((gammaSet_le_card hc).trans (by decide +kernel))

end WidthTwoExample
end Vizing.FairCert
#print axioms Vizing.FairCert.WidthTwoExample.vizing

/-! ## Failure of weighted fairness on a full width-two graph

At each omitted old vertex attach a triangle and give each of its two
new vertices a private leaf. The first ten labels are the leaves.
Labels 10 through 19 are their parents. The original graph starts at 20.
-/
namespace Vizing.FairCert.FullExample

open WidthTwoExample

def masks : List ℕ :=
  [1025, 2050, 4100, 8200, 16400, 32800, 65600, 131200, 262400, 524800, 67111937, 67111938,
   134230020, 134230024, 536920080, 536920096, 68719673408, 68719673472, 137439740160,
   137439740416, 286261248, 287309824, 29360128, 8602517504, 8614051840, 234881024, 369101824,
   4462751744, 4633657344, 3758145536, 5905580032, 19864223744, 22951231488, 163233923072,
   100931731456, 240518168576, 120259280896, 180389412864]

def H : SimpleGraph (Fin 38) where
  Adj i j := i ≠ j ∧ (masks.getD i.val 0).testBit j.val
  symm := ⟨by decide +kernel⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance : DecidableRel H.Adj := fun _ _ => by unfold H; infer_instance

def bags (i : Fin 38) : Finset (Fin 38) :=
  let L : List (Finset (Fin 38)) :=
    [{10},{11},{12},{13},{14},{15},
     {16},{17},{18},{19},{26,11},{26},
     {27,13},{27},{29,15},{29},{36,17},{36},
     {37,19},{37},{24,28},{24,28},{23,24},{24,33},
     {28,33},{26,27},{27,28},{28,32},{32,33},{30,31},
     {31,32},{32,34},{33,34},{34,37},{36,37},{36,37},
     {37},∅]
  L.getD i.val ∅

theorem width : WidthTwoOrder H bags := by
  unfold WidthTwoOrder
  decide +kernel

def old (x : Fin 18) : Fin 38 := ⟨x.val + 20, by omega⟩

def leaves : Finset (Fin 38) := {0,1,2,3,4,5,6,7,8,9}
def parents : Finset (Fin 38) := {10,11,12,13,14,15,16,17,18,19}

private def pull (S : Finset (Fin 38)) := target.filter fun x => old x ∈ S

private theorem old_adj : ∀ x y, graph.Adj x y → H.Adj (old x) (old y) := by
  decide +kernel

private theorem rest : ∀ z : Fin 38, (∃ x ∈ target, old x = z) ∨
    ∃ p ∈ parents, z = p ∨ H.Adj p z := by decide +kernel

private lemma project {S : Finset (Fin 38)} {D : Finset (Fin 18)}
    (h : Sat graph D (pull S)) : Sat H (parents ∪ D.image old) S := by
  rcases h with ⟨x,hx⟩ | h
  · obtain ⟨d,s⟩ := mem_inter.mp hx
    exact .inl ⟨old x,mem_inter.mpr ⟨mem_union_right _ (mem_image_of_mem old d),
      (mem_filter.mp s).2⟩⟩
  refine .inr fun z hz => ?_
  rcases rest z with ⟨x,hx,rfl⟩ | ⟨p,hp,hz⟩
  · obtain ⟨y,hy,e⟩ := mem_closedNbhdSet.mp (h (mem_filter.mpr ⟨hx,hz⟩))
    exact mem_closedNbhdSet.mpr ⟨old y, mem_union_right _ (mem_image_of_mem old hy),
      mem_closedNbhd.mpr ((mem_closedNbhd.mp e).imp (congrArg old) (old_adj _ _))⟩
  · exact mem_closedNbhdSet.mpr ⟨p,mem_union_left _ hp,mem_closedNbhd.mpr hz⟩

private def owner (i : Fin 38) : Fin 38 := ⟨i.val % 10, by omega⟩

private theorem leaf_adj : ∀ p ∈ leaves, ∀ y, p = y ∨ H.Adj y p →
    y.val < 20 ∧ owner y = p := by decide +kernel

private theorem old_only : ∀ x ∈ target, ∀ y, old x = y ∨ H.Adj y (old x) →
    ∃ z : Fin 18, old z = y ∧ (x = z ∨ graph.Adj z x) := by decide +kernel

theorem gamma_eq : gamma H = 16 := by
  apply le_antisymm
  · have h : IsDomSet H (parents ∪ ({4,5,8,9,13,15} : Finset (Fin 18)).image old) := by
      unfold IsDomSet Covers
      intro z _
      rcases rest z with ⟨x,hx,rfl⟩ | ⟨p,hp,hz⟩
      · have sub : target ⊆ closedNbhdSet graph {4,5,8,9,13,15} := by decide +kernel
        obtain ⟨y,hy,e⟩ := mem_closedNbhdSet.mp (sub hx)
        exact mem_closedNbhdSet.mpr ⟨old y,mem_union_right _ (mem_image_of_mem old hy),
          mem_closedNbhd.mpr ((mem_closedNbhd.mp e).imp (congrArg old) (old_adj _ _))⟩
      · exact mem_closedNbhdSet.mpr ⟨p,mem_union_left _ hp,mem_closedNbhd.mpr hz⟩
    exact (gammaSet_le_card h).trans (by decide +kernel)
  obtain ⟨D,hd,he⟩ := exists_min_cover H univ
  let A := D.filter fun y => y.val < 20
  let B := univ.filter fun z => old z ∈ D
  have sub : leaves ⊆ A.image owner := by
    intro p hp
    obtain ⟨y,hy,e⟩ := mem_closedNbhdSet.mp (hd (mem_univ p))
    obtain ⟨lt,eq⟩ := leaf_adj p hp y (mem_closedNbhd.mp e)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,lt⟩,eq⟩
  have hA : 10 ≤ A.card := (show leaves.card = 10 by decide) ▸
    (card_le_card sub).trans card_image_le
  have hB : 6 ≤ B.card := by
    refine cost ⟨B,subset_univ _,le_rfl,fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := mem_closedNbhdSet.mp (hd (mem_univ (old x)))
    obtain ⟨z,rfl,hz⟩ := old_only x hx y (mem_closedNbhd.mp e)
    exact mem_closedNbhdSet.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hy⟩,mem_closedNbhd.mpr hz⟩
  have inj : Function.Injective old := by
    intro x y e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
  have dis : Disjoint A (B.image old) := by
    refine disjoint_left.mpr fun y hy h => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have := (mem_filter.mp hy).2
    simp [old] at this
  have le : (A ∪ B.image old).card ≤ D.card :=
    card_le_card (union_subset (filter_subset _ _)
      (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2))
  rw [card_union_of_disjoint dis, card_image_of_injective _ inj] at le
  change D.card = gamma H at he
  omega

/-- For each leaf, five center sets dominating everything else. Their
union contains every other leaf and every old target. -/
private def data (i : Fin 38) : List (List (Fin 38)) :=
  let L : List (List (List (Fin 38))) :=
    [[[2,4,6,8,11,13,15,17,19,22,24,25,31,32,35],
      [3,5,7,9,11,12,14,16,18,20,21,23,27,29,36],
      [2,4,6,8,11,13,15,17,19,22,25,28,30,34,35],
      [3,5,7,9,11,12,14,16,18,20,24,27,29,33,35],
      [1,2,4,6,8,13,15,17,19,22,24,26,29,32,37]],
     [[2,4,6,8,10,13,15,17,19,22,24,25,31,32,35],
      [3,5,7,9,10,12,14,16,18,20,21,23,27,29,36],
      [2,4,6,8,10,13,15,17,19,22,25,28,30,34,35],
      [3,5,7,9,10,12,14,16,18,20,24,27,29,33,35],
      [0,2,4,6,8,13,15,17,19,22,24,26,29,32,37]],
     [[0,4,6,8,11,13,15,17,19,22,24,25,31,32,35],
      [1,3,5,7,9,10,14,16,18,20,21,23,27,29,36],
      [0,4,6,8,11,13,15,17,19,22,25,28,30,34,35],
      [1,3,5,7,9,10,14,16,18,20,24,27,29,33,35],
      [0,4,6,8,11,13,15,17,19,22,24,26,29,32,37]],
     [[0,4,6,8,11,12,15,17,19,22,24,25,31,32,35],
      [1,2,5,7,9,10,14,16,18,20,21,23,27,29,36],
      [0,4,6,8,11,12,15,17,19,22,25,28,30,34,35],
      [1,2,5,7,9,10,14,16,18,20,24,27,29,33,35],
      [0,4,6,8,11,12,15,17,19,22,24,26,29,32,37]],
     [[0,2,6,8,11,13,15,17,19,22,24,25,31,32,35],
      [1,3,5,7,9,10,12,16,18,20,21,23,27,29,36],
      [0,2,6,8,11,13,15,17,19,22,25,28,30,34,35],
      [1,3,5,7,9,10,12,16,18,20,24,27,29,33,35],
      [0,2,5,6,8,11,13,17,19,22,24,26,29,32,37]],
     [[0,2,6,8,11,13,14,17,19,22,24,25,31,32,35],
      [1,3,4,7,9,10,12,16,18,20,21,23,27,29,36],
      [0,2,6,8,11,13,14,17,19,22,25,28,30,34,35],
      [1,3,4,7,9,10,12,16,18,20,24,27,29,33,35],
      [0,2,4,6,8,11,13,17,19,22,24,26,29,32,37]],
     [[0,2,4,8,11,13,15,17,19,22,24,25,31,32,35],
      [1,3,5,7,9,10,12,14,18,20,21,23,27,29,36],
      [0,2,4,8,11,13,15,17,19,22,25,28,30,34,35],
      [1,3,5,9,10,12,14,17,18,20,24,27,29,33,35],
      [0,2,4,8,11,13,15,17,19,22,24,26,29,32,37]],
     [[0,2,4,8,11,13,15,16,19,22,24,25,31,32,35],
      [1,3,5,6,9,10,12,14,18,20,21,23,27,29,36],
      [0,2,4,8,11,13,15,16,19,22,25,28,30,34,35],
      [1,3,5,9,10,12,14,16,18,20,24,27,29,33,35],
      [0,2,4,8,11,13,15,16,19,22,24,26,29,32,37]],
     [[0,2,4,6,11,13,15,17,19,22,24,25,31,32,35],
      [1,3,5,7,10,12,14,16,19,20,21,23,27,29,36],
      [0,2,4,6,11,13,15,17,19,22,25,28,30,34,35],
      [1,3,5,7,10,12,14,16,19,20,24,27,29,33,35],
      [0,2,4,6,9,11,13,15,17,22,24,26,29,32,37]],
     [[0,2,4,6,11,13,15,17,18,22,24,25,31,32,35],
      [1,3,5,7,10,12,14,16,18,20,21,23,27,29,36],
      [0,2,4,6,11,13,15,17,18,22,25,28,30,34,35],
      [1,3,5,7,10,12,14,16,18,20,24,27,29,33,35],
      [0,2,4,6,8,11,13,15,17,22,24,26,29,32,37]]]
  L.getD i.val []

private def balls : List (Fin 38) → ℕ
  | [] => 0
  | y :: L => masks.getD y.val 0 ||| balls L

private lemma balls_spec (L : List (Fin 38)) (z : Fin 38)
    (h : (balls L).testBit z.val) : ∃ y ∈ L, z = y ∨ H.Adj y z := by
  induction L with
  | nil => simp [balls] at h
  | cons y L ih =>
    rw [balls, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨y,by simp,?_⟩
      by_cases e : z = y
      · exact Or.inl e
      · exact Or.inr ⟨Ne.symm e,h⟩
    · obtain ⟨x,hx,e⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

private theorem data_ok : ∀ p ∈ leaves, ∀ L ∈ data p, L.length = 15 ∧
    ∀ z : Fin 38, z ≠ p → (balls L).testBit z.val = true := by decide +kernel

private def tests (p : Fin 38) := (data p).map List.toFinset

private theorem test_ok : ∀ p ∈ leaves, ∀ D ∈ tests p, D.card ≤ 15 ∧
    ∀ z : Fin 38, z ≠ p → ∃ y ∈ D, z = y ∨ H.Adj y z := by
  intro p hp D hd
  obtain ⟨L,hl,rfl⟩ := List.mem_map.mp hd
  obtain ⟨h,e⟩ := data_ok p hp L hl
  refine ⟨(List.toFinset_card_le _).trans h.le, fun z hz => ?_⟩
  simpa using balls_spec L z (e z hz)

private theorem test_union : ∀ p ∈ leaves,
    (∀ x ∈ target, ∃ D ∈ tests p, old x ∈ D) ∧
    (∀ q ∈ leaves, q ≠ p → ∃ D ∈ tests p, q ∈ D) := by
  simp only [tests, List.mem_map, exists_exists_and_eq_and, List.mem_toFinset,
    ← List.mem_flatten]
  decide +kernel

end Vizing.FairCert.FullExample

namespace Vizing.FairCert.FullExample

open WidthTwoExample

variable {ι : Type*} [Fintype ι] {S : ι → Finset (Fin 38)} {w : ι → ℕ} {k : ℕ}

private lemma either_sat {p : Fin 38} (hp : p ∈ leaves) {D} (hd : D ∈ tests p)
    (T : Finset (Fin 38)) : Sat H D T ∨ p ∈ T := by
  by_cases ht : p ∈ T
  · exact .inr ht
  refine .inl (.inr fun z hz => ?_)
  obtain ⟨y,hy,e⟩ := (test_ok p hp D hd).2 z (fun h => ht (h ▸ hz))
  exact mem_closedNbhdSet.mpr ⟨y,hy,mem_closedNbhd.mpr e⟩

/-- Each leaf occurs with full weight. No positive-weight set containing
the leaf can meet any of its fifteen-center tests. -/
private lemma force (hf : Fair H k S w) (hw : 16*k ≤ ∑ i, w i)
    {p : Fin 38} (hp : p ∈ leaves) {D} (hd : D ∈ tests p) :
    k ≤ ∑ i, (if p ∈ S i then w i else 0) ∧
    ∀ i, w i ≠ 0 → p ∈ S i → ¬ Sat H D (S i) := by
  let f (i : ι) := if Sat H D (S i) then w i else 0
  let g (i : ι) := if p ∈ S i then w i else 0
  have ub : ∑ i, f i ≤ k * 15 := by
    exact (hf D).trans (Nat.mul_le_mul_left _ (test_ok p hp D hd).1)
  have ug : ∑ i, g i ≤ k := by
    apply le_trans _ (show ∑ i, (if Sat H {p} (S i) then w i else 0) ≤ k by
      simpa using hf {p})
    refine sum_le_sum fun i _ => ?_
    by_cases h : p ∈ S i
    · have e : Sat H {p} (S i) := .inl ⟨p,by simp [h]⟩
      simp [g,h,e]
    · simp [g,h]
  have each (i : ι) (_ : i ∈ univ) : w i ≤ f i + g i := by
    rcases either_sat hp hd (S i) with h|h
    · simp [f,h]
    · simp [g,h]
  constructor
  · have hh := sum_le_sum each
    rw [sum_add_distrib] at hh
    change k ≤ ∑ i, g i
    omega
  intro i hwi hpi hs
  have lt : ∑ i, w i < ∑ i, (f i + g i) := by
    refine sum_lt_sum each ⟨i,mem_univ _,?_⟩
    simp [f,g,hs,hpi,Nat.pos_of_ne_zero hwi]
  rw [sum_add_distrib] at lt
  omega

private lemma mass (hf : Fair H k S w) (hw : 16*k ≤ ∑ i, w i) :
    10*k ≤ ∑ i, if pull (S i) = ∅ then w i else 0 := by
  have count (i : ι) :
      ∑ p ∈ leaves, (if p ∈ S i then w i else 0) ≤
        if pull (S i) = ∅ then w i else 0 := by
    by_cases hwz : w i = 0
    · simp [hwz]
    rw [← sum_filter, sum_const, smul_eq_mul]
    rcases (leaves.filter (· ∈ S i)).eq_empty_or_nonempty with he|⟨p,hp⟩
    · rw [he]; simp
    obtain ⟨hpl,hps⟩ := mem_filter.mp hp
    obtain ⟨hx,hq⟩ := test_union p hpl
    have avoid (z : Fin 38) (hz : ∃ D ∈ tests p, z ∈ D) : z ∉ S i := by
      obtain ⟨D,hd,hz⟩ := hz
      intro h
      exact (force hf hw hpl hd).2 i hwz hps (.inl ⟨z,mem_inter.mpr ⟨hz,h⟩⟩)
    have empty : pull (S i) = ∅ := filter_eq_empty_iff.mpr fun x h => avoid _ (hx x h)
    have one : (leaves.filter (· ∈ S i)).card ≤ 1 := by
      apply (card_le_card (t := {p}) ?_).trans (card_singleton _).le
      intro q h
      obtain ⟨hl,hs⟩ := mem_filter.mp h
      exact mem_singleton.mpr (Classical.byContradiction fun ne => avoid _ (hq q hl ne) hs)
    rw [ite_eq_left empty]
    exact (Nat.mul_le_mul_right _ one).trans (one_mul _).le
  calc
    10*k = ∑ _p ∈ leaves, k := by rw [sum_const, smul_eq_mul, show leaves.card = 10 by decide]
    _ ≤ ∑ p ∈ leaves, ∑ i, (if p ∈ S i then w i else 0) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨D,hd,_⟩ := (test_union p hp).1 0 (by decide)
      exact (force hf hw hp hd).1
    _ = ∑ i, ∑ p ∈ leaves, (if p ∈ S i then w i else 0) := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => count i

/-- No fair weighting achieves the domination number, even with unrestricted
targets on this width-two graph. -/
theorem gap (hk : 0 < k) (hf : Fair H k S w) :
    ∑ i, w i < k * gamma H := by
  rw [gamma_eq, mul_comm]
  by_contra! hw
  let a (i : ι) := if pull (S i) = ∅ then w i else 0
  let b (i : ι) := if pull (S i) = ∅ then 0 else w i
  have lower : 10*k ≤ ∑ i, a i := mass hf hw
  have bound (D : Finset (Fin 18)) :
      (∑ i, a i) + (∑ i, if Sat graph D (pull (S i)) then b i else 0) ≤
        k * 10 + k * D.card := by
    rw [← sum_add_distrib, ← mul_add]
    refine le_trans (b := k * (parents ∪ D.image old).card) ?_
      (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
        (Nat.add_le_add (show parents.card ≤ 10 by decide) card_image_le)))
    refine le_trans (sum_le_sum fun i _ => ?_) (hf _)
    by_cases he : pull (S i) = ∅
    · have hs := project (S := S i) (D := D) (Or.inr (by rw [he]; simp))
      simp only [a,b,ite_eq_left he,ite_eq_left hs,ite_self,add_zero,le_refl]
    by_cases hs : Sat graph D (pull (S i))
    · simp only [a,b,ite_eq_right he,ite_eq_left hs,ite_eq_left (project hs),zero_add,le_refl]
    · simp [a,he,hs]
  have upper := bound ∅
  rw [card_empty] at upper
  have small : Fair graph k (fun i => pull (S i)) b := by
    intro D
    have := bound D
    change (∑ i, if Sat graph D (pull (S i)) then b i else 0) ≤ _
    omega
  have lt := dual (S := fun i => pull (S i)) (w := b) (fun _ => filter_subset _ _) small
  have total : (∑ i, a i) + ∑ i, b i = ∑ i, w i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold a b
    split <;> simp
  omega

end Vizing.FairCert.FullExample
#print axioms Vizing.FairCert.FullExample.width
#print axioms Vizing.FairCert.FullExample.gamma_eq
#print axioms Vizing.FairCert.FullExample.gap
