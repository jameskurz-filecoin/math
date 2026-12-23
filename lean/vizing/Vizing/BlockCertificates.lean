module

public import Vizing.MathlibBridge

@[expose] public section

/-!
# Fair families and the block theorem

`Fair H k S w`: no set `D` of centers satisfies more than `k * |D|` of the weight, where `D`
satisfies `S` when it meets `S` or dominates all of `S`. A fair family of weight `k * gamma H`
gives Vizing's inequality for `H` against every finite simple graph (`vizing_of_fair`).
Hereditary fair families exist at domination number at most two (`good_of_two`) and survive
disjoint unions and gluing at a cut vertex (`Good.disj`, `Good.glue`). Consequently Vizing's
inequality holds whenever every block of `H` has domination number at most two
(`vizing_blocks`). Written notes: `notes/opus_round11_vizing_classes.md`.
-/
open Finset
namespace Vizing.FairCert
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype ι]

/-- `D` satisfies `S`: it meets `S`, or dominates all of `S`. -/
def Sat (H : SimpleGraph W) [DecidableRel H.Adj] (D S : Finset W) : Prop :=
  (D ∩ S).Nonempty ∨ S ⊆ closedNbhdSet H D

instance (H : SimpleGraph W) [DecidableRel H.Adj] (D S : Finset W) : Decidable (Sat H D S) := by
  unfold Sat; infer_instance

/-- A fair weighting with denominator `k`: no `D` satisfies more than `k * |D|` of weight. -/
def Fair (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) (S : ι → Finset W) (w : ι → ℕ) : Prop :=
  ∀ D : Finset W, ∑ i, (if Sat H D (S i) then w i else 0) ≤ k * D.card

/-- The selected vertices dominate `G`. -/
lemma dominates {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (S : Finset W) :
    IsDomSet G (univ.filter fun g => Sat H (layerG D g) S) := by
  intro g _
  by_cases hs : Sat H (layerG D g) S
  · exact mem_closedNbhdSet.mpr ⟨g, by simpa using hs, self_mem_closedNbhd G g⟩
  · have hs' := hs
    simp only [Sat, not_or, not_subset] at hs'
    obtain ⟨-, h, hS, hn⟩ := hs'
    rcases box_dom_dichotomy hD g h with ⟨u, hu, hm⟩ | ⟨u, hu, hm⟩
    · refine mem_closedNbhdSet.mpr ⟨u, ?_, mem_closedNbhd_comm.mp hu⟩
      simp only [mem_filter, mem_univ, true_and]
      exact Or.inl ⟨h, mem_inter.mpr ⟨mem_image.mpr ⟨(u, h), mem_filter.mpr ⟨hm, rfl⟩, rfl⟩, hS⟩⟩
    · exact (hn (mem_closedNbhdSet.mpr ⟨u, mem_image.mpr ⟨(g, u), mem_filter.mpr ⟨hm, rfl⟩, rfl⟩,
        mem_closedNbhd_comm.mp hu⟩)).elim

/-- **Certificate theorem.** -/
theorem fair_bound (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {k : ℕ} {S : ι → Finset W} {w : ι → ℕ} (hf : Fair H k S w) :
    gamma G * ∑ i, w i ≤ k * gamma (boxProd G H) := by
  obtain ⟨D, hd, he⟩ := exists_min_cover (boxProd G H) Finset.univ
  have hc : gamma (boxProd G H) = D.card := he.symm
  have tot : ∑ g, (layerG D g).card = D.card := by
    rw [sum_card_layerG]; simp [sliceG]
  calc gamma G * ∑ i, w i = ∑ i, gamma G * w i := mul_sum ..
    _ ≤ ∑ i, (univ.filter fun g => Sat H (layerG D g) (S i)).card * w i :=
        sum_le_sum fun i _ => Nat.mul_le_mul_right _ (gammaSet_le_card (dominates hd (S i)))
    _ = ∑ i, ∑ g, (if Sat H (layerG D g) (S i) then w i else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul]
    _ = ∑ g, ∑ i, (if Sat H (layerG D g) (S i) then w i else 0) := sum_comm
    _ ≤ ∑ g, k * (layerG D g).card := sum_le_sum fun g _ => hf _
    _ = k * gamma (boxProd G H) := by rw [← mul_sum, tot, hc]

/-- Exact Vizing from an integral certificate, against Mathlib's box product. -/
theorem vizing_of_fair (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj]
    {k : ℕ} (hk : 0 < k) {S : ι → Finset W} {w : ι → ℕ} (hf : Fair H k S w)
    (hn : k * gamma H ≤ ∑ i, w i) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  have := fair_bound G H hf
  have h2 := Nat.mul_le_mul_left (gamma G) hn
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hk

/-! ### Hereditary certificates and gluing at a cut vertex -/
section Glue
variable {H : SimpleGraph W} [DecidableRel H.Adj]

/-- `n` centers inside `A` suffice to dominate `X`. -/
def Cov (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) (n : ℕ) (X : Finset W) : Prop :=
  ∃ D ⊆ A, D.card ≤ n ∧ X ⊆ closedNbhdSet H D

/-- `F` is an integral fair family of targets in `X`, for centers in `A`. -/
def FairIn (H : SimpleGraph W) [DecidableRel H.Adj] (A X : Finset W) (F : Finset (Finset W)) :
    Prop :=
  (∀ S ∈ F, S.Nonempty ∧ S ⊆ X) ∧ ∀ D ⊆ A, (F.filter (Sat H D)).card ≤ D.card

/-- Every target set in `A` has a fair family as large as its domination number. -/
def Good (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) : Prop :=
  ∀ X ⊆ A, ∃ F, FairIn H A X F ∧ Cov H A F.card X

lemma FairIn.card_le {A X D : Finset W} {F : Finset (Finset W)} (h : FairIn H A X F)
    (hD : D ⊆ A) (hX : X ⊆ closedNbhdSet H D) : F.card ≤ D.card := by
  have := h.2 D hD
  rwa [filter_true_of_mem (p := Sat H D) fun S hS => Or.inr ((h.1 S hS).2.trans hX)] at this

/-- A set of domination number at most two is good: use a maximal clique and its complement. -/
lemma good_of_two {A : Finset W} (h : Cov H A 2 A) : Good H A := by
  intro X hX
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, ⟨by simp, by simp⟩, ∅, by simp, by simp, by simp⟩
  by_cases h1 : ∃ v ∈ A, X ⊆ closedNbhd H v
  · obtain ⟨v, hv, hc⟩ := h1
    refine ⟨{X}, ⟨by simpa using hne, fun D _ => ?_⟩, {v}, by simpa using hv, by simp, fun x hx =>
      mem_closedNbhdSet.mpr ⟨v, by simp, hc hx⟩⟩
    rcases D.eq_empty_or_nonempty with rfl | hd
    · obtain ⟨x, hx⟩ := hne
      have : ¬ Sat H ∅ X := by
        rintro (h | h)
        · simp at h
        · obtain ⟨u, hu, -⟩ := mem_closedNbhdSet.mp (h hx)
          simp at hu
      simp [filter_singleton, this]
    · exact (card_filter_le _ _).trans (by simpa using hd.card_pos)
  push Not at h1
  -- a maximal clique of targets
  let Q := X.powerset.filter fun K => ∀ x ∈ K, ∀ y ∈ K, y ∈ closedNbhd H x
  obtain ⟨K, hK, hmax⟩ := Q.exists_max_image card ⟨∅, by simp [Q]⟩
  obtain ⟨hKX, hcl⟩ : K ⊆ X ∧ ∀ x ∈ K, ∀ y ∈ K, y ∈ closedNbhd H x := by simpa [Q] using hK
  have ext : ∀ y ∈ X, y ∉ K → ∃ x ∈ K, x ∉ closedNbhd H y := by
    intro y hy hyK
    by_contra hcon
    push Not at hcon
    have : insert y K ∈ Q := by
      simp only [Q, mem_filter, mem_powerset, insert_subset_iff]
      refine ⟨⟨hy, hKX⟩, ?_⟩
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact self_mem_closedNbhd H _
      · exact hcon b hb'
      · exact mem_closedNbhd_comm.mp (hcon a ha')
      · exact hcl a ha' b hb'
    have := hmax _ this
    rw [card_insert_of_notMem hyK] at this
    omega
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    by_cases hxK : x ∈ K
    · exact ⟨x, hxK⟩
    · obtain ⟨y, hy, -⟩ := ext x hx hxK
      exact ⟨y, hy⟩
  have hcomp : ∀ v ∈ K, ∃ y ∈ X \ K, y ∉ closedNbhd H v := by
    intro v hv
    obtain ⟨y, hy, hn⟩ := not_subset.mp (h1 v (hX (hKX hv)))
    exact ⟨y, mem_sdiff.mpr ⟨hy, fun hyK => hn (hcl v hv y hyK)⟩, hn⟩
  have hLne : (X \ K).Nonempty := by
    obtain ⟨v, hv⟩ := hKne
    obtain ⟨y, hy, -⟩ := hcomp v hv
    exact ⟨y, hy⟩
  have hne' : K ≠ X \ K := by
    intro he
    obtain ⟨v, hv⟩ := hKne
    exact (mem_sdiff.mp (he ▸ hv)).2 hv
  have hcard : ({K, X \ K} : Finset (Finset W)).card = 2 := card_pair hne'
  refine ⟨{K, X \ K}, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · exact ⟨hKne, hKX⟩
    · rw [mem_singleton.mp hS]; exact ⟨hLne, sdiff_subset⟩
  · intro D hD
    have sat1 : ∀ v S, Sat H {v} S → v ∈ S ∨ S ⊆ closedNbhd H v := by
      rintro v S (⟨x, hx⟩ | h)
      · rw [mem_inter, mem_singleton] at hx; exact Or.inl (hx.1 ▸ hx.2)
      · refine Or.inr fun x hx => ?_
        obtain ⟨u, hu, hxu⟩ := mem_closedNbhdSet.mp (h hx)
        rwa [mem_singleton.mp hu] at hxu
    rcases Nat.lt_or_ge D.card 2 with hlt | hge
    · rcases Nat.lt_or_ge D.card 1 with h0 | h1'
      · have : D = ∅ := card_eq_zero.mp (by omega)
        subst this
        rw [filter_false_of_mem]; · simp
        rintro S hS (h | h)
        · simp at h
        · have : S.Nonempty := by
            rcases mem_insert.mp hS with rfl | hS
            · exact hKne
            · rw [mem_singleton.mp hS]; exact hLne
          obtain ⟨x, hx⟩ := this
          obtain ⟨u, hu, -⟩ := mem_closedNbhdSet.mp (h hx)
          simp at hu
      · obtain ⟨v, rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
        have hvA : v ∈ A := hD (mem_singleton_self v)
        rw [card_singleton]
        by_contra hcon
        have hall : ({K, X \ K} : Finset (Finset W)).filter (Sat H {v}) = {K, X \ K} :=
          eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have s1 := (mem_filter.mp (hall.ge (mem_insert_self K _))).2
        have s2 := (mem_filter.mp (hall.ge (mem_insert_of_mem (mem_singleton_self _)))).2
        rcases sat1 v _ s1 with a | a
        · rcases sat1 v _ s2 with b | b
          · exact (mem_sdiff.mp b).2 a
          · obtain ⟨y, hy, hn⟩ := hcomp v a
            exact hn (b hy)
        · rcases sat1 v _ s2 with b | b
          · obtain ⟨x, hx, hn⟩ := ext v (mem_sdiff.mp b).1 (mem_sdiff.mp b).2
            exact hn (a hx)
          · obtain ⟨y, hy, hn⟩ := not_subset.mp (h1 v hvA)
            by_cases hyK : y ∈ K
            · exact hn (a hyK)
            · exact hn (b (mem_sdiff.mpr ⟨hy, hyK⟩))
    · exact (card_filter_le _ _).trans (hcard.le.trans hge)
  · obtain ⟨D, hD, hc, hs⟩ := h
    exact ⟨D, hD, by omega, hX.trans hs⟩


lemma nbhd_mono {D E : Finset W} (h : D ⊆ E) : closedNbhdSet H D ⊆ closedNbhdSet H E := by
  intro x hx
  obtain ⟨u, hu, hxu⟩ := mem_closedNbhdSet.mp hx
  exact mem_closedNbhdSet.mpr ⟨u, h hu, hxu⟩

/-- Domination across `A`, `B` passes through the cut vertex. -/
structure Cut (H : SimpleGraph W) [DecidableRel H.Adj] (A B : Finset W) (v : W) : Prop where
  memA : v ∈ A
  memB : v ∈ B
  inter : ∀ x ∈ A, x ∈ B → x = v
  sep : ∀ x ∈ A, ∀ y ∈ B, x ≠ v → y ≠ v → x ∉ closedNbhd H y

lemma Cut.symm {A B : Finset W} {v : W} (c : Cut H A B v) : Cut H B A v :=
  ⟨c.memB, c.memA, fun x h k => c.inter x k h,
    fun x hx y hy h k => fun m => c.sep y hy x hx k h (mem_closedNbhd_comm.mp m)⟩

/-- Targets of `A` away from `v` see only the centers in `A`. -/
lemma Cut.localA {A B D S : Finset W} {v : W} (c : Cut H A B v) (hD : D ⊆ A ∪ B) (hS : S ⊆ A)
    (hv : v ∉ S) (h : Sat H D S) : Sat H (D ∩ A) S := by
  rcases h with ⟨x, hx⟩ | h
  · obtain ⟨h1, h2⟩ := mem_inter.mp hx
    exact Or.inl ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨h1, hS h2⟩, h2⟩⟩
  · refine Or.inr fun x hx => ?_
    obtain ⟨u, hu, hxu⟩ := mem_closedNbhdSet.mp (h hx)
    refine mem_closedNbhdSet.mpr ⟨u, mem_inter.mpr ⟨hu, ?_⟩, hxu⟩
    by_contra hA
    have hB : u ∈ B := (mem_union.mp (hD hu)).resolve_left hA
    exact c.sep x (hS hx) u hB (fun e => hv (e ▸ hx)) (fun e => hA (e ▸ c.memA)) hxu

/-- Targets of `B` outside `N[v]` see only the centers in `B` other than `v`. -/
lemma Cut.localB {A B D S : Finset W} {v : W} (c : Cut H A B v) (hD : D ⊆ A ∪ B) (hS : S ⊆ B)
    (hv : ∀ x ∈ S, x ∉ closedNbhd H v) (h : Sat H D S) : Sat H ((D ∩ B).erase v) S := by
  have hvS : v ∉ S := fun h => hv v h (self_mem_closedNbhd H v)
  rcases c.symm.localA (by rwa [union_comm]) hS hvS h with ⟨x, hx⟩ | h
  · obtain ⟨h1, h2⟩ := mem_inter.mp hx
    exact Or.inl ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => hvS (e ▸ h2), h1⟩, h2⟩⟩
  · refine Or.inr fun x hx => ?_
    obtain ⟨u, hu, hxu⟩ := mem_closedNbhdSet.mp (h hx)
    exact mem_closedNbhdSet.mpr ⟨u, mem_erase.mpr ⟨fun e => hv x hx (e ▸ hxu), hu⟩, hxu⟩

lemma card_split {A B D : Finset W} {v : W} (c : Cut H A B v) :
    (D ∩ A).card + ((D ∩ B).erase v).card ≤ D.card := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset inter_subset_left ((erase_subset _ _).trans inter_subset_left))
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨h1, h2⟩ := mem_erase.mp hy
    exact h1 (c.inter x (mem_inter.mp hx).2 (mem_inter.mp h2).2)

/-- Union of an `A` family avoiding `v` and a `B` family avoiding `N[v]`. -/
lemma Cut.join {A B X P Q : Finset W} {v : W} (c : Cut H A B v) {F E : Finset (Finset W)}
    (hF : FairIn H A P F) (hE : FairIn H B Q E) (hP : P ⊆ A) (hPX : P ⊆ X) (hv : v ∉ P)
    (hQ : Q ⊆ B) (hQX : Q ⊆ X) (hQv : ∀ x ∈ Q, x ∉ closedNbhd H v) :
    FairIn H (A ∪ B) X (F ∪ E) ∧ (F ∪ E).card = F.card + E.card := by
  constructor
  · constructor
    · intro S hS
      rcases mem_union.mp hS with h | h
      · exact ⟨(hF.1 S h).1, (hF.1 S h).2.trans hPX⟩
      · exact ⟨(hE.1 S h).1, (hE.1 S h).2.trans hQX⟩
    · intro D hD
      rw [filter_union]
      calc _ ≤ (F.filter (Sat H D)).card + (E.filter (Sat H D)).card := card_union_le _ _
        _ ≤ (F.filter (Sat H (D ∩ A))).card + (E.filter (Sat H ((D ∩ B).erase v))).card := by
            refine Nat.add_le_add (card_le_card ?_) (card_le_card ?_)
            · intro S hS
              obtain ⟨h1, h2⟩ := mem_filter.mp hS
              have hs := (hF.1 S h1).2
              exact mem_filter.mpr ⟨h1, c.localA hD (hs.trans hP) (fun h => hv (hs h)) h2⟩
            · intro S hS
              obtain ⟨h1, h2⟩ := mem_filter.mp hS
              have hs := (hE.1 S h1).2
              exact mem_filter.mpr ⟨h1, c.localB hD (hs.trans hQ) (fun x h => hQv x (hs h)) h2⟩
        _ ≤ _ := Nat.add_le_add (hF.2 _ inter_subset_right)
              (hE.2 _ ((erase_subset _ _).trans inter_subset_right))
        _ ≤ D.card := card_split c
  · refine card_union_of_disjoint (disjoint_left.mpr fun S h1 h2 => ?_)
    obtain ⟨x, hx⟩ := (hF.1 S h1).1
    have a := (hF.1 S h1).2 hx
    exact hv (c.inter x (hP a) (hQ ((hE.1 S h2).2 hx)) ▸ a)

lemma Cov.union {A B P Q X : Finset W} {a b : ℕ} (hP : Cov H A a P) (hQ : Cov H B b Q)
    (hX : X ⊆ P ∪ Q) : Cov H (A ∪ B) (a + b) X := by
  obtain ⟨D, hD, hc, hs⟩ := hP
  obtain ⟨E, hE, hc', hs'⟩ := hQ
  refine ⟨D ∪ E, union_subset_union hD hE, (card_union_le _ _).trans (Nat.add_le_add hc hc'), ?_⟩
  intro x hx
  rcases mem_union.mp (hX hx) with h | h
  · exact nbhd_mono subset_union_left (hs h)
  · exact nbhd_mono subset_union_right (hs' h)

/-- A family for `P ∪ {v}` larger than the domination number of `P` has exactly one set at `v`. -/
lemma root_set {A P : Finset W} {v : W} {F : Finset (Finset W)} {n : ℕ} (hvA : v ∈ A)
    (hF : FairIn H A (insert v P) F) (hc : Cov H A n P) (hn : n < F.card) :
    ∃ S ∈ F, v ∈ S ∧ ∀ T ∈ F.erase S, v ∉ T := by
  obtain ⟨S, hS, hvS⟩ : ∃ S ∈ F, v ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨D, hD, hc, hs⟩ := hc
    have : FairIn H A P F := ⟨fun S hS => ⟨(hF.1 S hS).1, fun x hx =>
      ((mem_insert.mp ((hF.1 S hS).2 hx)).resolve_left fun e => h S hS (e ▸ hx))⟩, hF.2⟩
    have := this.card_le hD hs
    omega
  refine ⟨S, hS, hvS, fun T hT hvT => ?_⟩
  obtain ⟨hne, hT⟩ := mem_erase.mp hT
  have h1 := hF.2 {v} (by simpa using hvA)
  have h2 : ({T, S} : Finset (Finset W)) ⊆ F.filter (Sat H {v}) := by
    intro R hR
    rcases mem_insert.mp hR with rfl | hR
    · exact mem_filter.mpr ⟨hT, Or.inl ⟨v, by simp [hvT]⟩⟩
    · rw [mem_singleton.mp hR]; exact mem_filter.mpr ⟨hS, Or.inl ⟨v, by simp [hvS]⟩⟩
  have := card_le_card h2
  rw [card_pair hne] at this
  simp at h1
  omega

/-- The counting step when both root sets are merged. -/
lemma count_erase {A P D : Finset W} {F : Finset (Finset W)} {S : Finset W}
    (hF : FairIn H A P F) (hD : D ⊆ A) (hS : S ∈ F) :
    ((F.erase S).filter (Sat H D)).card + (if Sat H D S then 1 else 0) ≤ D.card := by
  refine le_trans (le_of_eq ?_) (hF.2 D hD)
  by_cases h : Sat H D S
  · rw [ite_eq_left h, filter_erase, card_erase_add_one (mem_filter.mpr ⟨hS, h⟩)]
  · rw [ite_eq_right h, filter_erase, erase_eq_of_notMem (by simp [h]), add_zero]

/-- **Gluing theorem.** Hereditary certificates survive gluing at a cut vertex. -/
theorem Good.glue {A B : Finset W} {v : W} (hA : Good H A) (hB : Good H B) (c : Cut H A B v) :
    Good H (A ∪ B) := by
  intro X hX
  let P := (X ∩ A).erase v
  let Q := (X ∩ B).erase v
  let P0 := P \ closedNbhd H v
  let Q0 := Q \ closedNbhd H v
  have PA : P ⊆ A := (erase_subset _ _).trans inter_subset_right
  have QB : Q ⊆ B := (erase_subset _ _).trans inter_subset_right
  have PX : P ⊆ X := (erase_subset _ _).trans inter_subset_left
  have QX : Q ⊆ X := (erase_subset _ _).trans inter_subset_left
  have vP : v ∉ P := notMem_erase _ _
  have vQ : v ∉ Q := notMem_erase _ _
  have hXPQ : ∀ x ∈ X, x = v ∨ x ∈ P ∪ Q := by
    intro x hx
    by_cases h : x = v
    · exact Or.inl h
    · right
      rcases mem_union.mp (hX hx) with h' | h'
      · exact mem_union_left _ (mem_erase.mpr ⟨h, mem_inter.mpr ⟨hx, h'⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨h, mem_inter.mpr ⟨hx, h'⟩⟩)
  obtain ⟨Fa, fFa, cFa⟩ := hA P PA
  obtain ⟨Fd, fFd, cFd⟩ := hA P0 (sdiff_subset.trans PA)
  obtain ⟨Ea, fEa, cEa⟩ := hB Q QB
  obtain ⟨Ed, fEd, cEd⟩ := hB Q0 (sdiff_subset.trans QB)
  have cv : ∀ {n}, Cov H (A ∪ B) n (P0 ∪ Q0) → Cov H (A ∪ B) (n + 1) X := by
    rintro n ⟨D, hD, hc, hs⟩
    refine ⟨insert v D, insert_subset (mem_union_left _ c.memA) hD,
      (card_insert_le _ _).trans (by omega), fun x hx => ?_⟩
    by_cases hv : x ∈ closedNbhd H v
    · exact mem_closedNbhdSet.mpr ⟨v, mem_insert_self _ _, hv⟩
    · refine nbhd_mono (subset_insert _ _) (hs ?_)
      rcases hXPQ x hx with rfl | h
      · exact (hv (self_mem_closedNbhd H _)).elim
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hv⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h, hv⟩)
  have cdd := cFd.union cEd (Subset.refl _)
  have far : ∀ {R : Finset W}, ∀ x ∈ R \ closedNbhd H v, x ∉ closedNbhd H v :=
    fun x hx => (mem_sdiff.mp hx).2
  by_cases h1 : Fd.card < Fa.card
  · obtain ⟨f, e⟩ := c.join fFa fEd PA PX vP (sdiff_subset.trans QB) (sdiff_subset.trans QX) far
    refine ⟨_, f, ?_⟩
    obtain ⟨D, hD, hc, hs⟩ := cv cdd
    exact ⟨D, hD, by omega, hs⟩
  by_cases h2 : Ed.card < Ea.card
  · obtain ⟨f, e⟩ := c.symm.join fEa fFd QB QX vQ (sdiff_subset.trans PA) (sdiff_subset.trans PX) far
    rw [union_comm B A] at f
    refine ⟨_, f, ?_⟩
    obtain ⟨D, hD, hc, hs⟩ := cv cdd
    exact ⟨D, hD, by omega, hs⟩
  -- from now on the free and the absent root cost the same on both sides
  have small : ∀ {n}, n ≤ Fd.card + Ed.card → Cov H (A ∪ B) n X →
      ∃ F, FairIn H (A ∪ B) X F ∧ Cov H (A ∪ B) F.card X := by
    rintro n hn ⟨D, hD, hc, hs⟩
    obtain ⟨f, e⟩ := c.join fFd fEd (sdiff_subset.trans PA) (sdiff_subset.trans PX)
      (fun h => vP (sdiff_subset h)) (sdiff_subset.trans QB) (sdiff_subset.trans QX) far
    exact ⟨_, f, D, hD, by omega, hs⟩
  by_cases hvX : v ∈ X
  swap
  · refine small (n := Fa.card + Ea.card) (by omega) (cFa.union cEa fun x hx => ?_)
    exact (hXPQ x hx).resolve_left fun e => hvX (e ▸ hx)
  obtain ⟨Fb, fFb, cFb⟩ := hA (insert v P) (insert_subset c.memA PA)
  obtain ⟨Eb, fEb, cEb⟩ := hB (insert v Q) (insert_subset c.memB QB)
  by_cases h3 : Fb.card ≤ Fd.card
  · refine small (n := Fb.card + Ea.card) (by omega) (cFb.union cEa fun x hx => ?_)
    rcases hXPQ x hx with rfl | h
    · simp
    · rcases mem_union.mp h with h | h <;> simp [h]
  by_cases h4 : Eb.card ≤ Ed.card
  · refine small (n := Fa.card + Eb.card) (by omega) (cFa.union cEb fun x hx => ?_)
    rcases hXPQ x hx with rfl | h
    · simp
    · rcases mem_union.mp h with h | h <;> simp [h]
  -- the merged case
  obtain ⟨S, hS, vS, uS⟩ := root_set c.memA fFb cFa (by omega)
  obtain ⟨T, hT, vT, uT⟩ := root_set c.memB fEb cEa (by omega)
  have subP : ∀ R ∈ Fb.erase S, R ⊆ P := fun R hR x hx =>
    (mem_insert.mp ((fFb.1 R (mem_of_mem_erase hR)).2 hx)).resolve_left fun e => uS R hR (e ▸ hx)
  have subQ : ∀ R ∈ Eb.erase T, R ⊆ Q := fun R hR x hx =>
    (mem_insert.mp ((fEb.1 R (mem_of_mem_erase hR)).2 hx)).resolve_left fun e => uT R hR (e ▸ hx)
  have SA : S ⊆ A := (fFb.1 S hS).2.trans (insert_subset c.memA PA)
  have TB : T ⊆ B := (fEb.1 T hT).2.trans (insert_subset c.memB QB)
  have hdis : Disjoint (Fb.erase S) (Eb.erase T) := by
    refine disjoint_left.mpr fun R h1 h2 => ?_
    obtain ⟨x, hx⟩ := (fFb.1 R (mem_of_mem_erase h1)).1
    have a := subP R h1 hx
    exact vP (c.inter x (PA a) (QB (subQ R h2 hx)) ▸ a)
  have hnew : S ∪ T ∉ Fb.erase S ∪ Eb.erase T := by
    intro h
    rcases mem_union.mp h with h | h
    · exact uS _ h (mem_union_left _ vS)
    · exact uT _ h (mem_union_left _ vS)
  refine ⟨insert (S ∪ T) (Fb.erase S ∪ Eb.erase T), ⟨?_, ?_⟩, ?_⟩
  · intro R hR
    have hin : insert v P ⊆ X := insert_subset hvX PX
    have hin' : insert v Q ⊆ X := insert_subset hvX QX
    rcases mem_insert.mp hR with rfl | hR
    · exact ⟨⟨v, mem_union_left _ vS⟩,
        union_subset ((fFb.1 S hS).2.trans hin) ((fEb.1 T hT).2.trans hin')⟩
    · rcases mem_union.mp hR with hR | hR
      · exact ⟨(fFb.1 R (mem_of_mem_erase hR)).1, (subP R hR).trans PX⟩
      · exact ⟨(fEb.1 R (mem_of_mem_erase hR)).1, (subQ R hR).trans QX⟩
  · intro D hD
    have hD' : D ⊆ B ∪ A := by rwa [union_comm]
    have k1 := count_erase fFb (inter_subset_right (s₁ := D) (s₂ := A)) hS
    have k2 := count_erase fEb (inter_subset_right (s₁ := D) (s₂ := B)) hT
    have m1 : ((Fb.erase S).filter (Sat H D)).card ≤
        ((Fb.erase S).filter (Sat H (D ∩ A))).card := card_le_card fun R hR => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hR
      exact mem_filter.mpr ⟨h1, c.localA hD ((subP R h1).trans PA) (uS R h1) h2⟩
    have m2 : ((Eb.erase T).filter (Sat H D)).card ≤
        ((Eb.erase T).filter (Sat H (D ∩ B))).card := card_le_card fun R hR => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hR
      exact mem_filter.mpr ⟨h1, c.symm.localA hD' ((subQ R h1).trans QB) (uT R h1) h2⟩
    have tot : ((insert (S ∪ T) (Fb.erase S ∪ Eb.erase T)).filter (Sat H D)).card ≤
        ((Fb.erase S).filter (Sat H D)).card + ((Eb.erase T).filter (Sat H D)).card +
          (if Sat H D (S ∪ T) then 1 else 0) := by
      rw [filter_insert]
      split
      · refine (card_insert_le _ _).trans ?_
        rw [filter_union]
        have := card_union_le ((Fb.erase S).filter (Sat H D)) ((Eb.erase T).filter (Sat H D))
        omega
      · rw [filter_union]
        exact card_union_le _ _
    by_cases hvD : v ∈ D
    · -- both sides hit their root set, and `v` is counted twice
      have s1 : Sat H (D ∩ A) S := Or.inl ⟨v, by simp [hvD, c.memA, vS]⟩
      have s2 : Sat H (D ∩ B) T := Or.inl ⟨v, by simp [hvD, c.memB, vT]⟩
      rw [ite_eq_left s1] at k1
      rw [ite_eq_left s2] at k2
      have hs := card_split (D := D) c
      have : ((D ∩ B).erase v).card + 1 = (D ∩ B).card :=
        card_erase_add_one (mem_inter.mpr ⟨hvD, c.memB⟩)
      split at tot <;> omega
    · have hs := card_split (D := D) c
      rw [erase_eq_of_notMem (fun h => hvD (mem_inter.mp h).1)] at hs
      by_cases hsat : Sat H D (S ∪ T)
      · have key : Sat H (D ∩ A) S ∨ Sat H (D ∩ B) T := by
          rcases hsat with ⟨x, hx⟩ | hdom
          · obtain ⟨h1, h2⟩ := mem_inter.mp hx
            rcases mem_union.mp h2 with h | h
            · exact Or.inl (Or.inl ⟨x, by simp [h1, h, SA h]⟩)
            · exact Or.inr (Or.inl ⟨x, by simp [h1, h, TB h]⟩)
          · obtain ⟨u, hu, hvu⟩ := mem_closedNbhdSet.mp (hdom (mem_union_left _ vS))
            have loc : ∀ {A' B' : Finset W} {R : Finset W}, Cut H A' B' v → D ⊆ A' ∪ B' →
                R ⊆ A' → R ⊆ closedNbhdSet H D → u ∈ A' → Sat H (D ∩ A') R := by
              intro A' B' R c' hD2 hR hdR huA
              refine Or.inr fun x hx => ?_
              by_cases hxv : x = v
              · exact mem_closedNbhdSet.mpr ⟨u, by simp [hu, huA], hxv ▸ hvu⟩
              · obtain ⟨z, hz, hxz⟩ := mem_closedNbhdSet.mp (hdR hx)
                refine mem_closedNbhdSet.mpr ⟨z, mem_inter.mpr ⟨hz, ?_⟩, hxz⟩
                by_contra hzA
                exact c'.sep x (hR hx) z ((mem_union.mp (hD2 hz)).resolve_left hzA) hxv
                  (fun e => hzA (e ▸ c'.memA)) hxz
            rcases mem_union.mp (hD hu) with h | h
            · exact Or.inl (loc c hD SA (subset_union_left.trans hdom) h)
            · exact Or.inr (loc c.symm hD' TB (subset_union_right.trans hdom) h)
        rw [ite_eq_left hsat] at tot
        rcases key with h | h
        · rw [ite_eq_left h] at k1; omega
        · rw [ite_eq_left h] at k2; omega
      · rw [ite_eq_right hsat] at tot
        omega
  · obtain ⟨D, hD, hc, hs⟩ := cv cdd
    refine ⟨D, hD, ?_, hs⟩
    rw [card_insert_of_notMem hnew, card_union_of_disjoint hdis, card_erase_of_mem hS,
      card_erase_of_mem hT]
    omega

/-- Hereditary certificates survive disjoint unions. -/
theorem Good.disj {A B : Finset W} (hA : Good H A) (hB : Good H B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, x ∉ closedNbhd H y) : Good H (A ∪ B) := by
  have dAB : ∀ x ∈ A, x ∉ B := fun x h k => sep x h x k (self_mem_closedNbhd H x)
  have loc : ∀ {A' B' D S : Finset W}, (∀ x ∈ A', ∀ y ∈ B', x ∉ closedNbhd H y) →
      D ⊆ A' ∪ B' → S ⊆ A' → Sat H D S → Sat H (D ∩ A') S := by
    rintro A' B' D S h' hD hS (⟨x, hx⟩ | h)
    · obtain ⟨h1, h2⟩ := mem_inter.mp hx
      exact Or.inl ⟨x, by simp [h1, h2, hS h2]⟩
    · refine Or.inr fun x hx => ?_
      obtain ⟨u, hu, hxu⟩ := mem_closedNbhdSet.mp (h hx)
      refine mem_closedNbhdSet.mpr ⟨u, mem_inter.mpr ⟨hu, ?_⟩, hxu⟩
      by_contra k
      exact h' x (hS hx) u ((mem_union.mp (hD hu)).resolve_left k) hxu
  intro X hX
  obtain ⟨F, fF, cF⟩ := hA (X ∩ A) inter_subset_right
  obtain ⟨E, fE, cE⟩ := hB (X ∩ B) inter_subset_right
  have dis : Disjoint F E := disjoint_left.mpr fun S h1 h2 => by
    obtain ⟨x, hx⟩ := (fF.1 S h1).1
    exact dAB x (mem_inter.mp ((fF.1 S h1).2 hx)).2 (mem_inter.mp ((fE.1 S h2).2 hx)).2
  refine ⟨F ∪ E, ⟨fun S hS => ?_, fun D hD => ?_⟩, ?_⟩
  · rcases mem_union.mp hS with h | h
    · exact ⟨(fF.1 S h).1, (fF.1 S h).2.trans inter_subset_left⟩
    · exact ⟨(fE.1 S h).1, (fE.1 S h).2.trans inter_subset_left⟩
  · have a : F.filter (Sat H D) ⊆ F.filter (Sat H (D ∩ A)) := fun S hS => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨h1, loc sep hD ((fF.1 S h1).2.trans inter_subset_right) h2⟩
    have b : E.filter (Sat H D) ⊆ E.filter (Sat H (D ∩ B)) := fun S hS => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨h1, loc (fun x hx y hy h => sep y hy x hx (mem_closedNbhd_comm.mp h))
        (by rwa [union_comm]) ((fE.1 S h1).2.trans inter_subset_right) h2⟩
    have hd : Disjoint (D ∩ A) (D ∩ B) := disjoint_left.mpr fun x h1 h2 =>
      dAB x (mem_inter.mp h1).2 (mem_inter.mp h2).2
    rw [filter_union]
    calc _ ≤ _ := card_union_le _ _
      _ ≤ (D ∩ A).card + (D ∩ B).card :=
          Nat.add_le_add ((card_le_card a).trans (fF.2 _ inter_subset_right))
            ((card_le_card b).trans (fE.2 _ inter_subset_right))
      _ = ((D ∩ A) ∪ (D ∩ B)).card := (card_union_of_disjoint hd).symm
      _ ≤ D.card := card_le_card (union_subset inter_subset_left inter_subset_left)
  · rw [card_union_of_disjoint dis]
    refine cF.union cE fun x hx => ?_
    rcases mem_union.mp (hX hx) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, h⟩)

/-- Graphs assembled from pieces of domination number at most two by disjoint unions and by
gluing at cut vertices. Every graph whose blocks have domination number at most two is one. -/
inductive Assembled (H : SimpleGraph W) [DecidableRel H.Adj] : Finset W → Prop
  | piece {A} : Cov H A 2 A → Assembled H A
  | disj {A B} : Assembled H A → Assembled H B →
      (∀ x ∈ A, ∀ y ∈ B, x ∉ closedNbhd H y) → Assembled H (A ∪ B)
  | glue {A B v} : Assembled H A → Assembled H B → Cut H A B v → Assembled H (A ∪ B)

lemma Assembled.good {A : Finset W} (h : Assembled H A) : Good H A := by
  induction h with
  | piece h => exact good_of_two h
  | disj _ _ sep ha hb => exact ha.disj hb sep
  | glue _ _ c ha hb => exact ha.glue hb c

end Glue

/-- A good second factor satisfies Vizing against every graph. -/
theorem vizing_of_good (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj] (h : Good H univ) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := by
  obtain ⟨F, hF, D, -, hc, hs⟩ := h univ (Subset.refl _)
  refine vizing_of_fair G H (k := 1) one_pos (S := fun S : F => S.1) (w := fun _ => 1) ?_ ?_
  · intro E
    have := hF.2 E (subset_univ _)
    rw [card_filter] at this
    rw [one_mul]
    refine le_trans (le_of_eq ?_) this
    exact sum_coe_sort F fun S => if Sat H E S then 1 else 0
  · have : gamma H ≤ D.card := gammaSet_le_card hs
    simp
    omega

/-- **Block theorem.** If `H` is assembled at cut vertices from pieces with domination number at
most two, Vizing's inequality holds for `H` and every finite simple graph `G`. -/
theorem vizing_blocks (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj] (h : Assembled H univ) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := vizing_of_good G H h.good

/-! A concrete instance: three 5-cycles in a chain, sharing the vertices 4 and 8. -/
section Example
def chainAdj (a b : Fin 13) : Bool :=
  let e : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(4,0),(4,5),(5,6),(6,7),(7,8),(8,4),
    (8,9),(9,10),(10,11),(11,12),(12,8)]
  e.contains (a.1, b.1) || e.contains (b.1, a.1)

def chain : SimpleGraph (Fin 13) where
  Adj a b := chainAdj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel chain.Adj := fun a b => by unfold chain; infer_instance

theorem vizing_chain (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (SimpleGraph.boxProd G chain).Adj] :
    gamma G * gamma chain ≤ gamma (SimpleGraph.boxProd G chain) := by
  refine vizing_blocks G chain ?_
  have h : Assembled chain ((({0,1,2,3,4} : Finset (Fin 13)) ∪ {4,5,6,7,8}) ∪ {8,9,10,11,12}) := by
    refine .glue (v := 8) (.glue (v := 4) (.piece ⟨{0,2}, ?_, ?_, ?_⟩) (.piece ⟨{4,6}, ?_, ?_, ?_⟩) ?_)
      (.piece ⟨{8,10}, ?_, ?_, ?_⟩) ?_
    all_goals first | decide | exact ⟨by decide, by decide, by decide, by decide⟩
  have e : (univ : Finset (Fin 13)) =
      (({0,1,2,3,4} : Finset (Fin 13)) ∪ {4,5,6,7,8}) ∪ {8,9,10,11,12} := by decide
  rw [e]; exact h
end Example
end Vizing.FairCert
#print axioms Vizing.FairCert.vizing_chain
#print axioms Vizing.FairCert.vizing_blocks
#print axioms Vizing.FairCert.vizing_of_fair
