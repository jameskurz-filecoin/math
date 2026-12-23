module

public import Vizing.BlockCertificates
public import Vizing.NamedClasses
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.Colex

@[expose] public section

/-!
# Cactus graphs, triple subdivisions and Kneser graphs on triples

The thread argument works for arbitrary integer weights with a common denominator.
Its integral version for restricted targets also gives the induction step on cycles.
The Kneser proof uses a separate uncovered-vertex bound, checked up to relabeling on
at most twelve points and then lifted to all larger ground sets.
-/

/-! ## Replacing or augmenting an edge by a path of length four -/

open Finset
namespace Vizing.FairCert
universe u
variable {V : Type*} {W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- On the active vertex sets, replace the edge d–a by d–e–f–g–a,
optionally keeping d–a. Vertices outside these sets are immaterial. -/
structure Thread (K H : SimpleGraph W) [DecidableRel K.Adj] [DecidableRel H.Adj]
    (A B : Finset W) (d e f g a : W) : Prop where
  left : d ∈ A
  right : a ∈ A
  edge : K.Adj d a
  extra : B = A ∪ {e, f, g}
  fresh : e ∉ A ∧ f ∉ A ∧ g ∉ A
  distinct : e ≠ f ∧ e ≠ g ∧ f ≠ g
  old : ∀ x ∈ A, ∀ y ∈ A, K.Adj x y ↔ H.Adj x y ∨ x = d ∧ y = a ∨ x = a ∧ y = d
  atE : ∀ x ∈ B, H.Adj e x ↔ x = d ∨ x = f
  atF : ∀ x ∈ B, H.Adj f x ↔ x = e ∨ x = g
  atG : ∀ x ∈ B, H.Adj g x ↔ x = f ∨ x = a

variable {K H : SimpleGraph W} [DecidableRel K.Adj] [DecidableRel H.Adj]
  {A B X : Finset W} {d e f g a : W}

namespace Thread

/-- Enlarge each old set containing the left endpoint by the last new vertex. -/
def extend (d g : W) (S : Finset W) := if d ∈ S then insert g S else S

variable (t : Thread K H A B d e f g a)

include t

omit [Fintype W] in
lemma sub : A ⊆ B := by rw [t.extra]; exact subset_union_left
omit [Fintype W] in
lemma new_mem : e ∈ B ∧ f ∈ B ∧ g ∈ B := by simp [t.extra]

lemma path :
    d ∈ closedNbhd H e ∧ f ∈ closedNbhd H e ∧
    f ∈ closedNbhd H g ∧ a ∈ closedNbhd H g := by
  simp only [mem_closedNbhd]
  exact ⟨Or.inr ((t.atE d (t.sub t.left)).mpr (.inl rfl)),
    Or.inr ((t.atE f t.new_mem.2.1).mpr (.inr rfl)),
    Or.inr ((t.atG f t.new_mem.2.1).mpr (.inl rfl)),
    Or.inr ((t.atG a (t.sub t.right)).mpr (.inr rfl))⟩

/-- One new center repairs any lost coverage of an endpoint and covers the thread. -/
lemma cover {n : ℕ} (hX : X ⊆ B) (h : Cov K A n (X ∩ A)) : Cov H B (n+1) X := by
  obtain ⟨D, hD, hc, hdom⟩ := h
  obtain ⟨de, fe, fg, ag⟩ := t.path
  obtain ⟨eb, fb, gb⟩ := t.new_mem
  have choose : ∃ z ∈ B, let E := closedNbhdSet H (insert z D);
                          e ∈ E ∧ f ∈ E ∧ g ∈ E ∧ (d ∈ D → a ∈ E) ∧ (a ∈ D → d ∈ E) := by
    have here (z x : W) (h : x ∈ closedNbhd H z) : x ∈ closedNbhdSet H (insert z D) :=
      mem_closedNbhdSet.mpr ⟨z, mem_insert_self _ _, h⟩
    have self (z : W) := here z z (self_mem_closedNbhd H z)
    have there (z x y : W) (hy : y ∈ D) (h : x ∈ closedNbhd H y) :
        x ∈ closedNbhdSet H (insert z D) :=
      mem_closedNbhdSet.mpr ⟨y, mem_insert_of_mem hy, h⟩
    by_cases hd : d ∈ D
    · exact ⟨g, gb, there g e d hd (mem_closedNbhd_comm.mp de), here g f fg, self g,
        fun _ => here g a ag, fun _ => there g d d hd (self_mem_closedNbhd _ _)⟩
    by_cases ha : a ∈ D
    · exact ⟨e, eb, self e, here e f fe, there e g a ha (mem_closedNbhd_comm.mp ag),
        fun h => (hd h).elim, fun _ => here e d de⟩
    exact ⟨f, fb, here f e (mem_closedNbhd_comm.mp fe), self f,
      here f g (mem_closedNbhd_comm.mp fg), fun h => (hd h).elim, fun h => (ha h).elim⟩
  obtain ⟨z, hz, he, hf, hg, ha, hd⟩ := choose
  refine ⟨insert z D, insert_subset hz (hD.trans t.sub),
    (card_insert_le _ _).trans (by omega), fun x hx => ?_⟩
  have hxB := hX hx
  rw [t.extra, mem_union, mem_insert, mem_insert, mem_singleton] at hxB
  rcases hxB with hxA | rfl | rfl | rfl
  · obtain ⟨y, hy, hxy⟩ := mem_closedNbhdSet.mp (hdom (mem_inter.mpr ⟨hx, hxA⟩))
    rw [mem_closedNbhd, t.old y (hD hy) x hxA] at hxy
    rcases hxy with rfl | hyx | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact subset_closedNbhdSet H _ (mem_insert_of_mem hy)
    · exact mem_closedNbhdSet.mpr ⟨y, mem_insert_of_mem hy, mem_closedNbhd.mpr (.inr hyx)⟩
    · exact ha hy
    · exact hd hy
  · exact he
  · exact hf
  · exact hg

private lemma simulate {D E : Finset W} (hD : D ⊆ B) (hE : D ∩ A ⊆ E)
    (hG : g ∈ D → d ∈ E) (hEF : e ∈ D → f ∈ D → d ∈ E)
    (S : Finset W) (hS : S ⊆ A) (hs : Sat H D (extend d g S)) : Sat K E S := by
  have old (x : W) (hx : x ∈ S) : x ∈ extend d g S := by
    unfold extend
    split
    · exact mem_insert_of_mem hx
    · exact hx
  rcases hs with ⟨x, hx⟩ | h
  · obtain ⟨hxD, hxS⟩ := mem_inter.mp hx
    have hit (hx : x ∈ S) := Or.inl (b := S ⊆ closedNbhdSet K E)
      (show (E ∩ S).Nonempty from ⟨x, mem_inter.mpr ⟨hE (mem_inter.mpr ⟨hxD, hS hx⟩), hx⟩⟩)
    unfold extend at hxS
    split at hxS
    · rename_i hd
      rcases mem_insert.mp hxS with rfl | hx
      · exact Or.inl ⟨d, mem_inter.mpr ⟨hG hxD, hd⟩⟩
      · exact hit hx
    · exact hit hxS
  refine Or.inr fun x hx => ?_
  have hxA := hS hx
  obtain ⟨y, hy, hxy⟩ := mem_closedNbhdSet.mp (h (old x hx))
  rw [mem_closedNbhd] at hxy
  have hyB := hD hy
  rw [t.extra, mem_union, mem_insert, mem_insert, mem_singleton] at hyB
  rcases hyB with hyA | rfl | rfl | rfl
  · refine mem_closedNbhdSet.mpr ⟨y, hE (mem_inter.mpr ⟨hy, hyA⟩), ?_⟩
    rw [mem_closedNbhd, t.old y hyA x hxA]
    exact hxy.imp_right Or.inl
  · rw [t.atE x (t.sub hxA)] at hxy
    rcases hxy with rfl | rfl | rfl
    · exact (t.fresh.1 hxA).elim
    · have hg : g ∈ extend x g S := by simp [extend, hx]
      obtain ⟨z, hz, hgz⟩ := mem_closedNbhdSet.mp (h hg)
      rw [mem_closedNbhd_comm, mem_closedNbhd, t.atG z (hD hz)] at hgz
      rcases hgz with rfl | rfl | rfl
      · exact subset_closedNbhdSet K _ (hG hz)
      · exact subset_closedNbhdSet K _ (hEF hy hz)
      · exact mem_closedNbhdSet.mpr ⟨z, hE (mem_inter.mpr ⟨hz, t.right⟩),
          mem_closedNbhd.mpr (.inr t.edge.symm)⟩
    · exact (t.fresh.2.1 hxA).elim
  · rw [t.atF x (t.sub hxA)] at hxy
    rcases hxy with rfl | rfl | rfl
    · exact (t.fresh.2.1 hxA).elim
    · exact (t.fresh.1 hxA).elim
    · exact (t.fresh.2.2 hxA).elim
  · rw [t.atG x (t.sub hxA)] at hxy
    rcases hxy with rfl | rfl | rfl
    · exact (t.fresh.2.2 hxA).elim
    · exact (t.fresh.2.1 hxA).elim
    · exact mem_closedNbhdSet.mpr ⟨d, hG hy, mem_closedNbhd.mpr (.inr t.edge)⟩

/-- Simulate satisfaction of all lifted sets at once, reserving a center
whenever the extra set is satisfied. -/
lemma project {D : Finset W} (hD : D ⊆ B) :
    ∃ E ⊆ A, E.card + (if Sat H D {e,f} then 1 else 0) ≤ D.card ∧
      ∀ S ⊆ A, Sat H D (extend d g S) → Sat K E S := by
  have pay : Sat H D {e,f} → e ∈ D ∨ f ∈ D ∨ g ∈ D ∧ d ∈ D := by
    rintro (⟨x,hx⟩ | hs)
    · simp only [mem_inter, mem_insert, mem_singleton] at hx
      rcases hx with ⟨h, rfl | rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
    obtain ⟨x, hx, hex⟩ := mem_closedNbhdSet.mp (hs (mem_insert_self e _))
    obtain ⟨y, hy, hfy⟩ := mem_closedNbhdSet.mp (hs (mem_insert_of_mem (mem_singleton_self f)))
    rw [mem_closedNbhd_comm, mem_closedNbhd, t.atE x (hD hx)] at hex
    rw [mem_closedNbhd_comm, mem_closedNbhd, t.atF y (hD hy)] at hfy
    grind
  have sum := card_sdiff_add_card_inter D A
  have one : Sat H D {e,f} → 1 ≤ (D \ A).card := by
    intro h
    apply card_pos.mpr
    rcases pay h with he | hf | ⟨hg, -⟩
    · exact ⟨e, mem_sdiff.mpr ⟨he, t.fresh.1⟩⟩
    · exact ⟨f, mem_sdiff.mpr ⟨hf, t.fresh.2.1⟩⟩
    · exact ⟨g, mem_sdiff.mpr ⟨hg, t.fresh.2.2⟩⟩
  by_cases cheap : d ∈ D ∨ (g ∉ D ∧ ¬(e ∈ D ∧ f ∈ D))
  · have hd : g ∈ D ∨ e ∈ D ∧ f ∈ D → d ∈ D ∩ A :=
      fun h => mem_inter.mpr ⟨by tauto, t.left⟩
    refine ⟨D ∩ A, inter_subset_right, ?_, t.simulate hD (Subset.refl _)
      (fun h => hd (.inl h)) (fun h k => hd (.inr ⟨h,k⟩))⟩
    split
    · rename_i h
      have := one h
      omega
    · omega
  refine ⟨insert d (D ∩ A), insert_subset t.left inter_subset_right, ?_,
    t.simulate hD (subset_insert _ _) (fun _ => mem_insert_self _ _) (fun _ _ => mem_insert_self _ _)⟩
  have := card_insert_le d (D ∩ A)
  have two (x y : W) (hne : x ≠ y) (hx : x ∈ D) (hy : y ∈ D) (hxA : x ∉ A) (hyA : y ∉ A) :
      2 ≤ (D \ A).card := by
    rw [← card_pair hne]
    exact card_le_card (insert_subset (mem_sdiff.mpr ⟨hx,hxA⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,hyA⟩)))
  have h2 : 2 ≤ (D \ A).card ∨ (1 ≤ (D \ A).card ∧ ¬ Sat H D {e,f}) := by
    have hd : d ∉ D := fun h => cheap (.inl h)
    have hg : g ∈ D ∨ e ∈ D ∧ f ∈ D := by tauto
    rcases hg with hg | ⟨he,hf⟩
    · by_cases h : Sat H D {e,f}
      · rcases pay h with he | hf | ⟨-,hd'⟩
        · exact .inl (two e g t.distinct.2.1 he hg t.fresh.1 t.fresh.2.2)
        · exact .inl (two f g t.distinct.2.2 hf hg t.fresh.2.1 t.fresh.2.2)
        · exact (hd hd').elim
      exact .inr ⟨card_pos.mpr ⟨g, mem_sdiff.mpr ⟨hg,t.fresh.2.2⟩⟩, h⟩
    · exact .inl (two e f t.distinct.1 he hf t.fresh.1 t.fresh.2.1)
  rcases h2 with h2 | ⟨h1,hn⟩
  · split <;> omega
  · rw [ite_eq_right hn]
    omega

/-- Hereditary version for a target set containing the two middle targets e and f. -/
theorem step (h : Good K A) (hX : X ⊆ B) (he : e ∈ X) (hf : f ∈ X)
    (hd : d ∈ X → g ∈ X) : ∃ F, FairIn H B X F ∧ Cov H B F.card X := by
  obtain ⟨F, hF, hc⟩ := h (X ∩ A) inter_subset_right
  have inA (S) (hS : S ∈ F) : S ⊆ A := (hF.1 S hS).2.trans inter_subset_right
  have back (S) (hS : S ∈ F) : (extend d g S).erase g = S := by
    have ng : g ∉ S := fun h => t.fresh.2.2 (inA S hS h)
    unfold extend
    split <;> simp [ng]
  have inj : Set.InjOn (extend d g) F := by
    intro S hS T hT heq
    rw [← back S hS, heq, back T hT]
  have fresh : ({e,f} : Finset W) ∉ F.image (extend d g) := by
    intro h
    obtain ⟨S,hS,eq⟩ := mem_image.mp h
    have em : e ∈ extend d g S := eq.symm ▸ mem_insert_self _ _
    have en : e ∉ S := fun h => t.fresh.1 (inA S hS h)
    unfold extend at em
    split at em <;> simp [en,t.distinct.2.1] at em
  refine ⟨insert {e,f} (F.image (extend d g)), ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    rcases mem_insert.mp hS with rfl | hs
    · exact ⟨⟨e, mem_insert_self _ _⟩, insert_subset he (singleton_subset_iff.mpr hf)⟩
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
    have hx := (hF.1 T hT).2.trans inter_subset_left
    unfold extend
    split
    · rename_i h
      exact ⟨⟨g, mem_insert_self _ _⟩, insert_subset (hd (hx h)) hx⟩
    · exact ⟨(hF.1 T hT).1, hx⟩
  · intro D hD
    obtain ⟨E,hE,hpay,hs⟩ := t.project hD
    have hcard : ((F.image (extend d g)).filter (Sat H D)).card ≤ E.card := by
      rw [filter_image]
      refine card_image_le.trans ((card_le_card ?_).trans (hF.2 E hE))
      intro S hS
      obtain ⟨hS,hs'⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨hS, hs S (inA S hS) hs'⟩
    rw [filter_insert]
    split
    · rename_i h
      rw [ite_eq_left h] at hpay
      exact (card_insert_le _ _).trans (by omega)
    · omega
  · rw [card_insert_of_notMem fresh, card_image_of_injOn inj]
    exact t.cover hX hc
end Thread

/-- A fair family on an active set, with integer weights and denominator k. -/
def Weighted {ι : Type*} [Fintype ι] (H : SimpleGraph W) [DecidableRel H.Adj]
    (A : Finset W) (k : ℕ) (S : ι → Finset W) (w : ι → ℕ) : Prop :=
  (∀ i, S i ⊆ A) ∧ ∀ D ⊆ A, ∑ i, (if Sat H D (S i) then w i else 0) ≤ k * D.card

/-- A matching cover and weighted lower bound on the induced graph on A. -/
def Tight (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) (n : ℕ) : Prop :=
  Cov H A n A ∧ ∃ (ι : Type u) (_ : Fintype ι) (k : ℕ) (S : ι → Finset W) (w : ι → ℕ),
    0 < k ∧ Weighted H A k S w ∧ ∑ i, w i = k * n

variable {n k : ℕ} {ι : Type*} [Fintype ι] {S : ι → Finset W} {w : ι → ℕ}

/-- Every cover bounds every weighted certificate on the active set. -/
lemma Weighted.le_cover (hw : Weighted H A k S w) (hc : Cov H A n A) :
    ∑ i, w i ≤ k * n := by
  obtain ⟨D, hD, hn, hd⟩ := hc
  have hall (i) : Sat H D (S i) := .inr ((hw.1 i).trans hd)
  have h := hw.2 D hD
  simp only [hall, ↓reduceIte] at h
  exact h.trans (Nat.mul_le_mul_left k hn)

/-- The common value in a tight certificate is the minimum cover size. -/
lemma Tight.minimal {m : ℕ} (h : Tight H A n) (hc : Cov H A m A) : n ≤ m := by
  obtain ⟨-, ι, hi, k, S, w, hk, hw, hs⟩ := h
  exact Nat.le_of_mul_le_mul_left (hs ▸ hw.le_cover hc) hk

/-- The new family has the same denominator and gains one unit of total weight. -/
lemma Thread.weighted (t : Thread K H A B d e f g a) (hw : Weighted K A k S w) :
    ∃ (T : Option ι → Finset W) (v : Option ι → ℕ),
      Weighted H B k T v ∧ ∑ i, v i = (∑ i, w i) + k := by
  let T : Option ι → Finset W := fun i => Option.elim i {e,f} (fun j => Thread.extend d g (S j))
  let v : Option ι → ℕ := fun i => Option.elim i k w
  refine ⟨T, v, ⟨?_, ?_⟩, ?_⟩
  · rintro (_|i)
    · exact insert_subset t.new_mem.1 (singleton_subset_iff.mpr t.new_mem.2.1)
    · change Thread.extend d g (S i) ⊆ B
      unfold Thread.extend
      split
      · exact insert_subset t.new_mem.2.2 ((hw.1 i).trans t.sub)
      · exact (hw.1 i).trans t.sub
  · intro D hD
    obtain ⟨E,hE,hpay,hs⟩ := t.project hD
    have bound : ∑ i, (if Sat H D (Thread.extend d g (S i)) then w i else 0) ≤ k * E.card := by
      refine le_trans (sum_le_sum ?_) (hw.2 E hE)
      intro i _
      split
      · rename_i h
        rw [ite_eq_left (hs _ (hw.1 i) h)]
      · exact Nat.zero_le _
    have h := Nat.mul_le_mul_left k hpay
    rw [Nat.mul_add] at h
    rw [Fintype.sum_option]
    change (if Sat H D {e,f} then k else 0) +
      (∑ i, if Sat H D (Thread.extend d g (S i)) then w i else 0) ≤ k * D.card
    split <;> simp_all only [↓reduceIte, Nat.mul_zero, Nat.mul_one] <;> omega
  · rw [Fintype.sum_option]
    exact Nat.add_comm k _

lemma Thread.tight (t : Thread K H A B d e f g a) (h : Tight K A n) : Tight H B (n+1) := by
  obtain ⟨hc, ι, hi, k, S, w, hk, hw, hs⟩ := h
  obtain ⟨T,v,hv,he⟩ := t.weighted hw
  refine ⟨t.cover (Subset.refl _) ?_, Option ι, inferInstance, k, T, v, hk, hv, ?_⟩
  · rwa [inter_eq_right.mpr t.sub]
  · rw [he, hs, Nat.mul_succ]

/-- The upper and lower bounds force the cover size on the full graph. -/
lemma Tight.gamma_eq (h : Tight H univ n) : gamma H = n := by
  obtain ⟨D, -, hc, hD⟩ := h.1
  obtain ⟨E, hE, he⟩ := exists_min_cover H univ
  exact le_antisymm ((gammaSet_le_card hD).trans hc)
    (h.minimal ⟨E, subset_univ _, he.le, hE⟩)

lemma Good.tight (h : Good H A) : ∃ n, Tight H A n := by
  obtain ⟨F,hF,hc⟩ := h A (Subset.refl _)
  refine ⟨F.card, hc, F, inferInstance, 1, fun s => s.val, fun _ => 1,
    one_pos, ⟨fun s => (hF.1 s.val s.property).2, ?_⟩, by simp⟩
  intro D hD
  have := hF.2 D hD
  rw [card_filter] at this
  rw [one_mul]
  exact le_trans (le_of_eq (sum_coe_sort F fun S => if Sat H D S then 1 else 0)) this

lemma tight_of_two (h : gamma H ≤ 2) : Tight H univ (gamma H) := by
  obtain ⟨D, hd, he⟩ := exists_min_cover H univ
  have hg : Good H univ := good_of_two ⟨D, subset_univ _, he.le.trans h, hd⟩
  obtain ⟨m, hm⟩ := hg.tight
  rw [hm.gamma_eq]
  exact hm

/-- Any exact weighted certificate can be used as a base. -/
lemma tight_of_weighted (hc : Cov H A n A) (hk : 0 < k) (hw : Weighted H A k S w)
    (hs : ∑ i, w i = k * n) : Tight H A n := by
  let e : ULift.{u} (Fin (Fintype.card ι)) ≃ ι :=
    Equiv.ulift.trans (Fintype.equivFin ι).symm
  refine ⟨hc, _, inferInstance, k, fun i => S (e i), fun i => w (e i), hk,
    ⟨fun i => hw.1 (e i), fun D hD => ?_⟩, (e.sum_comp w).trans hs⟩
  exact le_trans (le_of_eq (e.sum_comp (fun i => if Sat H D (S i) then w i else 0))) (hw.2 D hD)

lemma tight_of_fair (hk : 0 < k) (hf : Fair H k S w)
    (hs : ∑ i, w i = k * gamma H) : Tight H univ (gamma H) := by
  obtain ⟨D,hD,he⟩ := exists_min_cover H univ
  exact tight_of_weighted ⟨D, subset_univ _, he.le, hD⟩ hk
    (S := S) ⟨fun _ => subset_univ _, fun D _ => hf D⟩ hs

/-- Move a base certificate to its induced copy in the final vertex type.
This lets the starting graph use its own vertex type and index universe. -/
lemma Tight.map {J : SimpleGraph V} [DecidableRel J.Adj] {P : Finset V}
    (h : Tight J P n) (φ : J ↪g H) : Tight H (P.map φ.toEmbedding) n := by
  let i := φ.toEmbedding
  have near (x y : V) : i x ∈ closedNbhd H (i y) ↔ x ∈ closedNbhd J y := by
    rw [mem_closedNbhd, mem_closedNbhd, i.injective.eq_iff]
    exact or_congr Iff.rfl φ.map_rel_iff
  have dom (x : V) (D : Finset V) :
      i x ∈ closedNbhdSet H (D.map i) ↔ x ∈ closedNbhdSet J D := by
    rw [mem_closedNbhdSet, mem_closedNbhdSet]
    constructor
    · rintro ⟨v,hv,hx⟩
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
      exact ⟨y,hy,(near x y).mp hx⟩
    · rintro ⟨y,hy,hx⟩
      exact ⟨i y,(mem_map' i).mpr hy,(near x y).mpr hx⟩
  obtain ⟨⟨D,hD,hc,hdom⟩, ι, hi, k, S, w, hk, hw, hs⟩ := h
  refine tight_of_weighted (S := fun j => (S j).map i) ?_ hk
    ⟨fun j => map_subset_map.mpr (hw.1 j), ?_⟩ hs
  · refine ⟨D.map i, map_subset_map.mpr hD, by rwa [card_map], fun x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (dom y D).mpr (hdom hy)
  · intro C hC
    let E := P.filter (fun x => i x ∈ C)
    have ce : E.map i = C := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hy).2
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp (hC hx)
        exact (mem_map' i).mpr (mem_filter.mpr ⟨hy,hx⟩)
    rw [← ce, card_map]
    refine le_trans (sum_le_sum ?_) (hw.2 E (filter_subset _ _))
    intro j _
    have sat : Sat H (E.map i) ((S j).map i) → Sat J E (S j) := by
      rintro (⟨x,hx⟩ | hd)
      · obtain ⟨h1,h2⟩ := mem_inter.mp hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp h1
        exact Or.inl ⟨y,mem_inter.mpr ⟨hy,(mem_map' i).mp h2⟩⟩
      · exact Or.inr fun x hx => (dom x E).mp (hd ((mem_map' i).mpr hx))
    split
    · rename_i h
      rw [ite_eq_left (sat h)]
    · exact Nat.zero_le _

/-- Starting with a tight graph of domination number n, perform r successive
triple subdivisions. Each step can independently keep or delete the old edge.
The ambient type reserves all future vertices from the start. -/
inductive TripleBuilt (n : ℕ) : ℕ → (H : SimpleGraph W) → [DecidableRel H.Adj] → Finset W → Prop
  | base {K : SimpleGraph W} [DecidableRel K.Adj] {A} :
      Tight K A n → TripleBuilt n 0 K A
  | step {K H : SimpleGraph W} [DecidableRel K.Adj] [DecidableRel H.Adj] {A B d e f g a r} :
      TripleBuilt n r K A → Thread K H A B d e f g a → TripleBuilt n (r+1) H B

variable {r : ℕ}

lemma TripleBuilt.tight (h : TripleBuilt n r H B) : Tight H B (n+r) := by
  induction h with
  | base h => exact h
  | step _ t ih => exact t.tight ih

theorem TripleBuilt.gamma_eq (h : TripleBuilt n r H univ) : gamma H = n+r :=
  h.tight.gamma_eq

/-- Exact Vizing after arbitrarily many triple edge subdivisions. -/
theorem vizing_triple_subdivisions (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj]
    (h : TripleBuilt n r H univ) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := by
  obtain ⟨-, ι, hi, k, S, w, hk, hw, hs⟩ := h.tight
  exact vizing_of_fair G H hk (S := S) (w := w) (fun D => hw.2 D (subset_univ _))
    (by rw [hs,h.gamma_eq])

end Vizing.FairCert

open Finset
namespace Vizing.FairCert

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {H : SimpleGraph W} [DecidableRel H.Adj] {A B X : Finset W}

/-! ### Hereditary certificates for cycles and mixed block trees -/

/-- For independent targets, assign each target to one center of a minimum cover.
The fibers form a fair family, in any graph. -/
lemma fair_independent (hX : X ⊆ A) (hi : ∀ x ∈ X, ∀ y ∈ X, ¬H.Adj x y) :
    ∃ F, FairIn H A X F ∧ Cov H A F.card X := by
  let L := A.powerset.filter fun C => X ⊆ closedNbhdSet H C
  obtain ⟨C, hC, hm⟩ := L.exists_min_image card
    ⟨X, mem_filter.mpr ⟨mem_powerset.mpr hX, subset_closedNbhdSet H _⟩⟩
  have hA := mem_powerset.mp (mem_filter.mp hC).1
  have hc := (mem_filter.mp hC).2
  have hp : ∀ x, ∃ c, x ∈ X → c ∈ C ∧ x ∈ closedNbhd H c := by
    intro x
    by_cases h : x ∈ X
    · obtain ⟨c, h1, h2⟩ := mem_closedNbhdSet.mp (hc h)
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨x, fun hx => (h hx).elim⟩
  choose p hp using hp
  let S := fun c => X.filter fun x => p x = c
  have hpC : X.image p ⊆ C := image_subset_iff.mpr fun x hx => (hp x hx).1
  have hsur : X.image p = C := by
    apply eq_of_subset_of_card_le hpC
    exact hm _ (mem_filter.mpr ⟨mem_powerset.mpr (hpC.trans hA), fun x hx =>
      mem_closedNbhdSet.mpr ⟨p x, mem_image_of_mem p hx, (hp x hx).2⟩⟩)
  have ne : ∀ c ∈ C, (S c).Nonempty := by
    intro c h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hsur.ge h)
    exact ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have count : (C.image S).card = C.card := by
    refine card_image_iff.mpr fun c hc d _ e => ?_
    obtain ⟨x, hx⟩ := ne c hc
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp (e ▸ hx : x ∈ S d)).2
  refine ⟨C.image S, ⟨?_, ?_⟩, C, hA, count.ge, hc⟩
  · intro R h
    obtain ⟨c, hmem, rfl⟩ := mem_image.mp h
    exact ⟨ne c hmem, filter_subset _ _⟩
  intro D hD
  rw [filter_image]
  apply card_image_le.trans
  let T := C.filter fun c => Sat H D (S c)
  let R := (D \ X) ∪ (D ∩ X).image p
  have rA : R ⊆ A := union_subset (sdiff_subset.trans hD)
    ((image_mono p inter_subset_right).trans (hpC.trans hA))
  have rD : R.card ≤ D.card :=
    (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans
      (card_sdiff_add_card_inter D X).le)
  -- Replace the centers of all satisfied fibers by non-target centers of D
  -- and the assigned centers of targets in D.
  have hr : X ⊆ closedNbhdSet H ((C \ T) ∪ R) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hp x hx
    by_cases ht : p x ∈ T
    swap
    · exact mem_closedNbhdSet.mpr ⟨p x, mem_union_left _ (mem_sdiff.mpr ⟨h1, ht⟩), h2⟩
    have hit : ∀ y ∈ D, y ∈ S (p x) → x ∈ closedNbhdSet H ((C \ T) ∪ R) := by
      intro y hy h
      obtain ⟨hyX, e⟩ := mem_filter.mp h
      exact mem_closedNbhdSet.mpr ⟨p x, mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨y, mem_inter.mpr ⟨hy, hyX⟩, e⟩)), h2⟩
    rcases (mem_filter.mp ht).2 with ⟨y, hy⟩ | hd
    · exact hit y (mem_inter.mp hy).1 (mem_inter.mp hy).2
    have hxS : x ∈ S (p x) := mem_filter.mpr ⟨hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_closedNbhdSet.mp (hd hxS)
    rcases mem_closedNbhd.mp hxy with rfl | ha
    · exact hit _ hy hxS
    exact mem_closedNbhdSet.mpr ⟨y, mem_union_right _ (mem_union_left _
      (mem_sdiff.mpr ⟨hy, fun hyX => hi y hyX x hx ha⟩)), hxy⟩
  have h := (hm _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (sdiff_subset.trans hA) rA), hr⟩)).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card (show T ⊆ C from filter_subset _ _)
  change T.card ≤ D.card
  omega

/-- A cyclic ordering of an induced subgraph, allowing arbitrary edges to the outside. -/
structure CycleOrder (H : SimpleGraph W) (B : Finset W) (n : ℕ) where
  v : Fin n → W
  inj : Function.Injective v
  onto : ∀ x, x ∈ B ↔ ∃ i, v i = x
  adj : ∀ i j, H.Adj (v i) (v j) ↔ (SimpleGraph.cycleGraph n).Adj i j

namespace CycleOrder
variable {n : ℕ}

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
lemma mem (c : CycleOrder H B n) (i : Fin n) : c.v i ∈ B := (c.onto _).mpr ⟨i, rfl⟩

def turn (c : CycleOrder H B (n + 2)) (t : Fin (n + 2)) (rev : Bool) :
    CycleOrder H B (n + 2) where
  v i := c.v (if rev then t - i else t + i)
  inj := by
    cases rev
    · exact c.inj.comp (Equiv.addLeft t).injective
    · exact c.inj.comp (Equiv.subLeft t).injective
  onto x := by
    rw [c.onto]
    constructor
    · rintro ⟨i, rfl⟩
      cases rev
      · exact ⟨i - t, by simp⟩
      · exact ⟨t - i, by simp⟩
    · exact fun ⟨i, h⟩ => ⟨_, h⟩
  adj i j := by
    rw [c.adj, SimpleGraph.cycleGraph_adj, SimpleGraph.cycleGraph_adj]
    cases rev <;> simp [or_comm]

lemma linear_adj (hn : 2 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  rw [SimpleGraph.cycleGraph_adj']
  have h := Fin.coe_int_sub_eq_ite i j
  have h' := Fin.coe_int_sub_eq_ite j i
  split at h <;> split at h' <;> constructor <;> intro h₁ <;> omega

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
lemma orient (c : CycleOrder H B (n + 6)) (hX : X ⊆ B)
    (h : ∃ x ∈ X, ∃ y ∈ X, H.Adj x y) :
    ∃ b : CycleOrder H B (n + 6), b.v 0 ∈ X ∧ b.v 1 ∈ X ∧
      (b.v (Fin.last (n + 5)) ∈ X → b.v ⟨2, by omega⟩ ∈ X) := by
  obtain ⟨x, hx, y, hy, ha⟩ := h
  obtain ⟨i, rfl⟩ := (c.onto x).mp (hX hx)
  obtain ⟨j, rfl⟩ := (c.onto y).mp (hX hy)
  have start : ∃ t, c.v t ∈ X ∧ c.v (t + 1) ∈ X := by
    rcases SimpleGraph.cycleGraph_adj.mp ((c.adj _ _).mp ha) with h | h
    · exact ⟨j, hy, (sub_eq_iff_eq_add'.mp h) ▸ hx⟩
    · exact ⟨i, hx, (sub_eq_iff_eq_add'.mp h) ▸ hy⟩
  obtain ⟨t, ht, ht'⟩ := start
  by_cases hg : c.v (t + ⟨2, by omega⟩) ∈ X
  · exact ⟨c.turn t false, by simpa [turn] using ht, ht', fun _ => hg⟩
  refine ⟨c.turn (t + 1) true, by simpa [turn] using ht', by simpa [turn] using ht, ?_⟩
  have e : (1 : Fin (n + 6)) - Fin.last (n + 5) = ⟨2, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_sub]
  simp only [turn, ↓reduceIte, add_sub_assoc, e, hg, false_implies]

lemma small (c : CycleOrder H B n) (hl : 3 ≤ n) (hu : n ≤ 5) : Good H B := by
  let i : Fin n := ⟨1, by omega⟩
  let j := Fin.mk (n - 1) (by omega : n - 1 < n)
  refine good_of_two ⟨{c.v i, c.v j}, insert_subset (c.mem _) (singleton_subset_iff.mpr (c.mem _)),
    (card_insert_le _ _).trans (by simp), ?_⟩
  intro x hx
  obtain ⟨k, rfl⟩ := (c.onto _).mp hx
  by_cases h : k.val ≤ 2
  · refine mem_closedNbhdSet.mpr ⟨c.v i, by simp, ?_⟩
    rw [mem_closedNbhd, c.inj.eq_iff, c.adj, linear_adj (by omega), Fin.ext_iff]
    dsimp [i]
    omega
  · refine mem_closedNbhdSet.mpr ⟨c.v j, by simp, ?_⟩
    rw [mem_closedNbhd, c.inj.eq_iff, c.adj, linear_adj (by omega), Fin.ext_iff]
    dsimp [j]
    omega

omit [Fintype W] in
/-- Delete the first three vertices and close up the remaining path. -/
lemma shorten (c : CycleOrder H B (n + 6)) :
    ∃ (K : SimpleGraph W) (_inst : DecidableRel K.Adj) (A : Finset W),
      Nonempty (CycleOrder K A (n + 3)) ∧
      Thread K H A B (c.v (Fin.last (n + 5))) (c.v 0) (c.v 1) (c.v ⟨2, by omega⟩)
        (c.v ⟨3, by omega⟩) := by
  let d := c.v (Fin.last (n + 5))
  let a := c.v ⟨3, by omega⟩
  let g := c.v ⟨2, by omega⟩
  let A := B \ {c.v 0, c.v 1, g}
  let K := H ⊔ SimpleGraph.edge d a
  let _ : DecidableRel K.Adj := by unfold K; infer_instance
  have da : d ≠ a := by
    simp only [d, a, ne_eq, c.inj.eq_iff, Fin.ext_iff, Fin.val_last]
    omega
  have old : ∀ x y, K.Adj x y ↔ H.Adj x y ∨ x = d ∧ y = a ∨ x = a ∧ y = d := by
    intro x y
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    grind
  have keep (i : Fin (n + 6)) : c.v i ∈ A ↔ 3 ≤ i.val := by
    simp only [A, g, mem_sdiff, c.mem, true_and, mem_insert, mem_singleton,
      c.inj.eq_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  refine ⟨K, inferInstance, A, ⟨⟨fun i => c.v ⟨i.val + 3, by omega⟩, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro i j h
    rw [c.inj.eq_iff, Fin.ext_iff] at h
    dsimp at h
    omega
  · intro x
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := (c.onto x).mp (mem_sdiff.mp hx).1
      have := (keep _).mp hx
      exact ⟨⟨i.val - 3, by omega⟩, congrArg c.v (Fin.ext (by dsimp; omega))⟩
    · rintro ⟨i, rfl⟩
      exact (keep _).mpr (by dsimp; omega)
  · intro i j
    simp only [old, c.adj, linear_adj (n := n + 6) (by omega), linear_adj (n := n + 3) (by omega),
      d, a, c.inj.eq_iff, Fin.ext_iff, Fin.val_last]
    omega
  refine ⟨(keep _).mpr (by simp), (keep _).mpr (by simp),
    (old _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_, ?_, ?_, fun x _ y _ => old x y, ?_, ?_, ?_⟩
  · exact (sdiff_union_of_subset (insert_subset (c.mem _) (insert_subset (c.mem _)
      (singleton_subset_iff.mpr (c.mem _))))).symm
  · simp [keep]
  · simp only [ne_eq, c.inj.eq_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  all_goals
    intro x hx
    obtain ⟨i, rfl⟩ := (c.onto _).mp hx
    simp only [c.adj, linear_adj (n := n + 6) (by omega), c.inj.eq_iff, Fin.ext_iff, Fin.val_zero,
      Fin.val_one, Fin.val_last, true_and]
    omega

/-- Every induced cycle admits integral fair families for every target subset. -/
theorem good (c : CycleOrder H B n) (hn : 3 ≤ n) : Good H B := by
  induction n using Nat.strong_induction_on generalizing H B with
  | ind n ih =>
    by_cases hs : n ≤ 5
    · exact c.small hn hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    intro X hX
    by_cases hi : ∀ x ∈ X, ∀ y ∈ X, ¬H.Adj x y
    · exact fair_independent hX hi
    push Not at hi
    obtain ⟨b, he, hf, hd⟩ := c.orient hX hi
    obtain ⟨K, inst, A, ⟨a⟩, t⟩ := b.shorten
    exact t.step (ih (m + 3) (by omega) a (by omega)) hX he hf hd

end CycleOrder

theorem good_cycleGraph {n : ℕ} (hn : 3 ≤ n) : Good (SimpleGraph.cycleGraph n) univ := by
  let c : CycleOrder (SimpleGraph.cycleGraph n) univ n :=
    ⟨id, Function.injective_id, by simp, fun _ _ => Iff.rfl⟩
  exact c.good hn

/-- The block-tree description of cacti, allowing arbitrary additional blocks
dominated by at most two vertices. Bridges and isolated vertices are pieces. -/
inductive CactusBlocks (H : SimpleGraph W) [DecidableRel H.Adj] : Finset W → Prop
  | piece {A : Finset W} : Cov H A 2 A → CactusBlocks H A
  | cycle {A : Finset W} {n : ℕ} : 3 ≤ n → CycleOrder H A n → CactusBlocks H A
  | disj {A B : Finset W} : CactusBlocks H A → CactusBlocks H B →
      (∀ x ∈ A, ∀ y ∈ B, x ∉ closedNbhd H y) → CactusBlocks H (A ∪ B)
  | glue {A B : Finset W} {v : W} : CactusBlocks H A → CactusBlocks H B →
      Cut H A B v → CactusBlocks H (A ∪ B)

/-- In particular each bridge, isolated vertex or empty piece is allowed. -/
lemma CactusBlocks.small (h : A.card ≤ 2) : CactusBlocks H A :=
  .piece ⟨A, Subset.refl _, h, subset_closedNbhdSet H A⟩

theorem CactusBlocks.good (h : CactusBlocks H A) : Good H A := by
  induction h with
  | piece h => exact good_of_two h
  | cycle hn c => exact c.good hn
  | disj _ _ sep ha hb => exact ha.disj hb sep
  | glue _ _ cut ha hb => exact ha.glue hb cut

/-- Exact Vizing for cacti and mixed block trees. -/
theorem vizing_cactus (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj] (h : CactusBlocks H univ) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) := vizing_of_good G H h.good

end Vizing.FairCert

/-! ## Kneser graphs on triples -/


namespace Vizing
open Finset

/-- Vertices of KG(n,3) are unordered triples. -/
abbrev TripleVertex (n : ℕ) := {s : Finset (Fin n) // s.card = 3}

def kneser3Graph (n : ℕ) : SimpleGraph (TripleVertex n) where
  Adj a b := Disjoint a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro a h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < a.val.card by rw [a.property]; decide)
    exact disjoint_left.mp h hx hx⟩

instance (n : ℕ) : DecidableRel (kneser3Graph n).Adj :=
  fun a b => inferInstanceAs (Decidable (Disjoint a.val b.val))

/-- The domination number of KG(n,3) for n ≥ 7. -/
def tripleBound (n : ℕ) : ℕ :=
  if n < 10 then 7 else if n = 10 then 6 else if n = 11 then 5 else 4

-- Check the witnesses by branching on a point of the first unhit center.
-- Only three levels of branching are needed, even on a larger ground set.
private def tripleCheck (F : List (Finset ℕ)) : ℕ → Finset ℕ → Bool
  | 0, S => decide (S ∈ F) || (F.find? fun a => decide (Disjoint a S)).isSome
  | k+1, S =>
    match F.find? fun a => decide (Disjoint a S) with
    | none => false
    | some a => decide (∀ x ∈ a, tripleCheck F k (insert x S) = true)

private lemma tripleCheck_sound {F : List (Finset ℕ)} {T : Finset ℕ} (hT : T.card = 3)
    (hhit : ∀ a ∈ F, ¬Disjoint a T) {k : ℕ} {S : Finset ℕ} (hs : S ⊆ T)
    (hc : S.card + k = 3) (h : tripleCheck F k S = true) : T ∈ F := by
  induction k generalizing S with
  | zero =>
    have he := eq_of_subset_of_card_le hs (by omega)
    subst S
    have hn : (F.find? fun a => decide (Disjoint a T)) = none := by
      simpa [List.find?_eq_none] using hhit
    simpa [tripleCheck, hn] using h
  | succ k ih =>
    rw [tripleCheck] at h
    split at h
    · contradiction
    next a ha =>
      obtain ⟨x, hx, ht⟩ := not_disjoint_iff.mp (hhit a (List.mem_of_find?_eq_some ha))
      have hdis := List.find?_some ha
      simp only [decide_eq_true_eq] at hdis
      apply ih (insert_subset ht hs) _ (of_decide_eq_true h x hx)
      rw [card_insert_of_notMem (disjoint_left.mp hdis hx)]
      omega

private lemma tripleWitness {n m : ℕ} (hm : m ≤ n) (F : List (Finset ℕ))
    (hf : ∀ a ∈ F, a.card = 3 ∧ ∀ i ∈ a, i < m) (hc : tripleCheck F 3 ∅ = true) :
    gamma (kneser3Graph n) ≤ F.length := by
  have h {a} (ha : a ∈ F.toFinset) := hf a (List.mem_toFinset.mp ha)
  let v : F.toFinset → TripleVertex n := fun a =>
    ⟨a.val.attachFin (fun i hi => lt_of_lt_of_le ((h a.property).2 i hi) hm),
      (card_attachFin _ _).trans (h a.property).1⟩
  let D := F.toFinset.attach.image v
  have hd : D.card ≤ F.length := card_image_le.trans (by rw [card_attach]; exact F.toFinset_card_le)
  refine le_trans (gammaSet_le_card (G := kneser3Graph n) (S := D) ?_) hd
  intro t _
  by_contra hn
  have hv (a : F.toFinset) : v a ∈ D := mem_image_of_mem _ (mem_attach _ a)
  have hhit : ∀ a ∈ F, ¬Disjoint a (t.val.image Fin.val) := by
    intro a ha he
    let b : F.toFinset := ⟨a, List.mem_toFinset.mpr ha⟩
    refine hn (mem_closedNbhdSet.mpr ⟨v b, hv b, mem_closedNbhd.mpr (Or.inr ?_)⟩)
    exact disjoint_left.mpr fun x hx ht =>
      disjoint_left.mp he ((mem_attachFin _).mp hx) (mem_image_of_mem _ ht)
  have ht : (t.val.image Fin.val).card = 3 :=
    (card_image_of_injective _ Fin.val_injective).trans t.property
  have htF := tripleCheck_sound ht hhit (empty_subset _) rfl hc
  let b : F.toFinset := ⟨_, List.mem_toFinset.mpr htF⟩
  have he : v b = t := Subtype.ext (image_injective Fin.val_injective (image_val_attachFin _))
  exact hn (subset_closedNbhdSet _ _ (he ▸ hv b))

theorem gamma_kneser3_le {n : ℕ} (hn : 7 ≤ n) : gamma (kneser3Graph n) ≤ tripleBound n := by
  unfold tripleBound
  split
  · -- The lines of the Fano plane.
    exact tripleWitness hn
      [{0,1,3}, {1,2,4}, {2,3,5}, {3,4,6}, {4,5,0}, {5,6,1}, {6,0,2}] (by decide) (by decide)
  split
  · exact tripleWitness (m := 10) (by omega)
      [{0,1,2}, {3,4,5}, {6,7,8}, {6,7,9}, {6,8,9}, {7,8,9}] (by decide) (by decide)
  split
  · exact tripleWitness (m := 11) (by omega)
      [{0,1,2}, {3,4,5}, {6,7,8}, {6,9,10}, {7,9,10}] (by decide) (by decide)
  · exact tripleWitness (m := 12) (by omega)
      [{0,1,2}, {3,4,5}, {6,7,8}, {9,10,11}] (by decide) (by decide)

open Round11

/-- Three centers involve at most nine points. Extend these to twelve and
embed all holes of the resulting smaller problem into the original one. -/
theorem kneser3_large {n : ℕ} (hn : 12 ≤ n) (h : FourBound (kneser3Graph 12) 16) :
    FourBound (kneser3Graph n) 16 := by
  intro C
  by_cases hC : 4 ≤ C.card
  · omega
  have hu : (C.biUnion Subtype.val).card ≤ 12 := by
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl (g := fun _ => 3) (fun t _ => t.property), sum_const, smul_eq_mul]
    omega
  obtain ⟨U, hU, -, h12⟩ := exists_subsuperset_card_eq (subset_univ _) hu (by simpa using hn)
  let f := (U.orderEmbOfFin h12).toEmbedding
  let g : TripleVertex 12 ↪ TripleVertex n :=
    ⟨fun t => ⟨t.val.map f, (card_map _).trans t.property⟩,
      fun _ _ e => Subtype.ext (map_injective f (congrArg Subtype.val e))⟩
  let D := C.preimage g g.injective.injOn
  have hD : D.card ≤ C.card :=
    card_le_card_of_injOn g (fun _ ht => mem_preimage.mp ht) g.injective.injOn
  have liftCenter (t) (ht : t ∈ C) : ∃ s ∈ D, g s = t := by
    let S := t.val.preimage f f.injective.injOn
    have he : S.map f = t.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact mem_preimage.mp hy
      · intro hx
        have hr : x ∈ Set.range f := by
          rw [show Set.range f = ↑U from U.range_orderEmbOfFin h12]
          exact hU (mem_biUnion.mpr ⟨t, ht, hx⟩)
        obtain ⟨y, rfl⟩ := hr
        exact mem_map.mpr ⟨y, mem_preimage.mpr hx, rfl⟩
    let s : TripleVertex 12 := ⟨S, by rw [← card_map f, he, t.property]⟩
    have hs : g s = t := Subtype.ext he
    exact ⟨s, mem_preimage.mpr (hs ▸ ht), hs⟩
  apply (h D).trans
  refine Nat.add_le_add (Nat.mul_le_mul_left _ hD) (card_le_card_of_injOn g ?_ g.injective.injOn)
  intro v hv
  refine mem_sdiff.mpr ⟨mem_univ _, fun hcov => (mem_sdiff.mp hv).2 ?_⟩
  obtain ⟨t, ht, hvt⟩ := mem_closedNbhdSet.mp hcov
  obtain ⟨s, hs, rfl⟩ := liftCenter t ht
  refine mem_closedNbhdSet.mpr ⟨s, hs, mem_closedNbhd.mpr ?_⟩
  rcases mem_closedNbhd.mp hvt with he | hd
  · exact .inl (g.injective he)
  · exact .inr ((disjoint_map f).mp hd)

/-! ### The finite lower bound

Write triples as binary rows, with one column per ground point. Visit centers in
decreasing row order. Among all relabelings of a counterexample, choose one whose
set of rows is greatest in colex order. If two adjacent columns agree in the rows
already visited, their first difference must put the 1 in the higher column.
Otherwise swapping them increases the set of rows (`allowed`).

The search keeps two masks. Bit i of `p` records a previous difference between
columns i and i+1, with the top bit always set. Bit j of `h` represents the j-th
triple in `rows`, still undominated. The proof of `follow` tracks these invariants
along the branch of a maximal counterexample.
-/
namespace TripleSearch
variable {n : ℕ}

def code (a : TripleVertex n) : ℕ := ∑ i ∈ a.val.image Fin.val, 2 ^ i

def rows (n : ℕ) : List ℕ :=
  ((List.range n).flatMap fun k => (List.range k).flatMap fun j =>
     (List.range j).map fun i => (1 <<< k) ||| (1 <<< j) ||| (1 <<< i)).reverse

lemma code_inj : Function.Injective (@code n) := by
  intro a b h
  exact Subtype.ext (image_injective Fin.val_injective (geomSum_injective (n := 2) le_rfl h))

lemma code_bit (a : TripleVertex n) (i : ℕ) :
    (code a).testBit i = true ↔ i ∈ a.val.image Fin.val := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, code, toFinset_bitIndices_sum_two_pow]

lemma rows_eq (hs : (rows n).Pairwise (· > ·)) (hlen : (rows n).length = n.choose 3) :
    (rows n).toFinset = univ.image (@code n) := by
  apply eq_of_subset_of_card_le
  · intro m hm
    simp only [rows, List.mem_toFinset, List.mem_reverse, List.mem_flatMap, List.mem_range,
      List.mem_map] at hm
    obtain ⟨k, hk, j, hj, i, hi, rfl⟩ := hm
    let x : Fin n := ⟨k, hk⟩
    let y : Fin n := ⟨j, by omega⟩
    let z : Fin n := ⟨i, by omega⟩
    have he : ({x,y,z} : Finset _).card = 3 := by
      apply card_eq_three.mpr
      refine ⟨x,y,z,?_,?_,?_,rfl⟩ <;> simp only [x,y,z,Ne,Fin.ext_iff] <;> omega
    refine mem_image.mpr ⟨⟨_, he⟩, mem_univ _, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro a
    apply Bool.eq_iff_iff.mpr
    simp only [code_bit, image_insert, image_singleton, mem_insert, mem_singleton,
      Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, x, y, z]
    tauto
  · have hnd : (rows n).Nodup := hs.imp fun h => ne_of_gt h
    rw [List.toFinset_card_of_nodup hnd, hlen, card_image_of_injective _ code_inj, card_univ]
    simp [TripleVertex, Fintype.card_finset_len]

/-- Mask of triples left uncovered by the single center x. -/
def holes (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => 2 * holes x ys + if x &&& y == 0 || x == y then 0 else 1

/-- Test for at least k set bits by clearing one bit per step. -/
def enough : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, h => h != 0 && enough k (h &&& (h-1))

lemma enough_sound {k h : ℕ} (he : enough k h = true) : k ≤ h.bitIndices.toFinset.card := by
  induction k generalizing h with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [enough, Bool.and_eq_true, bne_iff_ne] at he
    have hlt : h &&& (h-1) < h := Nat.and_le_right.trans_lt (by omega)
    have sub : (h &&& (h-1)).bitIndices.toFinset ⊆ h.bitIndices.toFinset := by
      intro i hi
      simp only [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_and, Bool.and_eq_true] at *
      exact hi.1
    have hne : (h &&& (h-1)).bitIndices.toFinset ≠ h.bitIndices.toFinset :=
      fun e => hlt.ne (equivBitIndices.injective e)
    have hcard := card_lt_card (ssubset_of_subset_of_ne sub hne)
    exact Nat.succ_le_of_lt ((ih he.2).trans_lt hcard)

lemma full_bits (l : ℕ) : ((1 <<< l) - 1 : ℕ).bitIndices.toFinset = Finset.range l := by
  ext i
  simp [Nat.shiftLeft_eq]

abbrev Table := List (ℕ × ℕ × ℕ)

-- Each row stores the differences required before choosing it, the
-- differences it creates, and the mask of triples it leaves uncovered.
def need (x : ℕ) := x ^^^ (x &&& (x >>> 1))
def diff (x : ℕ) := x ^^^ (x >>> 1)

def table (n : ℕ) (l : List ℕ) : Table :=
  l.map fun x => (need x, diff x, holes x (rows n))

def scan (d h p : ℕ) (next : ℕ → ℕ → Table → Bool) : Table → Bool
  | [] => true
  | (x,y,m)::xs =>
    ((x &&& p != x) || (enough (4*d) (h &&& m) &&
        next (h &&& m) (p ||| y) xs)) && scan d h p next xs

def search : ℕ → ℕ → ℕ → Table → Bool
  | 0, _, _, _ => true
  | d+1, h, p, l => scan (d+1) h p (search d) l

def check (n d : ℕ) : Bool :=
  let l := rows n
  search (d-1) ((1 <<< l.length)-1) (1 <<< (n-1)) (table n l)

private def relabel (σ : Equiv.Perm (Fin n)) : TripleVertex n ↪ TripleVertex n where
  toFun a := ⟨a.val.map σ.toEmbedding, (card_map _).trans a.property⟩
  inj' := fun _ _ e => Subtype.ext (map_injective _ (congrArg Subtype.val e))

private def missed (C : Finset (TripleVertex n)) :=
  univ \ closedNbhdSet (kneser3Graph n) C

private lemma missed_relabel (σ : Equiv.Perm (Fin n)) (C : Finset (TripleVertex n)) :
    (missed (C.map (relabel σ))).card ≤ (missed C).card := by
  let f := relabel σ
  have surj (b : TripleVertex n) : ∃ a, f a = b := by
    refine ⟨relabel σ.symm b, Subtype.ext ?_⟩
    change (b.val.map σ.symm.toEmbedding).map σ.toEmbedding = b.val
    ext x
    simp [mem_map_equiv]
  rw [← card_map f (s := missed C)]
  apply card_le_card
  intro v hv
  obtain ⟨a,rfl⟩ := surj v
  refine mem_map.mpr ⟨a, mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hv).2 ?_⟩, rfl⟩
  obtain ⟨b,hb,hab⟩ := mem_closedNbhdSet.mp h
  refine mem_closedNbhdSet.mpr ⟨f b, mem_map.mpr ⟨b,hb,rfl⟩, mem_closedNbhd.mpr ?_⟩
  rcases mem_closedNbhd.mp hab with rfl | h
  · exact Or.inl rfl
  · exact Or.inr ((disjoint_map σ.toEmbedding).mpr h)

private lemma at_fin (a : TripleVertex n) (x : Fin n) :
    (code a).testBit x.val = true ↔ x ∈ a.val := by
  rw [code_bit]
  simp [← Fin.ext_iff]

private lemma swap_fixed {a : TripleVertex n} {x y : Fin n}
    (h : (code a).testBit x.val = (code a).testBit y.val) :
    relabel (Equiv.swap x y) a = a := by
  have he : x ∈ a.val ↔ y ∈ a.val := by rw [← at_fin, ← at_fin, h]
  apply Subtype.ext
  change a.val.map (Equiv.swap x y).toEmbedding = a.val
  ext z
  rw [mem_map_equiv, Equiv.symm_swap]
  by_cases hx : z = x
  · simpa [hx] using he.symm
  by_cases hy : z = y
  · simpa [hy] using he
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

private lemma swap_increases {a : TripleVertex n} {x y : Fin n} (hxy : x < y)
    (hx : x ∈ a.val) (hy : y ∉ a.val) :
    code a < code (relabel (Equiv.swap x y) a) := by
  unfold code
  rw [geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl,
    Colex.toColex_lt_toColex_iff_exists_forall_lt]
  refine ⟨y.val, mem_image_of_mem _ ?_, by simpa [← Fin.ext_iff] using hy, ?_⟩
  · change y ∈ a.val.map (Equiv.swap x y).toEmbedding
    simpa [mem_map_equiv] using hx
  intro i hi hn
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  by_cases h : z = x
  · subst z; exact hxy
  have h' : z ≠ y := fun e => hy (e ▸ hz)
  exact (hn (mem_image_of_mem _ (show z ∈ a.val.map (Equiv.swap x y).toEmbedding by
    rwa [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h h']))).elim

-- In a maximal counterexample, a new row cannot distinguish two
-- previously identical columns by putting the one in the lower position.
private def Canonical (C : Finset (TripleVertex n)) : Prop :=
  ∀ σ, toColex ((C.map (relabel σ)).image code) ≤ toColex (C.image code)

private def Free (D : Finset (TripleVertex n)) (p : ℕ) : Prop :=
  ∀ i, p.testBit i = false → i < n →
    i+1 < n ∧ ∀ b ∈ D, (code b).testBit i = (code b).testBit (i+1)

private lemma allowed {C D R : Finset (TripleVertex n)} {p : ℕ} {a : TripleVertex n}
    (hC : Canonical C) (he : C = D ∪ R) (hf : Free D p) (ha : a ∈ R)
    (hm : ∀ b ∈ R, code b ≤ code a) : need (code a) &&& p = need (code a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hp : p.testBit i = true
  · simp [hp]
  have hp' : p.testBit i = false := by simpa using hp
  simp only [need, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1 i]
  by_cases hi : (code a).testBit i = true
  swap
  · simp [show (code a).testBit i = false by simpa using hi]
  by_cases hj : (code a).testBit (i+1) = true
  · simp [hi, hj]
  exfalso
  have hin : i < n := by
    obtain ⟨x, -, rfl⟩ := mem_image.mp ((code_bit a i).mp hi)
    exact x.isLt
  obtain ⟨hj',hb⟩ := hf i hp' hin
  let x : Fin n := ⟨i,hin⟩
  let y : Fin n := ⟨i+1,hj'⟩
  let σ := Equiv.swap x y
  let f := relabel σ
  have fixed (b) (h : b ∈ D) : f b = b := swap_fixed (hb b h)
  have lt : code a < code (f a) := swap_increases (show x < y from Nat.lt_succ_self _)
    ((at_fin a x).mp hi) (fun h => hj ((at_fin a y).mpr h))
  apply (hC σ).not_gt
  rw [Colex.toColex_lt_toColex_iff_exists_forall_lt]
  refine ⟨code (f a), mem_image_of_mem _ (mem_map.mpr ⟨a, he.symm ▸ mem_union_right _ ha, rfl⟩),
    ?_, ?_⟩
  · intro h
    obtain ⟨b,hb',he'⟩ := mem_image.mp h
    obtain rfl := code_inj he'
    rcases mem_union.mp (he ▸ hb') with h | h
    · have eq := f.injective (fixed _ h)
      exact lt.ne (congrArg code eq.symm)
    · exact lt.not_ge (hm _ h)
  · intro j hj' hn
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hj'
    rcases mem_union.mp (he ▸ hb') with h | h
    · exact (hn (mem_image_of_mem _ (mem_map.mpr ⟨b,hb',fixed b h⟩))).elim
    · exact (hm b h).trans_lt lt

private lemma free_add {D : Finset (TripleVertex n)} {p : ℕ} (hf : Free D p)
    (a : TripleVertex n) : Free (insert a D) (p ||| diff (code a)) := by
  intro i hi hin
  simp only [diff, Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.add_comm 1 i] at hi
  obtain ⟨hn,hb⟩ := hf i hi.1 hin
  refine ⟨hn,fun b h => ?_⟩
  rcases mem_insert.mp h with rfl | h
  · simpa using hi.2
  · exact hb _ h

private lemma holes_bit {i x : ℕ} {l : List ℕ} (hi : i < l.length)
    (hb : (holes x l).testBit i = true) : x &&& l[i] ≠ 0 ∧ x ≠ l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    have e : holes x (y :: ys) = Nat.bit (!(x &&& y == 0 || x == y)) (holes x ys) := by
      rw [holes, Nat.bit_val]
      cases (x &&& y == 0 || x == y) <;> rfl
    rw [e] at hb
    cases i with
    | zero =>
      rw [Nat.testBit_bit_zero] at hb
      simpa using hb
    | succ i =>
      rw [Nat.testBit_bit_succ] at hb
      exact ih (by simpa using hi) hb

private lemma disjoint_codes {a b : TripleVertex n} (h : Disjoint a.val b.val) :
    code a &&& code b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, code_bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
  rintro ⟨ha, hb⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,e⟩ := mem_image.mp hb
  exact disjoint_left.mp h hx ((Fin.ext e) ▸ hy)

-- Each live bit certifies an actual uncovered vertex.
private def Tracks (D : Finset (TripleVertex n)) (h : ℕ) : Prop :=
  ∀ i ∈ h.bitIndices.toFinset, ∃ hi : i < (rows n).length,
    (rows n)[i] ∈ (missed D).image code

private lemma tracks_add {D : Finset (TripleVertex n)} {h : ℕ}
    (ht : Tracks D h) (a : TripleVertex n) :
    Tracks (insert a D) (h &&& holes (code a) (rows n)) := by
  intro i hi
  simp only [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_and, Bool.and_eq_true] at hi
  obtain ⟨hidx,hm⟩ := ht i (by simpa using hi.1)
  obtain ⟨v,hv,he⟩ := mem_image.mp hm
  obtain ⟨hand,hne⟩ := holes_bit hidx hi.2
  refine ⟨hidx, mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ _, fun hc => ?_⟩, he⟩⟩
  obtain ⟨b,hb,hvb⟩ := mem_closedNbhdSet.mp hc
  rcases mem_insert.mp hb with rfl | hb
  · rcases mem_closedNbhd.mp hvb with rfl | hd
    · exact hne he
    · rw [← he] at hand
      exact hand (disjoint_codes hd)
  · exact (mem_sdiff.mp hv).2 (mem_closedNbhdSet.mpr ⟨b,hb,hvb⟩)

private lemma tracks_card {D : Finset (TripleVertex n)} {h : ℕ}
    (hs : (rows n).Pairwise (· > ·)) (ht : Tracks D h) :
    h.bitIndices.toFinset.card ≤ (missed D).card := by
  let f (i : ℕ) := (rows n)[i]?.getD 0
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (card_image_le (s := missed D) (f := code))
  · intro i hi
    obtain ⟨hidx,hm⟩ := ht i hi
    simpa [f,hidx] using hm
  · intro i hi j hj he
    obtain ⟨hi',-⟩ := ht i hi
    obtain ⟨hj',-⟩ := ht j hj
    simp [f,hi',hj'] at he
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hs.nodup)
      (a₁ := ⟨i,hi'⟩) (a₂ := ⟨j,hj'⟩) he)

private lemma branch {d h p x : ℕ} {s t : List ℕ}
    (hs : search (d+1) h p (table n (s ++ x :: t)) = true) (hx : need x &&& p = need x) :
    enough (4*(d+1)) (h &&& holes x (rows n)) = true ∧
    search d (h &&& holes x (rows n)) (p ||| diff x) (table n t) = true := by
  induction s with
  | nil =>
    rw [search] at hs
    simpa only [List.nil_append, table, List.map_cons, scan, hx, bne_self_eq_false,
      Bool.false_or, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp hs).1
  | cons y s ih =>
    apply ih
    rw [search] at hs ⊢
    exact (Bool.and_eq_true_iff.mp hs).2

private lemma follow {C : Finset (TripleVertex n)} (hs : (rows n).Pairwise (· > ·))
    (hc : Canonical C) {d h p : ℕ} {l : List ℕ} {D R : Finset (TripleVertex n)}
    (he : C = D ∪ R) (hm : ∀ a ∈ R, code a ∈ l)
    (hl : l.Pairwise (· > ·)) (ht : Tracks D h) (hf : Free D p)
    (hk : 4*(d+1) ≤ h.bitIndices.toFinset.card)
    (hr : R.card ≤ d) (ok : search d h p (table n l) = true) :
    4*(d+1) ≤ 4*R.card + (missed C).card := by
  induction d generalizing h p l D R with
  | zero =>
    have : R = ∅ := card_eq_zero.mp (by omega)
    rw [this, union_empty] at he
    rw [he]
    exact (hk.trans (tracks_card hs ht)).trans (Nat.le_add_left _ _)
  | succ d ih =>
    rcases R.eq_empty_or_nonempty with rfl | hR
    · rw [union_empty] at he
      rw [he]
      exact (hk.trans (tracks_card hs ht)).trans (Nat.le_add_left _ _)
    obtain ⟨a,ha,hmax⟩ := R.exists_max_image code hR
    obtain ⟨s,t,rfl⟩ := List.append_of_mem (hm a ha)
    obtain ⟨-,hcons,hsep⟩ := List.pairwise_append.mp hl
    have rest : ∀ b ∈ R.erase a, code b ∈ t := by
      intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      rcases List.mem_append.mp (hm b hb) with h | h
      · exact ((hmax b hb).not_gt (hsep _ h _ List.mem_cons_self)).elim
      · exact (List.mem_cons.mp h).resolve_left (fun e => hne (code_inj e))
    have he' : C = insert a D ∪ R.erase a := by
      rw [he, insert_union, ← union_insert, insert_erase ha]
    obtain ⟨hb,hn⟩ := branch ok (allowed hc he hf ha hmax)
    have hcard := card_erase_add_one ha
    have hnext := ih he' rest (List.pairwise_cons.mp hcons).2 (tracks_add ht a)
      (free_add hf a) (enough_sound hb) (by omega) hn
    omega

theorem sound {d : ℕ} (hs : (rows n).IsChain (· > ·)) (hlen : (rows n).length = n.choose 3)
    (hsize : 4*d ≤ n.choose 3) (ok : check n d = true) :
    FourBound (kneser3Graph n) (4*d) := by
  intro B
  by_contra hB
  let bad := univ.filter (fun C : Finset (TripleVertex n) => 4*C.card + (missed C).card < 4*d)
  obtain ⟨C,hC,hmax⟩ := bad.exists_max_image (fun C => toColex (C.image code))
    ⟨B,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hB⟩⟩
  have hlt := (mem_filter.mp hC).2
  have hc : Canonical C := by
    intro σ
    apply hmax
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [card_map]
    exact lt_of_le_of_lt (Nat.add_le_add_left (missed_relabel σ C) _) hlt
  have hpair := List.isChain_iff_pairwise.mp hs
  have hrows := rows_eq hpair hlen
  have hm : ∀ a ∈ C, code a ∈ rows n := by
    intro a _
    rw [← List.mem_toFinset,hrows]
    exact mem_image_of_mem _ (mem_univ _)
  have ht : Tracks (∅ : Finset (TripleVertex n)) ((1 <<< (rows n).length)-1) := by
    intro i hi
    rw [full_bits, mem_range] at hi
    refine ⟨hi, ?_⟩
    have h : missed (∅ : Finset (TripleVertex n)) = univ := by simp [missed, closedNbhdSet]
    rw [h, ← hrows,List.mem_toFinset]
    exact List.getElem_mem hi
  have hf : Free (∅ : Finset (TripleVertex n)) (1 <<< (n-1)) := by
    intro i hi hin
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false_iff_not] at hi
    exact ⟨by omega,by simp⟩
  have hk : 4*(d-1+1) ≤ (((1 <<< (rows n).length)-1 : ℕ).bitIndices.toFinset).card := by
    rw [full_bits,card_range,hlen]
    omega
  have := follow hpair hc (empty_union C).symm hm hpair ht hf hk (by omega) ok
  omega

end TripleSearch

-- The kernel evaluates the finite search. Larger ground sets use the
-- twelve-point bound, so there are exactly six finite checks.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem kneser3_small (n : ℕ) (hn : 7 ≤ n) (hu : n ≤ 12) :
    FourBound (kneser3Graph n) (4 * tripleBound n) := by
  interval_cases n <;> apply TripleSearch.sound <;> decide +kernel

theorem kneser3_bound {n : ℕ} (hn : 7 ≤ n) :
    FourBound (kneser3Graph n) (4 * tripleBound n) := by
  by_cases hu : n ≤ 12
  · exact kneser3_small n hn hu
  have hd : tripleBound n = 4 := by unfold tripleBound; split_ifs <;> omega
  rw [hd]
  exact kneser3_large (by omega) (kneser3_small 12 (by decide) le_rfl)

theorem gamma_kneser3Graph {n : ℕ} (hn : 7 ≤ n) :
    gamma (kneser3Graph n) = tripleBound n := by
  refine le_antisymm (gamma_kneser3_le hn) ?_
  obtain ⟨C, hc, he⟩ := exists_min_cover (kneser3Graph n) univ
  have h := kneser3_bound hn C
  rw [sdiff_eq_empty_iff_subset.mpr hc, card_empty, he] at h
  unfold gamma
  omega

theorem kneser3_fourBound {n : ℕ} (hn : 7 ≤ n) :
    FourBound (kneser3Graph n) (4 * gamma (kneser3Graph n)) := by
  rw [gamma_kneser3Graph hn]
  exact kneser3_bound hn

theorem vizing_kneser3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 7 ≤ n)
    [DecidableRel (SimpleGraph.boxProd G (kneser3Graph n)).Adj] :
    gamma G * gamma (kneser3Graph n) ≤ gamma (SimpleGraph.boxProd G (kneser3Graph n)) :=
  vizing_four_exact G _ (.inr (kneser3_fourBound hn))

end Vizing

#print axioms Vizing.FairCert.vizing_cactus
#print axioms Vizing.FairCert.vizing_triple_subdivisions
#print axioms Vizing.vizing_kneser3
