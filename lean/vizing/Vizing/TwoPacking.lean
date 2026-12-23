module

public import Vizing.Cover

@[expose] public section

/-!
# Layer 4a: 2-Packings and the `3 * γ(U) ≤ |U| + ρ₂(U)` Theorem

Formalizes Equations (1) and (2) of `codex_round4.md`:
1. `IsTwoPacking G w`: `∀ v, ∑ u ∈ N[v], w u ≤ 2`.
2. `rho2Set G U`: maximum total mass `∑ u ∈ U, w u` of a 2-packing supported on `U`.
3. `three_mul_gammaSet_le`: `3 * γ_G(U) ≤ |U| + ρ₂(U)` (exact augmenting-path matching proof).
4. `three_mul_gammaSet_le_rho2_add_rho`: `6 * γ_G(U) ≤ 2 * |U| + 2 * ρ₂(G) + 3 * ρ(G)` (Eq. 2).
-/

namespace Vizing

open Finset

section TwoPacking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A 2-packing function `w : V → ℕ` puts total weight at most `2` on every closed neighborhood. -/
def IsTwoPacking (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) : Prop :=
  ∀ v : V, ∑ u ∈ closedNbhd G v, w u ≤ 2

/-- A 2-packing supported on `U ⊆ V`. -/
def IsTwoPackingOn (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → ℕ) : Prop :=
  IsTwoPacking G w ∧ ∀ u : V, u ∉ U → w u = 0

/-- Every 2-packing satisfies `w u ≤ 2` everywhere (since `u ∈ N[u]`). -/
lemma IsTwoPacking.le_two {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℕ}
    (hw : IsTwoPacking G w) (u : V) : w u ≤ 2 := by
  have h1 : w u ≤ ∑ x ∈ closedNbhd G u, w x :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd G u)
  exact h1.trans (hw u)

/-- Maximum mass `ρ₂(U)` of a 2-packing supported on `U` (defined via `sSup` over bounded `ℕ`). -/
noncomputable def rho2Set (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  sSup { k : ℕ | ∃ w : V → ℕ, IsTwoPackingOn G U w ∧ ∑ u ∈ U, w u = k }

noncomputable def rho2 (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  rho2Set G Finset.univ

lemma rho2Set_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    BddAbove { k : ℕ | ∃ w : V → ℕ, IsTwoPackingOn G U w ∧ ∑ u ∈ U, w u = k } := by
  refine ⟨2 * U.card, ?_⟩
  rintro k ⟨w, ⟨hw, _⟩, rfl⟩
  calc ∑ u ∈ U, w u ≤ ∑ _u ∈ U, 2 := Finset.sum_le_sum fun u _ => hw.le_two u
    _ = 2 * U.card := by simp [mul_comm]

lemma sum_le_rho2Set {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {w : V → ℕ}
    (hw : IsTwoPackingOn G U w) : ∑ u ∈ U, w u ≤ rho2Set G U :=
  le_csSup (rho2Set_bddAbove G U) ⟨w, hw, rfl⟩

lemma rho2Set_mono (G : SimpleGraph V) [DecidableRel G.Adj] {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    rho2Set G U₁ ≤ rho2Set G U₂ := by
  have hne : { k : ℕ | ∃ w : V → ℕ, IsTwoPackingOn G U₁ w ∧ ∑ u ∈ U₁, w u = k }.Nonempty := by
    refine ⟨0, fun _ => 0, ⟨fun _ => by simp, fun _ _ => rfl⟩, by simp⟩
  apply csSup_le hne
  rintro k ⟨w, ⟨hw, hsupp⟩, rfl⟩
  have hOn2 : IsTwoPackingOn G U₂ w := ⟨hw, fun u hu => hsupp u (fun h1 => hu (h h1))⟩
  have hsum : ∑ u ∈ U₁, w u = ∑ u ∈ U₂, w u := by
    apply Finset.sum_subset h
    intro u _ hu1; exact hsupp u hu1
  rw [hsum]
  exact sum_le_rho2Set hOn2

/-- Two distinct vertices share a dominator if some `v` contains both in `N[v]`. -/
def SharesDom (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop :=
  a ≠ b ∧ ∃ v : V, a ∈ closedNbhd G v ∧ b ∈ closedNbhd G v

lemma SharesDom.symm {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    (h : SharesDom G a b) : SharesDom G b a :=
  ⟨h.1.symm, let ⟨v, ha, hb⟩ := h.2; ⟨v, hb, ha⟩⟩

/-- A valid matching of dominator-sharing pairs inside `U`: a family `M` of 2-element subsets of `U`,
pairwise disjoint, each covered by a single vertex of `G`. -/
def IsDomMatching (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, e.card = 2 ∧ e ⊆ U ∧ ∃ v : V, Covers G {v} e) ∧
  (M : Set (Finset V)).PairwiseDisjoint id

/-- Helper: if `e.card = 2` and `x ∈ e`, there is a unique other element `y ∈ e` with `e = {x, y}` and `x ≠ y`. -/
lemma exists_other_of_card_two {e : Finset V} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y : V, y ∈ e ∧ x ≠ y ∧ e = {x, y} := by
  rcases Finset.card_eq_two.mp he with ⟨a, b, hab, rfl⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, by simp, hab, rfl⟩
  · exact ⟨a, by simp, hab.symm, by ext z; simp [or_comm]⟩

/-- **Core Theorem (Eq. 1b of `codex_round4.md`):**
For every finite graph `G` and target set `U ⊆ V`, `3 * γ_G(U) ≤ |U| + ρ₂(U)`. -/
theorem three_mul_gammaSet_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    3 * gammaSet G U ≤ U.card + rho2Set G U := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    -- Case 1: Some closed neighborhood N[v] meets U in at least 3 vertices.
    by_cases htriple : ∃ v : V, 3 ≤ (U ∩ closedNbhd G v).card
    · obtain ⟨v, hv⟩ := htriple
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hv
      have hTU : T ⊆ U := hTsub.trans Finset.inter_subset_left
      have hTN : T ⊆ closedNbhd G v := hTsub.trans Finset.inter_subset_right
      set U' := U \ T
      have hU'card : U'.card = U.card - 3 := by
        rw [Finset.card_sdiff_of_subset hTU, hTcard]
      have h3le : 3 ≤ U.card := by
        have := Finset.card_le_card hTU; omega
      have hU'lt : U'.card < k := by omega
      have hih := ih U'.card hU'lt U' rfl
      -- Cover U by {v} ∪ M' where M' is a minimum cover of U'.
      obtain ⟨M', hM'cov, hM'card⟩ := exists_min_cover G U'
      have hcovU : Covers G (insert v M') U := by
        intro u hu
        by_cases huT : u ∈ T
        · exact mem_closedNbhdSet.mpr ⟨v, mem_insert_self v M', hTN huT⟩
        · have huU' : u ∈ U' := mem_sdiff.mpr ⟨hu, huT⟩
          rcases mem_closedNbhdSet.mp (hM'cov huU') with ⟨m, hm, hum⟩
          exact mem_closedNbhdSet.mpr ⟨m, mem_insert_of_mem hm, hum⟩
      have hgam : gammaSet G U ≤ 1 + gammaSet G U' := by
        calc gammaSet G U ≤ (insert v M').card := gammaSet_le_card hcovU
          _ ≤ 1 + M'.card := by
            have := Finset.card_insert_le v M'; omega
          _ = 1 + gammaSet G U' := by rw [hM'card]
      have hrho : rho2Set G U' ≤ rho2Set G U := rho2Set_mono G Finset.sdiff_subset
      omega
    · -- Case 2: Every closed neighborhood meets U in at most 2 vertices!
      push Not at htriple
      have hdeg2 : ∀ v : V, (U ∩ closedNbhd G v).card ≤ 2 := fun v => Nat.lt_succ_iff.mp (htriple v)
      -- Take a maximum-size matching M of dominator-sharing pairs in U.
      let allMatch := (Finset.univ : Finset (Finset (Finset V))).filter (fun M => IsDomMatching G U M)
      have hne : allMatch.Nonempty := by
        refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ⟨fun _ h => absurd h (notMem_empty _), ?_⟩⟩⟩
        simp
      obtain ⟨M, hMmem, hMmax⟩ := allMatch.exists_max_image Finset.card hne
      have hM : IsDomMatching G U M := (mem_filter.mp hMmem).2
      have hMopt : ∀ M' : Finset (Finset V), IsDomMatching G U M' → M'.card ≤ M.card :=
        fun M' hM' => hMmax M' (mem_filter.mpr ⟨mem_univ _, hM'⟩)
      -- Matched vertices V_M = M.biUnion id, unmatched Unm = U \ V_M.
      set VM := M.biUnion id
      set Unm := U \ VM
      have hVMsub : VM ⊆ U := by
        intro u hu
        rcases mem_biUnion.mp hu with ⟨e, heM, hue⟩
        exact (hM.1 e heM).2.1 hue
      have hVMcard : VM.card = 2 * M.card := by
        rw [Finset.card_biUnion hM.2]
        have h2 : ∀ e ∈ M, (id e).card = 2 := fun e he => (hM.1 e he).1
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      have hUnmcard : Unm.card = U.card - 2 * M.card := by
        rw [Finset.card_sdiff_of_subset hVMsub, hVMcard]
      have h2Mle : 2 * M.card ≤ U.card := hVMcard ▸ Finset.card_le_card hVMsub
      -- Step A: Cover U with at most U.card - M.card centers (1 per e ∈ M + 1 per a ∈ Unm).
      have hgam_le : gammaSet G U ≤ U.card - M.card := by
        by_cases hUemp : U = ∅
        · subst hUemp
          have : gammaSet G ∅ ≤ (∅ : Finset V).card := gammaSet_le_card (by intro x hx; exact absurd hx (notMem_empty _))
          simp at this; omega
        · obtain ⟨u0, _⟩ := Finset.nonempty_iff_ne_empty.mpr hUemp
          let cEdge : Finset V → V := fun e =>
            if he : e ∈ M then Classical.choose (hM.1 e he).2.2 else u0
          let cov := M.image cEdge ∪ Unm
          have hcov : Covers G cov U := by
            intro u hu
            by_cases huVM : u ∈ VM
            · rcases mem_biUnion.mp huVM with ⟨e, heM, hue⟩
              have hcv := Classical.choose_spec (hM.1 e heM).2.2
              have hcu : u ∈ closedNbhdSet G {Classical.choose (hM.1 e heM).2.2} := hcv hue
              rcases mem_closedNbhdSet.mp hcu with ⟨v, hv, huv⟩
              rw [mem_singleton.mp hv] at huv
              refine mem_closedNbhdSet.mpr ⟨cEdge e, mem_union_left Unm (mem_image_of_mem cEdge heM), ?_⟩
              simp only [cEdge, heM, dite_true]
              exact huv
            · have huUnm : u ∈ Unm := mem_sdiff.mpr ⟨hu, huVM⟩
              exact mem_closedNbhdSet.mpr ⟨u, mem_union_right _ huUnm, self_mem_closedNbhd G u⟩
          have hcard_cov : cov.card ≤ M.card + Unm.card :=
            (card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
          have hg := gammaSet_le_card hcov
          omega
      -- Step B: No two unmatched vertices share a dominator!
      have hunm_indep : ∀ a ∈ Unm, ∀ b ∈ Unm, ¬ SharesDom G a b := by
        intro a ha b hb ⟨hab, v, hav, hbv⟩
        let e0 : Finset V := {a, b}
        have he0not : e0 ∉ M := by
          intro hmem
          have haVM : a ∈ VM := mem_biUnion.mpr ⟨e0, hmem, by simp [e0]⟩
          exact (mem_sdiff.mp ha).2 haVM
        have hM' : IsDomMatching G U (insert e0 M) := by
          constructor
          · intro e he
            rcases mem_insert.mp he with rfl | heM
            · refine ⟨Finset.card_pair hab, ?_, v, ?_⟩
              · intro x hx; simp only [e0, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact (mem_sdiff.mp ha).1
                · exact (mem_sdiff.mp hb).1
              · intro x hx; simp only [e0, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_closedNbhdSet.mpr ⟨v, mem_singleton_self v, hav⟩
                · exact mem_closedNbhdSet.mpr ⟨v, mem_singleton_self v, hbv⟩
            · exact hM.1 e heM
          · intro e₁ he₁ e₂ he₂ hne
            rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
            intro x hx1 hx2
            rcases mem_coe.mp he₁ |> mem_insert.mp with rfl | h1
            · rcases mem_coe.mp he₂ |> mem_insert.mp with rfl | h2
              · exact hne rfl
              · have hxVM : x ∈ VM := mem_biUnion.mpr ⟨e₂, h2, hx2⟩
                simp only [e0, mem_insert, mem_singleton] at hx1
                rcases hx1 with rfl | rfl
                · exact (mem_sdiff.mp ha).2 hxVM
                · exact (mem_sdiff.mp hb).2 hxVM
            · rcases mem_coe.mp he₂ |> mem_insert.mp with rfl | h2
              · have hxVM : x ∈ VM := mem_biUnion.mpr ⟨e₁, h1, hx1⟩
                simp only [e0, mem_insert, mem_singleton] at hx2
                rcases hx2 with rfl | rfl
                · exact (mem_sdiff.mp ha).2 hxVM
                · exact (mem_sdiff.mp hb).2 hxVM
              · exact Finset.disjoint_left.mp (hM.2 h1 h2 hne) hx1 hx2
        have hle := hMopt (insert e0 M) hM'
        rw [Finset.card_insert_of_notMem he0not] at hle
        omega
      -- Step C: Augmenting-path lemma! For e = {b₁, b₂} ∈ M, if a₁ ∈ Unm touches b₁ and a₂ ∈ Unm touches b₂, then a₁ = a₂!
      have haug : ∀ e ∈ M, ∀ b₁ ∈ e, ∀ b₂ ∈ e, b₁ ≠ b₂ →
          ∀ a₁ ∈ Unm, ∀ a₂ ∈ Unm, SharesDom G a₁ b₁ → SharesDom G a₂ b₂ → a₁ = a₂ := by
        intro e heM b₁ hb1 b₂ hb2 hbne a₁ ha1 a₂ ha2 h1 h2
        by_contra hane
        let e1 : Finset V := {a₁, b₁}
        let e2 : Finset V := {a₂, b₂}
        let M' := insert e1 (insert e2 (M.erase e))
        have he1_not : e1 ∉ insert e2 (M.erase e) := by
          intro hm
          rcases mem_insert.mp hm with heq | hm2
          · have ha1in : a₁ ∈ e2 := heq ▸ (by simp [e1])
            simp only [e2, mem_insert, mem_singleton] at ha1in
            rcases ha1in with h | rfl
            · exact hane h
            · exact (mem_sdiff.mp ha1).2 (mem_biUnion.mpr ⟨e, heM, hb2⟩)
          · have ha1VM : a₁ ∈ VM := mem_biUnion.mpr ⟨e1, (mem_erase.mp hm2).2, by simp [e1]⟩
            exact (mem_sdiff.mp ha1).2 ha1VM
        have he2_not : e2 ∉ M.erase e := by
          intro hm2
          have ha2VM : a₂ ∈ VM := mem_biUnion.mpr ⟨e2, (mem_erase.mp hm2).2, by simp [e2]⟩
          exact (mem_sdiff.mp ha2).2 ha2VM
        have hM' : IsDomMatching G U M' := by
          constructor
          · intro f hf
            rcases mem_insert.mp hf with rfl | hf1
            · refine ⟨Finset.card_pair h1.1, ?_, let ⟨v, hv1, hv2⟩ := h1.2; ⟨v, ?_⟩⟩
              · intro x hx; simp only [e1, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact (mem_sdiff.mp ha1).1
                · exact (hM.1 e heM).2.1 hb1
              · intro x hx; simp only [e1, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_closedNbhdSet.mpr ⟨v, mem_singleton_self v, hv1⟩
                · exact mem_closedNbhdSet.mpr ⟨v, mem_singleton_self v, hv2⟩
            · rcases mem_insert.mp hf1 with rfl | hf2
              · refine ⟨Finset.card_pair h2.1, ?_, let ⟨v, hv1, hv2⟩ := h2.2; ⟨v, ?_⟩⟩
                · intro x hx; simp only [e2, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact (mem_sdiff.mp ha2).1
                  · exact (hM.1 e heM).2.1 hb2
                · intro x hx; simp only [e2, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact mem_closedNbhdSet.mpr ⟨v, mem_singleton_self v, hv1⟩
                  · exact mem_closedNbhdSet.mpr ⟨v, mem_singleton_self v, hv2⟩
              · exact hM.1 f (mem_erase.mp hf2).2
          · intro f₁ hf₁ f₂ hf₂ hne
            rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
            intro x hx1 hx2
            have helper : ∀ f ∈ M.erase e, x ∈ f → x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ b₁ ∧ x ≠ b₂ := by
              intro f hfm hxf
              have hfM : f ∈ M := (mem_erase.mp hfm).2
              have hfne : f ≠ e := (mem_erase.mp hfm).1
              have hxVM : x ∈ VM := mem_biUnion.mpr ⟨f, hfM, hxf⟩
              refine ⟨fun h => (mem_sdiff.mp ha1).2 (h ▸ hxVM),
                      fun h => (mem_sdiff.mp ha2).2 (h ▸ hxVM),
                      fun h => Finset.disjoint_left.mp (hM.2 hfM heM hfne) hxf (h ▸ hb1),
                      fun h => Finset.disjoint_left.mp (hM.2 hfM heM hfne) hxf (h ▸ hb2)⟩
            rcases mem_coe.mp hf₁ |> mem_insert.mp with rfl | h1'
            · rcases mem_coe.mp hf₂ |> mem_insert.mp with rfl | h2'
              · exact hne rfl
              · rcases mem_insert.mp h2' with rfl | h2''
                · simp only [e1, e2, mem_insert, mem_singleton] at hx1 hx2
                  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                  · exact hane h
                  · exact (mem_sdiff.mp ha1).2 (mem_biUnion.mpr ⟨e, heM, h ▸ hb2⟩)
                  · exact (mem_sdiff.mp ha2).2 (mem_biUnion.mpr ⟨e, heM, h ▸ hb1⟩)
                  · exact hbne h
                · have h4 := helper f₂ h2'' hx2
                  simp only [e1, mem_insert, mem_singleton] at hx1
                  rcases hx1 with rfl | rfl
                  · exact h4.1 rfl
                  · exact h4.2.2.1 rfl
            · rcases mem_insert.mp h1' with rfl | h1''
              · rcases mem_coe.mp hf₂ |> mem_insert.mp with rfl | h2'
                · simp only [e1, e2, mem_insert, mem_singleton] at hx1 hx2
                  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                  · exact hane h.symm
                  · exact (mem_sdiff.mp ha2).2 (mem_biUnion.mpr ⟨e, heM, h ▸ hb1⟩)
                  · exact (mem_sdiff.mp ha1).2 (mem_biUnion.mpr ⟨e, heM, h ▸ hb2⟩)
                  · exact hbne h.symm
                · rcases mem_insert.mp h2' with rfl | h2''
                  · exact hne rfl
                  · have h4 := helper f₂ h2'' hx2
                    simp only [e2, mem_insert, mem_singleton] at hx1
                    rcases hx1 with rfl | rfl
                    · exact h4.2.1 rfl
                    · exact h4.2.2.2 rfl
              · rcases mem_coe.mp hf₂ |> mem_insert.mp with rfl | h2'
                · have h4 := helper f₁ h1'' hx1
                  simp only [e1, mem_insert, mem_singleton] at hx2
                  rcases hx2 with rfl | rfl
                  · exact h4.1 rfl
                  · exact h4.2.2.1 rfl
                · rcases mem_insert.mp h2' with rfl | h2''
                  · have h4 := helper f₁ h1'' hx1
                    simp only [e2, mem_insert, mem_singleton] at hx2
                    rcases hx2 with rfl | rfl
                    · exact h4.2.1 rfl
                    · exact h4.2.2.2 rfl
                  · exact Finset.disjoint_left.mp (hM.2 (mem_erase.mp h1'').2 (mem_erase.mp h2'').2 hne) hx1 hx2
        have hle := hMopt M' hM'
        have hM'card : M'.card = M.card + 1 := by
          simp only [M', Finset.card_insert_of_notMem he1_not, Finset.card_insert_of_notMem he2_not,
            Finset.card_erase_of_mem heM]
          have hpos : 0 < M.card := Finset.card_pos.mpr ⟨e, heM⟩
          omega
        omega
      -- Step D: Construct the 2-packing function `w : V → ℕ` supported on U!
      let touched (b : V) : Prop := ∃ a ∈ Unm, SharesDom G a b
      let restored (e : Finset V) : Prop := ∀ b ∈ e, touched b
      let lowered (a : V) : Prop := ∃ e ∈ M, restored e ∧ ∀ b ∈ e, SharesDom G a b
      let w : V → ℕ := fun u =>
        if u ∈ Unm then (if lowered u then 1 else 2)
        else if hu : u ∈ VM then
          (if (∃ e ∈ M, u ∈ e ∧ restored e) ∨ ¬ touched u then 1 else 0)
        else 0
      -- Verify IsTwoPackingOn G U w.
      have hw_on : IsTwoPackingOn G U w := by
        constructor
        · intro v
          have hsub : ∑ u ∈ closedNbhd G v, w u = ∑ u ∈ U ∩ closedNbhd G v, w u := by
            symm
            apply Finset.sum_subset Finset.inter_subset_right
            intro u _ huNot
            have huNotU : u ∉ U := fun hu => huNot (mem_inter.mpr ⟨hu, ‹_›⟩)
            have h1 : u ∉ Unm := fun h => huNotU (mem_sdiff.mp h).1
            have h2 : u ∉ VM := fun h => huNotU (hVMsub h)
            simp [w, h1, h2]
          rw [hsub]
          have hle2 := hdeg2 v
          have hw_le2 : ∀ u, w u ≤ 2 := by
            intro u; simp only [w]; split_ifs <;> omega
          by_cases h0 : (U ∩ closedNbhd G v).card ≤ 1
          · calc ∑ u ∈ U ∩ closedNbhd G v, w u ≤ ∑ _u ∈ U ∩ closedNbhd G v, 2 :=
                Finset.sum_le_sum fun u _ => hw_le2 u
              _ = 2 * (U ∩ closedNbhd G v).card := by simp [mul_comm]
              _ ≤ 2 := by omega
          · have h2eq : (U ∩ closedNbhd G v).card = 2 := by omega
            rcases Finset.card_eq_two.mp h2eq with ⟨x, y, hxy, heq⟩
            rw [heq, Finset.sum_pair hxy]
            have hxIn : x ∈ U ∩ closedNbhd G v := by rw [heq]; simp
            have hyIn : y ∈ U ∩ closedNbhd G v := by rw [heq]; simp
            have hxU : x ∈ U := (mem_inter.mp hxIn).1
            have hxN : x ∈ closedNbhd G v := (mem_inter.mp hxIn).2
            have hyU : y ∈ U := (mem_inter.mp hyIn).1
            have hyN : y ∈ closedNbhd G v := (mem_inter.mp hyIn).2
            have hsh : SharesDom G x y := ⟨hxy, v, hxN, hyN⟩
            by_cases hxUnm : x ∈ Unm <;> by_cases hyUnm : y ∈ Unm
            · exact absurd hsh (hunm_indep x hxUnm y hyUnm)
            · -- x ∈ Unm, y ∈ VM
              have hyVM : y ∈ VM := by
                by_contra h; exact hyUnm (mem_sdiff.mpr ⟨hyU, h⟩)
              have hytouch : touched y := ⟨x, hxUnm, hsh⟩
              by_cases hres : ∃ e ∈ M, y ∈ e ∧ restored e
              · rcases hres with ⟨e, heM, hye, herest⟩
                have hxlow : lowered x := by
                  refine ⟨e, heM, herest, ?_⟩
                  obtain ⟨y', hy'e, hyne, heeq⟩ := exists_other_of_card_two (hM.1 e heM).1 hye
                  obtain ⟨a', ha'Unm, ha'sh⟩ := herest y' hy'e
                  have hxa' : x = a' := haug e heM y hye y' hy'e hyne x hxUnm a' ha'Unm hsh ha'sh
                  intro b hb
                  rw [heeq] at hb; simp only [mem_insert, mem_singleton] at hb
                  rcases hb with rfl | rfl
                  · exact hsh
                  · exact hxa' ▸ ha'sh
                have hwx : w x = 1 := by simp [w, hxUnm, hxlow]
                have hwy : w y = 1 := by
                  simp only [w, hyUnm, ite_false, hyVM, dite_true]
                  rw [if_pos (Or.inl ⟨e, heM, hye, herest⟩)]
                omega
              · have hwy : w y = 0 := by simp [w, hyUnm, hyVM, hres, hytouch]
                have hwx := hw_le2 x
                omega
            · -- x ∈ VM, y ∈ Unm (symmetric)
              have hxVM : x ∈ VM := by
                by_contra h; exact hxUnm (mem_sdiff.mpr ⟨hxU, h⟩)
              have hxtouch : touched x := ⟨y, hyUnm, hsh.symm⟩
              by_cases hres : ∃ e ∈ M, x ∈ e ∧ restored e
              · rcases hres with ⟨e, heM, hxe, herest⟩
                have hylow : lowered y := by
                  refine ⟨e, heM, herest, ?_⟩
                  obtain ⟨x', hx'e, hxne, heeq⟩ := exists_other_of_card_two (hM.1 e heM).1 hxe
                  obtain ⟨a', ha'Unm, ha'sh⟩ := herest x' hx'e
                  have hya' : y = a' := haug e heM x hxe x' hx'e hxne y hyUnm a' ha'Unm hsh.symm ha'sh
                  intro b hb
                  rw [heeq] at hb; simp only [mem_insert, mem_singleton] at hb
                  rcases hb with rfl | rfl
                  · exact hsh.symm
                  · exact hya' ▸ ha'sh
                have hwx : w x = 1 := by
                  simp only [w, hxUnm, ite_false, hxVM, dite_true]
                  rw [if_pos (Or.inl ⟨e, heM, hxe, herest⟩)]
                have hwy : w y = 1 := by simp [w, hyUnm, hylow]
                omega
              · have hwx : w x = 0 := by simp [w, hxUnm, hxVM, hres, hxtouch]
                have hwy := hw_le2 y
                omega
            · -- Both x, y ∈ VM
              have hwx : w x ≤ 1 := by simp only [w, hxUnm, ite_false]; split_ifs <;> omega
              have hwy : w y ≤ 1 := by simp only [w, hyUnm, ite_false]; split_ifs <;> omega
              omega
        · intro u hu
          have h1 : u ∉ Unm := fun h => hu (mem_sdiff.mp h).1
          have h2 : u ∉ VM := fun h => hu (hVMsub h)
          simp [w, h1, h2]
      -- Step E: Bound ∑ u ∈ U, w u ≥ 2 * U.card - 3 * M.card!
      let M_rest := M.filter (fun e => restored e)
      let Unm_low := Unm.filter (fun a => lowered a)
      -- Each lowered a ∈ Unm_low has at least one restored e ∈ M_rest, and each restored e determines a uniquely!
      have hlow_le_rest : Unm_low.card ≤ M_rest.card := by
        -- Define f : M_rest → V sending each restored e to its unique common unmatched neighbor!
        have hex : ∀ e ∈ M_rest, ∃ a ∈ Unm, ∀ b ∈ e, SharesDom G a b := by
          intro e he
          have heM : e ∈ M := (mem_filter.mp he).1
          have hre : restored e := (mem_filter.mp he).2
          rcases Finset.card_eq_two.mp (hM.1 e heM).1 with ⟨b₁, b₂, hbne, heeq⟩
          obtain ⟨a₁, ha1, h1⟩ := hre b₁ (heeq ▸ by simp)
          obtain ⟨a₂, ha2, h2⟩ := hre b₂ (heeq ▸ by simp)
          have haeq : a₁ = a₂ := haug e heM b₁ (heeq ▸ by simp) b₂ (heeq ▸ by simp) hbne a₁ ha1 a₂ ha2 h1 h2
          refine ⟨a₁, ha1, fun b hb => ?_⟩
          rw [heeq] at hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact h1
          · exact haeq ▸ h2
        -- Show Unm_low ⊆ M_rest.image (fun e => if h : e ∈ M_rest then Classical.choose (hex e h) else ...)
        by_cases hlow_emp : Unm_low = ∅
        · rw [hlow_emp]; simp
        · obtain ⟨a0, _⟩ := Finset.nonempty_iff_ne_empty.mpr hlow_emp
          let pickA : Finset V → V := fun e =>
            if he : e ∈ M_rest then Classical.choose (hex e he) else a0
          have hsub : Unm_low ⊆ M_rest.image pickA := by
            intro a ha
            have haUnm : a ∈ Unm := (mem_filter.mp ha).1
            obtain ⟨e, heM, hre, hall⟩ := (mem_filter.mp ha).2
            have heR : e ∈ M_rest := mem_filter.mpr ⟨heM, hre⟩
            refine mem_image.mpr ⟨e, heR, ?_⟩
            simp only [pickA, heR, dite_true]
            have hspec := Classical.choose_spec (hex e heR)
            rcases Finset.card_eq_two.mp (hM.1 e heM).1 with ⟨b₁, b₂, hbne, heeq⟩
            exact haug e heM b₁ (heeq ▸ by simp) b₂ (heeq ▸ by simp) hbne
              _ hspec.1 a haUnm (hspec.2 b₁ (heeq ▸ by simp)) (hall b₂ (heeq ▸ by simp))
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
      -- Compute ∑ u ∈ Unm, w u = 2 * Unm.card - Unm_low.card.
      have hsum_Unm : ∑ u ∈ Unm, w u + Unm_low.card = 2 * Unm.card := by
        have hpart : ∑ u ∈ Unm, w u = ∑ u ∈ Unm_low, w u + ∑ u ∈ Unm \ Unm_low, w u := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]
          congr 1; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
        have h1 : ∑ u ∈ Unm_low, w u = Unm_low.card := by
          have : ∀ u ∈ Unm_low, w u = 1 := fun u hu => by
            have h1 := (mem_filter.mp hu).1; have h2 := (mem_filter.mp hu).2
            simp [w, h1, h2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        have h2 : ∑ u ∈ Unm \ Unm_low, w u = 2 * (Unm.card - Unm_low.card) := by
          have : ∀ u ∈ Unm \ Unm_low, w u = 2 := fun u hu => by
            have h1 := (mem_sdiff.mp hu).1
            have h2 : ¬ lowered u := fun hl => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨h1, hl⟩)
            simp [w, h1, h2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm,
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        have hle : Unm_low.card ≤ Unm.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      -- Compute ∑ u ∈ VM, w u ≥ M.card + M_rest.card.
      have hsum_VM : M.card + M_rest.card ≤ ∑ u ∈ VM, w u := by
        rw [Finset.sum_biUnion hM.2]
        simp only [id_eq]
        have hedge : ∀ e ∈ M, (if restored e then 2 else 1) ≤ ∑ b ∈ e, w b := by
          intro e heM
          rcases Finset.card_eq_two.mp (hM.1 e heM).1 with ⟨b₁, b₂, hbne, heeq⟩
          have hb1VM : b₁ ∈ VM := mem_biUnion.mpr ⟨e, heM, heeq ▸ by simp⟩
          have hb2VM : b₂ ∈ VM := mem_biUnion.mpr ⟨e, heM, heeq ▸ by simp⟩
          have hb1nU : b₁ ∉ Unm := fun h => (mem_sdiff.mp h).2 hb1VM
          have hb2nU : b₂ ∉ Unm := fun h => (mem_sdiff.mp h).2 hb2VM
          by_cases hre : restored e
          · have h1 : w b₁ = 1 := by
              simp only [w, hb1nU, ite_false, hb1VM, dite_true]
              rw [if_pos (Or.inl ⟨e, heM, heeq ▸ by simp, hre⟩)]
            have h2 : w b₂ = 1 := by
              simp only [w, hb2nU, ite_false, hb2VM, dite_true]
              rw [if_pos (Or.inl ⟨e, heM, heeq ▸ by simp, hre⟩)]
            rw [if_pos hre, heeq, Finset.sum_pair hbne, h1, h2]
          · -- Not restored: at least one of b₁, b₂ is NOT touched!
            have hnt : ¬ touched b₁ ∨ ¬ touched b₂ := by
              by_contra hboth
              push Not at hboth
              apply hre
              intro b hb
              rw [heeq] at hb; simp only [mem_insert, mem_singleton] at hb
              rcases hb with rfl | rfl
              · exact hboth.1
              · exact hboth.2
            rw [if_neg hre, heeq, Finset.sum_pair hbne]
            rcases hnt with hnt1 | hnt2
            · have h1 : w b₁ = 1 := by
                simp only [w, hb1nU, ite_false, hb1VM, dite_true]
                rw [if_pos (Or.inr hnt1)]
              omega
            · have h2 : w b₂ = 1 := by
                simp only [w, hb2nU, ite_false, hb2VM, dite_true]
                rw [if_pos (Or.inr hnt2)]
              omega
        have hsum_le : ∑ e ∈ M, (if restored e then 2 else 1) ≤ ∑ e ∈ M, ∑ b ∈ e, w b :=
          Finset.sum_le_sum hedge
        have hlhs : ∑ e ∈ M, (if restored e then 2 else 1) = M.card + M_rest.card := by
          have h1 : ∀ e ∈ M, (if restored e then 2 else 1) = 1 + (if restored e then 1 else 0) := by
            intro e _; split_ifs <;> omega
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        omega
      -- Combine ∑ u ∈ U, w u = ∑ u ∈ Unm, w u + ∑ u ∈ VM, w u!
      have hsum_U : ∑ u ∈ U, w u = ∑ u ∈ Unm, w u + ∑ u ∈ VM, w u := by
        rw [← Finset.sum_union (Finset.sdiff_disjoint)]
        congr 1; exact (Finset.sdiff_union_of_subset hVMsub).symm
      have hrho := sum_le_rho2Set hw_on
      omega

/-- **Eq. (2) of `codex_round4.md`:**
`6 * γ_G(U) ≤ 2 * |U| + ρ₂(G) + 3 * ρ(G)`.
Proof: remove triples sharing a dominator until remainder `T` has `|T ∩ N[v]| ≤ 2` everywhere;
then `T` itself is a 2-packing (`|T| ≤ ρ₂(G)`), and `2 * γ(T) ≤ |T| + ρ(T)` gives
`6 * γ(T) ≤ 3 * |T| + 3 * ρ(G) ≤ 2 * |T| + ρ₂(G) + 3 * ρ(G)`! -/
theorem six_mul_gammaSet_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    6 * gammaSet G U ≤ 2 * U.card + rho2 G + 3 * rho G := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    by_cases htriple : ∃ v : V, 3 ≤ (U ∩ closedNbhd G v).card
    · obtain ⟨v, hv⟩ := htriple
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hv
      have hTU : T ⊆ U := hTsub.trans Finset.inter_subset_left
      have hTN : T ⊆ closedNbhd G v := hTsub.trans Finset.inter_subset_right
      set U' := U \ T
      have hU'card : U'.card = U.card - 3 := by
        rw [Finset.card_sdiff_of_subset hTU, hTcard]
      have h3le : 3 ≤ U.card := by have := Finset.card_le_card hTU; omega
      have hih := ih U'.card (by omega) U' rfl
      obtain ⟨M', hM'cov, hM'card⟩ := exists_min_cover G U'
      have hcovU : Covers G (insert v M') U := by
        intro u hu
        by_cases huT : u ∈ T
        · exact mem_closedNbhdSet.mpr ⟨v, mem_insert_self v M', hTN huT⟩
        · rcases mem_closedNbhdSet.mp (hM'cov (mem_sdiff.mpr ⟨hu, huT⟩)) with ⟨m, hm, hum⟩
          exact mem_closedNbhdSet.mpr ⟨m, mem_insert_of_mem hm, hum⟩
      have hgam : gammaSet G U ≤ 1 + gammaSet G U' := by
        have := gammaSet_le_card hcovU
        have := Finset.card_insert_le v M'
        omega
      omega
    · push Not at htriple
      have hdeg2 : ∀ v : V, (U ∩ closedNbhd G v).card ≤ 2 := fun v => Nat.lt_succ_iff.mp (htriple v)
      -- Indicator of U is a 2-packing on univ!
      let w : V → ℕ := fun u => if u ∈ U then 1 else 0
      have hw : IsTwoPackingOn G Finset.univ w := by
        refine ⟨fun v => ?_, fun _ h => absurd (mem_univ _) h⟩
        have : ∑ u ∈ closedNbhd G v, w u = (U ∩ closedNbhd G v).card := by
          simp only [w, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext u; simp [and_comm]
        rw [this]; exact hdeg2 v
      have hU_le_rho2 : U.card ≤ rho2 G := by
        have hsum : ∑ u ∈ Finset.univ, w u = U.card := by
          simp [w]
        rw [← hsum]
        exact sum_le_rho2Set hw
      have h2g := two_mul_gammaSet_le G U
      have hrho : rhoSet G U ≤ rho G := by
        obtain ⟨P, _, hPpack, hPcard⟩ := exists_max_packing G U
        rw [← hPcard]
        exact card_le_rhoSet (subset_univ P) hPpack
      omega

end TwoPacking

end Vizing
