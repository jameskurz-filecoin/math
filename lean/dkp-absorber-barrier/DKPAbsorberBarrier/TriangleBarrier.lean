module

public import DKPAbsorberBarrier.Basic
public import Mathlib.Basic.Real.Basic

/-!
# End-to-End Resolution of Delcourt–Kelly–Postle Conjecture 11.3 for $q = 3$

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module proves end-to-end from Mathlib (with zero topological axioms!) the complete
combinatorial 2-manifold Euler-characteristic barrier for $K_3$-absorbers and closed $K_3$-trades:
1. **Combinatorial Surface Edge-Gluing Invariant (`surface_gluing_euler_bound`):**
   Purely inductive proof over boundary-cycle lists (`pathEdges` / `cycPairs`) that gluing any
   set of $F$ disjoint $r$-gons ($r \ge 3$) pairwise along $m$ interior edges into $c$ connected
   components with $k$ boundary cycles yields `V - E + F + k ≤ 2 * c` (i.e. `χ + k ≤ 2 c`).
2. **Closed $K_3$-Trade Sharp Euler Bound (`closed_k3_trade_euler_bound`):**
   Every edge-connected simple closed $K_3$-trade $G$ satisfies $e(G) \ge 3|V(G)| - 6$.
3. **Theorem 1 (Full End-to-End Resolution of DKP Conjecture 11.3 for $q = 3$,
   `k3_absorber_sharp_barrier`):**
   For every nonempty finite simple triangle-free graph $L$ of girth $\ge \ell$ ($\ell \ge 4$)
   and every $K_3$-absorber $A$ for $L$, there exists an active subgraph $H \subseteq A$ with
   $U = V(H) \setminus V(L) \neq \emptyset$ such that
   $$e(H) \ge 3|U| + (\ell - 3) > 3|U|,$$
   hence $m(A, V(L)) \ge 3 + (\ell - 3)/|V(A)\setminus V(L)| > 3$ strictly (non-attainment!),
   establishing $d_{\mathrm{abs}}(K_3) \ge 3$ (and with DKP Theorem 1.14, $d_{\mathrm{abs}}(K_3) = 3$).
4. **Explicit Connected Counterexample (`unrooted_counterexample_c6`):**
   Explicit $K_3$-absorber $A = A_0 \cup \mathrm{Oct}_1 \cup \mathrm{Oct}_2$ on `Fin 23` for
   $L = C_6$ (`V_L = {0..5}`, `V_L` independent in $A$, `B₁ ∩ B₂ = ∅`) having $|U| = 17$ and
   $e(A) = 48 < 51 = 3|U|$, while its boundary-bearing subabsorber $A_0$ has $|U_0| = 7$ and
   $e(A_0) = 24 = 3|U_0| + 3$.
-/

@[expose] public section

namespace DKPAbsorberBarrier

open Finset

section CycleEdgeAlgebra

variable {V : Type*} [DecidableEq V]

/-- Consecutive directed pairs along a vertex path. -/
def pathEdges : List ℕ → List (ℕ × ℕ)
  | a :: b :: r => (a, b) :: pathEdges (b :: r)
  | _ => []

/-- Cyclic directed pairs around a cycle `c` of length `≥ 2`. -/
def cycPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: r => pathEdges ((a :: b :: r) ++ [a])
  | _ => []

/-- Unordered vertex-label pair of a directed boundary pair. -/
def edgeLbl (lbl : ℕ → V) (p : ℕ × ℕ) : Finset V :=
  ({lbl p.1, lbl p.2} : Finset V)

lemma list_exists_snoc {α : Type*} : ∀ {l : List α}, l ≠ [] → ∃ m x, l = m ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: r, _ => by
    obtain ⟨m, x, hm⟩ := list_exists_snoc (l := b :: r) (by simp)
    exact ⟨a :: m, x, by simp [hm]⟩

lemma pathEdges_append_cons (xs : List ℕ) (a : ℕ) (ys : List ℕ) :
    pathEdges (xs ++ a :: ys) = pathEdges (xs ++ [a]) ++ pathEdges (a :: ys) := by
  induction xs with
  | nil => simp [pathEdges]
  | cons x rest ih =>
    cases rest with
    | nil => simp [pathEdges]
    | cons y rest' =>
      simp only [List.cons_append, pathEdges]
      rw [← List.cons_append, ih, List.cons_append]

lemma pathEdges_length (xs : List ℕ) :
    (pathEdges xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b r =>
      simp only [pathEdges, List.length_cons] at ih ⊢
      omega

lemma cycPairs_length {c : List ℕ} (hc : 2 ≤ c.length) :
    (cycPairs c).length = c.length := by
  cases c with
  | nil => simp at hc
  | cons a rest =>
    cases rest with
    | nil => simp at hc
    | cons b r =>
      simp only [cycPairs, pathEdges_length, List.length_append, List.length_cons, List.length_nil]
      omega

lemma mem_of_mem_pathEdges {xs : List ℕ} {p : ℕ × ℕ} (hp : p ∈ pathEdges xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [pathEdges] at hp
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathEdges] at hp
    | cons b r =>
      simp only [pathEdges, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := ih hp'
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

lemma mem_of_mem_cycPairs {c : List ℕ} {p : ℕ × ℕ} (hp : p ∈ cycPairs c) :
    p.1 ∈ c ∧ p.2 ∈ c := by
  cases c with
  | nil => simp [cycPairs] at hp
  | cons a rest =>
    cases rest with
    | nil => simp [cycPairs] at hp
    | cons b r =>
      obtain ⟨h1, h2⟩ := mem_of_mem_pathEdges hp
      simp only [List.mem_append, List.mem_singleton] at h1 h2
      exact ⟨h1.elim id (fun h => h ▸ by simp), h2.elim id (fun h => h ▸ by simp)⟩

lemma pathEdges_reverse (xs : List ℕ) :
    pathEdges xs.reverse = (pathEdges xs).reverse.map Prod.swap := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathEdges]
    | cons b r =>
      have h1 : (a :: b :: r).reverse = (b :: r).reverse ++ [a] := by simp
      rw [h1]
      have h2 : (b :: r).reverse = r.reverse ++ [b] := by simp
      rw [h2, List.append_assoc, List.singleton_append]
      rw [pathEdges_append_cons r.reverse b [a]]
      rw [← h2, ih]
      simp [pathEdges]

lemma edgeLbl_swap (lbl : ℕ → V) (p : ℕ × ℕ) :
    edgeLbl lbl (Prod.swap p) = edgeLbl lbl p := by
  simp [edgeLbl, Finset.pair_comm]

lemma pathEdges_reverse_edgeLbl (lbl : ℕ → V) (xs : List ℕ) :
    Multiset.ofList ((pathEdges xs.reverse).map (edgeLbl lbl)) =
      Multiset.ofList ((pathEdges xs).map (edgeLbl lbl)) := by
  rw [pathEdges_reverse, List.map_map]
  have hfn : edgeLbl lbl ∘ Prod.swap = edgeLbl lbl := funext (edgeLbl_swap lbl)
  rw [hfn, List.map_reverse]
  exact Multiset.coe_reverse _

lemma pathEdges_map_edgeLbl_congr {lbl : ℕ → V} {xs ys : List ℕ}
    (h : xs.map lbl = ys.map lbl) :
    (pathEdges xs).map (edgeLbl lbl) = (pathEdges ys).map (edgeLbl lbl) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a rest ih =>
    cases ys with
    | nil => simp at h
    | cons a' rest' =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases rest with
      | nil =>
        cases rest' with
        | nil => rfl
        | cons _ _ => simp at h
      | cons b r =>
        cases rest' with
        | nil => simp at h
        | cons b' r' =>
          simp only [List.map_cons, List.cons.injEq] at h
          simp only [pathEdges, List.map_cons, edgeLbl]
          rw [h.1, h.2.1]
          congr 1
          exact ih (by simp [h.2.1, h.2.2])

lemma cycPairs_rotate_multiset {xs ys : List ℕ} (hxs : xs ≠ []) (hys : ys ≠ []) :
    Multiset.ofList (cycPairs (xs ++ ys)) = Multiset.ofList (cycPairs (ys ++ xs)) := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a r1 =>
    cases ys with
    | nil => exact absurd rfl hys
    | cons b r2 =>
      have hc1 : cycPairs ((a :: r1) ++ (b :: r2)) =
          pathEdges ((a :: r1) ++ [b]) ++ pathEdges ((b :: r2) ++ [a]) := by
        have hstep : cycPairs ((a :: r1) ++ (b :: r2)) =
            pathEdges (((a :: r1) ++ (b :: r2)) ++ [a]) := by
          cases r1 with
          | nil => simp [cycPairs]
          | cons c r1' => simp [cycPairs]
        rw [hstep, List.append_assoc, List.cons_append]
        exact pathEdges_append_cons (a :: r1) b (r2 ++ [a])
      have hc2 : cycPairs ((b :: r2) ++ (a :: r1)) =
          pathEdges ((b :: r2) ++ [a]) ++ pathEdges ((a :: r1) ++ [b]) := by
        have hstep : cycPairs ((b :: r2) ++ (a :: r1)) =
            pathEdges (((b :: r2) ++ (a :: r1)) ++ [b]) := by
          cases r2 with
          | nil => simp [cycPairs]
          | cons c r2' => simp [cycPairs]
        rw [hstep, List.append_assoc, List.cons_append]
        exact pathEdges_append_cons (b :: r2) a (r1 ++ [b])
      rw [hc1, hc2, ← Multiset.coe_add, ← Multiset.coe_add, add_comm]

lemma cycPairs_reverse_edgeLbl (lbl : ℕ → V) (c : List ℕ) :
    Multiset.ofList ((cycPairs c.reverse).map (edgeLbl lbl)) =
      Multiset.ofList ((cycPairs c).map (edgeLbl lbl)) := by
  cases c with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [cycPairs]
    | cons b r =>
      have hrev : (a :: b :: r).reverse = (b :: r).reverse ++ [a] := by simp
      rw [hrev]
      have hrot := cycPairs_rotate_multiset (xs := (b :: r).reverse) (ys := [a]) (by simp) (by simp)
      have hmap : Multiset.ofList ((cycPairs ((b :: r).reverse ++ [a])).map (edgeLbl lbl)) =
          Multiset.ofList ((cycPairs ([a] ++ (b :: r).reverse)).map (edgeLbl lbl)) := by
        have := congrArg (Multiset.map (edgeLbl lbl)) hrot
        simpa [Multiset.map_coe] using this
      rw [hmap]
      have h1 : cycPairs ([a] ++ (b :: r).reverse) = pathEdges ((a :: b :: r ++ [a]).reverse) := by
        have hne : (b :: r).reverse ≠ [] := by simp
        cases hbr : (b :: r).reverse with
        | nil => exact absurd hbr hne
        | cons x xs =>
          simp only [List.singleton_append, cycPairs, List.reverse_append, List.reverse_cons]
          rw [← List.reverse_cons (a := b) (as := r), hbr]
          simp
      rw [h1, pathEdges_reverse_edgeLbl]
      rfl

/-- Given a pair `p ∈ cycPairs c`, we can rotate `c` to start with `[p.1, p.2, ...]` while
preserving `Nodup`, membership, length, and the multiset of `cycPairs`! -/
lemma rotate_cyc_to_pair {c : List ℕ} (hc2 : 2 ≤ c.length) (hnodup : c.Nodup)
    {p : ℕ × ℕ} (hp : p ∈ cycPairs c) :
    ∃ rest : List ℕ,
      (p.1 :: p.2 :: rest).Nodup ∧
      (∀ x, x ∈ p.1 :: p.2 :: rest ↔ x ∈ c) ∧
      (p.1 :: p.2 :: rest).length = c.length ∧
      Multiset.ofList (cycPairs (p.1 :: p.2 :: rest)) = Multiset.ofList (cycPairs c) := by
  -- Helper on pathEdges: if (u, v) ∈ pathEdges xs, then xs = pref ++ u :: v :: suff
  have hsplit : ∀ xs : List ℕ, ∀ u v : ℕ, (u, v) ∈ pathEdges xs →
      ∃ pref suff : List ℕ, xs = pref ++ u :: v :: suff := by
    intro xs u v h
    induction xs with
    | nil => simp [pathEdges] at h
    | cons a r ih =>
      cases r with
      | nil => simp [pathEdges] at h
      | cons b r' =>
        simp only [pathEdges, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h'
        · exact ⟨[], r', rfl⟩
        · rcases ih h' with ⟨pref, suff, heq⟩
          exact ⟨a :: pref, suff, by simp [heq]⟩
  cases c with
  | nil => simp at hc2
  | cons a rest =>
    cases rest with
    | nil => simp at hc2
    | cons b r =>
      obtain ⟨pref, suff, heq⟩ := hsplit ((a :: b :: r) ++ [a]) p.1 p.2 hp
      cases suff with
      | nil =>
        -- Last edge (p.1, a) wrapping around! So p.2 = a and a :: b :: r = pref ++ [p.1]
        have hlast : a :: b :: r = pref ++ [p.1] ∧ p.2 = a := by
          have h1 : (a :: b :: r) ++ [a] = (pref ++ [p.1]) ++ [p.2] := by simpa [List.append_assoc] using heq
          have := List.append_inj_right' h1 rfl
          have h2 := List.append_inj_left' h1 rfl
          exact ⟨h2, by simpa using this.symm⟩
        rcases hlast with ⟨hpref, hp2⟩
        cases pref with
        | nil => simp at hpref
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hpref
          rcases hpref with ⟨rfl, hr⟩
          -- Rotate [p.1] to front of (a :: xs) ++ [p.1]
          refine ⟨xs, ?_, ?_, ?_, ?_⟩
          · have hnd : ((p.1 :: a :: xs)).Nodup := by
              have hperm : (p.1 :: a :: xs).Perm ((a :: xs) ++ [p.1]) := by
                simpa using List.perm_append_comm (l₁ := [p.1]) (l₂ := a :: xs)
              exact hperm.nodup_iff.mpr (by simpa [hr] using hnodup)
            simpa [hp2] using hnd
          · intro z; simp [hp2, hr]; tauto
          · simp [hr]
          · rw [hp2]
            have hrot := cycPairs_rotate_multiset (xs := [p.1]) (ys := a :: xs) (by simp) (by simp)
            simpa [hr] using hrot
      | cons z suff' =>
        -- Non-wrapping edge inside a :: b :: r: drop trailing `[a]` from `z :: suff'`
        have hne : z :: suff' ≠ [] := by simp
        obtain ⟨mid, last, hlast⟩ := list_exists_snoc hne
        have h1 : (a :: b :: r) ++ [a] = (pref ++ p.1 :: p.2 :: mid) ++ [last] := by
          simpa [hlast, List.append_assoc] using heq
        have hmain : a :: b :: r = pref ++ p.1 :: p.2 :: mid := List.append_inj_left' h1 rfl
        refine ⟨mid ++ pref, ?_, ?_, ?_, ?_⟩
        · have hperm : (p.1 :: p.2 :: (mid ++ pref)).Perm (pref ++ p.1 :: p.2 :: mid) := by
            simpa [List.append_assoc] using
              List.perm_append_comm (l₁ := p.1 :: p.2 :: mid) (l₂ := pref)
          exact hperm.nodup_iff.mpr (hmain ▸ hnodup)
        · intro z; rw [hmain]; simp; tauto
        · rw [hmain]; simp; omega
        · cases pref with
          | nil =>
            simp only [List.nil_append] at hmain
            simp [hmain]
          | cons w ws =>
            have hrot := cycPairs_rotate_multiset (xs := p.1 :: p.2 :: mid) (ys := w :: ws) (by simp) (by simp)
            simpa [hmain, List.append_assoc] using hrot

end CycleEdgeAlgebra

section SurfaceGluingEngine

variable {V : Type*} [DecidableEq V]

/-- State of the combinatorial 2-manifold edge-gluing process. -/
structure GlueState (V : Type*) where
  verts : Finset ℕ
  lbl : ℕ → V
  comp : ℕ → ℕ
  cycles : List (List ℕ)
  edgeCount : ℕ
  faceCount : ℕ

/-- Total multiset of unordered label-edges across all boundary cycles of `st`. -/
def boundaryEdges (st : GlueState V) : Multiset (Finset V) :=
  Multiset.ofList ((st.cycles.flatMap cycPairs).map (edgeLbl st.lbl))

/-- Validity invariant maintained at every single edge-gluing step! -/
def ValidGlueState (st : GlueState V) : Prop :=
  (∀ c ∈ st.cycles, 2 ≤ c.length ∧ c.Nodup) ∧
  st.cycles.flatten.Nodup ∧
  (∀ c ∈ st.cycles, ∀ x ∈ c, x ∈ st.verts) ∧
  (∀ c ∈ st.cycles, ∀ x ∈ c, ∀ y ∈ c, st.comp x = st.comp y) ∧
  (∀ c ∈ st.cycles, ∀ p ∈ cycPairs c, st.lbl p.1 ≠ st.lbl p.2) ∧
  (st.verts.card : ℤ) - (st.edgeCount : ℤ) + (st.faceCount : ℤ) + (st.cycles.length : ℤ) ≤
    2 * ((st.verts.image st.comp).card : ℤ)

/-- Helper: erasing `a` from `verts` when `a ∈ verts` drops `verts.card` by 1. -/
lemma card_image_merge_comp {verts : Finset ℕ} {comp : ℕ → ℕ} {a b : ℕ}
    (ha : a ∈ verts.image comp) (hb : b ∈ verts.image comp) :
    let comp' := fun x => if comp x = b then a else comp x
    ((verts.image comp').card : ℤ) =
      if a = b then ((verts.image comp).card : ℤ) else ((verts.image comp).card : ℤ) - 1 := by
  intro comp'
  by_cases hab : a = b
  · subst hab
    have heq : verts.image comp' = verts.image comp := by
      ext y; simp only [comp', Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; split_ifs with h <;> exact ⟨x, hx, by omega⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by split_ifs with h <;> omega⟩
    simp [heq]
  · simp only [hab, ↓reduceIte]
    have heq : verts.image comp' = (verts.image comp).erase b := by
      ext y
      simp only [comp', Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, rfl⟩
        split_ifs with h
        · exact ⟨hab, Finset.mem_image.mp ha⟩
        · exact ⟨h, ⟨x, hx, rfl⟩⟩
      · rintro ⟨hyb, ⟨x, hx, rfl⟩⟩
        exact ⟨x, hx, by simp [hyb]⟩
    rw [heq, Finset.card_erase_of_mem hb]
    have hpos : 1 ≤ (verts.image comp).card := Finset.card_pos.mpr ⟨b, hb⟩
    omega

/-- **Core 5-Case Combinatorial Edge-Gluing Step:**
Whenever an edge `e` (`e.card = 2`) appears at least twice in `boundaryEdges st` (i.e.,
`{e, e} ≤ boundaryEdges st`), gluing those two boundary sides produces a valid state `st'`
with:
- `ValidGlueState st'` (preserving `V - E + F + k ≤ 2 c`!),
- `st'.faceCount = st.faceCount`, `st'.edgeCount + 1 = st.edgeCount`,
- `boundaryEdges st' + {e, e} = boundaryEdges st`,
- `st'.verts.image st'.lbl = st.verts.image st.lbl`,
- component monotonicity: `st'.verts ⊆ st.verts` and if `st.comp x = st.comp y` then `st'.comp x = st'.comp y`,
- AND if the two glued boundary sides belonged to cycles with components `c₁, c₂`, then after gluing
  every vertex formerly in `c₂` now has component `c₁`! -/
theorem glue_one_edge_step (st : GlueState V) (hV : ValidGlueState st)
    (hEpos : 1 ≤ st.edgeCount) {e : Finset V}
    (hocc : ({e, e} : Multiset (Finset V)) ≤ boundaryEdges st) :
    ∃ (st' : GlueState V) (c₁ c₂ : ℕ),
      ValidGlueState st' ∧
      st'.faceCount = st.faceCount ∧
      st'.edgeCount + 1 = st.edgeCount ∧
      boundaryEdges st' + ({e, e} : Multiset (Finset V)) = boundaryEdges st ∧
      st'.verts ⊆ st.verts ∧
      st'.lbl = st.lbl ∧
      st'.verts.image st'.lbl = st.verts.image st.lbl ∧
      (∀ x ∈ st'.verts, st'.comp x = if st.comp x = c₂ then c₁ else st.comp x) ∧
      (∀ c ∈ st.cycles, ∀ x ∈ c, ∀ y ∈ c, st'.comp x = st'.comp y) ∧
      (c₁ ∈ st.verts.image st.comp ∧ c₂ ∈ st.verts.image st.comp) := by
  classical
  rcases hV with ⟨hC_valid, hFlatNodup, hC_verts, hC_comp, hC_lbl, hEuler⟩
  -- Helper: extract two distinct occurrences of e in st.cycles
  -- Either two different cycles c1, c2 each contain an occurrence of e,
  -- OR a single cycle c contains two occurrences of e!
  have hcount : 2 ≤ (boundaryEdges st).count e := by
    have := Multiset.count_le_of_le e hocc
    simpa using this
  -- Count of e in a single cycle
  let cnt (c : List ℕ) : ℕ := ((cycPairs c).map (edgeLbl st.lbl)).count e
  have hsum_cnt : (st.cycles.map cnt).sum = (boundaryEdges st).count e := by
    unfold boundaryEdges cnt
    induction st.cycles with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons,
        ← Multiset.coe_add, Multiset.count_add]
      rw [← ih]
      simp [Multiset.coe_count]
  -- Helper: if cnt c ≥ 1 then ∃ p ∈ cycPairs c, edgeLbl st.lbl p = e
  have hex_pair : ∀ c, 1 ≤ cnt c → ∃ p ∈ cycPairs c, edgeLbl st.lbl p = e := by
    intro c h1
    dsimp only [cnt] at h1
    have hmem : e ∈ (cycPairs c).map (edgeLbl st.lbl) := List.count_pos_iff.mp (by omega)
    exact List.mem_map.mp hmem
  -- Split into: (A) some cycle c has cnt c ≥ 2, vs (B) two distinct cycles each have cnt ≥ 1!
  have hcases : (∃ pre c post, st.cycles = pre ++ c :: post ∧ 2 ≤ cnt c) ∨
      (∃ pre c₁ mid c₂ post, st.cycles = pre ++ c₁ :: mid ++ c₂ :: post ∧ 1 ≤ cnt c₁ ∧ 1 ≤ cnt c₂) := by
    have hgen : ∀ (L : List (List ℕ)), 2 ≤ (L.map cnt).sum →
        (∃ pre c post, L = pre ++ c :: post ∧ 2 ≤ cnt c) ∨
        (∃ pre c₁ mid c₂ post, L = pre ++ c₁ :: mid ++ c₂ :: post ∧ 1 ≤ cnt c₁ ∧ 1 ≤ cnt c₂) := by
      intro L hL
      induction L with
      | nil => simp at hL
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons] at hL
        by_cases hc2 : 2 ≤ cnt c
        · exact Or.inl ⟨[], c, rest, rfl, hc2⟩
        · by_cases hc1 : 1 ≤ cnt c
          · -- rest has sum ≥ 1, so some c₂ ∈ rest has cnt c₂ ≥ 1
            have hrest1 : 1 ≤ (rest.map cnt).sum := by omega
            have hex2 : ∃ mid c₂ post, rest = mid ++ c₂ :: post ∧ 1 ≤ cnt c₂ := by
              clear ih hL hc2 hc1
              induction rest with
              | nil => simp at hrest1
              | cons d ds ihd =>
                simp only [List.map_cons, List.sum_cons] at hrest1
                by_cases hd : 1 ≤ cnt d
                · exact ⟨[], d, ds, rfl, hd⟩
                · obtain ⟨mid, c₂, post, heq, hc₂⟩ := ihd (by omega)
                  exact ⟨d :: mid, c₂, post, by simp [heq], hc₂⟩
            obtain ⟨mid, c₂, post, heq, hc₂⟩ := hex2
            exact Or.inr ⟨[], c, mid, c₂, post, by simp [heq], hc1, hc₂⟩
          · rcases ih (by omega) with ⟨pre, d, post, heq, hd⟩ | ⟨pre, d₁, mid, d₂, post, heq, hd₁, hd₂⟩
            · exact Or.inl ⟨c :: pre, d, post, by simp [heq], hd⟩
            · exact Or.inr ⟨c :: pre, d₁, mid, d₂, post, by simp [heq], hd₁, hd₂⟩
    exact hgen st.cycles (by omega)
  -- Helper: if {a, b} = {c, d} and a ≠ b then (c = a ∧ d = b) ∨ (c = b ∧ d = a)
  have hpair_eq_cases : ∀ {a b c d : V}, a ≠ b → ({a, b} : Finset V) = {c, d} →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
    intro a b c d hab h
    have hc : c ∈ ({a, b} : Finset V) := h ▸ by simp
    have hd : d ∈ ({a, b} : Finset V) := h ▸ by simp
    have hcd : c ≠ d := by
      intro heq; subst heq
      have hcard := congrArg Finset.card h
      rw [Finset.card_pair hab] at hcard
      simp at hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd rfl hcd
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hcd
  -- Helper: multiset of boundary edges of a cycle list
  have hBE_perm : ∀ L₁ L₂ : List (List ℕ), L₁.Perm L₂ →
      Multiset.ofList ((L₁.flatMap cycPairs).map (edgeLbl st.lbl)) =
      Multiset.ofList ((L₂.flatMap cycPairs).map (edgeLbl st.lbl)) := by
    intro L₁ L₂ hp
    have hflat : (L₁.flatMap cycPairs).Perm (L₂.flatMap cycPairs) :=
      hp.flatMap (fun _ _ => List.Perm.refl _)
    exact Multiset.coe_eq_coe.mpr (hflat.map (edgeLbl st.lbl))
  -- Now handle Case B (two different cycles c₁, c₂) and Case A (one cycle c)!
  rcases hcases with ⟨pre, c, post, hEqCyc, hcnt2⟩ | ⟨pre, c₁, mid, c₂, post, hEqCyc, hcnt1, hcnt2⟩
  · -- ==================== CASE A: SAME CYCLE c ====================
    have hc_mem : c ∈ st.cycles := hEqCyc ▸ by simp
    obtain ⟨hc_len, hc_nodup⟩ := hC_valid c hc_mem
    obtain ⟨p₁, hp₁, hp₁e⟩ := hex_pair c (by omega)
    -- Rotate c so p₁ = (u, v) is at the front: c_rot = u :: v :: rest
    obtain ⟨rest, hrot_nd, hrot_mem, hrot_len, hrot_pairs⟩ :=
      rotate_cyc_to_pair hc_len hc_nodup hp₁
    set u := p₁.1
    set v := p₁.2
    have huv_e : edgeLbl st.lbl (u, v) = e := hp₁e
    have hlbl_uv : st.lbl u ≠ st.lbl v := hC_lbl c hc_mem p₁ hp₁
    have hcyc_lbl : ∀ p ∈ cycPairs (u :: v :: rest), st.lbl p.1 ≠ st.lbl p.2 := by
      intro p hp
      have : p ∈ cycPairs c := by
        have h1 : p ∈ Multiset.ofList (cycPairs (u :: v :: rest)) := hp
        rw [hrot_pairs] at h1
        exact h1
      exact hC_lbl c hc_mem p this
    -- Count of e in pathEdges (v :: rest ++ [u]) is ≥ 1!
    have hcnt_rest : 1 ≤ ((pathEdges (v :: rest ++ [u])).map (edgeLbl st.lbl)).count e := by
      have h1 : ((cycPairs (u :: v :: rest)).map (edgeLbl st.lbl)).count e = cnt c := by
        dsimp only [cnt]
        rw [← Multiset.coe_count, ← Multiset.coe_count]
        have := congrArg (Multiset.map (edgeLbl st.lbl)) hrot_pairs
        simpa [Multiset.map_coe] using congrArg (Multiset.count e) this
      have h2 : cycPairs (u :: v :: rest) = (u, v) :: pathEdges (v :: rest ++ [u]) := rfl
      rw [h2, List.map_cons, hp₁e, List.count_cons_self] at h1
      omega
    -- All vertices of c are in st.verts and have the same component comp0
    have hu_in_c : u ∈ c := (hrot_mem u).mp (by simp)
    have hv_in_c : v ∈ c := (hrot_mem v).mp (by simp)
    have hu_verts : u ∈ st.verts := hC_verts c hc_mem u hu_in_c
    have hv_verts : v ∈ st.verts := hC_verts c hc_mem v hv_in_c
    set comp0 := st.comp u
    have hcomp0_mem : comp0 ∈ st.verts.image st.comp := Finset.mem_image_of_mem _ hu_verts
    -- Helper: boundaryEdges of pre ++ post
    let others := pre ++ post
    have hperm_orig : st.cycles.Perm (c :: others) := by
      rw [hEqCyc]; exact List.perm_middle
    have hothers_flat_nd : others.flatten.Nodup := by
      have hnd : (c :: others).flatten.Nodup := (hperm_orig.flatten).nodup_iff.mp hFlatNodup
      exact (List.nodup_append.mp (by simpa using hnd)).2.1
    have hdisj_c_others : ∀ x ∈ c, x ∉ others.flatten := by
      have hnd : (c :: others).flatten.Nodup := (hperm_orig.flatten).nodup_iff.mp hFlatNodup
      exact fun x hx hmem => (List.nodup_append.mp (by simpa using hnd)).2.2 x hx x hmem rfl
    have hBE_orig : boundaryEdges st =
        Multiset.ofList ((cycPairs (u :: v :: rest)).map (edgeLbl st.lbl)) +
        Multiset.ofList ((others.flatMap cycPairs).map (edgeLbl st.lbl)) := by
      unfold boundaryEdges
      rw [hBE_perm st.cycles (c :: others) hperm_orig]
      simp only [List.flatMap_cons, List.map_append, ← Multiset.coe_add]
      congr 1
      have := congrArg (Multiset.map (edgeLbl st.lbl)) hrot_pairs
      simpa [Multiset.map_coe] using this.symm
    -- Now split on `rest`!
    cases rest with
    | nil =>
      -- ========== SUBCASE 2c: c_rot = [u, v] (2-gon closes off!) ==========
      -- verts unchanged, cycles = others (length drops by 1), edgeCount drops by 1!
      let st' : GlueState V :=
        { verts := st.verts, lbl := st.lbl, comp := st.comp, cycles := others,
          edgeCount := st.edgeCount - 1, faceCount := st.faceCount }
      refine ⟨st', comp0, comp0, ?_, rfl, by show st.edgeCount - 1 + 1 = st.edgeCount; omega, ?_,
        Finset.Subset.refl _, rfl, rfl,
        fun _ _ => by dsimp only [st']; split_ifs with h; exact h; rfl, hC_comp, hcomp0_mem, hcomp0_mem⟩
      · refine ⟨?_, hothers_flat_nd, ?_, ?_, ?_, ?_⟩
        · intro d hd; exact hC_valid d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
        · intro d hd; exact hC_verts d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
        · intro d hd; exact hC_comp d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
        · intro d hd; exact hC_lbl d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
        · have hlen_o : others.length + 1 = st.cycles.length := by
            have := hperm_orig.length_eq; simp at this; omega
          change (st.verts.card : ℤ) - ((st.edgeCount - 1 : ℕ) : ℤ) + (st.faceCount : ℤ) +
            (others.length : ℤ) ≤ 2 * ((st.verts.image st.comp).card : ℤ)
          omega
      · rw [hBE_orig]
        change Multiset.ofList ((others.flatMap cycPairs).map (edgeLbl st.lbl)) + {e, e} = _
        have h2gon : Multiset.ofList ((cycPairs [u, v]).map (edgeLbl st.lbl)) = {e, e} := by
          simp only [cycPairs, pathEdges, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
          have hvu : edgeLbl st.lbl (v, u) = e := by
            rw [← hp₁e]; simp [edgeLbl, u, v, Finset.pair_comm]
          rw [hp₁e, hvu]
          rfl
        rw [h2gon, add_comm]
    | cons w rest' =>
      -- Check if the second occurrence of e is the adjacent edge (v, w)!
      by_cases hvw_e : edgeLbl st.lbl (v, w) = e
      · -- ========== SUBCASE 2b-left: c_rot = u :: v :: w :: rest', edge (v, w) = e! ==========
        have hlbl_wu : st.lbl w = st.lbl u := by
          have h := hpair_eq_cases hlbl_uv (hp₁e.trans hvw_e.symm)
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1.symm hlbl_uv
          · exact h2
        -- rest' MUST be nonempty! (Otherwise (w, u) is in cycPairs [u, v, w] with lbl w = lbl u!)
        have hrest'_ne : rest' ≠ [] := by
          intro hnil; subst hnil
          have : (w, u) ∈ cycPairs [u, v, w] := by simp [cycPairs, pathEdges]
          exact hcyc_lbl (w, u) this hlbl_wu
        -- Merge w -> u: verts' = st.verts.erase w, new cycle = u :: rest'!
        have hw_mem_c : w ∈ c := (hrot_mem w).mp (by simp)
        have hw_verts : w ∈ st.verts := hC_verts c hc_mem w hw_mem_c
        have hnd1 := List.nodup_cons.mp hrot_nd
        have hnd2 := List.nodup_cons.mp hnd1.2
        have hnd3 := List.nodup_cons.mp hnd2.2
        have huw : u ≠ w := fun h => hnd1.1 (by simp [h])
        have hw_not_rest' : w ∉ rest' := hnd3.1
        have hw_not_others : w ∉ others.flatten := hdisj_c_others w hw_mem_c
        let c_new := u :: rest'
        let verts' := st.verts.erase w
        let st' : GlueState V :=
          { verts := verts', lbl := st.lbl, comp := st.comp, cycles := c_new :: others,
            edgeCount := st.edgeCount - 1, faceCount := st.faceCount }
        -- verts'.image st.comp = st.verts.image st.comp (since u ∈ verts' has same comp as w!)
        have hu_verts' : u ∈ verts' := Finset.mem_erase.mpr ⟨huw, hu_verts⟩
        have hcomp_img : verts'.image st.comp = st.verts.image st.comp := by
          apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset w _))
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          by_cases hxw : x = w
          · rw [hxw]
            exact Finset.mem_image.mpr ⟨u, hu_verts', hC_comp c hc_mem u hu_in_c w hw_mem_c⟩
          · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxw, hx⟩, rfl⟩
        have hlbl_img : verts'.image st.lbl = st.verts.image st.lbl := by
          apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset w _))
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          by_cases hxw : x = w
          · rw [hxw]
            exact Finset.mem_image.mpr ⟨u, hu_verts', hlbl_wu.symm⟩
          · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxw, hx⟩, rfl⟩
        -- Edge multiset equality: pathEdges (w :: rest' ++ [u]) has same edgeLbl as pathEdges (u :: rest' ++ [u])!
        have hpath_eq : (pathEdges (u :: rest' ++ [u])).map (edgeLbl st.lbl) =
            (pathEdges (w :: rest' ++ [u])).map (edgeLbl st.lbl) :=
          pathEdges_map_edgeLbl_congr (by simp [hlbl_wu])
        have hcnew_edges : (cycPairs c_new).map (edgeLbl st.lbl) =
            (pathEdges (w :: rest' ++ [u])).map (edgeLbl st.lbl) := by
          cases rest' with
          | nil => exact absurd rfl hrest'_ne
          | cons z r'' => exact hpath_eq
        refine ⟨st', comp0, comp0, ?_, rfl, by show st.edgeCount - 1 + 1 = st.edgeCount; omega, ?_,
          Finset.erase_subset _ _, rfl, hlbl_img,
          fun _ _ => by dsimp only [st']; split_ifs with h; exact h; rfl, hC_comp, hcomp0_mem, hcomp0_mem⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro d hd
            simp only [st', List.mem_cons] at hd
            rcases hd with rfl | hd
            · refine ⟨?_, List.nodup_cons.mpr ⟨fun h => hnd1.1 (by simp [h]), hnd3.2⟩⟩
              cases rest' with
              | nil => exact absurd rfl hrest'_ne
              | cons _ _ => simp [c_new]
            · exact hC_valid d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
          · simp only [st', List.flatten_cons]
            refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun h => hnd1.1 (by simp [h]), hnd3.2⟩,
              hothers_flat_nd, ?_⟩
            intro x hx
            have hxc : x ∈ c := (hrot_mem x).mp (by
              simp only [c_new, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · simp
              · simp [hx'])
            exact fun b hb hxb => hdisj_c_others x hxc (hxb ▸ hb)
          · intro d hd x hx
            simp only [st', List.mem_cons] at hd
            rcases hd with rfl | hd
            · have hxc : x ∈ c := (hrot_mem x).mp (by
                simp only [c_new, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · simp
                · simp [hx'])
              have hxw : x ≠ w := by
                simp only [c_new, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact huw
                · exact fun h => hw_not_rest' (h ▸ hx)
              exact Finset.mem_erase.mpr ⟨hxw, hC_verts c hc_mem x hxc⟩
            · have hxw : x ≠ w := fun h => hw_not_others (h ▸ List.mem_flatten.mpr ⟨d, hd, hx⟩)
              exact Finset.mem_erase.mpr ⟨hxw, hC_verts d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) x hx⟩
          · intro d hd x hx y hy
            simp only [st', List.mem_cons] at hd
            rcases hd with rfl | hd
            · have hxc : x ∈ c := (hrot_mem x).mp (by
                simp only [c_new, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · simp
                · simp [hx'])
              have hyc : y ∈ c := (hrot_mem y).mp (by
                simp only [c_new, List.mem_cons] at hy
                rcases hy with rfl | hy'
                · simp
                · simp [hy'])
              exact hC_comp c hc_mem x hxc y hyc
            · exact hC_comp d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) x hx y hy
          · intro d hd p hp
            simp only [st', List.mem_cons] at hd
            rcases hd with rfl | hd
            · have hmem_map : edgeLbl st.lbl p ∈ (pathEdges (w :: rest' ++ [u])).map (edgeLbl st.lbl) := by
                rw [← hcnew_edges]; exact List.mem_map_of_mem hp
              rcases List.mem_map.mp hmem_map with ⟨q, hq, hqe⟩
              have hq_in : q ∈ cycPairs (u :: v :: w :: rest') := by
                simp only [cycPairs, List.cons_append, pathEdges, List.mem_cons]
                exact Or.inr (Or.inr hq)
              have hqne := hcyc_lbl q hq_in
              intro heq
              have hcard := congrArg Finset.card hqe
              rw [edgeLbl, edgeLbl, heq, Finset.pair_eq_singleton, Finset.card_singleton,
                Finset.card_pair hqne] at hcard
              omega
            · exact hC_lbl d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) p hp
          · have hlen_o : (c_new :: others).length = st.cycles.length := hperm_orig.length_eq.symm
            have hvc : verts'.card + 1 = st.verts.card := by
              rw [Finset.card_erase_of_mem hw_verts]
              have := Finset.card_pos.mpr ⟨w, hw_verts⟩; omega
            change (verts'.card : ℤ) - ((st.edgeCount - 1 : ℕ) : ℤ) + (st.faceCount : ℤ) +
              ((c_new :: others).length : ℤ) ≤ 2 * ((verts'.image st.comp).card : ℤ)
            rw [hcomp_img, hlen_o]
            omega
        · rw [hBE_orig]
          unfold boundaryEdges
          simp only [st', List.flatMap_cons, List.map_append, ← Multiset.coe_add, hcnew_edges]
          have hcyc_exp : Multiset.ofList ((cycPairs (u :: v :: w :: rest')).map (edgeLbl st.lbl)) =
              Multiset.ofList ((pathEdges (w :: rest' ++ [u])).map (edgeLbl st.lbl)) + {e, e} := by
            simp only [cycPairs, List.cons_append, pathEdges, List.map_cons, huv_e, hvw_e]
            change e ::ₘ e ::ₘ Multiset.ofList ((pathEdges (w :: (rest' ++ [u]))).map (edgeLbl st.lbl)) = _
            rw [add_comm]; rfl
          rw [hcyc_exp]
          abel
      · -- Second occurrence of e is inside pathEdges (w :: rest' ++ [u])!
        have hcnt_tail : 1 ≤ ((pathEdges (w :: rest' ++ [u])).map (edgeLbl st.lbl)).count e := by
          have h1 : pathEdges (v :: w :: rest' ++ [u]) = (v, w) :: pathEdges (w :: rest' ++ [u]) := rfl
          rw [h1, List.map_cons, List.count_cons_of_ne hvw_e] at hcnt_rest
          exact hcnt_rest
        have hmem_tail : e ∈ (pathEdges (w :: rest' ++ [u])).map (edgeLbl st.lbl) :=
          List.count_pos_iff.mp (by omega)
        obtain ⟨⟨x, y⟩, hxy_mem, hxy_e⟩ := List.mem_map.mp hmem_tail
        -- Split w :: rest' ++ [u] = pref ++ x :: y :: suff!
        have hsplit : ∀ xs : List ℕ, (x, y) ∈ pathEdges xs →
            ∃ pref suff : List ℕ, xs = pref ++ x :: y :: suff := by
          intro xs h
          induction xs with
          | nil => simp [pathEdges] at h
          | cons a r ih =>
            cases r with
            | nil => simp [pathEdges] at h
            | cons b r' =>
              simp only [pathEdges, List.mem_cons, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩ | h'
              · exact ⟨[], r', rfl⟩
              · rcases ih h' with ⟨pref, suff, heq⟩
                exact ⟨a :: pref, suff, by simp [heq]⟩
        obtain ⟨pref, suff, hsp⟩ := hsplit (w :: rest' ++ [u]) hxy_mem
        cases suff with
        | nil =>
          -- ========== SUBCASE 2b-right: (x, u) is the wrapping edge! ==========
          -- So y = u, w :: rest' = pref ++ [x], lbl x = lbl v, pref ≠ []!
          have hlast : w :: rest' = pref ++ [x] ∧ y = u := by
            have h1 : (w :: rest') ++ [u] = (pref ++ [x]) ++ [y] := by simpa [List.append_assoc] using hsp
            exact ⟨List.append_inj_left' h1 rfl, by simpa using (List.append_inj_right' h1 rfl).symm⟩
          rcases hlast with ⟨hpref, hyu⟩
          subst hyu
          have hlbl_xv : st.lbl x = st.lbl v := by
            have h := hpair_eq_cases hlbl_uv (hp₁e.trans hxy_e.symm)
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd h2 hlbl_uv
            · exact h1
          have hpref_ne : pref ≠ [] := by
            intro hnil; subst hnil
            -- Then w :: rest' = [x] so w = x, meaning (v, w) = (v, x) with lbl v = lbl x!
            have hwx : w = x := (by simpa using hpref : w = x ∧ rest' = []).1
            have hvw_in : (v, w) ∈ cycPairs (u :: v :: w :: rest') := by simp [cycPairs, pathEdges]
            exact hcyc_lbl (v, w) hvw_in (hwx ▸ hlbl_xv.symm)
          -- Merge x -> v: verts' = st.verts.erase x, new cycle = v :: pref!
          have hx_mem_c : x ∈ c := (hrot_mem x).mp (by rw [List.mem_cons, List.mem_cons, hpref]; simp)
          have hx_verts : x ∈ st.verts := hC_verts c hc_mem x hx_mem_c
          have hnd_rot : (u :: v :: (pref ++ [x])).Nodup := hpref ▸ hrot_nd
          have hnd1 := List.nodup_cons.mp hnd_rot
          have hnd2 := List.nodup_cons.mp hnd1.2
          have hnd_px := List.nodup_append.mp hnd2.2
          have hxv : v ≠ x := fun h => hnd2.1 (by simp [h])
          have hx_not_pref : x ∉ pref := fun h => hnd_px.2.2 x h x (by simp) rfl
          have hx_not_others : x ∉ others.flatten := hdisj_c_others x hx_mem_c
          let c_new := v :: pref
          let verts' := st.verts.erase x
          let st' : GlueState V :=
            { verts := verts', lbl := st.lbl, comp := st.comp, cycles := c_new :: others,
              edgeCount := st.edgeCount - 1, faceCount := st.faceCount }
          have hv_verts' : v ∈ verts' := Finset.mem_erase.mpr ⟨hxv, hv_verts⟩
          have hcomp_img : verts'.image st.comp = st.verts.image st.comp := by
            apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset x _))
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
            by_cases hax : a = x
            · rw [hax]
              exact Finset.mem_image.mpr ⟨v, hv_verts', hC_comp c hc_mem v hv_in_c x hx_mem_c⟩
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hax, ha⟩, rfl⟩
          have hlbl_img : verts'.image st.lbl = st.verts.image st.lbl := by
            apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset x _))
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
            by_cases hax : a = x
            · rw [hax]
              exact Finset.mem_image.mpr ⟨v, hv_verts', hlbl_xv.symm⟩
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hax, ha⟩, rfl⟩
          have hcnew_edges : (cycPairs c_new).map (edgeLbl st.lbl) =
              (pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl) := by
            have hpe : (pathEdges (v :: pref ++ [v])).map (edgeLbl st.lbl) =
                (pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl) :=
              pathEdges_map_edgeLbl_congr (by simp [hlbl_xv])
            cases pref with
            | nil => exact absurd rfl hpref_ne
            | cons z r'' => exact hpe
          have hcyc_decomp : cycPairs (u :: v :: w :: rest') =
              (u, v) :: pathEdges (v :: pref ++ [x]) ++ [(x, u)] := by
            have h1 : (u :: v :: w :: rest') ++ [u] = u :: ((v :: pref) ++ x :: [u]) := by
              simp [hpref, List.append_assoc]
            change pathEdges ((u :: v :: w :: rest') ++ [u]) = _
            rw [h1]
            have h2 : pathEdges (u :: ((v :: pref) ++ x :: [u])) =
                (u, v) :: pathEdges ((v :: pref) ++ x :: [u]) := by simp [pathEdges]
            rw [h2, pathEdges_append_cons (v :: pref) x [u]]
            simp [pathEdges]
          refine ⟨st', comp0, comp0, ?_, rfl, by show st.edgeCount - 1 + 1 = st.edgeCount; omega, ?_,
            Finset.erase_subset _ _, rfl, hlbl_img,
            fun _ _ => by dsimp only [st']; split_ifs with h; exact h; rfl, hC_comp, hcomp0_mem, hcomp0_mem⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro d hd
              simp only [st', List.mem_cons] at hd
              rcases hd with rfl | hd
              · refine ⟨?_, List.nodup_cons.mpr ⟨fun h => hnd2.1 (by simp [h]), hnd_px.1⟩⟩
                cases pref with
                | nil => exact absurd rfl hpref_ne
                | cons _ _ => simp [c_new]
              · exact hC_valid d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
            · simp only [st', List.flatten_cons]
              refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun h => hnd2.1 (by simp [h]), hnd_px.1⟩,
                hothers_flat_nd, ?_⟩
              intro z hz
              have hzc : z ∈ c := (hrot_mem z).mp (by
                simp only [c_new, List.mem_cons] at hz
                rw [List.mem_cons, List.mem_cons, hpref]
                rcases hz with rfl | hz'
                · simp
                · simp [hz'])
              exact fun b hb hzb => hdisj_c_others z hzc (hzb ▸ hb)
            · intro d hd z hz
              simp only [st', List.mem_cons] at hd
              rcases hd with rfl | hd
              · have hzc : z ∈ c := (hrot_mem z).mp (by
                  simp only [c_new, List.mem_cons] at hz
                  rw [List.mem_cons, List.mem_cons, hpref]
                  rcases hz with rfl | hz'
                  · simp
                  · simp [hz'])
                have hzx : z ≠ x := by
                  simp only [c_new, List.mem_cons] at hz
                  rcases hz with rfl | hz
                  · exact hxv
                  · exact fun h => hx_not_pref (h ▸ hz)
                exact Finset.mem_erase.mpr ⟨hzx, hC_verts c hc_mem z hzc⟩
              · have hzx : z ≠ x := fun h => hx_not_others (h ▸ List.mem_flatten.mpr ⟨d, hd, hz⟩)
                exact Finset.mem_erase.mpr ⟨hzx, hC_verts d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) z hz⟩
            · intro d hd a ha b hb
              simp only [st', List.mem_cons] at hd
              rcases hd with rfl | hd
              · have hac : a ∈ c := (hrot_mem a).mp (by
                  simp only [c_new, List.mem_cons] at ha
                  rw [List.mem_cons, List.mem_cons, hpref]
                  rcases ha with rfl | ha'
                  · simp
                  · simp [ha'])
                have hbc : b ∈ c := (hrot_mem b).mp (by
                  simp only [c_new, List.mem_cons] at hb
                  rw [List.mem_cons, List.mem_cons, hpref]
                  rcases hb with rfl | hb'
                  · simp
                  · simp [hb'])
                exact hC_comp c hc_mem a hac b hbc
              · exact hC_comp d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) a ha b hb
            · intro d hd p hp
              simp only [st', List.mem_cons] at hd
              rcases hd with rfl | hd
              · have hmem_map : edgeLbl st.lbl p ∈ (pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl) := by
                  rw [← hcnew_edges]; exact List.mem_map_of_mem hp
                rcases List.mem_map.mp hmem_map with ⟨q, hq, hqe⟩
                have hq_in : q ∈ cycPairs (u :: v :: w :: rest') := by
                  rw [hcyc_decomp]
                  exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
                have hqne := hcyc_lbl q hq_in
                intro heq
                have hcard := congrArg Finset.card hqe
                rw [edgeLbl, edgeLbl, heq, Finset.pair_eq_singleton, Finset.card_singleton,
                  Finset.card_pair hqne] at hcard
                omega
              · exact hC_lbl d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) p hp
            · have hlen_o : (c_new :: others).length = st.cycles.length := hperm_orig.length_eq.symm
              have hvc : verts'.card + 1 = st.verts.card := by
                rw [Finset.card_erase_of_mem hx_verts]
                have := Finset.card_pos.mpr ⟨x, hx_verts⟩; omega
              change (verts'.card : ℤ) - ((st.edgeCount - 1 : ℕ) : ℤ) + (st.faceCount : ℤ) +
                ((c_new :: others).length : ℤ) ≤ 2 * ((verts'.image st.comp).card : ℤ)
              rw [hcomp_img, hlen_o]
              omega
          · rw [hBE_orig]
            unfold boundaryEdges
            simp only [st', List.flatMap_cons, List.map_append, ← Multiset.coe_add, hcnew_edges]
            have hcyc_exp : Multiset.ofList ((cycPairs (u :: v :: w :: rest')).map (edgeLbl st.lbl)) =
                Multiset.ofList ((pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl)) + {e, e} := by
              rw [hcyc_decomp]
              simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, huv_e, hxy_e]
              change {e} + Multiset.ofList ((pathEdges (v :: (pref ++ [x]))).map (edgeLbl st.lbl) ++ [e]) = _
              rw [← Multiset.coe_add]
              have hpair_ee : ({e, e} : Multiset (Finset V)) = {e} + {e} := rfl
              rw [hpair_ee]
              change {e} + (Multiset.ofList _ + {e}) = _
              abel
            rw [hcyc_exp]
            abel
        | cons z suff' =>
          -- ========== SUBCASE 2a: STRICTLY INTERIOR EDGE (x, y) IN SAME CYCLE! ==========
          -- Drop trailing `[u]` from `z :: suff'`: `w :: rest' = pref ++ x :: y :: mid2`
          have hne : z :: suff' ≠ [] := by simp
          obtain ⟨mid2, last, hlast⟩ := list_exists_snoc hne
          have h1 : (w :: rest') ++ [u] = (pref ++ x :: y :: mid2) ++ [last] := by
            simpa [hlast, List.append_assoc] using hsp
          have hwr : w :: rest' = pref ++ x :: y :: mid2 := List.append_inj_left' h1 rfl
          -- So c_rot = u :: v :: (pref ++ x :: y :: mid2) with u, v, x, y ALL FOUR DISTINCT!
          have hnd_all : (u :: v :: (pref ++ x :: y :: mid2)).Nodup := hwr ▸ hrot_nd
          have hnd_u := List.nodup_cons.mp hnd_all
          have hnd_v := List.nodup_cons.mp hnd_u.2
          have hnd_p := List.nodup_append.mp hnd_v.2
          have hnd_x := List.nodup_cons.mp hnd_p.2.1
          have hnd_y := List.nodup_cons.mp hnd_x.2
          have hux : u ≠ x := fun h => hnd_u.1 (by simp [h])
          have huy : u ≠ y := fun h => hnd_u.1 (by simp [h])
          have hvx : v ≠ x := fun h => hnd_v.1 (by simp [h])
          have hvy : v ≠ y := fun h => hnd_v.1 (by simp [h])
          have hxy_ne : x ≠ y := fun h => hnd_x.1 (by simp [h])
          have huv_ne : u ≠ v := fun h => hnd_u.1 (by simp [h])
          have hx_c : x ∈ c := (hrot_mem x).mp (by rw [List.mem_cons, List.mem_cons, hwr]; simp)
          have hy_c : y ∈ c := (hrot_mem y).mp (by rw [List.mem_cons, List.mem_cons, hwr]; simp)
          have hx_verts : x ∈ st.verts := hC_verts c hc_mem x hx_c
          have hy_verts : y ∈ st.verts := hC_verts c hc_mem y hy_c
          have hx_not_others : x ∉ others.flatten := hdisj_c_others x hx_c
          have hy_not_others : y ∉ others.flatten := hdisj_c_others y hy_c
          have hx_not_pref : x ∉ pref := fun h => hnd_p.2.2 x h x (by simp) rfl
          have hy_not_pref : y ∉ pref := fun h => hnd_p.2.2 y h y (by simp) rfl
          have hx_not_mid2 : x ∉ mid2 := fun h => hnd_x.1 (by simp [h])
          have hy_not_mid2 : y ∉ mid2 := hnd_y.1
          -- Exact pathEdges split of cycPairs (u :: v :: w :: rest'):
          have hcyc_split : cycPairs (u :: v :: w :: rest') =
              (u, v) :: pathEdges (v :: pref ++ [x]) ++ (x, y) :: pathEdges (y :: mid2 ++ [u]) := by
            have h0 : (u :: v :: w :: rest') ++ [u] = u :: ((v :: pref) ++ x :: (y :: mid2 ++ [u])) := by
              simp [hwr, List.append_assoc]
            change pathEdges ((u :: v :: w :: rest') ++ [u]) = _
            rw [h0]
            have hstep : pathEdges (u :: ((v :: pref) ++ x :: (y :: mid2 ++ [u]))) =
                (u, v) :: pathEdges ((v :: pref) ++ x :: (y :: mid2 ++ [u])) := by simp [pathEdges]
            rw [hstep, pathEdges_append_cons (v :: pref) x (y :: mid2 ++ [u])]
            rfl
          -- verts' = (st.verts.erase x).erase y drops cardinality by 2!
          let verts' := (st.verts.erase x).erase y
          have hv_card2 : verts'.card + 2 = st.verts.card := by
            have hy_ex : y ∈ st.verts.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hy_verts⟩
            rw [Finset.card_erase_of_mem hy_ex, Finset.card_erase_of_mem hx_verts]
            have h2 : 2 ≤ st.verts.card := by
              have hsub : ({x, y} : Finset ℕ) ⊆ st.verts := by
                intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl <;> assumption
              calc 2 = ({x, y} : Finset ℕ).card := (Finset.card_pair hxy_ne).symm
                _ ≤ st.verts.card := Finset.card_le_card hsub
            omega
          have hu_verts' : u ∈ verts' := Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, hu_verts⟩⟩
          have hv_verts' : v ∈ verts' := Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hv_verts⟩⟩
          have hcomp_img : verts'.image st.comp = st.verts.image st.comp := by
            apply Finset.Subset.antisymm (Finset.image_subset_image ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
            by_cases hbx : b = x
            · rw [hbx]; exact Finset.mem_image.mpr ⟨u, hu_verts', hC_comp c hc_mem u hu_in_c x hx_c⟩
            · by_cases hby : b = y
              · rw [hby]; exact Finset.mem_image.mpr ⟨u, hu_verts', hC_comp c hc_mem u hu_in_c y hy_c⟩
              · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩, rfl⟩
          -- Split by orientation of (x, y) relative to (u, v)!
          rcases hpair_eq_cases hlbl_uv (hp₁e.trans hxy_e.symm) with ⟨hlbl_xu, hlbl_yv⟩ | ⟨hlbl_xv, hlbl_yu⟩
          · -- ===== 2a-TWIST: lbl x = lbl u, lbl y = lbl v => ONE cycle `v :: pref ++ u :: mid2.reverse` =====
            have hlbl_img : verts'.image st.lbl = st.verts.image st.lbl := by
              apply Finset.Subset.antisymm (Finset.image_subset_image ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
              intro a ha
              rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
              by_cases hbx : b = x
              · rw [hbx]; exact Finset.mem_image.mpr ⟨u, hu_verts', hlbl_xu.symm⟩
              · by_cases hby : b = y
                · rw [hby]; exact Finset.mem_image.mpr ⟨v, hv_verts', hlbl_yv.symm⟩
                · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩, rfl⟩
            let c_new := (v :: pref) ++ (u :: mid2.reverse)
            let st' : GlueState V :=
              { verts := verts', lbl := st.lbl, comp := st.comp, cycles := c_new :: others,
                edgeCount := st.edgeCount - 1, faceCount := st.faceCount }
            have hcnew_nd : c_new.Nodup := by
              refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun h => hnd_v.1 (by simp [h]), hnd_p.1⟩,
                List.nodup_cons.mpr ⟨fun h => hnd_u.1 (by simp [List.mem_reverse.mp h]),
                  List.nodup_reverse.mpr hnd_y.2⟩, ?_⟩
              intro a ha b hb hab
              subst hab
              simp only [List.mem_cons, List.mem_reverse] at ha hb
              rcases ha with rfl | ha <;> rcases hb with hvu | hb
              · exact huv_ne hvu.symm
              · exact hnd_v.1 (by simp [hb])
              · subst hvu; exact hnd_u.1 (by simp [ha])
              · exact hnd_p.2.2 a ha a (by simp [hb]) rfl
            have hcnew_sub_c : ∀ a ∈ c_new, a ∈ c ∧ a ≠ x ∧ a ≠ y := by
              intro a ha
              simp only [c_new, List.mem_append, List.mem_cons, List.mem_reverse] at ha
              refine ⟨(hrot_mem a).mp (by
                rw [List.mem_cons, List.mem_cons, hwr]
                rcases ha with (rfl | ha') | (rfl | ha')
                · simp
                · simp [ha']
                · simp
                · simp [ha']), ?_, ?_⟩
              · rcases ha with (rfl | ha) | (rfl | ha)
                · exact hvx
                · exact fun h => hx_not_pref (h ▸ ha)
                · exact hux
                · exact fun h => hx_not_mid2 (h ▸ ha)
              · rcases ha with (rfl | ha) | (rfl | ha)
                · exact hvy
                · exact fun h => hy_not_pref (h ▸ ha)
                · exact huy
                · exact fun h => hy_not_mid2 (h ▸ ha)
            -- Multiset of edges of c_new matches pathEdges (v :: pref ++ [x]) + pathEdges (y :: mid2 ++ [u])!
            have hcnew_BE : Multiset.ofList ((cycPairs c_new).map (edgeLbl st.lbl)) =
                Multiset.ofList ((pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl)) +
                Multiset.ofList ((pathEdges (y :: mid2 ++ [u])).map (edgeLbl st.lbl)) := by
              have hcy : cycPairs c_new = pathEdges (v :: pref ++ [u]) ++ pathEdges (u :: mid2.reverse ++ [v]) := by
                have hlen2 : c_new = v :: (pref ++ u :: mid2.reverse) := rfl
                have hstep : cycPairs c_new = pathEdges (((v :: pref) ++ (u :: mid2.reverse)) ++ [v]) := by
                  cases pref with
                  | nil => simp [c_new, cycPairs]
                  | cons a r => simp [c_new, cycPairs]
                rw [hstep, List.append_assoc, List.cons_append]
                exact pathEdges_append_cons (v :: pref) u (mid2.reverse ++ [v])
              rw [hcy, List.map_append, ← Multiset.coe_add]
              congr 1
              · exact congrArg Multiset.ofList (pathEdges_map_edgeLbl_congr (by simp [hlbl_xu]))
              · have hrev : (u :: mid2.reverse ++ [v]) = (v :: mid2 ++ [u]).reverse := by simp
                rw [hrev, pathEdges_reverse_edgeLbl]
                exact congrArg Multiset.ofList (pathEdges_map_edgeLbl_congr (by simp [hlbl_yv]))
            refine ⟨st', comp0, comp0, ?_, rfl, by show st.edgeCount - 1 + 1 = st.edgeCount; omega, ?_,
              (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), rfl, hlbl_img,
              fun _ _ => by dsimp only [st']; split_ifs with h; exact h; rfl, hC_comp, hcomp0_mem, hcomp0_mem⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro d hd
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | hd
                · exact ⟨by simp [c_new]; omega, hcnew_nd⟩
                · exact hC_valid d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
              · simp only [st', List.flatten_cons]
                refine List.nodup_append.mpr ⟨hcnew_nd, hothers_flat_nd, ?_⟩
                intro a ha; exact fun b hb hab => hdisj_c_others a (hcnew_sub_c a ha).1 (hab ▸ hb)
              · intro d hd a ha
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | hd
                · obtain ⟨hac, hax, hay⟩ := hcnew_sub_c a ha
                  exact Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, hC_verts c hc_mem a hac⟩⟩
                · have hax : a ≠ x := fun h => hx_not_others (h ▸ List.mem_flatten.mpr ⟨d, hd, ha⟩)
                  have hay : a ≠ y := fun h => hy_not_others (h ▸ List.mem_flatten.mpr ⟨d, hd, ha⟩)
                  exact Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax,
                    hC_verts d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) a ha⟩⟩
              · intro d hd a ha b hb
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | hd
                · exact hC_comp c hc_mem a (hcnew_sub_c a ha).1 b (hcnew_sub_c b hb).1
                · exact hC_comp d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) a ha b hb
              · intro d hd p hp
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | hd
                · have hm : edgeLbl st.lbl p ∈ Multiset.ofList ((cycPairs c_new).map (edgeLbl st.lbl)) :=
                    List.mem_map_of_mem hp
                  rw [hcnew_BE, Multiset.mem_add] at hm
                  have hqex : ∃ q ∈ cycPairs (u :: v :: w :: rest'), edgeLbl st.lbl q = edgeLbl st.lbl p := by
                    rcases hm with h1 | h2
                    · rcases List.mem_map.mp h1 with ⟨q, hq, hqe⟩
                      exact ⟨q, by rw [hcyc_split]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hq), hqe⟩
                    · rcases List.mem_map.mp h2 with ⟨q, hq, hqe⟩
                      exact ⟨q, by rw [hcyc_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq), hqe⟩
                  rcases hqex with ⟨q, hq, hqe⟩
                  have hqne := hcyc_lbl q hq
                  intro heq
                  have hcard := congrArg Finset.card hqe
                  rw [edgeLbl, edgeLbl, heq, Finset.pair_eq_singleton, Finset.card_singleton,
                    Finset.card_pair hqne] at hcard
                  omega
                · exact hC_lbl d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) p hp
              · have hlen_o : (c_new :: others).length = st.cycles.length := hperm_orig.length_eq.symm
                change (verts'.card : ℤ) - ((st.edgeCount - 1 : ℕ) : ℤ) + (st.faceCount : ℤ) +
                  ((c_new :: others).length : ℤ) ≤ 2 * ((verts'.image st.comp).card : ℤ)
                rw [hcomp_img, hlen_o]
                omega
            · rw [hBE_orig]
              unfold boundaryEdges
              simp only [st', List.flatMap_cons, List.map_append, ← Multiset.coe_add, hcnew_BE]
              have hcyc_exp : Multiset.ofList ((cycPairs (u :: v :: w :: rest')).map (edgeLbl st.lbl)) =
                  Multiset.ofList ((pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl)) +
                  Multiset.ofList ((pathEdges (y :: mid2 ++ [u])).map (edgeLbl st.lbl)) + {e, e} := by
                rw [hcyc_split]
                simp only [List.cons_append, List.map_cons, List.map_append, huv_e, hxy_e]
                change {e} + Multiset.ofList ((pathEdges (v :: (pref ++ [x]))).map (edgeLbl st.lbl) ++
                  e :: (pathEdges (y :: (mid2 ++ [u]))).map (edgeLbl st.lbl)) = _
                rw [← Multiset.coe_add]
                have hpair_ee : ({e, e} : Multiset (Finset V)) = {e} + {e} := rfl
                rw [hpair_ee]
                change {e} + (Multiset.ofList _ + ({e} + Multiset.ofList _)) = _
                abel
              rw [hcyc_exp]
              abel
          · -- ===== 2a-SPLIT: lbl x = lbl v, lbl y = lbl u => TWO cycles `v :: pref` and `u :: mid2`! =====
            have hpref_ne : pref ≠ [] := by
              intro hnil; subst hnil
              have hvx_in : (v, x) ∈ cycPairs (u :: v :: w :: rest') := by
                rw [hcyc_split]; simp [pathEdges]
              exact hcyc_lbl (v, x) hvx_in hlbl_xv.symm
            have hmid2_ne : mid2 ≠ [] := by
              intro hnil; subst hnil
              have hyu_in : (y, u) ∈ cycPairs (u :: v :: w :: rest') := by
                rw [hcyc_split]; simp [pathEdges]
              exact hcyc_lbl (y, u) hyu_in hlbl_yu
            have hlbl_img : verts'.image st.lbl = st.verts.image st.lbl := by
              apply Finset.Subset.antisymm (Finset.image_subset_image ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
              intro a ha
              rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
              by_cases hbx : b = x
              · rw [hbx]; exact Finset.mem_image.mpr ⟨v, hv_verts', hlbl_xv.symm⟩
              · by_cases hby : b = y
                · rw [hby]; exact Finset.mem_image.mpr ⟨u, hu_verts', hlbl_yu.symm⟩
                · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩, rfl⟩
            let c_new1 := v :: pref
            let c_new2 := u :: mid2
            let st' : GlueState V :=
              { verts := verts', lbl := st.lbl, comp := st.comp, cycles := c_new1 :: c_new2 :: others,
                edgeCount := st.edgeCount - 1, faceCount := st.faceCount }
            have hc1_nd : c_new1.Nodup := List.nodup_cons.mpr ⟨fun h => hnd_v.1 (by simp [h]), hnd_p.1⟩
            have hc2_nd : c_new2.Nodup := List.nodup_cons.mpr ⟨fun h => hnd_u.1 (by simp [h]), hnd_y.2⟩
            have hc1_sub : ∀ a ∈ c_new1, a ∈ c ∧ a ≠ x ∧ a ≠ y := by
              intro a ha
              simp only [c_new1, List.mem_cons] at ha
              refine ⟨(hrot_mem a).mp (by
                rw [List.mem_cons, List.mem_cons, hwr]
                rcases ha with rfl | ha'
                · simp
                · simp [ha']), ?_, ?_⟩
              · rcases ha with rfl | ha
                · exact hvx
                · exact fun h => hx_not_pref (h ▸ ha)
              · rcases ha with rfl | ha
                · exact hvy
                · exact fun h => hy_not_pref (h ▸ ha)
            have hc2_sub : ∀ a ∈ c_new2, a ∈ c ∧ a ≠ x ∧ a ≠ y := by
              intro a ha
              simp only [c_new2, List.mem_cons] at ha
              refine ⟨(hrot_mem a).mp (by
                rw [List.mem_cons, List.mem_cons, hwr]
                rcases ha with rfl | ha'
                · simp
                · simp [ha']), ?_, ?_⟩
              · rcases ha with rfl | ha
                · exact hux
                · exact fun h => hx_not_mid2 (h ▸ ha)
              · rcases ha with rfl | ha
                · exact huy
                · exact fun h => hy_not_mid2 (h ▸ ha)
            have hc1_edges : (cycPairs c_new1).map (edgeLbl st.lbl) =
                (pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl) := by
              have hpe := pathEdges_map_edgeLbl_congr (lbl := st.lbl) (xs := v :: pref ++ [v]) (ys := v :: pref ++ [x]) (by simp [hlbl_xv])
              cases pref with
              | nil => exact absurd rfl hpref_ne
              | cons a r => exact hpe
            have hc2_edges : (cycPairs c_new2).map (edgeLbl st.lbl) =
                (pathEdges (y :: mid2 ++ [u])).map (edgeLbl st.lbl) := by
              have hpe := pathEdges_map_edgeLbl_congr (lbl := st.lbl) (xs := u :: mid2 ++ [u]) (ys := y :: mid2 ++ [u]) (by simp [hlbl_yu])
              cases mid2 with
              | nil => exact absurd rfl hmid2_ne
              | cons a r => exact hpe
            refine ⟨st', comp0, comp0, ?_, rfl, by show st.edgeCount - 1 + 1 = st.edgeCount; omega, ?_,
              (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), rfl, hlbl_img,
              fun _ _ => by dsimp only [st']; split_ifs with h; exact h; rfl, hC_comp, hcomp0_mem, hcomp0_mem⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro d hd
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | rfl | hd
                · refine ⟨?_, hc1_nd⟩
                  cases pref with | nil => exact absurd rfl hpref_ne | cons _ _ => simp [c_new1]
                · refine ⟨?_, hc2_nd⟩
                  cases mid2 with | nil => exact absurd rfl hmid2_ne | cons _ _ => simp [c_new2]
                · exact hC_valid d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
              · simp only [st', List.flatten_cons]
                refine List.nodup_append.mpr ⟨hc1_nd, List.nodup_append.mpr ⟨hc2_nd, hothers_flat_nd, ?_⟩, ?_⟩
                · intro a ha; exact fun b hb hab => hdisj_c_others a (hc2_sub a ha).1 (hab ▸ hb)
                · intro a ha b hb hab; subst hab
                  rw [List.mem_append] at hb
                  rcases hb with hb2 | hbo
                  · simp only [c_new1, c_new2, List.mem_cons] at ha hb2
                    rcases ha with rfl | ha <;> rcases hb2 with hvu | hb2
                    · exact huv_ne hvu.symm
                    · exact hnd_v.1 (by simp [hb2])
                    · subst hvu; exact hnd_u.1 (by simp [ha])
                    · exact hnd_p.2.2 a ha a (by simp [hb2]) rfl
                  · exact hdisj_c_others a (hc1_sub a ha).1 hbo
              · intro d hd a ha
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | rfl | hd
                · obtain ⟨hac, hax, hay⟩ := hc1_sub a ha
                  exact Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, hC_verts c hc_mem a hac⟩⟩
                · obtain ⟨hac, hax, hay⟩ := hc2_sub a ha
                  exact Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, hC_verts c hc_mem a hac⟩⟩
                · have hax : a ≠ x := fun h => hx_not_others (h ▸ List.mem_flatten.mpr ⟨d, hd, ha⟩)
                  have hay : a ≠ y := fun h => hy_not_others (h ▸ List.mem_flatten.mpr ⟨d, hd, ha⟩)
                  exact Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax,
                    hC_verts d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) a ha⟩⟩
              · intro d hd a ha b hb
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | rfl | hd
                · exact hC_comp c hc_mem a (hc1_sub a ha).1 b (hc1_sub b hb).1
                · exact hC_comp c hc_mem a (hc2_sub a ha).1 b (hc2_sub b hb).1
                · exact hC_comp d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) a ha b hb
              · intro d hd p hp
                simp only [st', List.mem_cons] at hd
                rcases hd with rfl | rfl | hd
                · have hm : edgeLbl st.lbl p ∈ (pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl) := by
                    rw [← hc1_edges]; exact List.mem_map_of_mem hp
                  rcases List.mem_map.mp hm with ⟨q, hq, hqe⟩
                  have hqne := hcyc_lbl q (by rw [hcyc_split]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hq))
                  intro heq
                  have hcard := congrArg Finset.card hqe
                  rw [edgeLbl, edgeLbl, heq, Finset.pair_eq_singleton, Finset.card_singleton,
                    Finset.card_pair hqne] at hcard
                  omega
                · have hm : edgeLbl st.lbl p ∈ (pathEdges (y :: mid2 ++ [u])).map (edgeLbl st.lbl) := by
                    rw [← hc2_edges]; exact List.mem_map_of_mem hp
                  rcases List.mem_map.mp hm with ⟨q, hq, hqe⟩
                  have hqne := hcyc_lbl q (by rw [hcyc_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))
                  intro heq
                  have hcard := congrArg Finset.card hqe
                  rw [edgeLbl, edgeLbl, heq, Finset.pair_eq_singleton, Finset.card_singleton,
                    Finset.card_pair hqne] at hcard
                  omega
                · exact hC_lbl d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) p hp
              · have hlen_o : (c_new1 :: c_new2 :: others).length = st.cycles.length + 1 := by
                  have := hperm_orig.length_eq; simp at this ⊢; omega
                change (verts'.card : ℤ) - ((st.edgeCount - 1 : ℕ) : ℤ) + (st.faceCount : ℤ) +
                  ((c_new1 :: c_new2 :: others).length : ℤ) ≤ 2 * ((verts'.image st.comp).card : ℤ)
                rw [hcomp_img, hlen_o]
                omega
            · rw [hBE_orig]
              unfold boundaryEdges
              simp only [st', List.flatMap_cons, List.map_append, ← Multiset.coe_add, hc1_edges, hc2_edges]
              have hcyc_exp : Multiset.ofList ((cycPairs (u :: v :: w :: rest')).map (edgeLbl st.lbl)) =
                  Multiset.ofList ((pathEdges (v :: pref ++ [x])).map (edgeLbl st.lbl)) +
                  Multiset.ofList ((pathEdges (y :: mid2 ++ [u])).map (edgeLbl st.lbl)) + {e, e} := by
                rw [hcyc_split]
                simp only [List.cons_append, List.map_cons, List.map_append, huv_e, hxy_e]
                change {e} + Multiset.ofList ((pathEdges (v :: (pref ++ [x]))).map (edgeLbl st.lbl) ++
                  e :: (pathEdges (y :: (mid2 ++ [u]))).map (edgeLbl st.lbl)) = _
                rw [← Multiset.coe_add]
                have hpair_ee : ({e, e} : Multiset (Finset V)) = {e} + {e} := rfl
                rw [hpair_ee]
                change {e} + (Multiset.ofList _ + ({e} + Multiset.ofList _)) = _
                abel
              rw [hcyc_exp]
              abel
  · -- ==================== CASE B: TWO DIFFERENT CYCLES c₁, c₂ ====================
    let others := pre ++ mid ++ post
    have hperm_orig : st.cycles.Perm (c₁ :: c₂ :: others) := by
      rw [hEqCyc]
      have h1 : (pre ++ c₁ :: mid ++ c₂ :: post).Perm (c₁ :: (pre ++ mid ++ c₂ :: post)) := by
        simp [List.append_assoc]
      have h2 : (pre ++ mid ++ c₂ :: post).Perm (c₂ :: (pre ++ mid ++ post)) := by
        simpa [List.append_assoc] using List.perm_middle (l₁ := pre ++ mid) (l₂ := post) (a := c₂)
      exact h1.trans (h2.cons c₁)
    have hc₁_mem : c₁ ∈ st.cycles := hperm_orig.mem_iff.mpr (by simp)
    have hc₂_mem : c₂ ∈ st.cycles := hperm_orig.mem_iff.mpr (by simp)
    obtain ⟨hc₁_len, hc₁_nd⟩ := hC_valid c₁ hc₁_mem
    obtain ⟨hc₂_len, hc₂_nd⟩ := hC_valid c₂ hc₂_mem
    obtain ⟨p₁, hp₁, hp₁e⟩ := hex_pair c₁ hcnt1
    obtain ⟨p₂, hp₂, hp₂e⟩ := hex_pair c₂ hcnt2
    obtain ⟨r₁, hr₁_nd, hr₁_mem, hr₁_len, hr₁_pairs⟩ := rotate_cyc_to_pair hc₁_len hc₁_nd hp₁
    set u := p₁.1
    set v := p₁.2
    have huv_e : edgeLbl st.lbl (u, v) = e := hp₁e
    have hlbl_uv : st.lbl u ≠ st.lbl v := hC_lbl c₁ hc₁_mem p₁ hp₁
    -- Orient c₂ so its first edge is (v', u') with lbl v' = lbl v and lbl u' = lbl u!
    have hrot2 : ∃ v' u' r₂,
        (v' :: u' :: r₂).Nodup ∧
        (∀ z, z ∈ v' :: u' :: r₂ ↔ z ∈ c₂) ∧
        st.lbl v' = st.lbl v ∧ st.lbl u' = st.lbl u ∧
        Multiset.ofList ((cycPairs (v' :: u' :: r₂)).map (edgeLbl st.lbl)) =
          Multiset.ofList ((cycPairs c₂).map (edgeLbl st.lbl)) := by
      obtain ⟨r₂, hr₂_nd, hr₂_mem, _, hr₂_pairs⟩ := rotate_cyc_to_pair hc₂_len hc₂_nd hp₂
      rcases hpair_eq_cases hlbl_uv (hp₁e.trans hp₂e.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- p₂ = (u', v') with lbl u' = lbl u, lbl v' = lbl v => reverse!
        -- Wait: reversing (u' :: v' :: r₂) gives r₂.reverse ++ [v', u'], rotating [v', u'] to front gives v' :: u' :: r₂.reverse!
        refine ⟨p₂.2, p₂.1, r₂.reverse, ?_, ?_, h2, h1, ?_⟩
        · have hperm : (p₂.2 :: p₂.1 :: r₂.reverse).Perm (p₂.1 :: p₂.2 :: r₂) := by
            have hp1 : (p₂.2 :: p₂.1 :: r₂.reverse).Perm (p₂.2 :: p₂.1 :: r₂) :=
              (List.reverse_perm r₂).cons p₂.1 |>.cons p₂.2
            exact hp1.trans (List.Perm.swap p₂.1 p₂.2 r₂)
          exact hperm.nodup_iff.mpr hr₂_nd
        · intro z; rw [← hr₂_mem z]; simp; tauto
        · have hrev_eq : (p₂.1 :: p₂.2 :: r₂).reverse = r₂.reverse ++ [p₂.2, p₂.1] := by simp
          have hrot_rev : Multiset.ofList (cycPairs (p₂.2 :: p₂.1 :: r₂.reverse)) =
              Multiset.ofList (cycPairs (p₂.1 :: p₂.2 :: r₂).reverse) := by
            rw [hrev_eq]
            cases r₂.reverse with
            | nil => simp
            | cons a ra =>
              simpa [List.append_assoc] using
                cycPairs_rotate_multiset (xs := [p₂.2, p₂.1]) (ys := a :: ra) (by simp) (by simp)
          have hmap := congrArg (Multiset.map (edgeLbl st.lbl)) hrot_rev
          simp only [Multiset.map_coe] at hmap
          rw [hmap, cycPairs_reverse_edgeLbl]
          have hm2 := congrArg (Multiset.map (edgeLbl st.lbl)) hr₂_pairs
          simpa [Multiset.map_coe] using hm2
      · -- Already (v', u') with lbl v' = lbl v, lbl u' = lbl u!
        refine ⟨p₂.1, p₂.2, r₂, hr₂_nd, hr₂_mem, h1, h2, ?_⟩
        have hm2 := congrArg (Multiset.map (edgeLbl st.lbl)) hr₂_pairs
        simpa [Multiset.map_coe] using hm2
    obtain ⟨v', u', r₂, hr₂_nd, hr₂_mem, hlbl_v', hlbl_u', hr₂_BE⟩ := hrot2
    -- Flat nodup gives pairwise disjointness of c₁, c₂, others.flatten!
    have hflat12o : (c₁ :: c₂ :: others).flatten.Nodup :=
      (hperm_orig.flatten).nodup_iff.mp hFlatNodup
    have hnd_split1 := List.nodup_append.mp (by simpa using hflat12o : (c₁ ++ (c₂ ++ others.flatten)).Nodup)
    have hnd_split2 := List.nodup_append.mp hnd_split1.2.1
    have hdisj_12 : ∀ a ∈ c₁, a ∉ c₂ := fun a ha h2 => hnd_split1.2.2 a ha a (List.mem_append_left _ h2) rfl
    have hdisj_1o : ∀ a ∈ c₁, a ∉ others.flatten := fun a ha ho => hnd_split1.2.2 a ha a (List.mem_append_right _ ho) rfl
    have hdisj_2o : ∀ a ∈ c₂, a ∉ others.flatten := fun a ha ho => hnd_split2.2.2 a ha a ho rfl
    have hothers_nd : others.flatten.Nodup := hnd_split2.2.1
    have hu_c1 : u ∈ c₁ := (hr₁_mem u).mp (by simp)
    have hv_c1 : v ∈ c₁ := (hr₁_mem v).mp (by simp)
    have hu'_c2 : u' ∈ c₂ := (hr₂_mem u').mp (by simp)
    have hv'_c2 : v' ∈ c₂ := (hr₂_mem v').mp (by simp)
    have hu_verts : u ∈ st.verts := hC_verts c₁ hc₁_mem u hu_c1
    have hv_verts : v ∈ st.verts := hC_verts c₁ hc₁_mem v hv_c1
    have hu'_verts : u' ∈ st.verts := hC_verts c₂ hc₂_mem u' hu'_c2
    have hv'_verts : v' ∈ st.verts := hC_verts c₂ hc₂_mem v' hv'_c2
    have hnd_r1_1 := List.nodup_cons.mp hr₁_nd
    have hnd_r1_2 := List.nodup_cons.mp hnd_r1_1.2
    have hnd_r2_1 := List.nodup_cons.mp hr₂_nd
    have hnd_r2_2 := List.nodup_cons.mp hnd_r2_1.2
    have hv'u' : v' ≠ u' := fun h => hnd_r2_1.1 (by simp [h])
    have hu'_not_c1 : u' ∉ c₁ := fun h => hdisj_12 u' h hu'_c2
    have hv'_not_c1 : v' ∉ c₁ := fun h => hdisj_12 v' h hv'_c2
    have hu'_not_r2 : u' ∉ r₂ := hnd_r2_2.1
    have hv'_not_r2 : v' ∉ r₂ := fun h => hnd_r2_1.1 (by simp [h])
    -- New cycle c_new = (v :: r₁) ++ (u :: r₂), verts' = (st.verts.erase u').erase v',
    -- comp' merges comp(v') into comp(u)!
    set comp1 := st.comp u
    set comp2 := st.comp v'
    let comp' := fun x => if st.comp x = comp2 then comp1 else st.comp x
    let verts' := (st.verts.erase u').erase v'
    let c_new := (v :: r₁) ++ (u :: r₂)
    let st' : GlueState V :=
      { verts := verts', lbl := st.lbl, comp := comp', cycles := c_new :: others,
        edgeCount := st.edgeCount - 1, faceCount := st.faceCount }
    have hu_verts' : u ∈ verts' := Finset.mem_erase.mpr
      ⟨fun h => hv'_not_c1 (h ▸ hu_c1), Finset.mem_erase.mpr ⟨fun h => hu'_not_c1 (h ▸ hu_c1), hu_verts⟩⟩
    have hv_verts' : v ∈ verts' := Finset.mem_erase.mpr
      ⟨fun h => hv'_not_c1 (h ▸ hv_c1), Finset.mem_erase.mpr ⟨fun h => hu'_not_c1 (h ▸ hv_c1), hv_verts⟩⟩
    have hv_card2 : verts'.card + 2 = st.verts.card := by
      have hv'_eu : v' ∈ st.verts.erase u' := Finset.mem_erase.mpr ⟨hv'u', hv'_verts⟩
      rw [Finset.card_erase_of_mem hv'_eu, Finset.card_erase_of_mem hu'_verts]
      have h2 : 2 ≤ st.verts.card := by
        have hsub : ({u', v'} : Finset ℕ) ⊆ st.verts := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        calc 2 = ({u', v'} : Finset ℕ).card := (Finset.card_pair hv'u'.symm).symm
          _ ≤ st.verts.card := Finset.card_le_card hsub
      omega
    have hcomp_img_eq : verts'.image comp' = st.verts.image comp' := by
      apply Finset.Subset.antisymm (Finset.image_subset_image ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      by_cases hbu' : b = u'
      · rw [hbu']
        have h1 : st.comp u' = comp2 := hC_comp c₂ hc₂_mem u' hu'_c2 v' hv'_c2
        have h2 : comp' u = comp' u' := by
          simp only [comp', h1, ↓reduceIte]
          by_cases hc : st.comp u = comp2 <;> simp [hc, comp1]
        exact Finset.mem_image.mpr ⟨u, hu_verts', h2⟩
      · by_cases hbv' : b = v'
        · rw [hbv']
          have h2 : comp' u = comp' v' := by
            simp only [comp', comp2]
            by_cases hc : st.comp u = st.comp v' <;> simp [hc, comp1]
          exact Finset.mem_image.mpr ⟨u, hu_verts', h2⟩
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbv', Finset.mem_erase.mpr ⟨hbu', hb⟩⟩, rfl⟩
    have hcomp1_mem : comp1 ∈ st.verts.image st.comp := Finset.mem_image_of_mem _ hu_verts
    have hcomp2_mem : comp2 ∈ st.verts.image st.comp := Finset.mem_image_of_mem _ hv'_verts
    have hcomp_card := card_image_merge_comp hcomp1_mem hcomp2_mem
    have hlbl_img : verts'.image st.lbl = st.verts.image st.lbl := by
      apply Finset.Subset.antisymm (Finset.image_subset_image ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      by_cases hbu' : b = u'
      · subst hbu'; exact Finset.mem_image.mpr ⟨u, hu_verts', hlbl_u'.symm⟩
      · by_cases hbv' : b = v'
        · subst hbv'; exact Finset.mem_image.mpr ⟨v, hv_verts', hlbl_v'.symm⟩
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbv', Finset.mem_erase.mpr ⟨hbu', hb⟩⟩, rfl⟩
    have hcnew_nd : c_new.Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨hnd_r1_2.1, hnd_r1_2.2⟩,
        List.nodup_cons.mpr ⟨fun h => hu'_not_c1 (by
          -- Wait: u ∉ r₂ because u ∈ c₁ and r₂ ⊆ c₂!
          have : u ∈ c₂ := (hr₂_mem u).mp (by simp [h])
          exact absurd this (hdisj_12 u hu_c1)), hnd_r2_2.2⟩, ?_⟩
      intro a ha b hb hab; subst hab
      have ha1 : a ∈ c₁ := (hr₁_mem a).mp (by simp [ha])
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hnd_r1_1.1 ha
      · exact hdisj_12 a ha1 ((hr₂_mem a).mp (by simp [hb]))
    have hcnew_mem : ∀ a ∈ c_new, (a ∈ c₁ ∨ a ∈ c₂) ∧ a ≠ u' ∧ a ≠ v' := by
      intro a ha
      simp only [c_new, List.mem_append, List.mem_cons] at ha
      rcases ha with (rfl | ha) | (rfl | ha)
      · exact ⟨Or.inl hv_c1, fun h => hu'_not_c1 (h ▸ hv_c1), fun h => hv'_not_c1 (h ▸ hv_c1)⟩
      · have hac1 : a ∈ c₁ := (hr₁_mem a).mp (by simp [ha])
        exact ⟨Or.inl hac1, fun h => hu'_not_c1 (h ▸ hac1), fun h => hv'_not_c1 (h ▸ hac1)⟩
      · exact ⟨Or.inl hu_c1, fun h => hu'_not_c1 (h ▸ hu_c1), fun h => hv'_not_c1 (h ▸ hu_c1)⟩
      · have hac2 : a ∈ c₂ := (hr₂_mem a).mp (by simp [ha])
        exact ⟨Or.inr hac2, fun h => hu'_not_r2 (h ▸ ha), fun h => hv'_not_r2 (h ▸ ha)⟩
    have hcnew_BE : Multiset.ofList ((cycPairs c_new).map (edgeLbl st.lbl)) =
        Multiset.ofList ((pathEdges (v :: r₁ ++ [u])).map (edgeLbl st.lbl)) +
        Multiset.ofList ((pathEdges (u' :: r₂ ++ [v'])).map (edgeLbl st.lbl)) := by
      have hcy : cycPairs c_new = pathEdges (v :: r₁ ++ [u]) ++ pathEdges (u :: r₂ ++ [v]) := by
        have hstep : cycPairs c_new = pathEdges (((v :: r₁) ++ (u :: r₂)) ++ [v]) := by
          cases r₁ with
          | nil => simp [c_new, cycPairs]
          | cons a ra => simp [c_new, cycPairs]
        rw [hstep, List.append_assoc, List.cons_append]
        exact pathEdges_append_cons (v :: r₁) u (r₂ ++ [v])
      rw [hcy, List.map_append, ← Multiset.coe_add]
      congr 1
      exact congrArg Multiset.ofList (pathEdges_map_edgeLbl_congr (by simp [hlbl_u', hlbl_v']))
    have hBE_c1 : Multiset.ofList ((cycPairs c₁).map (edgeLbl st.lbl)) =
        Multiset.ofList ((pathEdges (v :: r₁ ++ [u])).map (edgeLbl st.lbl)) + {e} := by
      have hm := congrArg (Multiset.map (edgeLbl st.lbl)) hr₁_pairs
      simp only [Multiset.map_coe] at hm
      rw [← hm]
      change Multiset.ofList (((u, v) :: pathEdges (v :: r₁ ++ [u])).map (edgeLbl st.lbl)) = _
      simp only [List.map_cons, huv_e]
      change e ::ₘ Multiset.ofList _ = _
      rw [add_comm]; rfl
    have hBE_c2 : Multiset.ofList ((cycPairs c₂).map (edgeLbl st.lbl)) =
        Multiset.ofList ((pathEdges (u' :: r₂ ++ [v'])).map (edgeLbl st.lbl)) + {e} := by
      rw [← hr₂_BE]
      have hv'u'_e : edgeLbl st.lbl (v', u') = e := by
        rw [← huv_e]; simp [edgeLbl, hlbl_v', hlbl_u', Finset.pair_comm]
      change Multiset.ofList (((v', u') :: pathEdges (u' :: r₂ ++ [v'])).map (edgeLbl st.lbl)) = _
      simp only [List.map_cons, hv'u'_e]
      change e ::ₘ Multiset.ofList _ = _
      rw [add_comm]; rfl
    refine ⟨st', comp1, comp2, ?_, rfl, by show st.edgeCount - 1 + 1 = st.edgeCount; omega, ?_,
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), rfl, hlbl_img,
      fun _ _ => rfl, ?_, hcomp1_mem, hcomp2_mem⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd
        simp only [st', List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact ⟨by simp [c_new]; omega, hcnew_nd⟩
        · exact hC_valid d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
      · simp only [st', List.flatten_cons]
        refine List.nodup_append.mpr ⟨hcnew_nd, hothers_nd, ?_⟩
        intro a ha
        rcases (hcnew_mem a ha).1 with h1 | h2
        · exact fun b hb hab => hdisj_1o a h1 (hab ▸ hb)
        · exact fun b hb hab => hdisj_2o a h2 (hab ▸ hb)
      · intro d hd a ha
        simp only [st', List.mem_cons] at hd
        rcases hd with rfl | hd
        · obtain ⟨h12, hau', hav'⟩ := hcnew_mem a ha
          have hav : a ∈ st.verts := h12.elim (hC_verts c₁ hc₁_mem a) (hC_verts c₂ hc₂_mem a)
          exact Finset.mem_erase.mpr ⟨hav', Finset.mem_erase.mpr ⟨hau', hav⟩⟩
        · have hau' : a ≠ u' := fun h => hdisj_2o u' hu'_c2 (h ▸ List.mem_flatten.mpr ⟨d, hd, ha⟩)
          have hav' : a ≠ v' := fun h => hdisj_2o v' hv'_c2 (h ▸ List.mem_flatten.mpr ⟨d, hd, ha⟩)
          exact Finset.mem_erase.mpr ⟨hav', Finset.mem_erase.mpr ⟨hau',
            hC_verts d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))) a ha⟩⟩
      · intro d hd a ha b hb
        simp only [st', List.mem_cons] at hd
        rcases hd with rfl | hd
        · have hca : comp' a = comp1 := by
            rcases (hcnew_mem a ha).1 with h1 | h2
            · have heq := hC_comp c₁ hc₁_mem a h1 u hu_c1
              dsimp only [comp']; rw [heq]; by_cases hc : comp1 = comp2 <;> simp [hc, comp1]
            · have heq := hC_comp c₂ hc₂_mem a h2 v' hv'_c2
              dsimp only [comp']; rw [heq]; simp [comp2]
          have hcb : comp' b = comp1 := by
            rcases (hcnew_mem b hb).1 with h1 | h2
            · have heq := hC_comp c₁ hc₁_mem b h1 u hu_c1
              dsimp only [comp']; rw [heq]; by_cases hc : comp1 = comp2 <;> simp [hc, comp1]
            · have heq := hC_comp c₂ hc₂_mem b h2 v' hv'_c2
              dsimp only [comp']; rw [heq]; simp [comp2]
          exact hca.trans hcb.symm
        · have heq := hC_comp d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))) a ha b hb
          dsimp only [st', comp']; rw [heq]
      · intro d hd p hp
        simp only [st', List.mem_cons] at hd
        rcases hd with rfl | hd
        · have hm : edgeLbl st.lbl p ∈ Multiset.ofList ((cycPairs c_new).map (edgeLbl st.lbl)) :=
            List.mem_map_of_mem hp
          rw [hcnew_BE, Multiset.mem_add] at hm
          have hqex : (∃ q ∈ cycPairs c₁, edgeLbl st.lbl q = edgeLbl st.lbl p) ∨
              (∃ q ∈ cycPairs c₂, edgeLbl st.lbl q = edgeLbl st.lbl p) := by
            rcases hm with h1 | h2
            · left
              have hm1 : edgeLbl st.lbl p ∈ Multiset.ofList ((cycPairs c₁).map (edgeLbl st.lbl)) := by
                rw [hBE_c1]; exact Multiset.mem_add.mpr (Or.inl h1)
              exact List.mem_map.mp hm1
            · right
              have hm2 : edgeLbl st.lbl p ∈ Multiset.ofList ((cycPairs c₂).map (edgeLbl st.lbl)) := by
                rw [hBE_c2]; exact Multiset.mem_add.mpr (Or.inl h2)
              exact List.mem_map.mp hm2
          have hcard2 : (edgeLbl st.lbl p).card = 2 := by
            rcases hqex with ⟨q, hq, hqe⟩ | ⟨q, hq, hqe⟩
            · rw [← hqe]; exact Finset.card_pair (hC_lbl c₁ hc₁_mem q hq)
            · rw [← hqe]; exact Finset.card_pair (hC_lbl c₂ hc₂_mem q hq)
          intro heq
          rw [edgeLbl, heq, Finset.pair_eq_singleton, Finset.card_singleton] at hcard2
          omega
        · exact hC_lbl d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))) p hp
      · have hlen_o : (c_new :: others).length + 1 = st.cycles.length := by
          have := hperm_orig.length_eq; simp at this ⊢; omega
        change (verts'.card : ℤ) - ((st.edgeCount - 1 : ℕ) : ℤ) + (st.faceCount : ℤ) +
          ((c_new :: others).length : ℤ) ≤ 2 * ((verts'.image comp').card : ℤ)
        rw [hcomp_img_eq]
        dsimp only [comp']
        by_cases hceq : comp1 = comp2
        · simp only [hceq, ↓reduceIte] at hcomp_card
          rw [hceq, hcomp_card]
          omega
        · simp only [hceq, ↓reduceIte] at hcomp_card
          rw [hcomp_card]
          omega
    · unfold boundaryEdges
      rw [hBE_perm st.cycles (c₁ :: c₂ :: others) hperm_orig]
      simp only [st', List.flatMap_cons, List.map_append, ← Multiset.coe_add, hcnew_BE, hBE_c1, hBE_c2]
      have hpair_ee : ({e, e} : Multiset (Finset V)) = {e} + {e} := rfl
      rw [hpair_ee]
      abel
    · intro d hd x hx y hy
      have heq := hC_comp d hd x hx y hy
      dsimp only [st', comp']
      rw [heq]

end SurfaceGluingEngine

section GirthAndClosedTrail

variable {V : Type*} [DecidableEq V]

/-- A finite simple graph `E` has girth at least `ℓ` if every simple cycle of `E`
(a `Nodup` list `w` of length `≥ 3` whose cyclic edges all lie in `E`) has length `≥ ℓ`. -/
def HasGirthGe (ℓ : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ w : List V, 3 ≤ w.length → w.Nodup →
    (∀ i : Fin w.length, ({w[i], w[(i.1 + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))} : Finset V) ∈ E) →
    ℓ ≤ w.length

/-- Every triangle-free simple graph `E` has girth at least `4`! -/
lemma hasGirthGe_four_of_triangleFree {E : Finset (Finset V)}
    (hfree : IsKqFree 3 E) : HasGirthGe 4 E := by
  intro w hlen hnd hedges
  by_contra hlt
  have h3 : w.length = 3 := by omega
  cases w with
  | nil => simp at h3
  | cons a r =>
    cases r with
    | nil => simp at h3
    | cons b r' =>
      cases r' with
      | nil => simp at h3
      | cons c r'' =>
        cases r'' with
        | nil =>
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          have hab : a ≠ b := fun h => h1.1 (by simp [h])
          have hac : a ≠ c := fun h => h1.1 (by simp [h])
          have hbc : b ≠ c := fun h => h2.1 (by simp [h])
          have he0 : ({a, b} : Finset V) ∈ E := by simpa using hedges ⟨0, by simp⟩
          have he1 : ({b, c} : Finset V) ∈ E := by simpa using hedges ⟨1, by simp⟩
          have he2 : ({c, a} : Finset V) ∈ E := by simpa using hedges ⟨2, by simp⟩
          let Q : Finset V := {a, b, c}
          have hQcard : Q.card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
          apply hfree Q hQcard
          intro e heQ
          obtain ⟨hsub, hcard⟩ := mem_cliqueEdges_iff.mp heQ
          obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair hcard
          have hx := hsub (Finset.mem_insert_self x {y})
          have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact he0
          · rwa [Finset.pair_comm]
          · rwa [Finset.pair_comm]
          · exact absurd rfl hxy
          · exact he1
          · exact he2
          · rwa [Finset.pair_comm]
          · exact absurd rfl hxy
        | cons _ _ => simp at h3

/-- Helper: cyclic edges of `c` indexed by `i : Fin c.length`. -/
lemma cycPairs_eq_ofFn {c : List ℕ} (hc : 2 ≤ c.length) :
    cycPairs c = List.ofFn (fun i : Fin c.length => (c[i], c[(i.1 + 1) % c.length]'(Nat.mod_lt _ (by omega)))) := by
  have hlen : (cycPairs c).length = c.length := cycPairs_length hc
  apply List.ext_getElem
  · rw [hlen, List.length_ofFn]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    -- Prove getElem of pathEdges directly!
    have hpe : ∀ (xs : List ℕ) (k : ℕ) (hk : k < (pathEdges xs).length),
        (pathEdges xs)[k] = (xs[k]'(by rw [pathEdges_length] at hk; omega),
          xs[k + 1]'(by rw [pathEdges_length] at hk; omega)) := by
      intro xs
      induction xs with
      | nil => intro k hk; simp [pathEdges] at hk
      | cons a r ih =>
        cases r with
        | nil => intro k hk; simp [pathEdges] at hk
        | cons b r' =>
          intro k hk
          cases k with
          | zero => rfl
          | succ k' =>
            simp only [pathEdges, List.getElem_cons_succ]
            exact ih k' (by simpa [pathEdges] using hk)
    cases c with
    | nil => simp at hc
    | cons a r =>
      cases r with
      | nil => simp at hc
      | cons b r' =>
        have h1 := hpe ((a :: b :: r') ++ [a]) i hi1
        change (pathEdges ((a :: b :: r') ++ [a]))[i] = _
        rw [h1]
        have hi_lt : i < (a :: b :: r').length := by rw [hlen] at hi1; exact hi1
        have hfirst : ((a :: b :: r') ++ [a])[i]'(by rw [List.length_append]; omega) = (a :: b :: r')[i] :=
          List.getElem_append_left hi_lt
        have hsecond : ((a :: b :: r') ++ [a])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) =
            (a :: b :: r')[(i + 1) % (a :: b :: r').length]'(Nat.mod_lt _ (by simp)) := by
          by_cases hlast : i + 1 < (a :: b :: r').length
          · rw [List.getElem_append_left hlast]
            congr 1
            exact (Nat.mod_eq_of_lt hlast).symm
          · have heq : i + 1 = (a :: b :: r').length := by omega
            simp only [heq, Nat.mod_self, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
        exact Prod.ext hfirst hsecond

/-- **Closed Trail Girth Lemma:**
Any closed walk `c` (`2 ≤ c.length`) whose consecutive labels differ (`lbl p.1 ≠ lbl p.2`) and
whose cyclic unordered edges `((cycPairs c).map (edgeLbl lbl))` are pairwise distinct (`Nodup`)
and all lie in a graph `E` of girth `≥ ℓ` must have length `≥ ℓ`! -/
lemma closed_trail_ge_girth {ℓ : ℕ} {E : Finset (Finset V)} (hgirth : HasGirthGe ℓ E)
    (lbl : ℕ → V) :
    ∀ (n : ℕ) (c : List ℕ), c.length = n → 2 ≤ c.length →
      (∀ p ∈ cycPairs c, lbl p.1 ≠ lbl p.2) →
      ((cycPairs c).map (edgeLbl lbl)).Nodup →
      (∀ p ∈ cycPairs c, edgeLbl lbl p ∈ E) →
      ℓ ≤ c.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hlen hc2 hne hnd_e hinE
    -- Cannot have length 2: the two edges {lbl a, lbl b} and {lbl b, lbl a} would collide!
    have hc3 : 3 ≤ c.length := by
      by_contra hlt
      have h2 : c.length = 2 := by omega
      cases c with
      | nil => simp at h2
      | cons a r =>
        cases r with
        | nil => simp at h2
        | cons b r' =>
          cases r' with
          | nil =>
            simp only [cycPairs, pathEdges, List.cons_append, List.nil_append, List.map_cons,
              List.map_nil, List.nodup_cons, List.mem_singleton, edgeLbl] at hnd_e
            exact hnd_e.1 (Finset.pair_comm (lbl a) (lbl b))
          | cons _ _ => simp at h2
    -- If c.map lbl is Nodup, apply HasGirthGe directly!
    by_cases hnd_v : (c.map lbl).Nodup
    · have hle_map : ℓ ≤ (c.map lbl).length := by
        refine hgirth (c.map lbl) (by simp; omega) hnd_v ?_
        intro i
        have hi : i.1 < c.length := by simpa using i.2
        have hmem : (c[i.1], c[(i.1 + 1) % c.length]'(Nat.mod_lt _ (by omega))) ∈ cycPairs c := by
          rw [cycPairs_eq_ofFn hc2, List.mem_ofFn]
          exact ⟨⟨i.1, hi⟩, rfl⟩
        simpa [edgeLbl] using hinE _ hmem
      simpa using hle_map
    · -- Otherwise, c.map lbl has a repeated label: find i < j < c.length with lbl c[i] = lbl c[j]!
      have hex_dup : ∃ i j : Fin c.length, i.1 < j.1 ∧ lbl c[i] = lbl c[j] := by
        rw [List.nodup_iff_injective_getElem] at hnd_v
        unfold Function.Injective at hnd_v
        push Not at hnd_v
        rcases hnd_v with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne_ij⟩
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at heq hne_ij
        rcases lt_or_gt_of_ne hne_ij with hlt | hgt
        · exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hlt, heq⟩
        · exact ⟨⟨j, hj⟩, ⟨i, hi⟩, hgt, heq.symm⟩
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hlbl_eq⟩ := hex_dup
      dsimp only at hij
      -- Take the strictly shorter closed subtrail c_sub = (c.drop i).take (j - i)!
      let c_sub := (c.drop i).take (j - i)
      have hsub_len : c_sub.length = j - i := by
        simp only [c_sub, List.length_take, List.length_drop]; omega
      have hsub_get : ∀ (k : ℕ) (hk : k < c_sub.length),
          c_sub[k] = c[i + k]'(by omega) := by
        intro k hk
        simp only [c_sub, List.getElem_take, List.getElem_drop]
      -- Cannot have j - i = 1 (adjacent vertices have distinct labels!)
      have hsub_ge2 : 2 ≤ c_sub.length := by
        by_contra hlt
        have h1 : j = i + 1 := by omega
        have hmem : (c[i], c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) ∈ cycPairs c := by
          rw [cycPairs_eq_ofFn hc2, List.mem_ofFn]; exact ⟨⟨i, hi⟩, rfl⟩
        have hmod : (i + 1) % c.length = j := by rw [← h1, Nat.mod_eq_of_lt (by omega)]
        have hne' := hne _ hmem
        simp only [hmod] at hne'
        exact hne' hlbl_eq
      -- Every cyclic edge of c_sub maps via edgeLbl to the cyclic edge at index (i + k) of c!
      have hsub_edge_eq : ∀ (k : Fin c_sub.length),
          edgeLbl lbl (c_sub[k], c_sub[(k.1 + 1) % c_sub.length]'(Nat.mod_lt _ (by omega))) =
          edgeLbl lbl (c[i + k.1]'(by omega), c[(i + k.1 + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
        intro k
        have hk0 : c_sub[k] = c[i + k.1]'(by omega) := hsub_get k.1 k.2
        rw [hk0]
        by_cases hlast : k.1 + 1 < c_sub.length
        · have hm1 : (k.1 + 1) % c_sub.length = k.1 + 1 := Nat.mod_eq_of_lt hlast
          have hm2 : (i + k.1 + 1) % c.length = i + (k.1 + 1) := by
            rw [Nat.add_assoc]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hm1, hm2, hsub_get (k.1 + 1) hlast]
        · have hkeq : k.1 + 1 = c_sub.length := by omega
          have hm1 : (k.1 + 1) % c_sub.length = 0 := by rw [hkeq, Nat.mod_self]
          have hm2 : (i + k.1 + 1) % c.length = j := by
            have : i + k.1 + 1 = j := by omega
            rw [this, Nat.mod_eq_of_lt hj]
          have hlbl_eq' : lbl c[i] = lbl c[j] := hlbl_eq
          simp only [hm1, hm2, hsub_get 0 (by omega), Nat.add_zero, edgeLbl, hlbl_eq']
      have hsub_ne : ∀ p ∈ cycPairs c_sub, lbl p.1 ≠ lbl p.2 := by
        intro p hp
        rw [cycPairs_eq_ofFn hsub_ge2, List.mem_ofFn] at hp
        rcases hp with ⟨k, rfl⟩
        have hmem_c : (c[i + k.1]'(by omega), c[(i + k.1 + 1) % c.length]'(Nat.mod_lt _ (by omega))) ∈ cycPairs c := by
          rw [cycPairs_eq_ofFn hc2, List.mem_ofFn]; exact ⟨⟨i + k.1, by omega⟩, rfl⟩
        have heq := hsub_edge_eq k
        have hne_c := hne _ hmem_c
        intro hbad
        have hcard := congrArg Finset.card heq
        rw [edgeLbl, edgeLbl, hbad, Finset.pair_eq_singleton, Finset.card_singleton,
          Finset.card_pair hne_c] at hcard
        omega
      have hsub_inE : ∀ p ∈ cycPairs c_sub, edgeLbl lbl p ∈ E := by
        intro p hp
        rw [cycPairs_eq_ofFn hsub_ge2, List.mem_ofFn] at hp
        rcases hp with ⟨k, rfl⟩
        rw [hsub_edge_eq k]
        exact hinE _ (by rw [cycPairs_eq_ofFn hc2, List.mem_ofFn]; exact ⟨⟨i + k.1, by omega⟩, rfl⟩)
      have hsub_nd : ((cycPairs c_sub).map (edgeLbl lbl)).Nodup := by
        rw [cycPairs_eq_ofFn hsub_ge2, List.map_ofFn, List.nodup_ofFn]
        intro k₁ k₂ heq
        dsimp only [Function.comp] at heq
        rw [hsub_edge_eq k₁, hsub_edge_eq k₂] at heq
        rw [cycPairs_eq_ofFn hc2, List.map_ofFn, List.nodup_ofFn] at hnd_e
        have hidx := hnd_e (a₁ := ⟨i + k₁.1, by omega⟩) (a₂ := ⟨i + k₂.1, by omega⟩) heq
        have hval := congrArg Fin.val hidx
        dsimp only at hval
        exact Fin.ext (by omega)
      have hlt_n : c_sub.length < n := by omega
      have := ih c_sub.length hlt_n c_sub rfl hsub_ge2 hsub_ne hsub_nd hsub_inE
      omega

end GirthAndClosedTrail

section ConnectedTriangleGluing

variable {V : Type*} [DecidableEq V]

/-- Build a fresh 3-cycle for triangle `T` (`T.card = 3`) using vertex IDs `base, base+1, base+2`
and component ID `cid`. -/
lemma single_triangle_state {T : Finset V} (hT : T.card = 3) (base cid : ℕ) :
    ∃ (st : GlueState V),
      ValidGlueState st ∧
      st.verts = {base, base + 1, base + 2} ∧
      st.faceCount = 1 ∧
      st.edgeCount = 3 ∧
      st.cycles = [[base, base + 1, base + 2]] ∧
      (∀ x ∈ st.verts, st.comp x = cid) ∧
      st.verts.image st.lbl = T ∧
      boundaryEdges st = Multiset.ofList (cliqueEdges T).toList := by
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT
  let lbl : ℕ → V := fun n => if n = base then a else if n = base + 1 then b else c
  let st : GlueState V :=
    { verts := {base, base + 1, base + 2}, lbl := lbl, comp := fun _ => cid,
      cycles := [[base, base + 1, base + 2]], edgeCount := 3, faceCount := 1 }
  have hvcard : st.verts.card = 3 := by
    dsimp only [st]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by omega)]
  have hcomp_card : (st.verts.image st.comp).card = 1 := by
    have : st.verts.image st.comp = {cid} := by
      ext x; simp [st]
    rw [this]; simp
  refine ⟨st, ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cyc hcyc; simp only [st, List.mem_singleton] at hcyc; subst hcyc
      exact ⟨by simp, by simp⟩
    · simp [st]
    · intro cyc hcyc x hx; simp only [st, List.mem_singleton] at hcyc; subst hcyc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [st]
    · intro _ _ _ _ _ _; rfl
    · intro cyc hcyc p hp; simp only [st, List.mem_singleton] at hcyc; subst hcyc
      simp only [cycPairs, pathEdges, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa [st, lbl] using hab
      · simpa [st, lbl] using hbc
      · simpa [st, lbl] using hac.symm
    · rw [hvcard, hcomp_card]; simp [st]
  · ext x
    simp only [st, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hTeq, lbl]
    constructor
    · rintro ⟨n, rfl | rfl | rfl, rfl⟩
      · simp
      · simp
      · simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨base, Or.inl rfl, by simp⟩
      · exact ⟨base + 1, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨base + 2, Or.inr (Or.inr rfl), by simp⟩
  · -- boundaryEdges st = { {a,b}, {b,c}, {c,a} } = (cliqueEdges T).val
    have hce : cliqueEdges T = {{a, b}, {b, c}, {c, a}} := by
      ext e
      simp only [mem_cliqueEdges_iff, hTeq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hcard⟩
        obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair hcard
        have hx := hsub (Finset.mem_insert_self x {y})
        have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Finset.pair_comm _ _))
        · exact Or.inl (Finset.pair_comm _ _)
        · exact absurd rfl hxy
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Finset.pair_comm _ _))
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair hab⟩
        · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair hbc⟩
        · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair hac.symm⟩
    have hbe : boundaryEdges st = ({({a, b} : Finset V), {b, c}, {c, a}} : Multiset (Finset V)) := by
      unfold boundaryEdges
      simp only [st, List.flatMap_cons, List.flatMap_nil, List.append_nil, cycPairs, pathEdges,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, edgeLbl, lbl]
      have h1 : base + 1 ≠ base := by omega
      have h2 : base + 2 ≠ base := by omega
      have h3 : base + 2 ≠ base + 1 := by omega
      simp only [↓reduceIte, h1, h2, h3]
      rfl
    have hnd_ce : ({({a, b} : Finset V), {b, c}, {c, a}} : Multiset (Finset V)).Nodup := by
      have hne1 : ({a, b} : Finset V) ≠ {b, c} := by
        intro h; have : a ∈ ({b, c} : Finset V) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      have hne2 : ({a, b} : Finset V) ≠ {c, a} := by
        intro h; have : b ∈ ({c, a} : Finset V) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hbc rfl
        · exact hab rfl
      have hne3 : ({b, c} : Finset V) ≠ {c, a} := by
        intro h; have : b ∈ ({c, a} : Finset V) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hbc rfl
        · exact hab rfl
      simp [hne1, hne2, hne3]
    rw [hbe, Finset.coe_toList]
    exact (Multiset.Nodup.ext hnd_ce (cliqueEdges T).nodup).mpr (fun e => by rw [hce]; simp)

/-- **Ultra-Clean Single-Triangle Attachment Along One Boundary Edge:**
Given a single-component valid state `st` (all vertices in component `0`) and a new triangle `T`
(`T.card = 3`) sharing an edge `e ∈ boundaryEdges st` (`e ∈ cliqueEdges T`), inserting one fresh
vertex `fresh` (labeled by the third vertex `z` of `T \ e`) directly between the two endpoints
`u, v` of `e` on its boundary cycle glues `T` along `e`, preserving `ValidGlueState` and keeping
the entire complex in component `0`! -/
lemma attach_and_glue_triangle (st : GlueState V) (hV : ValidGlueState st)
    (hne : st.verts.Nonempty) (hcomp0 : ∀ x ∈ st.verts, st.comp x = 0)
    {T : Finset V} (hT : T.card = 3) {e : Finset V}
    (he_st : e ∈ boundaryEdges st) (he_T : e ∈ cliqueEdges T) :
    ∃ st' : GlueState V,
      ValidGlueState st' ∧
      st'.verts.Nonempty ∧
      (∀ x ∈ st'.verts, st'.comp x = 0) ∧
      st'.faceCount = st.faceCount + 1 ∧
      st'.edgeCount = st.edgeCount + 2 ∧
      st'.verts.image st'.lbl = st.verts.image st.lbl ∪ T ∧
      boundaryEdges st' + ({e, e} : Multiset (Finset V)) =
        boundaryEdges st + Multiset.ofList (cliqueEdges T).toList := by
  classical
  rcases hV with ⟨hC_val, hFlat_nd, hC_v, hC_c, hC_l, hEul⟩
  have hex_c : ∃ pre c post, st.cycles = pre ++ c :: post ∧
      ∃ p ∈ cycPairs c, edgeLbl st.lbl p = e := by
    have hmem : e ∈ (st.cycles.flatMap cycPairs).map (edgeLbl st.lbl) := he_st
    rcases List.mem_map.mp hmem with ⟨p, hp, hpe⟩
    rcases List.mem_flatMap.mp hp with ⟨c, hc, hpc⟩
    rcases List.append_of_mem hc with ⟨pre, post, heq⟩
    exact ⟨pre, c, post, heq, p, hpc, hpe⟩
  obtain ⟨pre, c, post, hEqCyc, p, hp, hpe⟩ := hex_c
  let others := pre ++ post
  have hperm_orig : st.cycles.Perm (c :: others) := by rw [hEqCyc]; exact List.perm_middle
  have hc_mem : c ∈ st.cycles := hperm_orig.mem_iff.mpr (by simp)
  obtain ⟨hc_len, hc_nd⟩ := hC_val c hc_mem
  obtain ⟨rest, hrot_nd, hrot_mem, _, hrot_pairs⟩ := rotate_cyc_to_pair hc_len hc_nd hp
  set u := p.1
  set v := p.2
  have huv_e : edgeLbl st.lbl (u, v) = e := hpe
  have huv_lbl : st.lbl u ≠ st.lbl v := hC_l c hc_mem p hp
  obtain ⟨hsubT, _⟩ := mem_cliqueEdges_iff.mp he_T
  have huT : st.lbl u ∈ T := hsubT (hpe ▸ by simp [edgeLbl, u])
  have hvT : st.lbl v ∈ T := hsubT (hpe ▸ by simp [edgeLbl, v])
  have hcard_sdiff : (T \ e).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsubT, hT, (mem_cliqueEdges_iff.mp he_T).2]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hz_mem : z ∈ T \ e := by rw [hz_eq]; simp
  have hzT : z ∈ T := (Finset.mem_sdiff.mp hz_mem).1
  have hz_not_e : z ∉ e := (Finset.mem_sdiff.mp hz_mem).2
  have hzu : z ≠ st.lbl u := fun h => hz_not_e (hpe ▸ by simp [edgeLbl, h, u])
  have hzv : z ≠ st.lbl v := fun h => hz_not_e (hpe ▸ by simp [edgeLbl, h, v])
  have hTeq : T = {st.lbl u, st.lbl v, z} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [huv_lbl, hzu.symm]), Finset.card_pair hzv.symm, hT]
  let fresh := st.verts.sup id + 1
  have hfresh_not_verts : fresh ∉ st.verts := fun h =>
    Nat.lt_irrefl _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
  let lbl' (x : ℕ) : V := if x = fresh then z else st.lbl x
  let c_new := u :: fresh :: v :: rest
  let st' : GlueState V :=
    { verts := insert fresh st.verts, lbl := lbl', comp := fun _ => 0,
      cycles := c_new :: others, edgeCount := st.edgeCount + 2, faceCount := st.faceCount + 1 }
  have hfresh_not_rot : fresh ∉ u :: v :: rest := fun h =>
    hfresh_not_verts (hC_v c hc_mem fresh ((hrot_mem fresh).mp h))
  have hfresh_not_others : fresh ∉ others.flatten := by
    intro h
    rcases List.mem_flatten.mp h with ⟨d, hd, hfd⟩
    exact hfresh_not_verts (hC_v d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) fresh hfd)
  have hothers_flat_nd : others.flatten.Nodup := by
    have hnd : (c :: others).flatten.Nodup := (hperm_orig.flatten).nodup_iff.mp hFlat_nd
    exact (List.nodup_append.mp (by simpa using hnd)).2.1
  have hdisj_c_others : ∀ x ∈ c, x ∉ others.flatten := by
    have hnd : (c :: others).flatten.Nodup := (hperm_orig.flatten).nodup_iff.mp hFlat_nd
    exact fun x hx hmem => (List.nodup_append.mp (by simpa using hnd)).2.2 x hx x hmem rfl
  have hcnew_nd : c_new.Nodup := by
    have h1 := List.nodup_cons.mp hrot_nd
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, h1.2⟩⟩
    · simp only [List.mem_cons, not_or] at h1 ⊢
      exact ⟨fun h => hfresh_not_rot (by simp [h]), h1.1⟩
    · intro h; exact hfresh_not_rot (List.mem_cons_of_mem u h)
  have hlbl'_old : ∀ x ∈ st.verts, lbl' x = st.lbl x := fun x hx => by
    have hne : x ≠ fresh := fun h => hfresh_not_verts (h ▸ hx)
    simp [lbl', hne]
  have hcomp0_img : (st.verts.image st.comp).card = 1 := by
    have : st.verts.image st.comp = {0} := by
      ext y; simp only [Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx, h⟩ => h ▸ hcomp0 x hx, fun h => by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, h ▸ hcomp0 x hx⟩⟩
    rw [this]; simp
  have hcomp'_img : (st'.verts.image st'.comp).card = 1 := by
    have : st'.verts.image st'.comp = {0} := by
      ext y; simp only [st', Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨fresh, by simp, h.symm⟩⟩
    rw [this]; simp
  have hceT : Multiset.ofList (cliqueEdges T).toList =
      ({e, ({st.lbl u, z} : Finset V), ({z, st.lbl v} : Finset V)} : Multiset (Finset V)) := by
    have hset : cliqueEdges T = {e, {st.lbl u, z}, {z, st.lbl v}} := by
      ext f
      simp only [mem_cliqueEdges_iff, hTeq, Finset.mem_insert, Finset.mem_singleton, ← hpe, edgeLbl]
      constructor
      · rintro ⟨hsub, hcard⟩
        obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hcard
        have ha := hsub (Finset.mem_insert_self a {b})
        have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Finset.pair_comm _ _)
        · exact absurd rfl hab
        · exact Or.inr (Or.inr (Finset.pair_comm _ _))
        · exact Or.inr (Or.inl (Finset.pair_comm _ _))
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hab
      · rintro (rfl | rfl | rfl)
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair huv_lbl⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hzu.symm⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hzv⟩
    have hnd : ({e, ({st.lbl u, z} : Finset V), ({z, st.lbl v} : Finset V)} : Multiset (Finset V)).Nodup := by
      have h1 : e ≠ {st.lbl u, z} := fun h => hz_not_e (h ▸ by simp)
      have h2 : e ≠ {z, st.lbl v} := fun h => hz_not_e (h ▸ by simp)
      have h3 : ({st.lbl u, z} : Finset V) ≠ {z, st.lbl v} := by
        intro h; have : st.lbl u ∈ ({z, st.lbl v} : Finset V) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hzu h'.symm
        · exact huv_lbl h'
      simp [h1, h2, h3]
    rw [Finset.coe_toList]
    exact (Multiset.Nodup.ext (cliqueEdges T).nodup hnd).mpr (fun f => by rw [hset]; simp)
  refine ⟨st', ?_, ⟨fresh, by simp [st']⟩, fun _ _ => rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ => rfl, ?_, ?_⟩
    · intro d hd
      simp only [st', List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨by simp [c_new], hcnew_nd⟩
      · exact hC_val d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd))
    · simp only [st', List.flatten_cons]
      refine List.nodup_append.mpr ⟨hcnew_nd, hothers_flat_nd, ?_⟩
      intro x hx
      simp only [c_new, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact fun b hb hab => hdisj_c_others u ((hrot_mem u).mp (by simp)) (hab ▸ hb)
      · exact fun b hb hab => hfresh_not_others (hab ▸ hb)
      · exact fun b hb hab =>
          hdisj_c_others x ((hrot_mem x).mp (List.mem_cons_of_mem u (List.mem_cons.mpr hx))) (hab ▸ hb)
    · intro d hd x hx
      simp only [st', List.mem_cons, Finset.mem_insert] at hd ⊢
      rcases hd with rfl | hd
      · simp only [c_new, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact Or.inr (hC_v c hc_mem u ((hrot_mem u).mp (by simp)))
        · exact Or.inl rfl
        · exact Or.inr (hC_v c hc_mem x ((hrot_mem x).mp (List.mem_cons_of_mem u (List.mem_cons.mpr hx))))
      · exact Or.inr (hC_v d (hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)) x hx)
    · intro d hd q hq
      simp only [st', List.mem_cons] at hd
      rcases hd with rfl | hd
      · change q ∈ (u, fresh) :: (fresh, v) :: pathEdges (v :: rest ++ [u]) at hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · simp only [st', hlbl'_old u (hC_v c hc_mem u ((hrot_mem u).mp (by simp))), lbl', ↓reduceIte]
          exact hzu.symm
        · simp only [st', hlbl'_old v (hC_v c hc_mem v ((hrot_mem v).mp (by simp))), lbl', ↓reduceIte]
          exact hzv
        · have hq_rot : q ∈ cycPairs (u :: v :: rest) := List.mem_cons_of_mem (u, v) hq
          have hq_c : q ∈ cycPairs c := by
            have : q ∈ Multiset.ofList (cycPairs (u :: v :: rest)) := hq_rot
            rw [hrot_pairs] at this; exact this
          obtain ⟨hq1, hq2⟩ := mem_of_mem_cycPairs hq_c
          simp only [st', hlbl'_old _ (hC_v c hc_mem _ hq1), hlbl'_old _ (hC_v c hc_mem _ hq2)]
          exact hC_l c hc_mem q hq_c
      · have hd_st : d ∈ st.cycles := hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)
        obtain ⟨hq1, hq2⟩ := mem_of_mem_cycPairs hq
        simp only [st', hlbl'_old _ (hC_v d hd_st _ hq1), hlbl'_old _ (hC_v d hd_st _ hq2)]
        exact hC_l d hd_st q hq
    · have hvc : st'.verts.card = st.verts.card + 1 := Finset.card_insert_of_notMem hfresh_not_verts
      have hcl : st'.cycles.length = st.cycles.length := hperm_orig.length_eq.symm
      rw [hcomp'_img, hvc, hcl]
      rw [hcomp0_img] at hEul
      change ((st.verts.card + 1 : ℕ) : ℤ) - ((st.edgeCount + 2 : ℕ) : ℤ) +
        ((st.faceCount + 1 : ℕ) : ℤ) + (st.cycles.length : ℤ) ≤ 2 * (1 : ℤ)
      omega
  · ext x
    simp only [st', Finset.mem_image, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨a, rfl | ha, rfl⟩
      · right; simpa [lbl'] using hzT
      · left; exact ⟨a, ha, (hlbl'_old a ha).symm⟩
    · rintro (⟨a, ha, rfl⟩ | hxT)
      · exact ⟨a, Or.inr ha, hlbl'_old a ha⟩
      · rw [hTeq] at hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl
        · have huV := hC_v c hc_mem u ((hrot_mem u).mp (by simp))
          exact ⟨u, Or.inr huV, hlbl'_old u huV⟩
        · have hvV := hC_v c hc_mem v ((hrot_mem v).mp (by simp))
          exact ⟨v, Or.inr hvV, hlbl'_old v hvV⟩
        · exact ⟨fresh, Or.inl rfl, by simp [lbl']⟩
  · rw [hceT]
    have hBE_perm : ∀ L₁ L₂ : List (List ℕ), L₁.Perm L₂ →
        Multiset.ofList ((L₁.flatMap cycPairs).map (edgeLbl st.lbl)) =
        Multiset.ofList ((L₂.flatMap cycPairs).map (edgeLbl st.lbl)) := fun L₁ L₂ hp =>
      Multiset.coe_eq_coe.mpr ((hp.flatMap (fun _ _ => List.Perm.refl _)).map (edgeLbl st.lbl))
    have hBE_st : boundaryEdges st =
        Multiset.ofList (((u, v) :: pathEdges (v :: rest ++ [u])).map (edgeLbl st.lbl)) +
        Multiset.ofList ((others.flatMap cycPairs).map (edgeLbl st.lbl)) := by
      unfold boundaryEdges
      rw [hBE_perm st.cycles (c :: others) hperm_orig]
      simp only [List.flatMap_cons, List.map_append, ← Multiset.coe_add]
      congr 1
      have hcy : cycPairs (u :: v :: rest) = (u, v) :: pathEdges (v :: rest ++ [u]) := rfl
      rw [← hcy]
      have := congrArg (Multiset.map (edgeLbl st.lbl)) hrot_pairs
      simpa [Multiset.map_coe] using this.symm
    have hothers_lbl : ((others.flatMap cycPairs).map (edgeLbl lbl')) =
        ((others.flatMap cycPairs).map (edgeLbl st.lbl)) := by
      refine List.map_congr_left fun q hq => ?_
      rcases List.mem_flatMap.mp hq with ⟨d, hd, hqd⟩
      have hd_st := hperm_orig.mem_iff.mpr (List.mem_cons_of_mem c hd)
      obtain ⟨h1, h2⟩ := mem_of_mem_cycPairs hqd
      simp only [edgeLbl, hlbl'_old _ (hC_v d hd_st _ h1), hlbl'_old _ (hC_v d hd_st _ h2)]
    have htail_lbl : ((pathEdges (v :: rest ++ [u])).map (edgeLbl lbl')) =
        ((pathEdges (v :: rest ++ [u])).map (edgeLbl st.lbl)) := by
      refine List.map_congr_left fun q hq => ?_
      have hq_rot : q ∈ cycPairs (u :: v :: rest) := List.mem_cons_of_mem (u, v) hq
      have hq_c : q ∈ cycPairs c := by
        have : q ∈ Multiset.ofList (cycPairs (u :: v :: rest)) := hq_rot
        rw [hrot_pairs] at this; exact this
      obtain ⟨h1, h2⟩ := mem_of_mem_cycPairs hq_c
      simp only [edgeLbl, hlbl'_old _ (hC_v c hc_mem _ h1), hlbl'_old _ (hC_v c hc_mem _ h2)]
    have hBE_st' : boundaryEdges st' =
        ({({st.lbl u, z} : Finset V), ({z, st.lbl v} : Finset V)} : Multiset (Finset V)) +
        Multiset.ofList ((pathEdges (v :: rest ++ [u])).map (edgeLbl st.lbl)) +
        Multiset.ofList ((others.flatMap cycPairs).map (edgeLbl st.lbl)) := by
      unfold boundaryEdges
      simp only [st', List.flatMap_cons, List.map_append, ← Multiset.coe_add, hothers_lbl]
      congr 1
      change Multiset.ofList (((u, fresh) :: (fresh, v) :: pathEdges (v :: rest ++ [u])).map (edgeLbl lbl')) = _
      simp only [List.map_cons, htail_lbl]
      have h1 : edgeLbl lbl' (u, fresh) = {st.lbl u, z} := by
        simp [edgeLbl, hlbl'_old u (hC_v c hc_mem u ((hrot_mem u).mp (by simp))), lbl']
      have h2 : edgeLbl lbl' (fresh, v) = {z, st.lbl v} := by
        simp [edgeLbl, hlbl'_old v (hC_v c hc_mem v ((hrot_mem v).mp (by simp))), lbl']
      rw [h1, h2]
      have hpair_ms : ({({st.lbl u, z} : Finset V), ({z, st.lbl v} : Finset V)} : Multiset (Finset V)) =
          Multiset.ofList [{st.lbl u, z}, {z, st.lbl v}] := rfl
      rw [hpair_ms]
      change Multiset.ofList ([{st.lbl u, z}, {z, st.lbl v}] ++ _) = _
      rw [← Multiset.coe_add]
    rw [hBE_st, hBE_st']
    simp only [List.map_cons, huv_e]
    have hcons : Multiset.ofList (e :: ((pathEdges (v :: rest ++ [u])).map (edgeLbl st.lbl))) =
        {e} + Multiset.ofList ((pathEdges (v :: rest ++ [u])).map (edgeLbl st.lbl)) := rfl
    have hsplit1 : ({e, e} : Multiset (Finset V)) = {e} + {e} := rfl
    have hsplit2 : ({e, ({st.lbl u, z} : Finset V), {z, st.lbl v}} : Multiset (Finset V)) =
        {e} + {{st.lbl u, z}, {z, st.lbl v}} := rfl
    rw [hcons, hsplit1, hsplit2]
    abel

/-- **Connected Triangle-Complex Gluing Theorem (`glue_connected_triangles`):**
For any nonempty finite set `F` of triangles (`∀ T ∈ F, T.card = 3`) and interior edge set
`E_int ⊆ F.biUnion cliqueEdges` where every `e ∈ E_int` belongs to `2` triangles of `F`,
every `e ∈ E_bdry := F.biUnion cliqueEdges \ E_int` belongs to `1` triangle of `F`, and
`F` is connected via `E_int`-adjacency, there exists a final single-component valid state `st`
satisfying `ValidGlueState st`, `(st.verts.image st.comp).card = 1`, `st.faceCount = F.card`,
`st.edgeCount + E_int.card = 3 * F.card`, `boundaryEdges st = Multiset.ofList E_bdry.toList`,
and `st.verts.image st.lbl = vertsOf (F.biUnion cliqueEdges)`. -/
theorem glue_connected_triangles {F E_int : Finset (Finset V)}
    (hFne : F.Nonempty) (hF3 : ∀ T ∈ F, T.card = 3)
    (_hEint_sub : E_int ⊆ F.biUnion cliqueEdges)
    (hEint_deg2 : ∀ e ∈ E_int, (F.filter (fun T => e ∈ cliqueEdges T)).card = 2)
    (hEbdry_deg1 : ∀ e ∈ F.biUnion cliqueEdges \ E_int,
      (F.filter (fun T => e ∈ cliqueEdges T)).card = 1)
    (hFconn : ∀ T₁ ∈ F, ∀ T₂ ∈ F,
      Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ ∃ e ∈ E_int, e ∈ cliqueEdges A ∧ e ∈ cliqueEdges B) T₁ T₂) :
    let E_bdry := F.biUnion cliqueEdges \ E_int
    ∃ st : GlueState V,
      ValidGlueState st ∧
      (st.verts.image st.comp).card = 1 ∧
      st.faceCount = F.card ∧
      st.edgeCount + E_int.card = 3 * F.card ∧
      boundaryEdges st = Multiset.ofList E_bdry.toList ∧
      st.verts.image st.lbl = vertsOf (F.biUnion cliqueEdges) := by
  classical
  intro E_bdry
  let sideMultiset (G : Finset (Finset V)) : Multiset (Finset V) :=
    ∑ T ∈ G, Multiset.ofList (cliqueEdges T).toList
  have hside_count : ∀ G : Finset (Finset V), ∀ e : Finset V,
      (sideMultiset G).count e = (G.filter (fun T => e ∈ cliqueEdges T)).card := by
    intro G e
    induction G using Finset.induction_on with
    | empty => simp [sideMultiset]
    | @insert T G hTG ih =>
      simp only [sideMultiset, Finset.sum_insert hTG, Multiset.count_add, Finset.filter_insert]
      change (Multiset.ofList (cliqueEdges T).toList).count e + (sideMultiset G).count e = _
      rw [ih]
      by_cases heT : e ∈ cliqueEdges T
      · simp only [heT, ↓reduceIte, Finset.card_insert_of_notMem (fun h => hTG (Finset.mem_filter.mp h).1)]
        have h1 : (Multiset.ofList (cliqueEdges T).toList).count e = 1 := by
          rw [Finset.coe_toList, Multiset.count_eq_one_of_mem (cliqueEdges T).nodup heT]
        omega
      · simp only [heT, ↓reduceIte]
        have h0 : (Multiset.ofList (cliqueEdges T).toList).count e = 0 := by
          rw [Finset.coe_toList, Multiset.count_eq_zero]; exact heT
        omega
  have hcount_pair_zero : ∀ (S : Finset (Finset V)) (e : Finset V),
      e ∉ S → (∑ f ∈ S, ({f, f} : Multiset (Finset V))).count e = 0 := by
    intro S e heS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert f s hfs ihs =>
      rw [Finset.sum_insert hfs, Multiset.count_add, ihs (fun h => heS (Finset.mem_insert_of_mem h))]
      have hne : e ≠ f := fun h => heS (h ▸ Finset.mem_insert_self f s)
      have h0 : ({f, f} : Multiset (Finset V)).count e = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        change e ∈ f ::ₘ ({f} : Multiset (Finset V)) at hmem
        rw [Multiset.mem_cons, Multiset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> exact hne rfl
      omega
  have hPhase1 : ∀ n : ℕ, 1 ≤ n → n ≤ F.card →
      ∃ (G : Finset (Finset V)) (E_tree : Finset (Finset V)) (st : GlueState V),
        G ⊆ F ∧ G.card = n ∧ E_tree ⊆ E_int ∧ E_tree.card + 1 = n ∧
        ValidGlueState st ∧ st.verts.Nonempty ∧ (∀ x ∈ st.verts, st.comp x = 0) ∧
        st.faceCount = n ∧ st.edgeCount + E_tree.card = 3 * n ∧
        st.verts.image st.lbl = vertsOf (G.biUnion cliqueEdges) ∧
        boundaryEdges st + ∑ e ∈ E_tree, ({e, e} : Multiset (Finset V)) = sideMultiset G := by
    intro n
    induction n with
    | zero => intro h1; omega
    | succ k ih =>
      intro _ hle
      cases k with
      | zero =>
        obtain ⟨T₀, hT₀⟩ := hFne
        obtain ⟨st0, hV0, hverts0, hface0, hedge0, _, hcomp0, hlbl0, hbe0⟩ :=
          single_triangle_state (hF3 T₀ hT₀) 0 0
        have hT₀_verts : vertsOf (({T₀} : Finset (Finset V)).biUnion cliqueEdges) = T₀ := by
          ext v; simp only [Finset.singleton_biUnion, mem_vertsOf_iff]
          constructor
          · rintro ⟨e, he, hve⟩; exact (mem_cliqueEdges_iff.mp he).1 hve
          · intro hv
            have hpos : 0 < (T₀.erase v).card := by rw [Finset.card_erase_of_mem hv, hF3 T₀ hT₀]; omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            exact ⟨{v, u}, pair_mem_cliqueEdges_iff.mpr ⟨hv, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1.symm⟩, by simp⟩
        refine ⟨{T₀}, ∅, st0, Finset.singleton_subset_iff.mpr hT₀, rfl, Finset.empty_subset _, rfl,
          hV0, ⟨0, by rw [hverts0]; simp⟩, hcomp0, hface0, by simp [hedge0], by rw [hlbl0, hT₀_verts], by simp [sideMultiset, hbe0]⟩
      | succ m =>
        obtain ⟨G, E_tree, st, hGF, hGcard, hEt_sub, hEt_card, hV, hne, hcomp0, hface, hedge, hlbl, hbe⟩ :=
          ih (by omega) (by omega)
        have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
        have hFnotG : (F \ G).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hGF]; omega)
        obtain ⟨T₁, hT₁G⟩ := hGne
        obtain ⟨T₂, hT₂FG⟩ := hFnotG
        have hcross : ∃ A ∈ G, ∃ B ∈ F \ G, ∃ e ∈ E_int, e ∈ cliqueEdges A ∧ e ∈ cliqueEdges B := by
          have hr := hFconn T₁ (hGF hT₁G) T₂ (Finset.mem_sdiff.mp hT₂FG).1
          have haux : ∀ {X Y}, Relation.ReflTransGen
              (fun A B => A ∈ F ∧ B ∈ F ∧ ∃ e ∈ E_int, e ∈ cliqueEdges A ∧ e ∈ cliqueEdges B) X Y →
              X ∈ G → Y ∈ F \ G →
              ∃ A ∈ G, ∃ B ∈ F \ G, ∃ e ∈ E_int, e ∈ cliqueEdges A ∧ e ∈ cliqueEdges B := by
            intro X Y hrel
            induction hrel with
            | refl => intro h1 h2; exact absurd h1 (Finset.mem_sdiff.mp h2).2
            | @tail Z W _ hstep ih' =>
              intro hX hW
              by_cases hZG : Z ∈ G
              · rcases hstep with ⟨_, _, e, he, heZ, heW⟩
                exact ⟨Z, hZG, W, hW, e, he, heZ, heW⟩
              · exact ih' hX (Finset.mem_sdiff.mpr ⟨hstep.1, hZG⟩)
          exact haux hr hT₁G hT₂FG
        obtain ⟨A, hAG, T, hTFG, e, heInt, heA, heT⟩ := hcross
        have hTF : T ∈ F := (Finset.mem_sdiff.mp hTFG).1
        have hTnotG : T ∉ G := (Finset.mem_sdiff.mp hTFG).2
        have he_cnt_G : (sideMultiset G).count e = 1 := by
          rw [hside_count]
          have hsub : G.filter (fun Q => e ∈ cliqueEdges Q) ⊆ (F.filter (fun Q => e ∈ cliqueEdges Q)).erase T := by
            intro Q hQ
            obtain ⟨hQG, heQ⟩ := Finset.mem_filter.mp hQ
            exact Finset.mem_erase.mpr ⟨fun h => hTnotG (h ▸ hQG), Finset.mem_filter.mpr ⟨hGF hQG, heQ⟩⟩
          have hle1 : (G.filter (fun Q => e ∈ cliqueEdges Q)).card ≤ 1 := by
            calc (G.filter (fun Q => e ∈ cliqueEdges Q)).card
                ≤ ((F.filter (fun Q => e ∈ cliqueEdges Q)).erase T).card := Finset.card_le_card hsub
              _ = (F.filter (fun Q => e ∈ cliqueEdges Q)).card - 1 :=
                  Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTF, heT⟩)
              _ = 1 := by rw [hEint_deg2 e heInt]
          have hge1 : 1 ≤ (G.filter (fun Q => e ∈ cliqueEdges Q)).card :=
            Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAG, heA⟩⟩
          omega
        have he_not_Et : e ∉ E_tree := by
          intro hmem
          have hc := congrArg (Multiset.count e) hbe
          rw [Multiset.count_add, he_cnt_G] at hc
          have hge2 : 2 ≤ (∑ f ∈ E_tree, ({f, f} : Multiset (Finset V))).count e := by
            rw [← Finset.add_sum_erase _ _ hmem, Multiset.count_add]
            have : ({e, e} : Multiset (Finset V)).count e = 2 := by simp
            omega
          omega
        have he_in_st : e ∈ boundaryEdges st := by
          have hc := congrArg (Multiset.count e) hbe
          rw [Multiset.count_add, he_cnt_G, hcount_pair_zero E_tree e he_not_Et] at hc
          exact Multiset.count_pos.mp (by omega)
        obtain ⟨st', hV', hne', hcomp0', hface', hedge', hlbl', hbe'⟩ :=
          attach_and_glue_triangle st hV hne hcomp0 (hF3 T hTF) he_in_st heT
        have hT_verts : vertsOf (cliqueEdges T) = T := by
          ext v; simp only [mem_vertsOf_iff]
          constructor
          · rintro ⟨f, hf, hvf⟩; exact (mem_cliqueEdges_iff.mp hf).1 hvf
          · intro hv
            have hpos : 0 < (T.erase v).card := by rw [Finset.card_erase_of_mem hv, hF3 T hTF]; omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            exact ⟨{v, u}, pair_mem_cliqueEdges_iff.mpr ⟨hv, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1.symm⟩, by simp⟩
        refine ⟨insert T G, insert e E_tree, st',
          Finset.insert_subset hTF hGF, by rw [Finset.card_insert_of_notMem hTnotG, hGcard],
          Finset.insert_subset heInt hEt_sub, by rw [Finset.card_insert_of_notMem he_not_Et]; omega,
          hV', hne', hcomp0', by omega, by rw [Finset.card_insert_of_notMem he_not_Et]; omega, ?_, ?_⟩
        · rw [hlbl', hlbl, Finset.biUnion_insert, vertsOf_union, hT_verts, Finset.union_comm]
        · rw [Finset.sum_insert he_not_Et]
          simp only [sideMultiset, Finset.sum_insert hTnotG]
          have h1 := congrArg (· + ∑ f ∈ E_tree, ({f, f} : Multiset (Finset V))) hbe'
          calc boundaryEdges st' + ({e, e} + ∑ f ∈ E_tree, ({f, f} : Multiset (Finset V)))
              = (boundaryEdges st' + {e, e}) + ∑ f ∈ E_tree, ({f, f} : Multiset (Finset V)) := by abel
            _ = (boundaryEdges st + Multiset.ofList (cliqueEdges T).toList) +
                ∑ f ∈ E_tree, ({f, f} : Multiset (Finset V)) := h1
            _ = Multiset.ofList (cliqueEdges T).toList +
                (boundaryEdges st + ∑ f ∈ E_tree, ({f, f} : Multiset (Finset V))) := by abel
            _ = Multiset.ofList (cliqueEdges T).toList + sideMultiset G := by rw [hbe]
  obtain ⟨G, E_tree, st1, hGF, hGcard, hEt_sub, _, hV1, hne1, hcomp1, hface1, hedge1, hlbl1, hbe1⟩ :=
    hPhase1 F.card (Finset.card_pos.mpr hFne) (le_refl _)
  have hGeqF : G = F := Finset.eq_of_subset_of_card_le hGF (by omega)
  rw [hGeqF] at hGcard hlbl1 hbe1
  have hPhase2 : ∀ (R : Finset (Finset V)), R ⊆ E_int \ E_tree →
      ∃ st : GlueState V,
        ValidGlueState st ∧
        (st.verts.image st.comp).card = 1 ∧
        st.faceCount = F.card ∧
        st.edgeCount + (E_tree ∪ R).card = 3 * F.card ∧
        st.verts.image st.lbl = vertsOf (F.biUnion cliqueEdges) ∧
        boundaryEdges st + ∑ e ∈ E_tree ∪ R, ({e, e} : Multiset (Finset V)) = sideMultiset F := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      have hcomp_img : (st1.verts.image st1.comp).card = 1 := by
        have : st1.verts.image st1.comp = {0} := by
          ext y; simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨x, hx, h⟩ => h ▸ hcomp1 x hx, fun h => by obtain ⟨x, hx⟩ := hne1; exact ⟨x, hx, h ▸ hcomp1 x hx⟩⟩
        rw [this]; simp
      exact ⟨st1, hV1, hcomp_img, hface1, by simpa using hedge1, hlbl1, by simpa using hbe1⟩
    | @insert e R heR ih =>
      intro hsub
      have he_in_diff : e ∈ E_int \ E_tree := hsub (Finset.mem_insert_self e R)
      have heInt : e ∈ E_int := (Finset.mem_sdiff.mp he_in_diff).1
      have heNotEt : e ∉ E_tree := (Finset.mem_sdiff.mp he_in_diff).2
      have hRsub : R ⊆ E_int \ E_tree := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨st, hV, hcomp_card, hface, hedge, hlbl, hbe⟩ := ih hRsub
      have he_not_UR : e ∉ E_tree ∪ R := by simp [heNotEt, heR]
      have hcnt_st : (boundaryEdges st).count e = 2 := by
        have hc := congrArg (Multiset.count e) hbe
        rw [Multiset.count_add, hside_count, hEint_deg2 e heInt,
          hcount_pair_zero (E_tree ∪ R) e he_not_UR] at hc
        omega
      have hocc : ({e, e} : Multiset (Finset V)) ≤ boundaryEdges st := by
        rw [Multiset.le_iff_count]
        intro f
        by_cases hfe : f = e
        · subst hfe; simp [hcnt_st]
        · simp [hfe]
      have hEpos : 1 ≤ st.edgeCount := by
        have hle_tot : (E_tree ∪ insert e R).card ≤ E_int.card := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact hEt_sub h1
          · exact (Finset.mem_sdiff.mp (hsub h2)).1
        have hEint_le : 2 * E_int.card ≤ 3 * F.card := by
          have hdc : ∑ x ∈ E_int, (F.filter (fun T => x ∈ cliqueEdges T)).card =
              ∑ T ∈ F, (E_int.filter (fun x => x ∈ cliqueEdges T)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          have hl : ∑ x ∈ E_int, (F.filter (fun T => x ∈ cliqueEdges T)).card = 2 * E_int.card := by
            calc ∑ x ∈ E_int, (F.filter (fun T => x ∈ cliqueEdges T)).card
                = ∑ _x ∈ E_int, 2 := Finset.sum_congr rfl fun x hx => hEint_deg2 x hx
              _ = 2 * E_int.card := by simp [Nat.mul_comm]
          have hr : ∑ T ∈ F, (E_int.filter (fun x => x ∈ cliqueEdges T)).card ≤ 3 * F.card := by
            calc ∑ T ∈ F, (E_int.filter (fun x => x ∈ cliqueEdges T)).card
                ≤ ∑ T ∈ F, (cliqueEdges T).card := Finset.sum_le_sum fun T _ =>
                    Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
              _ = ∑ _T ∈ F, 3 := Finset.sum_congr rfl fun T hT => by rw [card_cliqueEdges, hF3 T hT]; decide
              _ = 3 * F.card := by simp [Nat.mul_comm]
          omega
        have hUR_lt : (E_tree ∪ R).card < (E_tree ∪ insert e R).card := by
          rw [Finset.union_insert, Finset.card_insert_of_notMem he_not_UR]; omega
        have hFpos : 1 ≤ F.card := Finset.card_pos.mpr hFne
        omega
      obtain ⟨st', c₁, c₂, hV', hface', hedge', hbe', hvsub', hlbl_eq', hlbl_img', hcomp_upd, _, hc1_mem, hc2_mem⟩ :=
        glue_one_edge_step st hV hEpos hocc
      have hc12 : c₁ = c₂ := by
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcomp_card
        have h1 : c₁ = c₀ := Finset.mem_singleton.mp (hc₀ ▸ hc1_mem)
        have h2 : c₂ = c₀ := Finset.mem_singleton.mp (hc₀ ▸ hc2_mem)
        exact h1.trans h2.symm
      have hcomp'_card : (st'.verts.image st'.comp).card = 1 := by
        have hne_st' : st'.verts.Nonempty := by
          have hne_lbl : (st'.verts.image st'.lbl).Nonempty := by
            rw [hlbl_img', hlbl]
            obtain ⟨T₀, hT₀⟩ := hFne
            have hpos : 0 < (cliqueEdges T₀).card := by rw [card_cliqueEdges, hF3 T₀ hT₀]; decide
            obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [(mem_cliqueEdges_iff.mp hf).2]; omega : 0 < f.card)
            exact ⟨a, mem_vertsOf_iff.mpr ⟨f, Finset.mem_biUnion.mpr ⟨T₀, hT₀, hf⟩, ha⟩⟩
          exact Finset.image_nonempty.mp hne_lbl
        have hsub_img : st'.verts.image st'.comp ⊆ st.verts.image st.comp := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [hcomp_upd x hx, hc12]
          by_cases h : st.comp x = c₂
          · simp only [h, ↓reduceIte]; exact hc2_mem
          · simp only [h, ↓reduceIte]; exact Finset.mem_image_of_mem _ (hvsub' hx)
        have hle1 : (st'.verts.image st'.comp).card ≤ 1 := hcomp_card ▸ Finset.card_le_card hsub_img
        have hge1 : 1 ≤ (st'.verts.image st'.comp).card := Finset.card_pos.mpr (hne_st'.image _)
        omega
      refine ⟨st', hV', hcomp'_card, by omega, ?_, by rw [hlbl_img', hlbl], ?_⟩
      · rw [Finset.union_insert, Finset.card_insert_of_notMem he_not_UR]; omega
      · rw [Finset.union_insert, Finset.sum_insert he_not_UR]
        calc boundaryEdges st' + ({e, e} + ∑ f ∈ E_tree ∪ R, ({f, f} : Multiset (Finset V)))
            = (boundaryEdges st' + {e, e}) + ∑ f ∈ E_tree ∪ R, ({f, f} : Multiset (Finset V)) := by abel
          _ = boundaryEdges st + ∑ f ∈ E_tree ∪ R, ({f, f} : Multiset (Finset V)) := by rw [hbe']
          _ = sideMultiset F := hbe
  obtain ⟨st, hV, hcomp_card, hface, hedge, hlbl, hbe⟩ :=
    hPhase2 (E_int \ E_tree) (Finset.Subset.refl _)
  have hUR_eq : E_tree ∪ (E_int \ E_tree) = E_int := Finset.union_sdiff_of_subset hEt_sub
  rw [hUR_eq] at hedge hbe
  have hbe_eq : boundaryEdges st = Multiset.ofList E_bdry.toList := by
    rw [Finset.coe_toList]
    ext e
    have hc := congrArg (Multiset.count e) hbe
    rw [Multiset.count_add, hside_count] at hc
    by_cases heInt : e ∈ E_int
    · rw [hEint_deg2 e heInt] at hc
      have h2 : (∑ f ∈ E_int, ({f, f} : Multiset (Finset V))).count e = 2 := by
        rw [← Finset.add_sum_erase _ _ heInt, Multiset.count_add,
          hcount_pair_zero (E_int.erase e) e (Finset.notMem_erase e E_int)]
        have h1 : ({e, e} : Multiset (Finset V)).count e = 2 := by simp
        omega
      have he_not_bdry : e ∉ E_bdry := fun h => (Finset.mem_sdiff.mp h).2 heInt
      rw [Multiset.count_eq_zero.mpr he_not_bdry]
      omega
    · have h0 : (∑ f ∈ E_int, ({f, f} : Multiset (Finset V))).count e = 0 :=
        hcount_pair_zero E_int e heInt
      by_cases heU : e ∈ F.biUnion cliqueEdges
      · have heB : e ∈ E_bdry := Finset.mem_sdiff.mpr ⟨heU, heInt⟩
        rw [hEbdry_deg1 e heB] at hc
        rw [Multiset.count_eq_one_of_mem E_bdry.nodup heB]
        omega
      · have heNotB : e ∉ E_bdry := fun h => heU (Finset.mem_sdiff.mp h).1
        have hfilt0 : (F.filter (fun T => e ∈ cliqueEdges T)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T hTF heT; exact heU (Finset.mem_biUnion.mpr ⟨T, hTF, heT⟩)
        rw [hfilt0] at hc
        rw [Multiset.count_eq_zero.mpr heNotB]
        omega
  exact ⟨st, hV, hcomp_card, hface, hedge, hbe_eq, hlbl⟩

end ConnectedTriangleGluing

section HeadlineK3Theorems

variable {V : Type*} [DecidableEq V]

/-- **Closed $K_3$-Trade Sharp Euler Bound (End-to-End, Zero Topological Axioms):**
Every edge-connected simple closed $K_3$-trade `(T₁, T₂)` on edge set `E` satisfies
`3 * (vertsOf E).card ≤ E.card + 6`. -/
theorem closed_k3_trade_euler_bound {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 3 E T₁) (hT₂ : IsKqDecomp 3 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    3 * (vertsOf E).card ≤ E.card + 6 := by
  classical
  let F := T₁ ∪ T₂
  have hFne : F.Nonempty := hne.mono Finset.subset_union_left
  have hF3 : ∀ T ∈ F, T.card = 3 := fun T hT =>
    (Finset.mem_union.mp hT).elim (hT₁.1 T) (hT₂.1 T)
  have hFbiU : F.biUnion cliqueEdges = E := by
    dsimp only [F]; rw [Finset.union_biUnion, hT₁.2.1, hT₂.2.1, Finset.union_self]
  have hdeg2 : ∀ e ∈ E, (F.filter (fun T => e ∈ cliqueEdges T)).card = 2 := by
    intro e he
    obtain ⟨Q₁, ⟨hQ₁, heQ₁⟩, huniq₁⟩ := unique_clique_of_mem_edges hT₁ he
    obtain ⟨Q₂, ⟨hQ₂, heQ₂⟩, huniq₂⟩ := unique_clique_of_mem_edges hT₂ he
    have hne12 : Q₁ ≠ Q₂ := fun h => Finset.disjoint_left.mp hdisjT hQ₁ (h ▸ hQ₂)
    have hfilt : F.filter (fun T => e ∈ cliqueEdges T) = {Q₁, Q₂} := by
      ext T; simp only [F, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hT1 | hT2, heT⟩
        · exact Or.inl (huniq₁ T ⟨hT1, heT⟩)
        · exact Or.inr (huniq₂ T ⟨hT2, heT⟩)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl hQ₁, heQ₁⟩
        · exact ⟨Or.inr hQ₂, heQ₂⟩
    rw [hfilt, Finset.card_pair hne12]
  have hFconn : ∀ A ∈ F, ∀ B ∈ F,
      Relation.ReflTransGen (fun X Y => X ∈ F ∧ Y ∈ F ∧ ∃ e ∈ E, e ∈ cliqueEdges X ∧ e ∈ cliqueEdges Y) A B := by
    intro A hA B hB
    have hr := hconn A hA B hB
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail X Y _ hadj ih =>
      obtain ⟨e, heX, heY⟩ := Finset.not_disjoint_iff.mp hadj.2.2
      have heE : e ∈ E := hFbiU ▸ Finset.mem_biUnion.mpr ⟨X, hadj.1, heX⟩
      exact (ih hadj.1).tail ⟨hadj.1, hadj.2.1, e, heE, heX, heY⟩
  obtain ⟨st, hV, hcomp1, hface, hedge, _, hlbl⟩ :=
    glue_connected_triangles hFne hF3 (hFbiU ▸ Finset.Subset.refl E) hdeg2
      (by rw [hFbiU, Finset.sdiff_self]; intro _ h; simp at h) hFconn
  have hE_3F : 2 * E.card = 3 * F.card := by
    have h1 := card_edges_of_decomp hT₁
    have h2 := card_edges_of_decomp hT₂
    have hFcard : F.card = T₁.card + T₂.card := Finset.card_union_of_disjoint hdisjT
    have hc32 : (3 : ℕ).choose 2 = 3 := by decide
    rw [hc32] at h1 h2
    omega
  have hV_ge : (vertsOf E).card ≤ st.verts.card := by
    rw [← hFbiU, ← hlbl]; exact Finset.card_image_le
  have hEul := hV.2.2.2.2.2
  rw [hcomp1] at hEul
  omega

/-- **Theorem 1 (Full End-to-End Resolution of Delcourt–Kelly–Postle Conjecture 11.3 for $q = 3$):**
Let `L` be any nonempty finite simple triangle-free graph of girth `≥ ℓ` (`ℓ ≥ 4`), and let
`(E_A, B₁, B₂)` be any `K_3`-absorber for `(E_L, V_L)` (DKP Definition 1.7). Then there exists
an active subgraph `E_H ⊆ E_A` with nonempty `U = vertsOf E_H \ V_L` such that
$$|E_H| \ge 3 |U| + (\ell - 3),$$
and hence the rooted density satisfies the strict inequality
$$\frac{|E_H|}{|U|} \ge 3 + \frac{\ell - 3}{|U|} > 3.$$
In particular (combining with DKP Theorem 1.14), $d_{\mathrm{abs}}(K_3) = 3$ with strict
non-attainment on every finite triangle-free $K_3$-divisible graph $L$. -/
theorem k3_absorber_sharp_barrier {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber 3 E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree 3 E_L) (hLgirth : HasGirthGe ℓ E_L) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      3 * (vertsOf E_H \ V_L).card + (ℓ - 3) ≤ E_H.card ∧
      (3 : ℝ) + ((ℓ - 3 : ℕ) : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤
        (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) := by
  classical
  have hAct := active_trade_of_absorber hAbs
  rcases hAct with ⟨hdisjT, hE₁sub, hdisjLE₁, hT₁, hT₂⟩
  set T₁ := B₁ \ B₂
  set T₂ := B₂ \ B₁
  set E₁ := T₁.biUnion cliqueEdges
  obtain ⟨e₀, he₀L⟩ := hLne
  have he₀U : e₀ ∈ E₁ ∪ E_L := Finset.mem_union_right _ he₀L
  rw [← hT₂.2.1, Finset.mem_biUnion] at he₀U
  obtain ⟨Q₀, hQ₀T₂, he₀Q₀⟩ := he₀U
  let F : Finset (Finset V) :=
    (T₁ ∪ T₂).filter (fun Q => Relation.ReflTransGen (cliqueAdj T₁ T₂) Q₀ Q)
  let S₁ := T₁.filter (fun Q => Q ∈ F)
  let S₂ := T₂.filter (fun Q => Q ∈ F)
  let E_H := S₁.biUnion cliqueEdges
  let E_2c := S₂.biUnion cliqueEdges
  let L_c := E_L.filter (fun e => e ∈ E_2c)
  have hF_closed : ∀ {A B}, A ∈ F → cliqueAdj T₁ T₂ A B → B ∈ F := fun hA hadj =>
    Finset.mem_filter.mpr ⟨hadj.2.1, Relation.ReflTransGen.tail (Finset.mem_filter.mp hA).2 hadj⟩
  have hS₁decomp : IsKqDecomp 3 E_H S₁ := by
    refine ⟨fun Q hQ => hT₁.1 Q (Finset.mem_filter.mp hQ).1, rfl, ?_⟩
    intro A hA B hB hne; exact hT₁.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
  have hS₂decomp : IsKqDecomp 3 E_2c S₂ := by
    refine ⟨fun Q hQ => hT₂.1 Q (Finset.mem_filter.mp hQ).1, rfl, ?_⟩
    intro A hA B hB hne; exact hT₂.2.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne
  have hEH_sub_E₁ : E_H ⊆ E₁ := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨Q, hQ, heQ⟩
    exact Finset.mem_biUnion.mpr ⟨Q, (Finset.mem_filter.mp hQ).1, heQ⟩
  have hEH_sub_EA : E_H ⊆ E_A := hEH_sub_E₁.trans hE₁sub
  have hdisj_EH_L : Disjoint E_H E_L := Disjoint.mono_left hEH_sub_E₁ hdisjLE₁.symm
  have hE2c_eq : E_2c = E_H ∪ L_c := by
    ext e; simp only [Finset.mem_union, L_c, Finset.mem_filter]
    constructor
    · intro he2
      have heU : e ∈ E₁ ∪ E_L := by
        rcases Finset.mem_biUnion.mp he2 with ⟨Q, hQ, heQ⟩
        rw [← hT₂.2.1, Finset.mem_biUnion]; exact ⟨Q, (Finset.mem_filter.mp hQ).1, heQ⟩
      rcases Finset.mem_union.mp heU with he₁ | heL
      · left
        rcases Finset.mem_biUnion.mp he2 with ⟨B, hBS₂, heB⟩
        rcases Finset.mem_biUnion.mp he₁ with ⟨A, hAT₁, heA⟩
        have hadj : cliqueAdj T₁ T₂ B A :=
          ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hBS₂).1,
           Finset.mem_union_left _ hAT₁, Finset.not_disjoint_iff.mpr ⟨e, heB, heA⟩⟩
        exact Finset.mem_biUnion.mpr
          ⟨A, Finset.mem_filter.mpr ⟨hAT₁, hF_closed (Finset.mem_filter.mp hBS₂).2 hadj⟩, heA⟩
      · exact Or.inr ⟨heL, he2⟩
    · rintro (heH | ⟨_, he2⟩)
      · rcases Finset.mem_biUnion.mp heH with ⟨A, hAS₁, heA⟩
        have heU : e ∈ E₁ ∪ E_L := Finset.mem_union_left _ (by
          rw [← hT₁.2.1, Finset.mem_biUnion]; exact ⟨A, (Finset.mem_filter.mp hAS₁).1, heA⟩)
        rw [← hT₂.2.1, Finset.mem_biUnion] at heU
        rcases heU with ⟨B, hBT₂, heB⟩
        have hadj : cliqueAdj T₁ T₂ A B :=
          ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hAS₁).1,
           Finset.mem_union_right _ hBT₂, Finset.not_disjoint_iff.mpr ⟨e, heA, heB⟩⟩
        exact Finset.mem_biUnion.mpr
          ⟨B, Finset.mem_filter.mpr ⟨hBT₂, hF_closed (Finset.mem_filter.mp hAS₁).2 hadj⟩, heB⟩
      · exact he2
  have hF_eq : F = S₁ ∪ S₂ := by
    ext Q; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hQF
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hQF).1 with h1 | h2
      · exact Or.inl ⟨h1, hQF⟩
      · exact Or.inr ⟨h2, hQF⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hF_biU : F.biUnion cliqueEdges = E_H ∪ L_c := by
    rw [hF_eq, Finset.union_biUnion]
    change E_H ∪ E_2c = E_H ∪ L_c
    rw [hE2c_eq, ← Finset.union_assoc, Finset.union_self]
  have hQ₀F : Q₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hQ₀T₂, Relation.ReflTransGen.refl⟩
  have hFne : F.Nonempty := ⟨Q₀, hQ₀F⟩
  have hF3 : ∀ T ∈ F, T.card = 3 := fun T hT => by
    rw [hF_eq, Finset.mem_union] at hT
    exact hT.elim (hS₁decomp.1 T) (hS₂decomp.1 T)
  have hdisjS : Disjoint S₁ S₂ :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjT
  have hdeg2 : ∀ e ∈ E_H, (F.filter (fun T => e ∈ cliqueEdges T)).card = 2 := by
    intro e he
    obtain ⟨Q₁, ⟨hQ₁, heQ₁⟩, hu₁⟩ := unique_clique_of_mem_edges hS₁decomp he
    obtain ⟨Q₂, ⟨hQ₂, heQ₂⟩, hu₂⟩ := unique_clique_of_mem_edges hS₂decomp (hE2c_eq ▸ Finset.mem_union_left _ he)
    have hne12 : Q₁ ≠ Q₂ := fun h => Finset.disjoint_left.mp hdisjS hQ₁ (h ▸ hQ₂)
    have hfilt : F.filter (fun T => e ∈ cliqueEdges T) = {Q₁, Q₂} := by
      ext T; rw [hF_eq]; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h2, heT⟩
        · exact Or.inl (hu₁ T ⟨h1, heT⟩)
        · exact Or.inr (hu₂ T ⟨h2, heT⟩)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl hQ₁, heQ₁⟩
        · exact ⟨Or.inr hQ₂, heQ₂⟩
    rw [hfilt, Finset.card_pair hne12]
  have hdisj_EH_Lc : Disjoint E_H L_c := Disjoint.mono_right (Finset.filter_subset _ _) hdisj_EH_L
  have hBdry_eq : F.biUnion cliqueEdges \ E_H = L_c := by
    rw [hF_biU, Finset.union_sdiff_cancel_left hdisj_EH_Lc]
  have hdeg1 : ∀ e ∈ F.biUnion cliqueEdges \ E_H, (F.filter (fun T => e ∈ cliqueEdges T)).card = 1 := by
    intro e he
    rw [hBdry_eq] at he
    have he2c : e ∈ E_2c := (Finset.mem_filter.mp he).2
    obtain ⟨Q₂, ⟨hQ₂, heQ₂⟩, hu₂⟩ := unique_clique_of_mem_edges hS₂decomp he2c
    have hfilt : F.filter (fun T => e ∈ cliqueEdges T) = {Q₂} := by
      ext T; rw [hF_eq]; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h2, heT⟩
        · exfalso
          exact Finset.disjoint_left.mp hdisj_EH_Lc (Finset.mem_biUnion.mpr ⟨T, h1, heT⟩) he
        · exact hu₂ T ⟨h2, heT⟩
      · rintro rfl; exact ⟨Or.inr hQ₂, heQ₂⟩
    rw [hfilt]; simp
  have hFconn : ∀ A ∈ F, ∀ B ∈ F,
      Relation.ReflTransGen (fun X Y => X ∈ F ∧ Y ∈ F ∧ ∃ e ∈ E_H, e ∈ cliqueEdges X ∧ e ∈ cliqueEdges Y) A B := by
    have hfrom0 : ∀ B ∈ F, Relation.ReflTransGen
        (fun X Y => X ∈ F ∧ Y ∈ F ∧ ∃ e ∈ E_H, e ∈ cliqueEdges X ∧ e ∈ cliqueEdges Y) Q₀ B := by
      intro B hB
      have hr := (Finset.mem_filter.mp hB).2
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail X Y hrX hadj ih =>
        have hXF : X ∈ F := Finset.mem_filter.mpr ⟨hadj.1, hrX⟩
        have hYF : Y ∈ F := Finset.mem_filter.mpr ⟨hadj.2.1, Relation.ReflTransGen.tail hrX hadj⟩
        obtain ⟨e, heX, heY⟩ := Finset.not_disjoint_iff.mp hadj.2.2
        by_cases hXY : X = Y
        · subst hXY; exact ih hXF
        · have heEH : e ∈ E_H := by
            have heU : e ∈ E_H ∪ L_c := hF_biU ▸ Finset.mem_biUnion.mpr ⟨X, hXF, heX⟩
            rcases Finset.mem_union.mp heU with h | h
            · exact h
            · exfalso
              have h1 := hdeg1 e (hBdry_eq ▸ h)
              have hge2 : 2 ≤ (F.filter (fun T => e ∈ cliqueEdges T)).card := by
                have hsub : ({X, Y} : Finset (Finset V)) ⊆ F.filter (fun T => e ∈ cliqueEdges T) := by
                  intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
                  rcases hZ with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨hXF, heX⟩
                  · exact Finset.mem_filter.mpr ⟨hYF, heY⟩
                calc 2 = ({X, Y} : Finset (Finset V)).card := (Finset.card_pair hXY).symm
                  _ ≤ _ := Finset.card_le_card hsub
              omega
          exact (ih hXF).tail ⟨hXF, hYF, e, heEH, heX, heY⟩
    have hsymm : ∀ {A B}, Relation.ReflTransGen
        (fun X Y => X ∈ F ∧ Y ∈ F ∧ ∃ e ∈ E_H, e ∈ cliqueEdges X ∧ e ∈ cliqueEdges Y) A B →
        Relation.ReflTransGen
        (fun X Y => X ∈ F ∧ Y ∈ F ∧ ∃ e ∈ E_H, e ∈ cliqueEdges X ∧ e ∈ cliqueEdges Y) B A := by
      intro A B h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        rcases hs with ⟨h1, h2, e, he, h3, h4⟩
        exact Relation.ReflTransGen.head ⟨h2, h1, e, he, h4, h3⟩ ih
    intro A hA B hB
    exact (hsymm (hfrom0 A hA)).trans (hfrom0 B hB)
  obtain ⟨st, hV, hcomp1, hface, hedge, hbe, hlbl⟩ :=
    glue_connected_triangles hFne hF3 (hF_biU ▸ Finset.subset_union_left) hdeg2 hdeg1 hFconn
  rw [hBdry_eq] at hbe
  set U := vertsOf E_H \ V_L
  have hUne : U.Nonempty := by
    have hnotSub : ¬ cliqueEdges Q₀ ⊆ E_L := hLfree Q₀ (hT₂.1 Q₀ hQ₀T₂)
    rw [Finset.not_subset] at hnotSub
    rcases hnotSub with ⟨e₁, he₁Q₀, he₁notL⟩
    have he₁E2 : e₁ ∈ E_2c := Finset.mem_biUnion.mpr ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀T₂, hQ₀F⟩, he₁Q₀⟩
    rw [hE2c_eq, Finset.mem_union] at he₁E2
    have he₁EH : e₁ ∈ E_H := he₁E2.resolve_right (fun h => he₁notL (Finset.mem_filter.mp h).1)
    have hnotVL : ¬ (e₁ ⊆ V_L) := hAbs.2.2.2.1 e₁ (hEH_sub_EA he₁EH)
    rw [Finset.not_subset] at hnotVL
    rcases hnotVL with ⟨w, hwe₁, hwnotVL⟩
    exact ⟨w, Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e₁, he₁EH, hwe₁⟩, hwnotVL⟩⟩
  have h3F_eq : 3 * F.card = 2 * E_H.card + L_c.card := by
    have h1 := card_edges_of_decomp hS₁decomp
    have h2 := card_edges_of_decomp hS₂decomp
    have hc32 : (3 : ℕ).choose 2 = 3 := by decide
    rw [hc32] at h1 h2
    have hFcard : F.card = S₁.card + S₂.card := by rw [hF_eq, Finset.card_union_of_disjoint hdisjS]
    have hE2card : E_2c.card = E_H.card + L_c.card := by rw [hE2c_eq, Finset.card_union_of_disjoint hdisj_EH_Lc]
    omega
  rcases hV with ⟨hC_val, hFlat_nd, hC_v, _, hC_l, hEul⟩
  let V_bdry := st.cycles.flatten.toFinset
  let V_int := st.verts \ V_bdry
  have hVb_sub : V_bdry ⊆ st.verts := by
    intro x hx
    rw [List.mem_toFinset, List.mem_flatten] at hx
    rcases hx with ⟨c, hc, hxc⟩
    exact hC_v c hc x hxc
  have hVb_card : V_bdry.card = L_c.card := by
    have h1 : V_bdry.card = st.cycles.flatten.length := List.toFinset_card_of_nodup hFlat_nd
    have h2 : st.cycles.flatten.length = (st.cycles.flatMap cycPairs).length := by
      have haux : ∀ L : List (List ℕ), (∀ c ∈ L, 2 ≤ c.length) →
          L.flatten.length = (L.flatMap cycPairs).length := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.flatten_cons, List.flatMap_cons, List.length_append]
          rw [cycPairs_length (hL c (by simp)), ih (fun d hd => hL d (List.mem_cons_of_mem c hd))]
      exact haux st.cycles (fun c hc => (hC_val c hc).1)
    have h3 : (st.cycles.flatMap cycPairs).length = L_c.card := by
      have hc := congrArg Multiset.card hbe
      unfold boundaryEdges at hc
      simpa using hc
    omega
  have hV_split : st.verts.card = V_int.card + L_c.card := by
    have h := Finset.card_sdiff_add_card_eq_card hVb_sub
    change V_int.card + V_bdry.card = st.verts.card at h
    omega
  have hVb_in_VL : ∀ x ∈ V_bdry, st.lbl x ∈ V_L := by
    intro x hx
    rw [List.mem_toFinset, List.mem_flatten] at hx
    rcases hx with ⟨c, hc, hxc⟩
    have hc2 := (hC_val c hc).1
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxc
    let p := (c[i], c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)))
    have hp : p ∈ cycPairs c := by rw [cycPairs_eq_ofFn hc2, List.mem_ofFn]; exact ⟨⟨i, hi⟩, rfl⟩
    have hpe : edgeLbl st.lbl p ∈ boundaryEdges st :=
      List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨c, hc, hp⟩, rfl⟩
    rw [hbe] at hpe
    have hpe_Lc : edgeLbl st.lbl p ∈ L_c := by simpa using hpe
    have heL : edgeLbl st.lbl p ∈ E_L := (Finset.mem_filter.mp hpe_Lc).1
    exact hAbs.2.2.1 (mem_vertsOf_iff.mpr ⟨edgeLbl st.lbl p, heL, by simp [edgeLbl, p, hxi]⟩)
  have hU_sub_Vint : U ⊆ V_int.image st.lbl := by
    intro w hw
    obtain ⟨hwEH, hwnotVL⟩ := Finset.mem_sdiff.mp hw
    have hw_img : w ∈ st.verts.image st.lbl := by
      rw [hlbl, hF_biU, vertsOf_union]; exact Finset.mem_union_left _ hwEH
    rcases Finset.mem_image.mp hw_img with ⟨x, hxV, rfl⟩
    refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxV, fun hxb => hwnotVL (hVb_in_VL x hxb)⟩, rfl⟩
  have hU_le_Vint : U.card ≤ V_int.card :=
    (Finset.card_le_card hU_sub_Vint).trans Finset.card_image_le
  have hL_c_pos : 1 ≤ L_c.card := by
    have he₀Lc : e₀ ∈ L_c := Finset.mem_filter.mpr
      ⟨he₀L, Finset.mem_biUnion.mpr ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀T₂, hQ₀F⟩, he₀Q₀⟩⟩
    exact Finset.card_pos.mpr ⟨e₀, he₀Lc⟩
  have hk_ge1 : 1 ≤ st.cycles.length := by
    by_contra h0
    have hnil : st.cycles = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : L_c.card = 0 := by
      have hc := congrArg Multiset.card hbe
      unfold boundaryEdges at hc
      rw [hnil] at hc; simpa using hc.symm
    omega
  have hall_nd_edges : ((st.cycles.flatMap cycPairs).map (edgeLbl st.lbl)).Nodup := by
    have hnd : (boundaryEdges st).Nodup := by rw [hbe, Finset.coe_toList]; exact L_c.nodup
    exact Multiset.coe_nodup.mp hnd
  have hcyc_ge_l : ∀ c ∈ st.cycles, ℓ ≤ c.length := by
    intro c hc
    have hnd_c : ((cycPairs c).map (edgeLbl st.lbl)).Nodup := by
      rcases List.append_of_mem hc with ⟨pre, post, hEq⟩
      rw [hEq] at hall_nd_edges
      simp only [List.flatMap_append, List.flatMap_cons, List.map_append] at hall_nd_edges
      exact (List.nodup_append.mp (List.nodup_append.mp hall_nd_edges).2.1).1
    have hinEL : ∀ p ∈ cycPairs c, edgeLbl st.lbl p ∈ E_L := by
      intro p hp
      have hmem : edgeLbl st.lbl p ∈ boundaryEdges st :=
        List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨c, hc, hp⟩, rfl⟩
      rw [hbe] at hmem
      have hmem_Lc : edgeLbl st.lbl p ∈ L_c := by simpa using hmem
      exact (Finset.mem_filter.mp hmem_Lc).1
    exact closed_trail_ge_girth hLgirth st.lbl c.length c rfl (hC_val c hc).1 (hC_l c hc) hnd_c hinEL
  have hLc_ge_kl : st.cycles.length * ℓ ≤ L_c.card := by
    have hsum : (st.cycles.map List.length).sum = L_c.card := by
      rw [← hVb_card, List.toFinset_card_of_nodup hFlat_nd, List.length_flatten]
    rw [← hsum]
    have haux : ∀ L : List (List ℕ), (∀ c ∈ L, ℓ ≤ c.length) →
        L.length * ℓ ≤ (L.map List.length).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hL c (by simp)
        have h2 := ih (fun d hd => hL d (List.mem_cons_of_mem c hd))
        omega
    exact haux st.cycles hcyc_ge_l
  rw [hcomp1] at hEul
  have hnat : 3 * U.card + (ℓ - 3) ≤ E_H.card := by
    have hkl : ℓ + 3 ≤ st.cycles.length * ℓ + 3 * st.cycles.length := by
      have : 1 * ℓ ≤ st.cycles.length * ℓ := Nat.mul_le_mul_right ℓ hk_ge1
      omega
    omega
  refine ⟨E_H, hEH_sub_EA, hUne, hnat, ?_⟩
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hUne
  have hreal : (3 : ℝ) * (U.card : ℝ) + ((ℓ - 3 : ℕ) : ℝ) ≤ (E_H.card : ℝ) := by exact_mod_cast hnat
  change (3 : ℝ) + ((ℓ - 3 : ℕ) : ℝ) / (U.card : ℝ) ≤ (E_H.card : ℝ) / (U.card : ℝ)
  rw [← mul_div_cancel_right₀ (3 : ℝ) (ne_of_gt hUpos), ← add_div]
  exact (div_le_div_iff_of_pos_right hUpos).mpr hreal

/-- **Explicit Connected Counterexample to the Un-Rooted Inequality $e(A) \ge 3|V(A)\setminus V(L)|$:**
On `Fin 23`, let `L = C_6` on `V_L = {0..5}`, let `A₀` be the explicit triangulated-disk absorber
(`|V(A₀) \ V_L| = 7`, `e(A₀) = 24 = 3 * 7 + 3`), and pinch two octahedra `K_{2,2,2}` onto vertices
`0` and `1` of `V_L` (`B₁ ∩ B₂ = ∅`, `V_L` independent in `A`). Then `A` is a valid `K_3`-absorber
for `L = C_6` with `|V(A) \ V_L| = 17` and `e(A) = 48 < 51 = 3 * 17` (ratio `48 / 17 < 3`),
while its boundary-bearing subgraph `A₀ ⊆ A` satisfies `e(A₀) = 24 = 3 * 7 + 3 > 3 * 7`. -/
def c6LeaveEdges : Finset (Finset (Fin 23)) :=
  {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}}

def c6LeaveVerts : Finset (Fin 23) :=
  {0, 1, 2, 3, 4, 5}

def c6DiskB1 : Finset (Finset (Fin 23)) :=
  {{0, 11, 6}, {1, 6, 7}, {2, 7, 8}, {3, 8, 9}, {4, 9, 10}, {5, 10, 11}, {6, 8, 12}, {9, 11, 12}}

def c6DiskB2 : Finset (Finset (Fin 23)) :=
  {{0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9}, {4, 5, 10}, {5, 0, 11},
   {6, 7, 8}, {9, 10, 11}, {8, 9, 12}, {11, 6, 12}}

def oct1B1 : Finset (Finset (Fin 23)) :=
  {{0, 14, 16}, {0, 15, 17}, {13, 14, 17}, {13, 15, 16}}

def oct1B2 : Finset (Finset (Fin 23)) :=
  {{0, 14, 17}, {0, 15, 16}, {13, 14, 16}, {13, 15, 17}}

def oct2B1 : Finset (Finset (Fin 23)) :=
  {{1, 19, 21}, {1, 20, 22}, {18, 19, 22}, {18, 20, 21}}

def oct2B2 : Finset (Finset (Fin 23)) :=
  {{1, 19, 22}, {1, 20, 21}, {18, 19, 21}, {18, 20, 22}}

/-- Fast canonical pair representation for finite `Fin 23` graph verification (zero `powersetCard`
kernel reduction!). -/
private def canonPair (a b : Fin 23) : Fin 23 × Fin 23 :=
  if a ≤ b then (a, b) else (b, a)

private def pairToFinset (p : Fin 23 × Fin 23) : Finset (Fin 23) :=
  {p.1, p.2}

private lemma pairToFinset_canonPair (a b : Fin 23) :
    pairToFinset (canonPair a b) = ({a, b} : Finset (Fin 23)) := by
  unfold canonPair pairToFinset
  split_ifs
  · rfl
  · exact Finset.pair_comm b a

private lemma pairToFinset_inj_sorted {p q : Fin 23 × Fin 23}
    (hp : p.1 < p.2) (hq : q.1 < q.2)
    (heq : pairToFinset p = pairToFinset q) : p = q := by
  have heq' : ({p.1, p.2} : Finset (Fin 23)) = {q.1, q.2} := heq
  have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin 23)) := heq' ▸ Finset.mem_insert_self p.1 {p.2}
  have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin 23)) := heq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
  rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
  · exact absurd (h1.trans h2.symm) (ne_of_lt hp)
  · exact Prod.ext h1 h2
  · exact absurd (lt_trans hp (h2 ▸ h1 ▸ hq)) (lt_irrefl _)
  · exact absurd (h1.trans h2.symm) (ne_of_lt hp)

private def triToFinset (t : Fin 23 × Fin 23 × Fin 23) : Finset (Fin 23) :=
  {t.1, t.2.1, t.2.2}

private def triCanonEdges (t : Fin 23 × Fin 23 × Fin 23) : List (Fin 23 × Fin 23) :=
  [canonPair t.1 t.2.1, canonPair t.2.1 t.2.2, canonPair t.1 t.2.2]

private lemma cliqueEdges_triToFinset {t : Fin 23 × Fin 23 × Fin 23}
    (h12 : t.1 ≠ t.2.1) (h13 : t.1 ≠ t.2.2) (h23 : t.2.1 ≠ t.2.2) :
    cliqueEdges (triToFinset t) = ((triCanonEdges t).map pairToFinset).toFinset := by
  ext e
  simp only [mem_cliqueEdges_iff, triToFinset, triCanonEdges, List.map_cons, List.map_nil,
    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, pairToFinset_canonPair]
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair hcard
    have hx := hsub (Finset.mem_insert_self x {y})
    have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact absurd rfl hxy
  · rintro (rfl | rfl | rfl)
    · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair h12⟩
    · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair h23⟩
    · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair h13⟩

private def c6LeaveList : List (Fin 23 × Fin 23) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]

private def c6DiskB1List : List (Fin 23 × Fin 23 × Fin 23) :=
  [(0, 11, 6), (1, 6, 7), (2, 7, 8), (3, 8, 9), (4, 9, 10), (5, 10, 11), (6, 8, 12), (9, 11, 12)]

private def c6DiskB2List : List (Fin 23 × Fin 23 × Fin 23) :=
  [(0, 1, 6), (1, 2, 7), (2, 3, 8), (3, 4, 9), (4, 5, 10), (5, 0, 11),
   (6, 7, 8), (9, 10, 11), (8, 9, 12), (11, 6, 12)]

private def oct1B1List : List (Fin 23 × Fin 23 × Fin 23) :=
  [(0, 14, 16), (0, 15, 17), (13, 14, 17), (13, 15, 16)]

private def oct1B2List : List (Fin 23 × Fin 23 × Fin 23) :=
  [(0, 14, 17), (0, 15, 16), (13, 14, 16), (13, 15, 17)]

private def oct2B1List : List (Fin 23 × Fin 23 × Fin 23) :=
  [(1, 19, 21), (1, 20, 22), (18, 19, 22), (18, 20, 21)]

private def oct2B2List : List (Fin 23 × Fin 23 × Fin 23) :=
  [(1, 19, 22), (1, 20, 21), (18, 19, 21), (18, 20, 22)]

private lemma biUnion_triList_eq (L : List (Fin 23 × Fin 23 × Fin 23))
    (hdist : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    (L.map triToFinset).toFinset.biUnion cliqueEdges =
      ((L.flatMap triCanonEdges).map pairToFinset).toFinset := by
  ext e
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨Q, ⟨t, htL, rfl⟩, heQ⟩
    obtain ⟨h12, h13, h23⟩ := hdist t htL
    rw [cliqueEdges_triToFinset h12 h13 h23, List.mem_toFinset, List.mem_map] at heQ
    rcases heQ with ⟨p, hp, rfl⟩
    exact ⟨p, ⟨t, htL, hp⟩, rfl⟩
  · rintro ⟨p, ⟨t, htL, hp⟩, rfl⟩
    obtain ⟨h12, h13, h23⟩ := hdist t htL
    refine ⟨triToFinset t, ⟨t, htL, rfl⟩, ?_⟩
    rw [cliqueEdges_triToFinset h12 h13 h23, List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, rfl⟩

private lemma isKqDecomp_of_triList (L : List (Fin 23 × Fin 23 × Fin 23))
    (hdist : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hnd : (L.flatMap triCanonEdges).Nodup)
    (hsorted : ∀ p ∈ L.flatMap triCanonEdges, p.1 < p.2) :
    IsKqDecomp 3 (((L.flatMap triCanonEdges).map pairToFinset).toFinset)
      ((L.map triToFinset).toFinset) := by
  refine ⟨?_, biUnion_triList_eq L hdist, ?_⟩
  · intro Q hQ
    rw [List.mem_toFinset, List.mem_map] at hQ
    rcases hQ with ⟨t, htL, rfl⟩
    obtain ⟨h12, h13, h23⟩ := hdist t htL
    dsimp only [triToFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [List.mem_toFinset, List.mem_map] at hQ₁ hQ₂
    rcases hQ₁ with ⟨t₁, ht₁, rfl⟩
    rcases hQ₂ with ⟨t₂, ht₂, rfl⟩
    have htne : t₁ ≠ t₂ := fun h => hne (congrArg triToFinset h)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨a1, a2, a3⟩ := hdist t₁ ht₁
    obtain ⟨b1, b2, b3⟩ := hdist t₂ ht₂
    rw [cliqueEdges_triToFinset a1 a2 a3, List.mem_toFinset, List.mem_map] at he₁
    rw [cliqueEdges_triToFinset b1 b2 b3, List.mem_toFinset, List.mem_map] at he₂
    rcases he₁ with ⟨p₁, hp₁, rfl⟩
    rcases he₂ with ⟨p₂, hp₂, heq⟩
    have hp_eq : p₁ = p₂ := pairToFinset_inj_sorted
      (hsorted p₁ (List.mem_flatMap.mpr ⟨t₁, ht₁, hp₁⟩))
      (hsorted p₂ (List.mem_flatMap.mpr ⟨t₂, ht₂, hp₂⟩)) heq.symm
    subst hp_eq
    have hdup : ∀ (M : List (Fin 23 × Fin 23 × Fin 23)),
        (M.flatMap triCanonEdges).Nodup →
        ∀ x ∈ M, ∀ y ∈ M, x ≠ y → ∀ p, p ∈ triCanonEdges x → p ∉ triCanonEdges y := by
      intro M hM
      induction M with
      | nil => intro _ hx; simp at hx
      | cons a rest ih =>
        rw [List.flatMap_cons, List.nodup_append] at hM
        intro x hx y hy hxy p hpx hpy
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact hxy rfl
        · exact hM.2.2 p hpx p (List.mem_flatMap.mpr ⟨y, hy, hpy⟩) rfl
        · exact hM.2.2 p hpy p (List.mem_flatMap.mpr ⟨x, hx, hpx⟩) rfl
        · exact ih hM.2.1 x hx y hy hxy p hpx hpy
    exact hdup L hnd t₁ ht₁ t₂ ht₂ htne p₁ hp₁ hp₂

private lemma card_pairList_toFinset (E : List (Fin 23 × Fin 23))
    (hnd : E.Nodup) (hsorted : ∀ p ∈ E, p.1 < p.2) :
    (E.map pairToFinset).toFinset.card = E.length := by
  have hnd_map : (E.map pairToFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro p hp q hq heq
    exact pairToFinset_inj_sorted (hsorted p hp) (hsorted q hq) heq
  rw [List.toFinset_card_of_nodup hnd_map, List.length_map]

private lemma vertsOf_pairList_eq (E : List (Fin 23 × Fin 23)) :
    vertsOf ((E.map pairToFinset).toFinset) = (E.flatMap (fun p => [p.1, p.2])).toFinset := by
  ext v
  simp only [mem_vertsOf_iff, List.mem_toFinset, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨p, hpE, rfl⟩, hvp⟩
    simp only [pairToFinset, Finset.mem_insert, Finset.mem_singleton] at hvp
    exact ⟨p, hpE, hvp⟩
  · rintro ⟨p, hpE, hv⟩
    exact ⟨pairToFinset p, ⟨p, hpE, rfl⟩, by simp [pairToFinset, hv]⟩

theorem unrooted_counterexample_c6 :
    let B₁ := c6DiskB1 ∪ oct1B1 ∪ oct2B1
    let B₂ := c6DiskB2 ∪ oct1B2 ∪ oct2B2
    let E_A := B₁.biUnion cliqueEdges
    let E_A0 := c6DiskB1.biUnion cliqueEdges
    IsKqAbsorber 3 c6LeaveEdges E_A c6LeaveVerts B₁ B₂ ∧
    Disjoint B₁ B₂ ∧
    (vertsOf E_A \ c6LeaveVerts).card = 17 ∧
    E_A.card = 48 ∧
    E_A.card < 3 * (vertsOf E_A \ c6LeaveVerts).card ∧
    (vertsOf E_A0 \ c6LeaveVerts).card = 7 ∧
    E_A0.card = 24 := by
  intro B₁ B₂ E_A E_A0
  let L₁ := c6DiskB1List ++ oct1B1List ++ oct2B1List
  let L₂ := c6DiskB2List ++ oct1B2List ++ oct2B2List
  let E₁List := L₁.flatMap triCanonEdges
  let E₂List := L₂.flatMap triCanonEdges
  let E₀List := c6DiskB1List.flatMap triCanonEdges
  have hB₁_eq : B₁ = (L₁.map triToFinset).toFinset := by
    ext Q; simp [B₁, L₁, c6DiskB1, oct1B1, oct2B1, c6DiskB1List, oct1B1List, oct2B1List, triToFinset]
    tauto
  have hB₂_eq : B₂ = (L₂.map triToFinset).toFinset := by
    ext Q; simp [B₂, L₂, c6DiskB2, oct1B2, oct2B2, c6DiskB2List, oct1B2List, oct2B2List, triToFinset]
    tauto
  have hB₀_eq : c6DiskB1 = (c6DiskB1List.map triToFinset).toFinset := by
    ext Q; simp [c6DiskB1, c6DiskB1List, triToFinset]
  have hEL_eq : c6LeaveEdges = (c6LeaveList.map pairToFinset).toFinset := by
    ext e; simp [c6LeaveEdges, c6LeaveList, pairToFinset, Finset.pair_comm (5 : Fin 23) 0]
  have hdist₁ : ∀ t ∈ L₁, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    have hb : L₁.all (fun t => decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true := by decide
    intro t ht; exact of_decide_eq_true (List.all_eq_true.mp hb t ht)
  have hdist₂ : ∀ t ∈ L₂, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    have hb : L₂.all (fun t => decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true := by decide
    intro t ht; exact of_decide_eq_true (List.all_eq_true.mp hb t ht)
  have hdist₀ : ∀ t ∈ c6DiskB1List, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    have hb : c6DiskB1List.all (fun t => decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true := by decide
    intro t ht; exact of_decide_eq_true (List.all_eq_true.mp hb t ht)
  have hnd₁ : E₁List.Nodup := by decide
  have hnd₂ : E₂List.Nodup := by decide
  have hnd₀ : E₀List.Nodup := by decide
  have hsort₁ : ∀ p ∈ E₁List, p.1 < p.2 := by
    have hb : E₁List.all (fun p => decide (p.1 < p.2)) = true := by decide
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp hb p hp)
  have hsort₂ : ∀ p ∈ E₂List, p.1 < p.2 := by
    have hb : E₂List.all (fun p => decide (p.1 < p.2)) = true := by decide
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp hb p hp)
  have hsort₀ : ∀ p ∈ E₀List, p.1 < p.2 := by
    have hb : E₀List.all (fun p => decide (p.1 < p.2)) = true := by decide
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp hb p hp)
  have hsortL : ∀ p ∈ c6LeaveList, p.1 < p.2 := by
    have hb : c6LeaveList.all (fun p => decide (p.1 < p.2)) = true := by decide
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp hb p hp)
  have hEA_eq : E_A = (E₁List.map pairToFinset).toFinset := by
    dsimp only [E_A]; rw [hB₁_eq]; exact biUnion_triList_eq L₁ hdist₁
  have hEA0_eq : E_A0 = (E₀List.map pairToFinset).toFinset := by
    dsimp only [E_A0]; rw [hB₀_eq]; exact biUnion_triList_eq c6DiskB1List hdist₀
  have hE₂_eq : (E₂List.map pairToFinset).toFinset = E_A ∪ c6LeaveEdges := by
    rw [hEA_eq, hEL_eq]
    have hfwd : E₂List.all (fun p => decide (p ∈ E₁List ∨ p ∈ c6LeaveList)) = true := by decide
    have hrev1 : E₁List.all (fun p => decide (p ∈ E₂List)) = true := by decide
    have hrev2 : c6LeaveList.all (fun p => decide (p ∈ E₂List)) = true := by decide
    ext e
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases of_decide_eq_true (List.all_eq_true.mp hfwd p hp) with h1 | h2
      · exact Or.inl ⟨p, h1, rfl⟩
      · exact Or.inr ⟨p, h2, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, of_decide_eq_true (List.all_eq_true.mp hrev1 p hp), rfl⟩
      · exact ⟨p, of_decide_eq_true (List.all_eq_true.mp hrev2 p hp), rfl⟩
  have hdecomp₁ : IsKqDecomp 3 E_A B₁ := by
    rw [hEA_eq, hB₁_eq]; exact isKqDecomp_of_triList L₁ hdist₁ hnd₁ hsort₁
  have hdecomp₂ : IsKqDecomp 3 (E_A ∪ c6LeaveEdges) B₂ := by
    rw [← hE₂_eq, hB₂_eq]; exact isKqDecomp_of_triList L₂ hdist₂ hnd₂ hsort₂
  have hEA_card : E_A.card = 48 := by
    rw [hEA_eq, card_pairList_toFinset E₁List hnd₁ hsort₁]; decide
  have hEA0_card : E_A0.card = 24 := by
    rw [hEA0_eq, card_pairList_toFinset E₀List hnd₀ hsort₀]; decide
  have hU_eq : vertsOf E_A \ c6LeaveVerts =
      (Finset.univ.filter (fun v : Fin 23 => 6 ≤ v.1)) := by
    rw [hEA_eq, vertsOf_pairList_eq]
    have hv_iff : ∀ v : Fin 23, (v ∈ E₁List.flatMap (fun p => [p.1, p.2]) ∧ 6 ≤ v.1) ↔ 6 ≤ v.1 := by decide
    ext v
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hVL : v ∉ c6LeaveVerts ↔ 6 ≤ v.1 := by
      revert v; decide
    rw [hVL]
    exact hv_iff v
  have hU_card : (vertsOf E_A \ c6LeaveVerts).card = 17 := by
    rw [hU_eq]; decide
  have hU0_eq : vertsOf E_A0 \ c6LeaveVerts =
      (Finset.univ.filter (fun v : Fin 23 => 6 ≤ v.1 ∧ v.1 ≤ 12)) := by
    rw [hEA0_eq, vertsOf_pairList_eq]
    have hv_iff : ∀ v : Fin 23, (v ∈ E₀List.flatMap (fun p => [p.1, p.2]) ∧ 6 ≤ v.1) ↔
        (6 ≤ v.1 ∧ v.1 ≤ 12) := by decide
    ext v
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hVL : v ∉ c6LeaveVerts ↔ 6 ≤ v.1 := by
      revert v; decide
    rw [hVL]
    exact hv_iff v
  have hU0_card : (vertsOf E_A0 \ c6LeaveVerts).card = 7 := by
    rw [hU0_eq]; decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hdecomp₁, hdecomp₂⟩, ?_, hU_card, hEA_card, by omega, hU0_card, hEA0_card⟩
  · intro e he
    rw [hEL_eq, List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    exact Finset.card_pair (ne_of_lt (hsortL p hp))
  · intro e he
    rw [hEA_eq, List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    exact Finset.card_pair (ne_of_lt (hsort₁ p hp))
  · rw [hEL_eq, vertsOf_pairList_eq]
    intro v hv
    rw [List.mem_toFinset] at hv
    have : ∀ x : Fin 23, x ∈ c6LeaveList.flatMap (fun p => [p.1, p.2]) → x ∈ c6LeaveVerts := by decide
    exact this v hv
  · intro e he hsub
    rw [hEA_eq, List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    have hp1 : p.1 ∈ c6LeaveVerts := hsub (Finset.mem_insert_self p.1 {p.2})
    have hp2 : p.2 ∈ c6LeaveVerts := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2))
    have hno : E₁List.all (fun q => decide (¬ (q.1.1 < 6 ∧ q.2.1 < 6))) = true := by decide
    have hvl_lt : ∀ x : Fin 23, x ∈ c6LeaveVerts → x.1 < 6 := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hno p hp) ⟨hvl_lt p.1 hp1, hvl_lt p.2 hp2⟩
  · rw [hEL_eq, hEA_eq, Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset, List.mem_map] at he1 he2
    rcases he1 with ⟨p₁, hp₁, rfl⟩
    rcases he2 with ⟨p₂, hp₂, heq⟩
    have hpeq := pairToFinset_inj_sorted (hsortL p₁ hp₁) (hsort₁ p₂ hp₂) heq.symm
    subst hpeq
    have hdisj_list : c6LeaveList.all (fun p => decide (p ∉ E₁List)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hdisj_list p₁ hp₁) hp₂
  · rw [hB₁_eq, hB₂_eq, Finset.disjoint_left]
    intro Q hQ1 hQ2
    rw [List.mem_toFinset, List.mem_map] at hQ1 hQ2
    rcases hQ1 with ⟨t₁, ht₁, rfl⟩
    rcases hQ2 with ⟨t₂, ht₂, heq⟩
    have hv1 : t₁.1 ∈ triToFinset t₂ := heq ▸ by simp [triToFinset]
    have hv2 : t₁.2.1 ∈ triToFinset t₂ := heq ▸ by simp [triToFinset]
    have hv3 : t₁.2.2 ∈ triToFinset t₂ := heq ▸ by simp [triToFinset]
    have hno_tri : L₁.all (fun x => L₂.all (fun y =>
        decide (¬ ((x.1 = y.1 ∨ x.1 = y.2.1 ∨ x.1 = y.2.2) ∧
           (x.2.1 = y.1 ∨ x.2.1 = y.2.1 ∨ x.2.1 = y.2.2) ∧
           (x.2.2 = y.1 ∨ x.2.2 = y.2.1 ∨ x.2.2 = y.2.2))))) = true := by decide
    have hmem_or : ∀ (v : Fin 23) (y : Fin 23 × Fin 23 × Fin 23),
        v ∈ triToFinset y → (v = y.1 ∨ v = y.2.1 ∨ v = y.2.2) := by
      intro v y hv; simpa [triToFinset] using hv
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hno_tri t₁ ht₁) t₂ ht₂)
      ⟨hmem_or _ t₂ hv1, hmem_or _ t₂ hv2, hmem_or _ t₂ hv3⟩

/-- Existential form of the explicit `C_6 + 2 Oct` counterexample: there exists a connected
`2`-regular triangle-free `6`-cycle `(E_L, V_L)` and a `K_3`-absorber `(E_A, B₁, B₂)` with
`Disjoint B₁ B₂`, `|V(A) \ V(L)| = 17`, `|E(A)| = 48 < 3 * 17`, and a boundary-bearing
sub-decomposition `B₀ ⊆ B₁` with `|V(A₀) \ V(L)| = 7` and `|E(A₀)| = 24`. -/
theorem exists_unrooted_counterexample_c6 :
    ∃ (E_L E_A : Finset (Finset (Fin 23))) (V_L : Finset (Fin 23))
      (B₁ B₂ B₀ : Finset (Finset (Fin 23))),
      E_L.card = 6 ∧
      V_L.card = 6 ∧
      IsKqFree 3 E_L ∧
      IsGraphConnectedOn E_L V_L ∧
      (∀ v ∈ V_L, degOf E_L v = 2) ∧
      IsKqAbsorber 3 E_L E_A V_L B₁ B₂ ∧
      Disjoint B₁ B₂ ∧
      (vertsOf E_A \ V_L).card = 17 ∧
      E_A.card = 48 ∧
      E_A.card < 3 * (vertsOf E_A \ V_L).card ∧
      B₀ ⊆ B₁ ∧
      (vertsOf (B₀.biUnion cliqueEdges) \ V_L).card = 7 ∧
      (B₀.biUnion cliqueEdges).card = 24 := by
  obtain ⟨hAbs, hDisj, hU, hEA, hlt, hU0, hEA0⟩ := unrooted_counterexample_c6
  have hEL_eq : c6LeaveEdges = (c6LeaveList.map pairToFinset).toFinset := by
    ext e; simp [c6LeaveEdges, c6LeaveList, pairToFinset, Finset.pair_comm (5 : Fin 23) 0]
  have hsortL : ∀ p ∈ c6LeaveList, p.1 < p.2 := by
    have hb : c6LeaveList.all (fun p => decide (p.1 < p.2)) = true := by decide
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp hb p hp)
  have hndL : c6LeaveList.Nodup := by decide
  have hEL_card : c6LeaveEdges.card = 6 := by
    rw [hEL_eq, card_pairList_toFinset c6LeaveList hndL hsortL]; decide
  have hVL_card : c6LeaveVerts.card = 6 := by decide
  have hL_edge_iff : ∀ a b : Fin 23, ({a, b} : Finset (Fin 23)) ∈ c6LeaveEdges ↔
      canonPair a b ∈ c6LeaveList := by
    intro a b
    rw [hEL_eq, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, heq⟩
      have hne : a ≠ b := by
        intro h; subst h
        have hc := congrArg Finset.card heq
        rw [pairToFinset, Finset.card_pair (ne_of_lt (hsortL p hp)), Finset.pair_eq_singleton,
          Finset.card_singleton] at hc
        omega
      have hcp_lt : (canonPair a b).1 < (canonPair a b).2 := by
        unfold canonPair; split_ifs with h
        · exact lt_of_le_of_ne h hne
        · exact lt_of_not_ge h
      have hpeq := pairToFinset_inj_sorted (hsortL p hp) hcp_lt (heq.trans (pairToFinset_canonPair a b).symm)
      exact hpeq ▸ hp
    · intro hmem
      exact ⟨canonPair a b, hmem, pairToFinset_canonPair a b⟩
  have hLfree : IsKqFree 3 c6LeaveEdges := by
    have hbip : c6LeaveList.all (fun p => decide (p.1.1 % 2 ≠ p.2.1 % 2)) = true := by decide
    have hpar : ∀ x y : Fin 23, ({x, y} : Finset (Fin 23)) ∈ c6LeaveEdges → x.1 % 2 ≠ y.1 % 2 := by
      intro x y hxy
      have hm := (hL_edge_iff x y).mp hxy
      have hp := of_decide_eq_true (List.all_eq_true.mp hbip _ hm)
      unfold canonPair at hp
      split_ifs at hp
      · exact hp
      · exact hp.symm
    intro Q hQ hsub
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hQ
    have h1 := hpar a b (hsub (pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hab⟩))
    have h2 := hpar a c (hsub (pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hac⟩))
    have h3 := hpar b c (hsub (pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hbc⟩))
    omega
  have hLconn : IsGraphConnectedOn c6LeaveEdges c6LeaveVerts := by
    have hstep : ∀ (a b : Fin 23), canonPair a b ∈ c6LeaveList → edgeAdj c6LeaveEdges a b :=
      fun a b h => (hL_edge_iff a b).mpr h
    have h01 : edgeAdj c6LeaveEdges 0 1 := hstep 0 1 (by decide)
    have h12 : edgeAdj c6LeaveEdges 1 2 := hstep 1 2 (by decide)
    have h23 : edgeAdj c6LeaveEdges 2 3 := hstep 2 3 (by decide)
    have h34 : edgeAdj c6LeaveEdges 3 4 := hstep 3 4 (by decide)
    have h45 : edgeAdj c6LeaveEdges 4 5 := hstep 4 5 (by decide)
    have hreach0 : ∀ v ∈ c6LeaveVerts, Relation.ReflTransGen (edgeAdj c6LeaveEdges) 0 v := by
      intro v hv
      simp only [c6LeaveVerts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01
      · exact (Relation.ReflTransGen.single h01).tail h12
      · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
      · exact (((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34
      · exact ((((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34).tail h45
    have hsymm : ∀ {x y : Fin 23}, Relation.ReflTransGen (edgeAdj c6LeaveEdges) x y →
        Relation.ReflTransGen (edgeAdj c6LeaveEdges) y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        have hcb : edgeAdj c6LeaveEdges c b := by
          unfold edgeAdj at hbc ⊢; rwa [Finset.pair_comm]
        exact Relation.ReflTransGen.head hcb ih
    intro u hu v hv
    exact (hsymm (hreach0 u hu)).trans (hreach0 v hv)
  have hLreg : ∀ v ∈ c6LeaveVerts, degOf c6LeaveEdges v = 2 := by
    intro v hv
    have hfilt : c6LeaveEdges.filter (fun e => v ∈ e) =
        ((c6LeaveList.filter (fun p => decide (v = p.1 ∨ v = p.2))).map pairToFinset).toFinset := by
      rw [hEL_eq]
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hvp⟩
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        simpa [pairToFinset] using hvp
      · rintro ⟨p, ⟨hp, hvp⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, by simpa [pairToFinset] using hvp⟩
    unfold degOf
    rw [hfilt, card_pairList_toFinset _ (hndL.filter _) (fun p hp => hsortL p (List.mem_filter.mp hp).1)]
    have hdeg2 : ∀ x : Fin 23, x ∈ c6LeaveVerts →
        (c6LeaveList.filter (fun p => decide (x = p.1 ∨ x = p.2))).length = 2 := by decide
    exact hdeg2 v hv
  refine ⟨c6LeaveEdges, (c6DiskB1 ∪ oct1B1 ∪ oct2B1).biUnion cliqueEdges, c6LeaveVerts,
    c6DiskB1 ∪ oct1B1 ∪ oct2B1, c6DiskB2 ∪ oct1B2 ∪ oct2B2, c6DiskB1,
    hEL_card, hVL_card, hLfree, hLconn, hLreg, hAbs, hDisj, hU, hEA, hlt, ?_, hU0, hEA0⟩
  exact Finset.subset_union_left.trans Finset.subset_union_left

end HeadlineK3Theorems

end DKPAbsorberBarrier

