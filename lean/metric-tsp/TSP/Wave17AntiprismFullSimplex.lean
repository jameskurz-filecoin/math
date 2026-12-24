module
public import TSP.Wave17PlanarFourPortGluing
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Wave 17C: Infinite Full-Simplex Antiprism Theorem (`P_{A_k - v}^{open}(1/3) = Δ_9` for ALL `k ≥ 3`)

This module formalizes Wave 14A Theorem 1 (subsuming Wave 13C Theorem 2A for `W_5 = A_3 - v`):

1. **Concrete graph `antiprismStrip k`** on `StripVertex k := Fin (k - 1) ⊕ Fin k` (`2 k - 1`
   vertices `u₁..u_{k-1}` and `w₀..w_{k-1}`), defined as an explicit `SimpleGraph` with the 5
   edge families (top rail, bottom rail, bottom wrap, left diagonals, right diagonals) and exact
   4 boundary port vertices `(e₁, e₂, e₃, e₄) = (u₁, u_{k-1}, w_{k-1}, w₀)`.
2. **Faithful `IsValidOpenTour k s E`**:
   - every edge of `E` lies in `antiprismStrip k`,
   - every vertex `v` has total degree `edgeDeg E v + stripPortDeg k s v ∈ {2, 4}`,
   - connected components in `E` match `s` exactly: 1 spanning component for `J` and all 6
     two-port states; 2 vertex-disjoint spanning components `(e₁, e₂) | (e₃, e₄)` for `P1` and
     `(e₁, e₄) | (e₂, e₃)` for `P2`.
3. **Headline Theorems (for ALL `k ≥ 3`):**
   - `antiprism_P1_half`: 2 edge-disjoint tours for `P1` with every internal edge load `≤ 1/2`.
   - `antiprism_J_exact_half`: 4 tours for `J` with every internal edge load **identically `= 1/2`**.
   - `antiprism_full_simplex`: for every `k ≥ 3` and every `s : BoundaryState`, a distribution of
     `≤ 4` valid open tours of `antiprismStrip k` with every internal edge load `≤ 2/3`.
   - `antiprism_full_simplex_convex`: for every `k ≥ 3` and every boundary-state probability law
     `μ : BoundaryState → ℚ`, a finite open-tour distribution on `antiprismStrip k` realizing exact
     boundary marginal `μ` with every internal edge load `≤ 2/3` (`P_{A_k - v}^{open}(1/3) = Δ_9`).
-/

@[expose] public section

open Finset

namespace TSP.Wave17

/-! ## 1. Universal Simple-Path Edge-Set Toolkit -/

section PathToolkit

variable {V : Type} [DecidableEq V]

/-- Edge set of a vertex walk `[v₀, v₁, ..., vₘ]`: `{s(vᵢ, vᵢ₊₁)}`. -/
def pathEdges : List V → Finset (Sym2 V)
  | [] | [_] => ∅
  | a :: b :: rest => insert s(a, b) (pathEdges (b :: rest))

/-- Internal degree of vertex `v` in an edge set `E : Finset (Sym2 V)`. -/
def edgeDeg (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter fun e => v ∈ e).card

/-- Reachability in an edge set `E : Finset (Sym2 V)`. -/
def EdgeReach (E : Finset (Sym2 V)) : V → V → Prop :=
  Relation.ReflTransGen fun u v => s(u, v) ∈ E

omit [DecidableEq V] in
theorem edgeReach_mono {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) {u v : V}
    (hr : EdgeReach E₁ u v) : EdgeReach E₂ u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (h hstep)

omit [DecidableEq V] in
theorem edgeReach_symm {E : Finset (Sym2 V)} {u v : V} (hr : EdgeReach E u v) :
    EdgeReach E v u := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rwa [Sym2.eq_swap]

omit [DecidableEq V] in
theorem edgeReach_invariant {E : Finset (Sym2 V)} (P : V → Prop)
    (hclosed : ∀ x y, s(x, y) ∈ E → (P x ↔ P y)) {u v : V} (hr : EdgeReach E u v) :
    P u ↔ P v := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hclosed _ _ hstep)

theorem pathEdges_cons_ne_nil (a : V) (L : List V) (h : L ≠ []) :
    pathEdges (a :: L) = insert s(a, L.head h) (pathEdges L) := by
  cases L with
  | nil => exact (h rfl).elim
  | cons b rest => rfl

@[simp] theorem pathEdges_pair (a b : V) : pathEdges [a, b] = {s(a, b)} := rfl

omit [DecidableEq V] in
theorem isChain_cons_ne_nil {R : V → V → Prop} (a : V) (L : List V) (h : L ≠ []) :
    (a :: L).IsChain R ↔ R a (L.head h) ∧ L.IsChain R := by
  cases L with
  | nil => exact (h rfl).elim
  | cons b rest => exact List.isChain_cons_cons

theorem edgeDeg_union_disjoint {E₁ E₂ : Finset (Sym2 V)} (hd : Disjoint E₁ E₂) (v : V) :
    edgeDeg (E₁ ∪ E₂) v = edgeDeg E₁ v + edgeDeg E₂ v := by
  unfold edgeDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hd

theorem edgeDeg_insert_of_notMem {E : Finset (Sym2 V)} {e : Sym2 V} (h : e ∉ E) (v : V) :
    edgeDeg (insert e E) v = (if v ∈ e then 1 else 0) + edgeDeg E v := by
  unfold edgeDeg
  rw [Finset.filter_insert]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem]
    · omega
    · simp [h]
  · omega

theorem mem_pathEdges_endpoints {L : List V} {e : Sym2 V} (he : e ∈ pathEdges L) {v : V}
    (hv : v ∈ e) : v ∈ L := by
  match L with
  | [] | [_] => simp [pathEdges] at he
  | a :: b :: rest =>
    simp only [pathEdges, Finset.mem_insert] at he
    rcases he with rfl | hrest
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem a (mem_pathEdges_endpoints hrest hv)

theorem edgeDeg_pathEdges_of_notMem {L : List V} {v : V} (hv : v ∉ L) :
    edgeDeg (pathEdges L) v = 0 := by
  unfold edgeDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hvmem
  exact hv (mem_pathEdges_endpoints he hvmem)

theorem edgeDeg_pathEdges :
    ∀ (L : List V) (_hnd : L.Nodup) (hlen : 2 ≤ L.length) (v : V),
      edgeDeg (pathEdges L) v =
        if v ∈ L then
          if v = L.head (by intro h; simp [h] at hlen) ∨
             v = L.getLast (by intro h; simp [h] at hlen)
          then 1 else 2
        else 0
  | [], _, hlen, _ => by simp at hlen
  | [_], _, hlen, _ => by simp at hlen
  | [a, b], _, _, v => by
    have hpe : pathEdges [a, b] = {s(a, b)} := rfl
    rw [hpe, edgeDeg, Finset.filter_singleton]
    simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
      List.mem_cons, List.not_mem_nil, or_false, Sym2.mem_iff]
    by_cases hva : v = a
    · subst hva; simp
    · by_cases hvb : v = b
      · subst hvb; simp
      · simp [hva, hvb]
  | a :: b :: c :: rest, hnd, _, v => by
    have ha_notMem : a ∉ b :: c :: rest := (List.nodup_cons.mp hnd).1
    have hnd' : (b :: c :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hlen' : 2 ≤ (b :: c :: rest).length := by simp
    have hnotEdge : s(a, b) ∉ pathEdges (b :: c :: rest) := fun hmem =>
      ha_notMem (mem_pathEdges_endpoints hmem (Sym2.mem_mk_left a b))
    have ih := edgeDeg_pathEdges (b :: c :: rest) hnd' hlen' v
    rw [pathEdges, edgeDeg_insert_of_notMem hnotEdge v, ih]
    have hgl_mem : (c :: rest).getLast (by simp) ∈ c :: rest := List.getLast_mem _
    have hb_ne_gl : b ≠ (c :: rest).getLast (by simp) := fun heq =>
      (List.nodup_cons.mp hnd').1 (heq ▸ hgl_mem)
    have hgl_eq : (a :: b :: c :: rest).getLast (by simp) =
        (c :: rest).getLast (by simp) := rfl
    have hgl_eq' : (b :: c :: rest).getLast (by simp) =
        (c :: rest).getLast (by simp) := rfl
    simp only [List.head_cons, hgl_eq, hgl_eq', Sym2.mem_iff]
    by_cases hva : v = a
    · subst hva
      simp [ha_notMem]
    · by_cases hvb : v = b
      · subst hvb
        simp [hva, hb_ne_gl]
      · have hmem_iff : (v ∈ a :: b :: c :: rest) ↔ (v ∈ b :: c :: rest) := by
          simp [hva]
        simp [hva, hvb, hmem_iff]

theorem edgeReach_pathEdges :
    ∀ {L : List V} {u v : V}, u ∈ L → v ∈ L → EdgeReach (pathEdges L) u v
  | [], _, _, hu, _ => by simp at hu
  | [a], u, v, hu, hv => by
    simp only [List.mem_singleton] at hu hv
    subst hu; subst hv; exact Relation.ReflTransGen.refl
  | a :: b :: rest, u, v, hu, hv => by
    have hsub : pathEdges (b :: rest) ⊆ pathEdges (a :: b :: rest) := by
      intro e he; simp [pathEdges, he]
    have hab : EdgeReach (pathEdges (a :: b :: rest)) a b :=
      Relation.ReflTransGen.single (by simp [pathEdges])
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact Relation.ReflTransGen.refl
    · exact hab.trans (edgeReach_mono hsub (edgeReach_pathEdges (by simp) hv'))
    · exact (edgeReach_mono hsub (edgeReach_pathEdges hu' (by simp))).trans (edgeReach_symm hab)
    · exact edgeReach_mono hsub (edgeReach_pathEdges hu' hv')

theorem pathEdges_append :
    ∀ (L₁ L₂ : List V) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      pathEdges (L₁ ++ L₂) =
        insert s(L₁.getLast h₁, L₂.head h₂) (pathEdges L₁ ∪ pathEdges L₂)
  | [], _, h₁, _ => (h₁ rfl).elim
  | [a], b :: rest, _, _ => by
    simp [pathEdges]
  | a :: b :: rest, L₂, _, h₂ => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ih := pathEdges_append (b :: rest) L₂ hne h₂
    change insert s(a, b) (pathEdges ((b :: rest) ++ L₂)) = _
    rw [ih]
    have hgl : (a :: b :: rest).getLast (List.cons_ne_nil _ _) =
        (b :: rest).getLast hne := rfl
    rw [hgl]
    ext e
    simp only [pathEdges, Finset.mem_insert, Finset.mem_union]
    tauto

theorem pathEdges_reverse : ∀ (L : List V), pathEdges L.reverse = pathEdges L
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [List.reverse_cons]
    have hne : (b :: rest).reverse ≠ [] := by simp
    rw [pathEdges_append (b :: rest).reverse [a] hne (by simp)]
    rw [pathEdges_reverse (b :: rest)]
    have hgl : (b :: rest).reverse.getLast hne = b := by simp
    rw [hgl]
    simp [pathEdges, Sym2.eq_swap]

theorem pathEdges_subset_of_chain {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype V] :
    ∀ {L : List V}, L.IsChain G.Adj →
      ∀ e ∈ pathEdges L, e ∈ G.edgeFinset
  | [], _, e, he => by simp [pathEdges] at he
  | [_], _, e, he => by simp [pathEdges] at he
  | a :: b :: rest, hch, e, he => by
    rw [List.isChain_cons_cons] at hch
    simp only [pathEdges, Finset.mem_insert] at he
    rcases he with rfl | hrest
    · exact (G.mem_edgeFinset).mpr hch.1
    · exact pathEdges_subset_of_chain hch.2 e hrest

/-- Edge load of a finite weighted list of open tours on edge `e`. -/
def edgeLoad (tours : List (Finset (Sym2 V) × ℚ)) (e : Sym2 V) : ℚ :=
  ((tours.filter fun t => decide (e ∈ t.1)).map Prod.snd).sum

theorem edgeLoad_two_le_half (T₁ T₂ : Finset (Sym2 V)) (e : Sym2 V)
    (h : e ∉ T₁ ∨ e ∉ T₂) :
    edgeLoad [(T₁, (1 : ℚ) / 2), (T₂, 1 / 2)] e ≤ 1 / 2 := by
  unfold edgeLoad
  by_cases h1 : e ∈ T₁ <;> by_cases h2 : e ∈ T₂
  · rcases h with hn | hn <;> exact absurd (by assumption) hn
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem edgeLoad_three_le_two_thirds (T₁ T₂ T₃ : Finset (Sym2 V)) (e : Sym2 V)
    (h : e ∉ T₁ ∨ e ∉ T₂ ∨ e ∉ T₃) :
    edgeLoad [(T₁, (1 : ℚ) / 3), (T₂, 1 / 3), (T₃, 1 / 3)] e ≤ 2 / 3 := by
  unfold edgeLoad
  by_cases h1 : e ∈ T₁ <;> by_cases h2 : e ∈ T₂ <;> by_cases h3 : e ∈ T₃
  · rcases h with hn | hn | hn <;> exact absurd (by assumption) hn
  · simp [h1, h2, h3]; norm_num
  · simp [h1, h2, h3]; norm_num
  · simp [h1, h2, h3]; norm_num
  · simp [h1, h2, h3]; norm_num
  · simp [h1, h2, h3]; norm_num
  · simp [h1, h2, h3]; norm_num
  · simp [h1, h2, h3]; norm_num

end PathToolkit

/-! ## 2. Concrete Antiprism Strip `A_k - t_0` (`k ≥ 3`) -/

/-- Vertices of the antiprism strip `A_k - t_0`:
- `Sum.inl i` represents top vertex `u_{i+1}` for `0 ≤ i < k - 1`;
- `Sum.inr j` represents bottom vertex `w_j` for `0 ≤ j < k`. -/
abbrev StripVertex (k : ℕ) := Fin (k - 1) ⊕ Fin k

/-- Top vertex `u_{i+1}` (`0 ≤ i < k - 1`). -/
abbrev topV {k : ℕ} (i : ℕ) (hi : i < k - 1) : StripVertex k :=
  Sum.inl ⟨i, hi⟩

/-- Bottom vertex `w_j` (`0 ≤ j < k`). -/
abbrev botV {k : ℕ} (j : ℕ) (hj : j < k) : StripVertex k :=
  Sum.inr ⟨j, hj⟩

/-- Adjacency predicate of `A_k - t_0` with the exact 5 edge families:
1. top rail `u_{i+1} u_{i+2}` (`i + 1 = i'`),
2. bottom rail `w_j w_{j+1}` (`j + 1 = j'`),
3. bottom wrap `w_0 w_{k-1}`,
4. left-leaning diagonal `u_{i+1} w_i` (`i = j`),
5. right-leaning diagonal `u_{i+1} w_{i+1}` (`i + 1 = j`). -/
def antiprismAdj (k : ℕ) : StripVertex k → StripVertex k → Prop
  | Sum.inl i, Sum.inl i' => i.val + 1 = i'.val ∨ i'.val + 1 = i.val
  | Sum.inr j, Sum.inr j' =>
      j.val + 1 = j'.val ∨ j'.val + 1 = j.val ∨
      (j.val = 0 ∧ j'.val = k - 1) ∨ (j.val = k - 1 ∧ j'.val = 0)
  | Sum.inl i, Sum.inr j => j.val = i.val ∨ j.val = i.val + 1
  | Sum.inr j, Sum.inl i => j.val = i.val ∨ j.val = i.val + 1

instance (k : ℕ) : DecidableRel (antiprismAdj k) := fun u v => by
  cases u <;> cases v <;> unfold antiprismAdj <;> infer_instance

/-- Concrete finite `SimpleGraph` for the planar 4-port antiprism strip `A_k - t_0` (`k ≥ 3`). -/
def antiprismStrip (k : ℕ) (hk : 3 ≤ k) : SimpleGraph (StripVertex k) where
  Adj := antiprismAdj k
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [antiprismAdj] at h ⊢ <;> omega⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [antiprismAdj] at h <;> omega⟩

instance (k : ℕ) (hk : 3 ≤ k) : DecidableRel (antiprismStrip k hk).Adj :=
  inferInstanceAs (DecidableRel (antiprismAdj k))

/-- Exact 4 clockwise boundary port vertices of `A_k - t_0`:
`(e₁, e₂, e₃, e₄) = (u₁, u_{k-1}, w_{k-1}, w₀)`. -/
def stripPortVertex (k : ℕ) (hk : 3 ≤ k) (p : Fin 4) : StripVertex k :=
  match p.val with
  | 0 => topV 0 (by omega)
  | 1 => topV (k - 2) (by omega)
  | 2 => botV (k - 1) (by omega)
  | _ => botV 0 (by omega)

@[simp] theorem stripPortVertex_0 (k : ℕ) (hk : 3 ≤ k) :
    stripPortVertex k hk 0 = topV 0 (by omega) := rfl

@[simp] theorem stripPortVertex_1 (k : ℕ) (hk : 3 ≤ k) :
    stripPortVertex k hk 1 = topV (k - 2) (by omega) := rfl

@[simp] theorem stripPortVertex_2 (k : ℕ) (hk : 3 ≤ k) :
    stripPortVertex k hk 2 = botV (k - 1) (by omega) := rfl

@[simp] theorem stripPortVertex_3 (k : ℕ) (hk : 3 ≤ k) :
    stripPortVertex k hk 3 = botV 0 (by omega) := rfl

/-- Number of active external ports attached to vertex `v` in boundary state `s`. -/
def stripPortDeg (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState) (v : StripVertex k) : ℕ :=
  (if portActive s 0 ∧ v = stripPortVertex k hk 0 then 1 else 0) +
  (if portActive s 1 ∧ v = stripPortVertex k hk 1 then 1 else 0) +
  (if portActive s 2 ∧ v = stripPortVertex k hk 2 then 1 else 0) +
  (if portActive s 3 ∧ v = stripPortVertex k hk 3 then 1 else 0)

/-- Faithful open binary-tour predicate on `antiprismStrip k hk` for boundary state `s`:
1. `E` is a subset of edges of `antiprismStrip k hk`;
2. every vertex `v` has total degree (internal `E`-degree + active port degree) in `{2, 4}`;
3. connected components of `E` match `s` exactly:
   - `P1 = (12|34)`: two vertex-disjoint spanning components containing `(e₁, e₂)` and `(e₃, e₄)`;
   - `P2 = (14|23)`: two vertex-disjoint spanning components containing `(e₁, e₄)` and `(e₂, e₃)`;
   - `J` and all six 2-port states: one single spanning connected component. -/
def IsValidOpenTour (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState)
    (E : Finset (Sym2 (StripVertex k))) : Prop :=
  (∀ e ∈ E, e ∈ (antiprismStrip k hk).edgeFinset) ∧
  (∀ v : StripVertex k,
    edgeDeg E v + stripPortDeg k hk s v = 2 ∨
    edgeDeg E v + stripPortDeg k hk s v = 4) ∧
  match s with
  | .P1 =>
      EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 1) ∧
      EdgeReach E (stripPortVertex k hk 3) (stripPortVertex k hk 2) ∧
      ¬ EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 3) ∧
      ∀ v : StripVertex k,
        EdgeReach E v (stripPortVertex k hk 0) ∨ EdgeReach E v (stripPortVertex k hk 3)
  | .P2 =>
      EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 3) ∧
      EdgeReach E (stripPortVertex k hk 1) (stripPortVertex k hk 2) ∧
      ¬ EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 1) ∧
      ∀ v : StripVertex k,
        EdgeReach E v (stripPortVertex k hk 0) ∨ EdgeReach E v (stripPortVertex k hk 1)
  | _ => ∀ u v : StripVertex k, EdgeReach E u v

/-! ### 5-family edge classification for `antiprismStrip k` -/

theorem antiprism_edge_cases {k : ℕ} (hk : 3 ≤ k) {e : Sym2 (StripVertex k)}
    (he : e ∈ (antiprismStrip k hk).edgeFinset) :
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k - 1, e = s(topV i h1, topV (i + 1) h2)) ∨
    (∃ j : ℕ, ∃ h1 : j < k, ∃ h2 : j + 1 < k, e = s(botV j h1, botV (j + 1) h2)) ∨
    (e = s(botV 0 (by omega), botV (k - 1) (by omega))) ∨
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i < k, e = s(topV i h1, botV i h2)) ∨
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k, e = s(topV i h1, botV (i + 1) h2)) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        change antiprismAdj k (Sum.inl i) (Sum.inl i') at he
        simp only [antiprismAdj] at he
        left
        rcases he with h | h
        · refine ⟨i.val, i.isLt, by omega, ?_⟩
          simp [topV, Fin.ext_iff]; omega
        · refine ⟨i'.val, i'.isLt, by omega, ?_⟩
          simp [topV, Fin.ext_iff]; omega
      | inr j =>
        change antiprismAdj k (Sum.inl i) (Sum.inr j) at he
        simp only [antiprismAdj] at he
        rcases he with h | h
        · right; right; right; left
          refine ⟨i.val, i.isLt, by omega, ?_⟩
          simp [topV, botV, Fin.ext_iff]; omega
        · right; right; right; right
          refine ⟨i.val, i.isLt, by omega, ?_⟩
          simp [topV, botV, Fin.ext_iff]; omega
    | inr j =>
      cases v with
      | inl i =>
        change antiprismAdj k (Sum.inr j) (Sum.inl i) at he
        simp only [antiprismAdj] at he
        rcases he with h | h
        · right; right; right; left
          refine ⟨i.val, i.isLt, by omega, ?_⟩
          simp [topV, botV, Fin.ext_iff]; omega
        · right; right; right; right
          refine ⟨i.val, i.isLt, by omega, ?_⟩
          simp [topV, botV, Fin.ext_iff]; omega
      | inr j' =>
        change antiprismAdj k (Sum.inr j) (Sum.inr j') at he
        simp only [antiprismAdj] at he
        rcases he with h | h | ⟨h0, h1⟩ | ⟨h1, h0⟩
        · right; left
          refine ⟨j.val, j.isLt, by omega, ?_⟩
          simp [botV, Fin.ext_iff]; omega
        · right; left
          refine ⟨j'.val, j'.isLt, by omega, ?_⟩
          simp [botV, Fin.ext_iff]; omega
        · right; right; left
          simp [botV, Fin.ext_iff, h0, h1]
        · right; right; left
          simp [botV, Fin.ext_iff, h0, h1]

/-! ### Left-right reflection automorphism `σ` -/

/-- Left-right reflection `σ(u_i) = u_{k-i}`, `σ(w_j) = w_{k-1-j}` of `A_k - t_0`. -/
def reflectV (k : ℕ) : StripVertex k → StripVertex k
  | Sum.inl i => Sum.inl ⟨k - 2 - i.val, by omega⟩
  | Sum.inr j => Sum.inr ⟨k - 1 - j.val, by omega⟩

theorem reflectV_involutive (k : ℕ) (v : StripVertex k) : reflectV k (reflectV k v) = v := by
  cases v with
  | inl i =>
    simp only [reflectV, Sum.inl.injEq, Fin.ext_iff]
    omega
  | inr j =>
    simp only [reflectV, Sum.inr.injEq, Fin.ext_iff]
    omega

theorem reflectV_injective (k : ℕ) : Function.Injective (reflectV k) :=
  Function.Involutive.injective (reflectV_involutive k)

def reflectEdge (k : ℕ) : Sym2 (StripVertex k) → Sym2 (StripVertex k) :=
  Sym2.map (reflectV k)

@[simp] theorem reflectEdge_mk (k : ℕ) (u v : StripVertex k) :
    reflectEdge k s(u, v) = s(reflectV k u, reflectV k v) := rfl

theorem reflectEdge_involutive (k : ℕ) (e : Sym2 (StripVertex k)) :
    reflectEdge k (reflectEdge k e) = e := by
  induction e using Sym2.ind with
  | _ u v => simp [reflectEdge, reflectV_involutive]

theorem reflectEdge_injective (k : ℕ) : Function.Injective (reflectEdge k) :=
  Function.Involutive.injective (reflectEdge_involutive k)

def reflectTour (k : ℕ) (E : Finset (Sym2 (StripVertex k))) : Finset (Sym2 (StripVertex k)) :=
  E.image (reflectEdge k)

theorem mem_reflectTour_iff {k : ℕ} {E : Finset (Sym2 (StripVertex k))}
    {e : Sym2 (StripVertex k)} :
    e ∈ reflectTour k E ↔ reflectEdge k e ∈ E := by
  unfold reflectTour
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
    rwa [reflectEdge_involutive]
  · intro h
    exact Finset.mem_image.mpr ⟨reflectEdge k e, h, reflectEdge_involutive k e⟩

theorem reflect_adj {k : ℕ} (hk : 3 ≤ k) (u v : StripVertex k) :
    (antiprismStrip k hk).Adj (reflectV k u) (reflectV k v) ↔ (antiprismStrip k hk).Adj u v := by
  cases u with
  | inl i =>
    cases v with
    | inl i' => simp only [antiprismStrip, antiprismAdj, reflectV]; omega
    | inr j => simp only [antiprismStrip, antiprismAdj, reflectV]; omega
  | inr j =>
    cases v with
    | inl i => simp only [antiprismStrip, antiprismAdj, reflectV]; omega
    | inr j' => simp only [antiprismStrip, antiprismAdj, reflectV]; omega

theorem reflect_mem_edgeFinset {k : ℕ} (hk : 3 ≤ k) (e : Sym2 (StripVertex k)) :
    reflectEdge k e ∈ (antiprismStrip k hk).edgeFinset ↔ e ∈ (antiprismStrip k hk).edgeFinset := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(reflectV k u, reflectV k v) ∈ (antiprismStrip k hk).edgeFinset ↔
      s(u, v) ∈ (antiprismStrip k hk).edgeFinset
    simp only [SimpleGraph.mem_edgeFinset]
    exact reflect_adj hk u v

theorem edgeDeg_reflectTour {k : ℕ} (E : Finset (Sym2 (StripVertex k))) (v : StripVertex k) :
    edgeDeg (reflectTour k E) v = edgeDeg E (reflectV k v) := by
  unfold edgeDeg reflectTour
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (reflectEdge_injective k)]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hv⟩
    refine ⟨he, ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      change v ∈ s(reflectV k x, reflectV k y) at hv
      simp only [Sym2.mem_iff] at hv ⊢
      rcases hv with h | h
      · left; rw [h, reflectV_involutive]
      · right; rw [h, reflectV_involutive]
  · rintro ⟨he, hv⟩
    refine ⟨he, ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      change v ∈ s(reflectV k x, reflectV k y)
      simp only [Sym2.mem_iff] at hv ⊢
      rcases hv with h | h
      · left; rw [← h, reflectV_involutive]
      · right; rw [← h, reflectV_involutive]

theorem edgeReach_reflectTour {k : ℕ} {E : Finset (Sym2 (StripVertex k))} {u v : StripVertex k} :
    EdgeReach (reflectTour k E) u v ↔ EdgeReach E (reflectV k u) (reflectV k v) := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      exact (mem_reflectTour_iff.mp hstep)
  · intro hr
    have hback : ∀ x y, EdgeReach E x y → EdgeReach (reflectTour k E) (reflectV k x) (reflectV k y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rw [mem_reflectTour_iff]
        change s(reflectV k (reflectV k _), reflectV k (reflectV k _)) ∈ E
        rw [reflectV_involutive, reflectV_involutive]
        exact hstep
    simpa [reflectV_involutive] using hback _ _ hr

/-- Action of left-right reflection `σ` on the 9 boundary states (`e₁ ↔ e₂`, `e₄ ↔ e₃`). -/
def reflectState : BoundaryState → BoundaryState
  | .s14 => .s23
  | .s23 => .s14
  | .s13 => .s24
  | .s24 => .s13
  | s    => s

theorem stripPortVertex_reflect {k : ℕ} (hk : 3 ≤ k) :
    reflectV k (stripPortVertex k hk 0) = stripPortVertex k hk 1 ∧
    reflectV k (stripPortVertex k hk 1) = stripPortVertex k hk 0 ∧
    reflectV k (stripPortVertex k hk 2) = stripPortVertex k hk 3 ∧
    reflectV k (stripPortVertex k hk 3) = stripPortVertex k hk 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [reflectV, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV]

theorem stripPortDeg_reflect {k : ℕ} (hk : 3 ≤ k) (s : BoundaryState) (v : StripVertex k) :
    stripPortDeg k hk (reflectState s) v = stripPortDeg k hk s (reflectV k v) := by
  obtain ⟨h01, h10, h23, h32⟩ := stripPortVertex_reflect hk
  have eq0 : (v = stripPortVertex k hk 0) ↔ (reflectV k v = stripPortVertex k hk 1) :=
    ⟨fun h => by rw [h, h01], fun h => by
      have := congrArg (reflectV k) h; rwa [reflectV_involutive, h10] at this⟩
  have eq1 : (v = stripPortVertex k hk 1) ↔ (reflectV k v = stripPortVertex k hk 0) :=
    ⟨fun h => by rw [h, h10], fun h => by
      have := congrArg (reflectV k) h; rwa [reflectV_involutive, h01] at this⟩
  have eq2 : (v = stripPortVertex k hk 2) ↔ (reflectV k v = stripPortVertex k hk 3) :=
    ⟨fun h => by rw [h, h23], fun h => by
      have := congrArg (reflectV k) h; rwa [reflectV_involutive, h32] at this⟩
  have eq3 : (v = stripPortVertex k hk 3) ↔ (reflectV k v = stripPortVertex k hk 2) :=
    ⟨fun h => by rw [h, h32], fun h => by
      have := congrArg (reflectV k) h; rwa [reflectV_involutive, h23] at this⟩
  unfold stripPortDeg
  cases s <;>
    (simp only [reflectState, eq0, eq1, eq2, eq3]
     simp only [portActive, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
     try simp only [show (3 : Fin 4).val = 3 from rfl]
     simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte]
     omega)

theorem isValidOpenTour_reflect {k : ℕ} (hk : 3 ≤ k) {s : BoundaryState}
    {E : Finset (Sym2 (StripVertex k))} (h : IsValidOpenTour k hk s E) :
    IsValidOpenTour k hk (reflectState s) (reflectTour k E) := by
  obtain ⟨hsub, hdeg, hconn⟩ := h
  obtain ⟨h01, h10, h23, h32⟩ := stripPortVertex_reflect hk
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_reflectTour_iff] at he
    exact (reflect_mem_edgeFinset hk e).mp (hsub _ he)
  · intro v
    rw [edgeDeg_reflectTour, stripPortDeg_reflect]
    exact hdeg (reflectV k v)
  · cases s with
    | P1 =>
      rcases hconn with ⟨h12, h43, hsep, hcov⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [edgeReach_reflectTour, h01, h10]; exact edgeReach_symm h12
      · rw [edgeReach_reflectTour, h32, h23]; exact edgeReach_symm h43
      · rw [edgeReach_reflectTour, h01, h32]
        intro hbad
        exact hsep (h12.trans (hbad.trans (edgeReach_symm h43)))
      · intro v
        rw [edgeReach_reflectTour, edgeReach_reflectTour, h01, h32]
        rcases hcov (reflectV k v) with hL | hR
        · exact Or.inl (hL.trans h12)
        · exact Or.inr (hR.trans h43)
    | P2 =>
      rcases hconn with ⟨h14, h23', hsep, hcov⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [edgeReach_reflectTour, h01, h32]; exact h23'
      · rw [edgeReach_reflectTour, h10, h23]; exact h14
      · rw [edgeReach_reflectTour, h01, h10]; intro hbad; exact hsep (edgeReach_symm hbad)
      · intro v
        rw [edgeReach_reflectTour, edgeReach_reflectTour, h01, h10]
        exact (hcov (reflectV k v)).symm
    | s12 | s23 | s34 | s14 | s13 | s24 | J =>
      intro u v
      rw [edgeReach_reflectTour]
      exact hconn _ _

theorem edgeLoad_reflectTour {k : ℕ}
    (tours : List (Finset (Sym2 (StripVertex k)) × ℚ)) (e : Sym2 (StripVertex k)) :
    edgeLoad (tours.map fun t => (reflectTour k t.1, t.2)) e =
      edgeLoad tours (reflectEdge k e) := by
  induction tours with
  | nil => simp [edgeLoad]
  | cons hd tl ih =>
    unfold edgeLoad at ih ⊢
    by_cases h : reflectEdge k e ∈ hd.1
    · have h' : e ∈ reflectTour k hd.1 := mem_reflectTour_iff.mpr h
      simp [h, h', ih]
    · have h' : e ∉ reflectTour k hd.1 := fun hm => h (mem_reflectTour_iff.mp hm)
      simp [h, h', ih]

/-! ### Helper for Hamiltonian paths & 2-component paths -/

theorem stripPortVertex_injective {k : ℕ} (hk : 3 ≤ k) :
    Function.Injective (stripPortVertex k hk) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp [stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV, Fin.ext_iff] at hab ⊢ <;> omega

theorem stripPortDeg_eq_twoPort {k : ℕ} (hk : 3 ≤ k) {s : BoundaryState}
    {p₁ p₂ : Fin 4} (hpne : p₁ ≠ p₂)
    (hact : ∀ p : Fin 4, portActive s p = true ↔ p = p₁ ∨ p = p₂)
    (v : StripVertex k) :
    stripPortDeg k hk s v =
      if v = stripPortVertex k hk p₁ ∨ v = stripPortVertex k hk p₂ then 1 else 0 := by
  have hsum : stripPortDeg k hk s v =
      ∑ p : Fin 4, if portActive s p = true ∧ v = stripPortVertex k hk p then 1 else 0 := by
    rw [Fin.sum_univ_four]; unfold stripPortDeg; rfl
  rw [hsum]
  have hterm : ∀ p : Fin 4,
      (if portActive s p = true ∧ v = stripPortVertex k hk p then 1 else 0) =
      (if (p = p₁ ∨ p = p₂) ∧ v = stripPortVertex k hk p then 1 else 0) := fun p => by
    simp [hact p]
  simp_rw [hterm]
  have hinj := stripPortVertex_injective hk
  have hne_v : stripPortVertex k hk p₁ ≠ stripPortVertex k hk p₂ := fun h => hpne (hinj h)
  by_cases hv1 : v = stripPortVertex k hk p₁
  · subst hv1
    have h1 : ∀ p : Fin 4,
        (if (p = p₁ ∨ p = p₂) ∧ stripPortVertex k hk p₁ = stripPortVertex k hk p then 1 else 0) =
        if p = p₁ then 1 else 0 := fun p => by
      by_cases hp : p = p₁
      · subst hp; simp
      · have hne : stripPortVertex k hk p₁ ≠ stripPortVertex k hk p := fun h => hp (hinj h).symm
        simp [hp, hne]
    simp_rw [h1]; simp
  · by_cases hv2 : v = stripPortVertex k hk p₂
    · subst hv2
      have h2 : ∀ p : Fin 4,
          (if (p = p₁ ∨ p = p₂) ∧ stripPortVertex k hk p₂ = stripPortVertex k hk p then 1 else 0) =
          if p = p₂ then 1 else 0 := fun p => by
        by_cases hp : p = p₂
        · subst hp; simp
        · have hne : stripPortVertex k hk p₂ ≠ stripPortVertex k hk p := fun h => hp (hinj h).symm
          simp [hp, hne]
      simp_rw [h2]; simp
    · have h0 : ∀ p : Fin 4,
          (if (p = p₁ ∨ p = p₂) ∧ v = stripPortVertex k hk p then 1 else 0) = 0 := fun p => by
        split_ifs with h
        · rcases h.1 with rfl | rfl
          · exact absurd h.2 hv1
          · exact absurd h.2 hv2
        · rfl
      simp_rw [h0]; simp [hv1, hv2]

theorem valid_hamPath_twoPort {k : ℕ} (hk : 3 ≤ k) {s : BoundaryState}
    (hs : s ∈ twoPortStates) {p₁ p₂ : Fin 4} (hpne : p₁ ≠ p₂)
    (hact : ∀ p : Fin 4, portActive s p = true ↔ p = p₁ ∨ p = p₂)
    (L : List (StripVertex k)) (hnd : L.Nodup) (hch : L.IsChain (antiprismStrip k hk).Adj)
    (hcov : ∀ v, v ∈ L)
    (hlen : 2 ≤ L.length)
    (hhead : L.head (by intro h; simp [h] at hlen) = stripPortVertex k hk p₁)
    (hlast : L.getLast (by intro h; simp [h] at hlen) = stripPortVertex k hk p₂) :
    IsValidOpenTour k hk s (pathEdges L) := by
  have hsub : ∀ e ∈ pathEdges L, e ∈ (antiprismStrip k hk).edgeFinset :=
    pathEdges_subset_of_chain hch
  have hdeg : ∀ v, edgeDeg (pathEdges L) v + stripPortDeg k hk s v = 2 ∨
      edgeDeg (pathEdges L) v + stripPortDeg k hk s v = 4 := by
    intro v
    left
    rw [edgeDeg_pathEdges L hnd hlen v, stripPortDeg_eq_twoPort hk hpne hact v, hhead, hlast]
    simp only [hcov v, ↓reduceIte]
    split_ifs <;> omega
  have hreach : ∀ u v, EdgeReach (pathEdges L) u v := fun u v =>
    edgeReach_pathEdges (hcov u) (hcov v)
  cases s <;> simp [twoPortStates] at hs <;> exact ⟨hsub, hdeg, hreach⟩

theorem stripPortDeg_allFour {k : ℕ} (hk : 3 ≤ k) {s : BoundaryState}
    (hs : s = .J ∨ s = .P1 ∨ s = .P2) (v : StripVertex k) :
    stripPortDeg k hk s v =
      if v = stripPortVertex k hk 0 ∨ v = stripPortVertex k hk 1 ∨
         v = stripPortVertex k hk 2 ∨ v = stripPortVertex k hk 3
      then 1 else 0 := by
  have h01 : stripPortVertex k hk 0 ≠ stripPortVertex k hk 1 := by
    simp [stripPortVertex, topV, Fin.ext_iff]; omega
  have h02 : stripPortVertex k hk 0 ≠ stripPortVertex k hk 2 := by
    simp [stripPortVertex_0, stripPortVertex_2, topV, botV]
  have h03 : stripPortVertex k hk 0 ≠ stripPortVertex k hk 3 := by
    simp [stripPortVertex_0, stripPortVertex_3, topV, botV]
  have h12 : stripPortVertex k hk 1 ≠ stripPortVertex k hk 2 := by
    simp [stripPortVertex_1, stripPortVertex_2, topV, botV]
  have h13 : stripPortVertex k hk 1 ≠ stripPortVertex k hk 3 := by
    simp [stripPortVertex_1, stripPortVertex_3, topV, botV]
  have h23 : stripPortVertex k hk 2 ≠ stripPortVertex k hk 3 := by
    simp [stripPortVertex, botV, Fin.ext_iff]; omega
  unfold stripPortDeg
  have hact4 : ∀ p : Fin 4, portActive s p = true := by
    intro p; rcases hs with rfl | rfl | rfl <;> fin_cases p <;> rfl
  simp only [hact4, true_and]
  by_cases h0 : v = stripPortVertex k hk 0
  · subst h0; simp only [h01, h02, h03, ↓reduceIte, true_or]
  · by_cases h1 : v = stripPortVertex k hk 1
    · subst h1; simp only [h01.symm, h12, h13, ↓reduceIte, true_or, or_true, false_or]
    · by_cases h2 : v = stripPortVertex k hk 2
      · subst h2; simp only [h02.symm, h12.symm, h23, ↓reduceIte, true_or, or_true]
      · by_cases h3 : v = stripPortVertex k hk 3
        · subst h3; simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte, or_true]
        · simp only [h0, h1, h2, h3, ↓reduceIte, or_self]

/-! ## 3. Canonical Path Building Blocks on `A_k - t_0` -/

/-- Top rail segment `[u_{a+1}, ..., u_{a+n+1}]` (length `n + 1`). -/
def topSeg (k : ℕ) (a : ℕ) : (n : ℕ) → (a + n < k - 1) → List (StripVertex k)
  | 0, h => [topV a (by omega)]
  | n + 1, h => topV a (by omega) :: topSeg k (a + 1) n (by omega)

/-- Bottom rail segment `[w_a, ..., w_{a+n}]` (length `n + 1`). -/
def botSeg (k : ℕ) (a : ℕ) : (n : ℕ) → (a + n < k) → List (StripVertex k)
  | 0, h => [botV a (by omega)]
  | n + 1, h => botV a (by omega) :: botSeg k (a + 1) n (by omega)

/-- Top-to-top zig-zag `[top a, bot (a+1), top (a+1), ..., bot (a+n), top (a+n)]`. -/
def zigTT (k : ℕ) (a : ℕ) : (n : ℕ) → (a + n < k - 1) → List (StripVertex k)
  | 0, h => [topV a (by omega)]
  | n + 1, h => topV a (by omega) :: botV (a + 1) (by omega) :: zigTT k (a + 1) n (by omega)

/-- Bottom-to-top zig-zag `[bot a, top a, bot (a+1), top (a+1), ..., bot (a+n), top (a+n)]`. -/
def zigBT (k : ℕ) (a : ℕ) : (n : ℕ) → (a + n < k - 1) → List (StripVertex k)
  | 0, h => [botV a (by omega), topV a (by omega)]
  | n + 1, h => botV a (by omega) :: topV a (by omega) :: zigBT k (a + 1) n (by omega)

/-- Left-diagonal 2-column snake from `bot p` to `bot (p + 2 m)`. -/
def snakeA (k : ℕ) (p : ℕ) : (m : ℕ) → (p + 2 * m < k) → List (StripVertex k)
  | 0, h => [botV p (by omega)]
  | m + 1, h =>
      botV p (by omega) :: topV p (by omega) :: topV (p + 1) (by omega) ::
        botV (p + 1) (by omega) :: snakeA k (p + 2) m (by omega)

/-- Right-diagonal 2-column snake from `bot p` to `bot (p + 2 m)`. -/
def snakeB (k : ℕ) (p : ℕ) : (m : ℕ) → (p + 2 * m < k) → List (StripVertex k)
  | 0, h => [botV p (by omega)]
  | m + 1, h =>
      botV p (by omega) :: botV (p + 1) (by omega) :: topV p (by omega) ::
        topV (p + 1) (by omega) :: snakeB k (p + 2) m (by omega)

/-- Pure zig-zag 2-column snake from `bot p` to `bot (p + 2 m)`. -/
def snakeC (k : ℕ) (p : ℕ) : (m : ℕ) → (p + 2 * m < k) → List (StripVertex k)
  | 0, h => [botV p (by omega)]
  | m + 1, h =>
      botV p (by omega) :: topV p (by omega) :: botV (p + 1) (by omega) ::
        topV (p + 1) (by omega) :: snakeC k (p + 2) m (by omega)

/-! ### Basic properties of `topSeg`, `botSeg`, `zigTT`, `zigBT`, `snakeA/B/C` -/

-- `topSeg` lemmas
theorem topSeg_ne_nil {k a n} (h : a + n < k - 1) : topSeg k a n h ≠ [] := by
  cases n <;> simp [topSeg]

theorem topSeg_head {k a n} (h : a + n < k - 1) :
    (topSeg k a n h).head (topSeg_ne_nil h) = topV a (by omega) := by
  cases n <;> rfl

theorem topSeg_getLast {k a n} (h : a + n < k - 1) :
    (topSeg k a n h).getLast (topSeg_ne_nil h) = topV (a + n) h := by
  induction n generalizing a with
  | zero => simp [topSeg]
  | succ n ih =>
    simp only [topSeg, List.getLast_cons (topSeg_ne_nil _)]
    rw [ih]
    simp only [topV, Sum.inl.injEq, Fin.ext_iff]; omega

theorem mem_topSeg_iff {k a n} (h : a + n < k - 1) (v : StripVertex k) :
    v ∈ topSeg k a n h ↔ ∃ i : Fin (k - 1), v = Sum.inl i ∧ a ≤ i.val ∧ i.val ≤ a + n := by
  induction n generalizing a with
  | zero =>
    simp only [topSeg, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
    · rintro ⟨i, rfl, h1, h2⟩; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; omega
  | succ n ih =>
    simp only [topSeg, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, rfl, h1, h2⟩)
      · exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
      · exact ⟨i, rfl, by omega, by omega⟩
    · rintro ⟨i, rfl, h1, h2⟩
      by_cases hi : i.val = a
      · left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact hi
      · right; exact ⟨i, rfl, by omega, by omega⟩

theorem topSeg_nodup {k a n} (h : a + n < k - 1) : (topSeg k a n h).Nodup := by
  induction n generalizing a with
  | zero => simp [topSeg]
  | succ n ih =>
    simp only [topSeg, List.nodup_cons]
    refine ⟨?_, ih _⟩
    rw [mem_topSeg_iff]
    rintro ⟨i, heq, h1, _⟩
    simp [topV, Fin.ext_iff] at heq
    omega

theorem topSeg_chain {k a n} (hk : 3 ≤ k) (h : a + n < k - 1) :
    (topSeg k a n h).IsChain (antiprismStrip k hk).Adj := by
  induction n generalizing a with
  | zero => simp [topSeg]
  | succ n ih =>
    rw [topSeg, isChain_cons_ne_nil _ _ (topSeg_ne_nil _), topSeg_head]
    exact ⟨by simp [antiprismStrip, antiprismAdj], ih _⟩

theorem mem_pathEdges_topSeg {k a n} (h : a + n < k - 1) {e : Sym2 (StripVertex k)}
    (he : e ∈ pathEdges (topSeg k a n h)) :
    ∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k - 1,
      a ≤ i ∧ i < a + n ∧ e = s(topV i h1, topV (i + 1) h2) := by
  induction n generalizing a with
  | zero => simp [topSeg, pathEdges] at he
  | succ n ih =>
    rw [topSeg, pathEdges_cons_ne_nil _ _ (topSeg_ne_nil _), topSeg_head] at he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | hrest
    · exact ⟨a, by omega, by omega, le_refl a, by omega, rfl⟩
    · rcases ih (by omega) hrest with ⟨i, h1, h2, hi1, hi2, rfl⟩
      exact ⟨i, h1, h2, by omega, by omega, rfl⟩

-- `botSeg` lemmas
theorem botSeg_ne_nil {k a n} (h : a + n < k) : botSeg k a n h ≠ [] := by
  cases n <;> simp [botSeg]

theorem botSeg_head {k a n} (h : a + n < k) :
    (botSeg k a n h).head (botSeg_ne_nil h) = botV a (by omega) := by
  cases n <;> rfl

theorem botSeg_getLast {k a n} (h : a + n < k) :
    (botSeg k a n h).getLast (botSeg_ne_nil h) = botV (a + n) h := by
  induction n generalizing a with
  | zero => simp [botSeg]
  | succ n ih =>
    simp only [botSeg, List.getLast_cons (botSeg_ne_nil _)]
    rw [ih]
    simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega

theorem mem_botSeg_iff {k a n} (h : a + n < k) (v : StripVertex k) :
    v ∈ botSeg k a n h ↔ ∃ j : Fin k, v = Sum.inr j ∧ a ≤ j.val ∧ j.val ≤ a + n := by
  induction n generalizing a with
  | zero =>
    simp only [botSeg, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
    · rintro ⟨j, rfl, h1, h2⟩; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega
  | succ n ih =>
    simp only [botSeg, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, rfl, h1, h2⟩)
      · exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
      · exact ⟨j, rfl, by omega, by omega⟩
    · rintro ⟨j, rfl, h1, h2⟩
      by_cases hj : j.val = a
      · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj
      · right; exact ⟨j, rfl, by omega, by omega⟩

theorem botSeg_nodup {k a n} (h : a + n < k) : (botSeg k a n h).Nodup := by
  induction n generalizing a with
  | zero => simp [botSeg]
  | succ n ih =>
    simp only [botSeg, List.nodup_cons]
    refine ⟨?_, ih _⟩
    rw [mem_botSeg_iff]
    rintro ⟨j, heq, h1, _⟩
    simp [botV, Fin.ext_iff] at heq
    omega

theorem botSeg_chain {k a n} (hk : 3 ≤ k) (h : a + n < k) :
    (botSeg k a n h).IsChain (antiprismStrip k hk).Adj := by
  induction n generalizing a with
  | zero => simp [botSeg]
  | succ n ih =>
    rw [botSeg, isChain_cons_ne_nil _ _ (botSeg_ne_nil _), botSeg_head]
    exact ⟨by simp [antiprismStrip, antiprismAdj], ih _⟩

theorem mem_pathEdges_botSeg {k a n} (h : a + n < k) {e : Sym2 (StripVertex k)}
    (he : e ∈ pathEdges (botSeg k a n h)) :
    ∃ j : ℕ, ∃ h1 : j < k, ∃ h2 : j + 1 < k,
      a ≤ j ∧ j < a + n ∧ e = s(botV j h1, botV (j + 1) h2) := by
  induction n generalizing a with
  | zero => simp [botSeg, pathEdges] at he
  | succ n ih =>
    rw [botSeg, pathEdges_cons_ne_nil _ _ (botSeg_ne_nil _), botSeg_head] at he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | hrest
    · exact ⟨a, by omega, by omega, le_refl a, by omega, rfl⟩
    · rcases ih (by omega) hrest with ⟨j, h1, h2, hj1, hj2, rfl⟩
      exact ⟨j, h1, h2, by omega, by omega, rfl⟩

-- `zigTT` lemmas
theorem zigTT_ne_nil {k a n} (h : a + n < k - 1) : zigTT k a n h ≠ [] := by
  cases n <;> simp [zigTT]

theorem zigTT_head {k a n} (h : a + n < k - 1) :
    (zigTT k a n h).head (zigTT_ne_nil h) = topV a (by omega) := by
  cases n <;> rfl

theorem zigTT_getLast {k a n} (h : a + n < k - 1) :
    (zigTT k a n h).getLast (zigTT_ne_nil h) = topV (a + n) h := by
  induction n generalizing a with
  | zero => simp [zigTT]
  | succ n ih =>
    simp only [zigTT, List.getLast_cons_cons, List.getLast_cons (zigTT_ne_nil _)]
    rw [ih]
    simp only [topV, Sum.inl.injEq, Fin.ext_iff]; omega

theorem mem_zigTT_iff {k a n} (h : a + n < k - 1) (v : StripVertex k) :
    v ∈ zigTT k a n h ↔
      (∃ i : Fin (k - 1), v = Sum.inl i ∧ a ≤ i.val ∧ i.val ≤ a + n) ∨
      (∃ j : Fin k, v = Sum.inr j ∧ a + 1 ≤ j.val ∧ j.val ≤ a + n) := by
  induction n generalizing a with
  | zero =>
    simp only [zigTT, List.mem_singleton]
    constructor
    · rintro rfl; left; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
    · rintro (⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · simp only [topV, Sum.inl.injEq, Fin.ext_iff]; omega
      · omega
  | succ n ih =>
    simp only [zigTT, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · left; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
      · right; exact ⟨⟨a + 1, by omega⟩, rfl, le_refl _, by dsimp; omega⟩
      · left; exact ⟨i, rfl, by omega, by omega⟩
      · right; exact ⟨j, rfl, by omega, by omega⟩
    · rintro (⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · by_cases hi : i.val = a
        · left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact hi
        · right; right; left; exact ⟨i, rfl, by omega, by omega⟩
      · by_cases hj : j.val = a + 1
        · right; left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj
        · right; right; right; exact ⟨j, rfl, by omega, by omega⟩

theorem zigTT_nodup {k a n} (h : a + n < k - 1) : (zigTT k a n h).Nodup := by
  induction n generalizing a with
  | zero => simp [zigTT]
  | succ n ih =>
    simp only [zigTT, List.nodup_cons]
    refine ⟨?_, ?_, ih _⟩
    · simp only [List.mem_cons, mem_zigTT_iff]
      rintro (h1 | ⟨i, heq, hi1, _⟩ | ⟨j, heq, _, _⟩)
      · simp [topV, botV] at h1
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq
    · rw [mem_zigTT_iff]
      rintro (⟨i, heq, _, _⟩ | ⟨j, heq, hj1, _⟩)
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega

theorem zigTT_chain {k a n} (hk : 3 ≤ k) (h : a + n < k - 1) :
    (zigTT k a n h).IsChain (antiprismStrip k hk).Adj := by
  induction n generalizing a with
  | zero => simp [zigTT]
  | succ n ih =>
    rw [zigTT, List.isChain_cons_cons, isChain_cons_ne_nil _ _ (zigTT_ne_nil _), zigTT_head]
    exact ⟨by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj], ih _⟩

theorem mem_pathEdges_zigTT {k a n} (h : a + n < k - 1) {e : Sym2 (StripVertex k)}
    (he : e ∈ pathEdges (zigTT k a n h)) :
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k,
      a ≤ i ∧ i < a + n ∧ e = s(topV i h1, botV (i + 1) h2)) ∨
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i < k,
      a + 1 ≤ i ∧ i ≤ a + n ∧ e = s(topV i h1, botV i h2)) := by
  induction n generalizing a with
  | zero => simp [zigTT, pathEdges] at he
  | succ n ih =>
    rw [zigTT, pathEdges, pathEdges_cons_ne_nil _ _ (zigTT_ne_nil _), zigTT_head] at he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | hrest
    · left; exact ⟨a, by omega, by omega, le_refl a, by omega, rfl⟩
    · right; exact ⟨a + 1, by omega, by omega, le_refl _, by omega, Sym2.eq_swap⟩
    · rcases ih (by omega) hrest with ⟨i, h1, h2, hi1, hi2, rfl⟩ | ⟨i, h1, h2, hi1, hi2, rfl⟩
      · left; exact ⟨i, h1, h2, by omega, by omega, rfl⟩
      · right; exact ⟨i, h1, h2, by omega, by omega, rfl⟩

-- `zigBT` lemmas
theorem zigBT_ne_nil {k a n} (h : a + n < k - 1) : zigBT k a n h ≠ [] := by
  cases n <;> simp [zigBT]

theorem zigBT_head {k a n} (h : a + n < k - 1) :
    (zigBT k a n h).head (zigBT_ne_nil h) = botV a (by omega) := by
  cases n <;> rfl

theorem zigBT_getLast {k a n} (h : a + n < k - 1) :
    (zigBT k a n h).getLast (zigBT_ne_nil h) = topV (a + n) h := by
  induction n generalizing a with
  | zero => simp [zigBT]
  | succ n ih =>
    simp only [zigBT, List.getLast_cons_cons, List.getLast_cons (zigBT_ne_nil _)]
    rw [ih]
    simp only [topV, Sum.inl.injEq, Fin.ext_iff]; omega

theorem mem_zigBT_iff {k a n} (h : a + n < k - 1) (v : StripVertex k) :
    v ∈ zigBT k a n h ↔
      (∃ i : Fin (k - 1), v = Sum.inl i ∧ a ≤ i.val ∧ i.val ≤ a + n) ∨
      (∃ j : Fin k, v = Sum.inr j ∧ a ≤ j.val ∧ j.val ≤ a + n) := by
  induction n generalizing a with
  | zero =>
    simp only [zigBT, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · right; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
      · left; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
    · rintro (⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · right; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; omega
      · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega
  | succ n ih =>
    simp only [zigBT, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · right; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
      · left; exact ⟨⟨a, by omega⟩, rfl, le_refl a, by dsimp; omega⟩
      · left; exact ⟨i, rfl, by omega, by omega⟩
      · right; exact ⟨j, rfl, by omega, by omega⟩
    · rintro (⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · by_cases hi : i.val = a
        · right; left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact hi
        · right; right; left; exact ⟨i, rfl, by omega, by omega⟩
      · by_cases hj : j.val = a
        · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj
        · right; right; right; exact ⟨j, rfl, by omega, by omega⟩

theorem zigBT_nodup {k a n} (h : a + n < k - 1) : (zigBT k a n h).Nodup := by
  induction n generalizing a with
  | zero => simp [zigBT, topV, botV]
  | succ n ih =>
    simp only [zigBT, List.nodup_cons]
    refine ⟨?_, ?_, ih _⟩
    · simp only [List.mem_cons, mem_zigBT_iff]
      rintro (h1 | ⟨i, heq, _, _⟩ | ⟨j, heq, hj1, _⟩)
      · simp [topV, botV] at h1
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega
    · rw [mem_zigBT_iff]
      rintro (⟨i, heq, hi1, _⟩ | ⟨j, heq, _, _⟩)
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq

theorem zigBT_chain {k a n} (hk : 3 ≤ k) (h : a + n < k - 1) :
    (zigBT k a n h).IsChain (antiprismStrip k hk).Adj := by
  induction n generalizing a with
  | zero => simp [zigBT, antiprismStrip, antiprismAdj]
  | succ n ih =>
    rw [zigBT, List.isChain_cons_cons, isChain_cons_ne_nil _ _ (zigBT_ne_nil _), zigBT_head]
    exact ⟨by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj], ih _⟩

theorem mem_pathEdges_zigBT {k a n} (h : a + n < k - 1) {e : Sym2 (StripVertex k)}
    (he : e ∈ pathEdges (zigBT k a n h)) :
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i < k,
      a ≤ i ∧ i ≤ a + n ∧ e = s(topV i h1, botV i h2)) ∨
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k,
      a ≤ i ∧ i < a + n ∧ e = s(topV i h1, botV (i + 1) h2)) := by
  induction n generalizing a with
  | zero =>
    simp only [zigBT, pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he
    left; exact ⟨a, by omega, by omega, le_refl a, by omega, by rw [he, Sym2.eq_swap]⟩
  | succ n ih =>
    rw [zigBT, pathEdges, pathEdges_cons_ne_nil _ _ (zigBT_ne_nil _), zigBT_head] at he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | hrest
    · left; exact ⟨a, by omega, by omega, le_refl a, by omega, Sym2.eq_swap⟩
    · right; exact ⟨a, by omega, by omega, le_refl a, by omega, rfl⟩
    · rcases ih (by omega) hrest with ⟨i, h1, h2, hi1, hi2, rfl⟩ | ⟨i, h1, h2, hi1, hi2, rfl⟩
      · left; exact ⟨i, h1, h2, by omega, by omega, rfl⟩
      · right; exact ⟨i, h1, h2, by omega, by omega, rfl⟩

-- `snakeA`, `snakeB`, `snakeC` lemmas
theorem snakeA_ne_nil {k p m} (h : p + 2 * m < k) : snakeA k p m h ≠ [] := by
  cases m <;> simp [snakeA]

theorem snakeA_head {k p m} (h : p + 2 * m < k) :
    (snakeA k p m h).head (snakeA_ne_nil h) = botV p (by omega) := by
  cases m <;> rfl

theorem snakeA_getLast {k p m} (h : p + 2 * m < k) :
    (snakeA k p m h).getLast (snakeA_ne_nil h) = botV (p + 2 * m) h := by
  induction m generalizing p with
  | zero => simp [snakeA]
  | succ m ih =>
    simp only [snakeA, List.getLast_cons_cons, List.getLast_cons (snakeA_ne_nil _)]
    rw [ih]
    simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega

theorem mem_snakeA_iff {k p m} (h : p + 2 * m < k) (v : StripVertex k) :
    v ∈ snakeA k p m h ↔
      (∃ i : Fin (k - 1), v = Sum.inl i ∧ p ≤ i.val ∧ i.val < p + 2 * m) ∨
      (∃ j : Fin k, v = Sum.inr j ∧ p ≤ j.val ∧ j.val ≤ p + 2 * m) := by
  induction m generalizing p with
  | zero =>
    simp only [snakeA, List.mem_singleton]
    constructor
    · rintro rfl; right; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
    · rintro (⟨_, _, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · omega
      · simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega
  | succ m ih =>
    simp only [snakeA, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | rfl | rfl | ⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · right; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
      · left; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
      · left; exact ⟨⟨p + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      · right; exact ⟨⟨p + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      · left; exact ⟨i, rfl, by omega, by omega⟩
      · right; exact ⟨j, rfl, by omega, by omega⟩
    · rintro (⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · by_cases h0 : i.val = p
        · right; left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact h0
        · by_cases h1' : i.val = p + 1
          · right; right; left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact h1'
          · right; right; right; right; left; exact ⟨i, rfl, by omega, by omega⟩
      · by_cases h0 : j.val = p
        · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact h0
        · by_cases h1' : j.val = p + 1
          · right; right; right; left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact h1'
          · right; right; right; right; right; exact ⟨j, rfl, by omega, by omega⟩

theorem snakeA_nodup {k p m} (h : p + 2 * m < k) : (snakeA k p m h).Nodup := by
  induction m generalizing p with
  | zero => simp [snakeA]
  | succ m ih =>
    simp only [snakeA, List.nodup_cons, List.mem_cons, mem_snakeA_iff]
    refine ⟨?_, ?_, ?_, ?_, ih _⟩
    · rintro (h1 | h2 | h3 | ⟨_, heq, _, _⟩ | ⟨j, heq, hj, _⟩)
      · simp [topV, botV] at h1
      · simp [topV, botV] at h2
      · simp [botV, Fin.ext_iff] at h3
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega
    · rintro (h1 | h2 | ⟨i, heq, hi, _⟩ | ⟨_, heq, _, _⟩)
      · simp [topV, Fin.ext_iff] at h1
      · simp [topV, botV] at h2
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq
    · rintro (h1 | ⟨i, heq, hi, _⟩ | ⟨_, heq, _, _⟩)
      · simp [topV, botV] at h1
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq
    · rintro (⟨_, heq, _, _⟩ | ⟨j, heq, hj, _⟩)
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega

theorem snakeA_chain {k p m} (hk : 3 ≤ k) (h : p + 2 * m < k) :
    (snakeA k p m h).IsChain (antiprismStrip k hk).Adj := by
  induction m generalizing p with
  | zero => simp [snakeA]
  | succ m ih =>
    rw [snakeA, List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons,
      isChain_cons_ne_nil _ _ (snakeA_ne_nil _), snakeA_head]
    exact ⟨by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj], ih _⟩

theorem mem_pathEdges_snakeA {k p m} (h : p + 2 * m < k) {e : Sym2 (StripVertex k)}
    (he : e ∈ pathEdges (snakeA k p m h)) :
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i < k, p ≤ i ∧ e = s(topV i h1, botV i h2)) ∨
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k - 1, p ≤ i ∧ e = s(topV i h1, topV (i + 1) h2)) ∨
    (∃ j : ℕ, ∃ h1 : j < k, ∃ h2 : j + 1 < k, p ≤ j ∧ e = s(botV j h1, botV (j + 1) h2)) := by
  induction m generalizing p with
  | zero => simp [snakeA, pathEdges] at he
  | succ m ih =>
    rw [snakeA, pathEdges, pathEdges, pathEdges,
      pathEdges_cons_ne_nil _ _ (snakeA_ne_nil _), snakeA_head] at he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | rfl | rfl | hrest
    · left; exact ⟨p, by omega, by omega, le_refl p, Sym2.eq_swap⟩
    · right; left; exact ⟨p, by omega, by omega, le_refl p, rfl⟩
    · left; exact ⟨p + 1, by omega, by omega, by omega, rfl⟩
    · right; right; exact ⟨p + 1, by omega, by omega, by omega, rfl⟩
    · rcases ih (by omega) hrest with ⟨i, h1, h2, hi, rfl⟩ | ⟨i, h1, h2, hi, rfl⟩ | ⟨j, h1, h2, hj, rfl⟩
      · left; exact ⟨i, h1, h2, by omega, rfl⟩
      · right; left; exact ⟨i, h1, h2, by omega, rfl⟩
      · right; right; exact ⟨j, h1, h2, by omega, rfl⟩

-- `snakeB` lemmas
theorem snakeB_ne_nil {k p m} (h : p + 2 * m < k) : snakeB k p m h ≠ [] := by
  cases m <;> simp [snakeB]

theorem snakeB_head {k p m} (h : p + 2 * m < k) :
    (snakeB k p m h).head (snakeB_ne_nil h) = botV p (by omega) := by
  cases m <;> rfl

theorem snakeB_getLast {k p m} (h : p + 2 * m < k) :
    (snakeB k p m h).getLast (snakeB_ne_nil h) = botV (p + 2 * m) h := by
  induction m generalizing p with
  | zero => simp [snakeB]
  | succ m ih =>
    simp only [snakeB, List.getLast_cons_cons, List.getLast_cons (snakeB_ne_nil _)]
    rw [ih]
    simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega

theorem mem_snakeB_iff {k p m} (h : p + 2 * m < k) (v : StripVertex k) :
    v ∈ snakeB k p m h ↔
      (∃ i : Fin (k - 1), v = Sum.inl i ∧ p ≤ i.val ∧ i.val < p + 2 * m) ∨
      (∃ j : Fin k, v = Sum.inr j ∧ p ≤ j.val ∧ j.val ≤ p + 2 * m) := by
  induction m generalizing p with
  | zero =>
    simp only [snakeB, List.mem_singleton]
    constructor
    · rintro rfl; right; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
    · rintro (⟨_, _, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · omega
      · simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega
  | succ m ih =>
    simp only [snakeB, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | rfl | rfl | ⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · right; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
      · right; exact ⟨⟨p + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      · left; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
      · left; exact ⟨⟨p + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      · left; exact ⟨i, rfl, by omega, by omega⟩
      · right; exact ⟨j, rfl, by omega, by omega⟩
    · rintro (⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · by_cases h0 : i.val = p
        · right; right; left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact h0
        · by_cases h1' : i.val = p + 1
          · right; right; right; left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact h1'
          · right; right; right; right; left; exact ⟨i, rfl, by omega, by omega⟩
      · by_cases h0 : j.val = p
        · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact h0
        · by_cases h1' : j.val = p + 1
          · right; left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact h1'
          · right; right; right; right; right; exact ⟨j, rfl, by omega, by omega⟩

theorem snakeB_nodup {k p m} (h : p + 2 * m < k) : (snakeB k p m h).Nodup := by
  induction m generalizing p with
  | zero => simp [snakeB]
  | succ m ih =>
    simp only [snakeB, List.nodup_cons, List.mem_cons, mem_snakeB_iff]
    refine ⟨?_, ?_, ?_, ?_, ih _⟩
    · rintro (h1 | h2 | h3 | ⟨_, heq, _, _⟩ | ⟨j, heq, hj, _⟩)
      · simp [botV, Fin.ext_iff] at h1
      · simp [topV, botV] at h2
      · simp [topV, botV] at h3
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega
    · rintro (h1 | h2 | ⟨_, heq, _, _⟩ | ⟨j, heq, hj, _⟩)
      · simp [topV, botV] at h1
      · simp [topV, botV] at h2
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega
    · rintro (h1 | ⟨i, heq, hi, _⟩ | ⟨_, heq, _, _⟩)
      · simp [topV, Fin.ext_iff] at h1
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq
    · rintro (⟨i, heq, hi, _⟩ | ⟨_, heq, _, _⟩)
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq

theorem snakeB_chain {k p m} (hk : 3 ≤ k) (h : p + 2 * m < k) :
    (snakeB k p m h).IsChain (antiprismStrip k hk).Adj := by
  induction m generalizing p with
  | zero => simp [snakeB]
  | succ m ih =>
    rw [snakeB, List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons,
      isChain_cons_ne_nil _ _ (snakeB_ne_nil _), snakeB_head]
    exact ⟨by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj], ih _⟩

theorem mem_pathEdges_snakeB {k p m} (h : p + 2 * m < k) {e : Sym2 (StripVertex k)}
    (he : e ∈ pathEdges (snakeB k p m h)) :
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k, p ≤ i ∧ e = s(topV i h1, botV (i + 1) h2)) ∨
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k - 1, p ≤ i ∧ e = s(topV i h1, topV (i + 1) h2)) ∨
    (∃ j : ℕ, ∃ h1 : j < k, ∃ h2 : j + 1 < k, p ≤ j ∧ e = s(botV j h1, botV (j + 1) h2)) := by
  induction m generalizing p with
  | zero => simp [snakeB, pathEdges] at he
  | succ m ih =>
    rw [snakeB, pathEdges, pathEdges, pathEdges,
      pathEdges_cons_ne_nil _ _ (snakeB_ne_nil _), snakeB_head] at he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | rfl | rfl | hrest
    · right; right; exact ⟨p, by omega, by omega, le_refl p, rfl⟩
    · left; exact ⟨p, by omega, by omega, le_refl p, Sym2.eq_swap⟩
    · right; left; exact ⟨p, by omega, by omega, le_refl p, rfl⟩
    · left; exact ⟨p + 1, by omega, by omega, by omega, rfl⟩
    · rcases ih (by omega) hrest with ⟨i, h1, h2, hi, rfl⟩ | ⟨i, h1, h2, hi, rfl⟩ | ⟨j, h1, h2, hj, rfl⟩
      · left; exact ⟨i, h1, h2, by omega, rfl⟩
      · right; left; exact ⟨i, h1, h2, by omega, rfl⟩
      · right; right; exact ⟨j, h1, h2, by omega, rfl⟩

-- `snakeC` lemmas
theorem snakeC_ne_nil {k p m} (h : p + 2 * m < k) : snakeC k p m h ≠ [] := by
  cases m <;> simp [snakeC]

theorem snakeC_head {k p m} (h : p + 2 * m < k) :
    (snakeC k p m h).head (snakeC_ne_nil h) = botV p (by omega) := by
  cases m <;> rfl

theorem snakeC_getLast {k p m} (h : p + 2 * m < k) :
    (snakeC k p m h).getLast (snakeC_ne_nil h) = botV (p + 2 * m) h := by
  induction m generalizing p with
  | zero => simp [snakeC]
  | succ m ih =>
    simp only [snakeC, List.getLast_cons_cons, List.getLast_cons (snakeC_ne_nil _)]
    rw [ih]
    simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega

theorem mem_snakeC_iff {k p m} (h : p + 2 * m < k) (v : StripVertex k) :
    v ∈ snakeC k p m h ↔
      (∃ i : Fin (k - 1), v = Sum.inl i ∧ p ≤ i.val ∧ i.val < p + 2 * m) ∨
      (∃ j : Fin k, v = Sum.inr j ∧ p ≤ j.val ∧ j.val ≤ p + 2 * m) := by
  induction m generalizing p with
  | zero =>
    simp only [snakeC, List.mem_singleton]
    constructor
    · rintro rfl; right; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
    · rintro (⟨_, _, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · omega
      · simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega
  | succ m ih =>
    simp only [snakeC, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | rfl | rfl | ⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · right; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
      · left; exact ⟨⟨p, by omega⟩, rfl, le_refl p, by dsimp; omega⟩
      · right; exact ⟨⟨p + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      · left; exact ⟨⟨p + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      · left; exact ⟨i, rfl, by omega, by omega⟩
      · right; exact ⟨j, rfl, by omega, by omega⟩
    · rintro (⟨i, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩)
      · by_cases h0 : i.val = p
        · right; left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact h0
        · by_cases h1' : i.val = p + 1
          · right; right; right; left; simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact h1'
          · right; right; right; right; left; exact ⟨i, rfl, by omega, by omega⟩
      · by_cases h0 : j.val = p
        · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact h0
        · by_cases h1' : j.val = p + 1
          · right; right; left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact h1'
          · right; right; right; right; right; exact ⟨j, rfl, by omega, by omega⟩

theorem snakeC_nodup {k p m} (h : p + 2 * m < k) : (snakeC k p m h).Nodup := by
  induction m generalizing p with
  | zero => simp [snakeC]
  | succ m ih =>
    simp only [snakeC, List.nodup_cons, List.mem_cons, mem_snakeC_iff]
    refine ⟨?_, ?_, ?_, ?_, ih _⟩
    · rintro (h1 | h2 | h3 | ⟨_, heq, _, _⟩ | ⟨j, heq, hj, _⟩)
      · simp [topV, botV] at h1
      · simp [botV, Fin.ext_iff] at h2
      · simp [topV, botV] at h3
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega
    · rintro (h1 | h2 | ⟨i, heq, hi, _⟩ | ⟨_, heq, _, _⟩)
      · simp [topV, botV] at h1
      · simp [topV, Fin.ext_iff] at h2
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq
    · rintro (h1 | ⟨_, heq, _, _⟩ | ⟨j, heq, hj, _⟩)
      · simp [topV, botV] at h1
      · simp [botV] at heq
      · simp [botV, Fin.ext_iff] at heq; omega
    · rintro (⟨i, heq, hi, _⟩ | ⟨_, heq, _, _⟩)
      · simp [topV, Fin.ext_iff] at heq; omega
      · simp [topV] at heq

theorem snakeC_chain {k p m} (hk : 3 ≤ k) (h : p + 2 * m < k) :
    (snakeC k p m h).IsChain (antiprismStrip k hk).Adj := by
  induction m generalizing p with
  | zero => simp [snakeC]
  | succ m ih =>
    rw [snakeC, List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons,
      isChain_cons_ne_nil _ _ (snakeC_ne_nil _), snakeC_head]
    exact ⟨by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj],
           by simp [antiprismStrip, antiprismAdj], ih _⟩

theorem mem_pathEdges_snakeC {k p m} (h : p + 2 * m < k) {e : Sym2 (StripVertex k)}
    (he : e ∈ pathEdges (snakeC k p m h)) :
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i < k, p ≤ i ∧ e = s(topV i h1, botV i h2)) ∨
    (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k, p ≤ i ∧ e = s(topV i h1, botV (i + 1) h2)) := by
  induction m generalizing p with
  | zero => simp [snakeC, pathEdges] at he
  | succ m ih =>
    rw [snakeC, pathEdges, pathEdges, pathEdges,
      pathEdges_cons_ne_nil _ _ (snakeC_ne_nil _), snakeC_head] at he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | rfl | rfl | hrest
    · left; exact ⟨p, by omega, by omega, le_refl p, Sym2.eq_swap⟩
    · right; exact ⟨p, by omega, by omega, le_refl p, rfl⟩
    · left; exact ⟨p + 1, by omega, by omega, by omega, Sym2.eq_swap⟩
    · right; exact ⟨p + 1, by omega, by omega, by omega, rfl⟩
    · rcases ih (by omega) hrest with ⟨i, h1, h2, hi, rfl⟩ | ⟨i, h1, h2, hi, rfl⟩
      · left; exact ⟨i, h1, h2, by omega, rfl⟩
      · right; exact ⟨i, h1, h2, by omega, rfl⟩

theorem topSeg_length {k a n} (h : a + n < k - 1) : (topSeg k a n h).length = n + 1 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [topSeg, ih]

theorem botSeg_length {k a n} (h : a + n < k) : (botSeg k a n h).length = n + 1 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [botSeg, ih]

theorem zigTT_length {k a n} (h : a + n < k - 1) : (zigTT k a n h).length = 2 * n + 1 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [zigTT, ih]; omega

theorem zigBT_length {k a n} (h : a + n < k - 1) : (zigBT k a n h).length = 2 * n + 2 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [zigBT, ih]; omega

theorem snakeA_length {k p m} (h : p + 2 * m < k) : (snakeA k p m h).length = 4 * m + 1 := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp [snakeA, ih]; omega

theorem snakeB_length {k p m} (h : p + 2 * m < k) : (snakeB k p m h).length = 4 * m + 1 := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp [snakeB, ih]; omega

theorem snakeC_length {k p m} (h : p + 2 * m < k) : (snakeC k p m h).length = 4 * m + 1 := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp [snakeC, ih]; omega

/-! ### Helper for joining two chains cleanly -/

theorem isChain_append {V : Type} {R : V → V → Prop} {L₁ L₂ : List V}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (hc₁ : L₁.IsChain R) (hc₂ : L₂.IsChain R)
    (hmid : R (L₁.getLast h₁) (L₂.head h₂)) :
    (L₁ ++ L₂).IsChain R := by
  induction L₁ with
  | nil => exact (h₁ rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases L₂ with
      | nil => exact (h₂ rfl).elim
      | cons b rest =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hmid, hc₂⟩
    | cons b rest =>
      simp only [List.cons_append, List.isChain_cons_cons] at hc₁ ⊢
      exact ⟨hc₁.1, ih (List.cons_ne_nil b rest) hc₁.2 hmid⟩

theorem isChain_reverse_symm {V : Type} {R : V → V → Prop} (hsym : ∀ {x y}, R x y → R y x)
    {L : List V} (h : L.IsChain R) : L.reverse.IsChain R := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons] at h
      rw [List.reverse_cons]
      refine isChain_append (by simp) (by simp) (ih h.2) (by simp) ?_
      simp only [List.getLast_reverse, List.head_cons]
      exact hsym h.1

/-! ## 4. State `P1 = (12|34)` for ALL `k ≥ 3` (2 Edge-Disjoint Tours, Load `≤ 1/2`) -/

def tourP1_1 (k : ℕ) (hk : 3 ≤ k) : Finset (Sym2 (StripVertex k)) :=
  pathEdges (topSeg k 0 (k - 2) (by omega)) ∪ pathEdges (botSeg k 0 (k - 1) (by omega))

def tourP1_2 (k : ℕ) (hk : 3 ≤ k) : Finset (Sym2 (StripVertex k)) :=
  pathEdges (zigTT k 0 (k - 2) (by omega)) ∪
    pathEdges [botV 0 (by omega), botV (k - 1) (by omega)]

/-- **Sharper `P1` Theorem (ALL `k ≥ 3`):** State `P1 = (12|34)` is realized by 2 edge-disjoint
valid open tours of `antiprismStrip k`, achieving max internal edge load `≤ 1/2`. -/
theorem antiprism_P1_half (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 2 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .P1 t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 1 / 2) := by
  let L1 := topSeg k 0 (k - 2) (by omega)
  let L2 := botSeg k 0 (k - 1) (by omega)
  let M1 := zigTT k 0 (k - 2) (by omega)
  let M2 : List (StripVertex k) := [botV 0 (by omega), botV (k - 1) (by omega)]
  have hT1 : IsValidOpenTour k hk .P1 (tourP1_1 k hk) := by
    have hdisj : Disjoint (pathEdges L1) (pathEdges L2) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases mem_pathEdges_topSeg _ h1 with ⟨_, _, _, _, _, rfl⟩
      rcases mem_pathEdges_botSeg _ h2 with ⟨_, _, _, _, _, heq⟩
      simp [topV, botV] at heq
    have hL1len : 2 ≤ L1.length := by rw [topSeg_length]; omega
    have hL2len : 2 ≤ L2.length := by rw [botSeg_length]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact pathEdges_subset_of_chain (topSeg_chain hk _) e h1
      · exact pathEdges_subset_of_chain (botSeg_chain hk _) e h2
    · intro v
      left
      rw [tourP1_1, edgeDeg_union_disjoint hdisj v,
        edgeDeg_pathEdges L1 (topSeg_nodup _) hL1len v,
        edgeDeg_pathEdges L2 (botSeg_nodup _) hL2len v,
        stripPortDeg_allFour hk (Or.inr (Or.inl rfl)) v,
        topSeg_head, topSeg_getLast, botSeg_head, botSeg_getLast]
      cases v with
      | inl i =>
        have h1 : Sum.inl i ∈ L1 := (mem_topSeg_iff _ _).mpr ⟨i, rfl, Nat.zero_le _, by omega⟩
        have h2 : Sum.inl i ∉ L2 := by rw [mem_botSeg_iff]; rintro ⟨_, h, _, _⟩; cases h
        simp only [h1, h2, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1,
          stripPortVertex_2, stripPortVertex_3, topV, botV, zero_add, reduceCtorEq, or_false]
        split_ifs <;> omega
      | inr j =>
        have h1 : Sum.inr j ∉ L1 := by rw [mem_topSeg_iff]; rintro ⟨_, h, _, _⟩; cases h
        have h2 : Sum.inr j ∈ L2 := (mem_botSeg_iff _ _).mpr ⟨j, rfl, Nat.zero_le _, by omega⟩
        simp only [h1, h2, ↓reduceIte, zero_add, stripPortVertex_0, stripPortVertex_1,
          stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq, false_or,
          Sum.inr.injEq, Fin.ext_iff]
        split_ifs <;> omega
    · exact edgeReach_mono Finset.subset_union_left
        (edgeReach_pathEdges ((mem_topSeg_iff _ _).mpr ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩)
          ((mem_topSeg_iff _ _).mpr ⟨⟨k - 2, by omega⟩, rfl, by omega, by omega⟩))
    · exact edgeReach_mono Finset.subset_union_right
        (edgeReach_pathEdges ((mem_botSeg_iff _ _).mpr ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩)
          ((mem_botSeg_iff _ _).mpr ⟨⟨k - 1, by omega⟩, rfl, by omega, by omega⟩))
    · intro hbad
      have hinv := edgeReach_invariant (fun v : StripVertex k => v.isLeft = true) (by
        intro x y hxy
        rcases Finset.mem_union.mp hxy with h1 | h2
        · rcases mem_pathEdges_topSeg _ h1 with ⟨_, _, _, _, _, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [topV]
        · rcases mem_pathEdges_botSeg _ h2 with ⟨_, _, _, _, _, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [botV]) hbad
      simp [stripPortVertex_0, stripPortVertex_3, topV, botV] at hinv
    · intro v
      cases v with
      | inl i =>
        left
        exact edgeReach_mono Finset.subset_union_left
          (edgeReach_pathEdges ((mem_topSeg_iff _ _).mpr ⟨i, rfl, Nat.zero_le _, by omega⟩)
            ((mem_topSeg_iff _ _).mpr ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩))
      | inr j =>
        right
        exact edgeReach_mono Finset.subset_union_right
          (edgeReach_pathEdges ((mem_botSeg_iff _ _).mpr ⟨j, rfl, Nat.zero_le _, by omega⟩)
            ((mem_botSeg_iff _ _).mpr ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩))
  have hT2 : IsValidOpenTour k hk .P1 (tourP1_2 k hk) := by
    have hdisj : Disjoint (pathEdges M1) (pathEdges M2) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [M2, pathEdges_pair, Finset.mem_singleton] at h2
      subst h2
      rcases mem_pathEdges_zigTT _ h1 with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
        simp [topV, botV] at heq
    have hM1len : 2 ≤ M1.length := by rw [zigTT_length]; omega
    have hM2nd : M2.Nodup := by simp [M2, botV, Fin.ext_iff]; omega
    have hM2ch : M2.IsChain (antiprismStrip k hk).Adj := by
      simp [M2, antiprismStrip, antiprismAdj]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact pathEdges_subset_of_chain (zigTT_chain hk _) e h1
      · exact pathEdges_subset_of_chain hM2ch e h2
    · intro v
      left
      rw [tourP1_2, edgeDeg_union_disjoint hdisj v,
        edgeDeg_pathEdges M1 (zigTT_nodup _) hM1len v,
        edgeDeg_pathEdges M2 hM2nd (by simp [M2]) v,
        stripPortDeg_allFour hk (Or.inr (Or.inl rfl)) v,
        zigTT_head, zigTT_getLast]
      cases v with
      | inl i =>
        have h1 : Sum.inl i ∈ M1 := (mem_zigTT_iff _ _).mpr
          (Or.inl ⟨i, rfl, Nat.zero_le _, by omega⟩)
        have h2 : Sum.inl i ∉ M2 := by simp [M2, botV]
        simp only [h1, h2, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1,
          stripPortVertex_2, stripPortVertex_3, topV, botV, zero_add, reduceCtorEq, or_false]
        split_ifs <;> omega
      | inr j =>
        by_cases hj : j.val = 0 ∨ j.val = k - 1
        · have h1 : Sum.inr j ∉ M1 := by
            rw [mem_zigTT_iff]; rintro (⟨_, h, _, _⟩ | ⟨j', heq, hj1, hj2⟩)
            · cases h
            · simp at heq; subst heq; omega
          have h2 : Sum.inr j ∈ M2 := by
            simp only [M2, List.mem_cons, List.not_mem_nil, or_false, botV, Sum.inr.injEq, Fin.ext_iff]
            exact hj
          simp only [h1, h2, ↓reduceIte, zero_add, M2, List.head_cons, List.getLast_cons_cons,
            List.getLast_singleton, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq, false_or,
            Sum.inr.injEq, Fin.ext_iff]
          rcases hj with h0 | h1
          · simp [h0]
          · simp [h1]
        · have h1 : Sum.inr j ∈ M1 := (mem_zigTT_iff _ _).mpr
            (Or.inr ⟨j, rfl, by omega, by omega⟩)
          have h2 : Sum.inr j ∉ M2 := by
            simp only [M2, List.mem_cons, List.not_mem_nil, or_false, botV, Sum.inr.injEq, Fin.ext_iff]
            exact hj
          simp only [h1, h2, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq,
            false_or, Sum.inr.injEq, Fin.ext_iff]
          have hne0 : j.val ≠ 0 := fun h => hj (Or.inl h)
          have hnek : j.val ≠ k - 1 := fun h => hj (Or.inr h)
          simp [hne0, hnek]
    · exact edgeReach_mono Finset.subset_union_left
        (edgeReach_pathEdges ((mem_zigTT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩))
          ((mem_zigTT_iff _ _).mpr (Or.inl ⟨⟨k - 2, by omega⟩, rfl, by omega, by omega⟩)))
    · exact edgeReach_mono Finset.subset_union_right
        (edgeReach_pathEdges (by simp) (by simp))
    · intro hbad
      have hinv := edgeReach_invariant (fun v : StripVertex k => v ∈ M1) (by
        intro x y hxy
        rcases Finset.mem_union.mp hxy with h1 | h2
        · exact ⟨fun _ => mem_pathEdges_endpoints h1 (Sym2.mem_mk_right x y),
                 fun _ => mem_pathEdges_endpoints h1 (Sym2.mem_mk_left x y)⟩
        · simp only [pathEdges_pair, Finset.mem_singleton, Sym2.eq_iff] at h2
          have hnot0 : botV 0 (by omega) ∉ M1 := by
            rw [mem_zigTT_iff]; rintro (⟨_, h, _, _⟩ | ⟨j, heq, hj, _⟩)
            · cases h
            · simp [botV, Fin.ext_iff] at heq; omega
          have hnotk : botV (k - 1) (by omega) ∉ M1 := by
            rw [mem_zigTT_iff]; rintro (⟨_, h, _, _⟩ | ⟨j, heq, _, hj⟩)
            · cases h
            · simp [botV, Fin.ext_iff] at heq; omega
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hnot0, hnotk]) hbad
      have h0in : stripPortVertex k hk 0 ∈ M1 :=
        (mem_zigTT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩)
      have h3out : stripPortVertex k hk 3 ∉ M1 := by
        rw [mem_zigTT_iff]; rintro (⟨_, h, _, _⟩ | ⟨j, heq, hj, _⟩)
        · cases h
        · simp [botV, Fin.ext_iff] at heq; omega
      exact h3out (hinv.mp h0in)
    · intro v
      cases v with
      | inl i =>
        left
        exact edgeReach_mono Finset.subset_union_left
          (edgeReach_pathEdges ((mem_zigTT_iff _ _).mpr (Or.inl ⟨i, rfl, by omega, by omega⟩))
            ((mem_zigTT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩)))
      | inr j =>
        by_cases hj : j.val = 0 ∨ j.val = k - 1
        · right
          have hv : Sum.inr j ∈ M2 := by
            simp only [M2, List.mem_cons, List.not_mem_nil, or_false, botV, Sum.inr.injEq, Fin.ext_iff]
            exact hj
          exact edgeReach_mono Finset.subset_union_right
            (edgeReach_pathEdges hv (by simp))
        · left
          exact edgeReach_mono Finset.subset_union_left
            (edgeReach_pathEdges ((mem_zigTT_iff _ _).mpr (Or.inr ⟨j, rfl, by omega, by omega⟩))
              ((mem_zigTT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩)))
  refine ⟨[(tourP1_1 k hk, 1 / 2), (tourP1_2 k hk, 1 / 2)], rfl, ?_, by norm_num, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, hT1⟩
    · exact ⟨by norm_num, hT2⟩
  · intro e he
    apply edgeLoad_two_le_half
    rcases antiprism_edge_cases hk he with
      ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩ | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
    · -- top rail not in tourP1_2
      right; unfold tourP1_2; simp only [Finset.mem_union, not_or]
      constructor
      · intro hm; rcases mem_pathEdges_zigTT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · simp [pathEdges, topV, botV]
    · -- bottom rail not in tourP1_2
      right; unfold tourP1_2; simp only [Finset.mem_union, not_or]
      constructor
      · intro hm; rcases mem_pathEdges_zigTT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · simp [pathEdges, botV, Fin.ext_iff]; omega
    · -- bottom wrap not in tourP1_1
      left; unfold tourP1_1; simp only [Finset.mem_union, not_or]
      constructor
      · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
      · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨j, _, _, _, _, heq⟩
        simp [botV, Fin.ext_iff] at heq; omega
    · -- left diag not in tourP1_1
      left; unfold tourP1_1; simp only [Finset.mem_union, not_or]
      constructor
      · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
      · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
    · -- right diag not in tourP1_1
      left; unfold tourP1_1; simp only [Finset.mem_union, not_or]
      constructor
      · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
      · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq

/-! ## 5. State `J` for ALL `k ≥ 3` (4 Tours, EVERY Edge Load Identically `= 1/2`!) -/

def tourJ1 (k : ℕ) (hk : 3 ≤ k) : Finset (Sym2 (StripVertex k)) :=
  pathEdges (botV 0 (by omega) :: topV 0 (by omega) :: botSeg k 1 (k - 2) (by omega)) ∪
    pathEdges (topSeg k 0 (k - 2) (by omega))

def tourJ2 (k : ℕ) (hk : 3 ≤ k) : Finset (Sym2 (StripVertex k)) :=
  reflectTour k (tourJ1 k hk)

def tourJ3 (k : ℕ) (hk : 3 ≤ k) : Finset (Sym2 (StripVertex k)) :=
  pathEdges (botV (k - 1) (by omega) :: botV 0 (by omega) :: zigBT k 1 (k - 3) (by omega)) ∪
    pathEdges [botV 0 (by omega), topV 0 (by omega)]

def tourJ4 (k : ℕ) (hk : 3 ≤ k) : Finset (Sym2 (StripVertex k)) :=
  reflectTour k (tourJ3 k hk)

private theorem mem_tourJ1_cases {k : ℕ} (hk : 3 ≤ k) {e : Sym2 (StripVertex k)} :
    e ∈ tourJ1 k hk ↔
      (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k - 1, e = s(topV i h1, topV (i + 1) h2)) ∨
      (∃ j : ℕ, ∃ h1 : j < k, ∃ h2 : j + 1 < k, 1 ≤ j ∧ e = s(botV j h1, botV (j + 1) h2)) ∨
      e = s(topV 0 (by omega), botV 0 (by omega)) ∨
      e = s(topV 0 (by omega), botV 1 (by omega)) := by
  unfold tourJ1
  have hbot : botSeg k 1 (k - 2) (by omega) ≠ [] := botSeg_ne_nil _
  have hpath : pathEdges (botV 0 (by omega) :: topV 0 (by omega) :: botSeg k 1 (k - 2) (by omega)) =
      insert s(botV 0 (by omega), topV 0 (by omega))
        (insert s(topV 0 (by omega), botV 1 (by omega))
          (pathEdges (botSeg k 1 (k - 2) (by omega)))) := by
    have hsplit : botV 0 (by omega) :: topV 0 (by omega) :: botSeg k 1 (k - 2) (by omega) =
        [botV 0 (by omega), topV 0 (by omega)] ++ botSeg k 1 (k - 2) (by omega) := rfl
    rw [hsplit, pathEdges_append _ _ (by simp) hbot, botSeg_head]
    ext x; simp only [pathEdges, List.getLast_cons_cons, List.getLast_singleton,
      Finset.mem_insert, Finset.mem_union]; tauto
  rw [hpath]
  simp only [Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro ((rfl | rfl | hb) | ht)
    · right; right; left; exact Sym2.eq_swap
    · right; right; right; rfl
    · rcases mem_pathEdges_botSeg _ hb with ⟨j, h1, h2, hj1, _, rfl⟩
      right; left; exact ⟨j, h1, h2, hj1, rfl⟩
    · rcases mem_pathEdges_topSeg _ ht with ⟨i, h1, h2, _, _, rfl⟩
      left; exact ⟨i, h1, h2, rfl⟩
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, hj1, rfl⟩ | rfl | rfl)
    · right
      have hmem : ∀ a n (ha : a + n < k - 1), a ≤ i → i < a + n →
          s(topV i h1, topV (i + 1) h2) ∈ pathEdges (topSeg k a n ha) := by
        intro a n
        induction n generalizing a with
        | zero => intro _ _ _; omega
        | succ n ih =>
          intro ha hi1 hi2
          rw [topSeg, pathEdges_cons_ne_nil _ _ (topSeg_ne_nil _), topSeg_head, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia; left; rfl
          · right; exact ih (a + 1) (by omega) (by omega) (by omega)
      exact hmem 0 (k - 2) (by omega) (Nat.zero_le i) (by omega)
    · left; right; right
      have hmem : ∀ a n (ha : a + n < k), a ≤ j → j < a + n →
          s(botV j h1, botV (j + 1) h2) ∈ pathEdges (botSeg k a n ha) := by
        intro a n
        induction n generalizing a with
        | zero => intro _ _ _; omega
        | succ n ih =>
          intro ha hj1' hj2'
          rw [botSeg, pathEdges_cons_ne_nil _ _ (botSeg_ne_nil _), botSeg_head, Finset.mem_insert]
          by_cases hja : j = a
          · subst hja; left; rfl
          · right; exact ih (a + 1) (by omega) (by omega) (by omega)
      exact hmem 1 (k - 2) (by omega) hj1 (by omega)
    · left; left; exact Sym2.eq_swap
    · left; right; left; rfl

private theorem mem_tourJ3_cases {k : ℕ} (hk : 3 ≤ k) {e : Sym2 (StripVertex k)} :
    e ∈ tourJ3 k hk ↔
      e = s(botV 0 (by omega), botV (k - 1) (by omega)) ∨
      e = s(botV 0 (by omega), botV 1 (by omega)) ∨
      (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i < k, e = s(topV i h1, botV i h2)) ∨
      (∃ i : ℕ, ∃ h1 : i < k - 1, ∃ h2 : i + 1 < k, 1 ≤ i ∧ i < k - 2 ∧
        e = s(topV i h1, botV (i + 1) h2)) := by
  unfold tourJ3
  have hzig : zigBT k 1 (k - 3) (by omega) ≠ [] := zigBT_ne_nil _
  have hpath : pathEdges (botV (k - 1) (by omega) :: botV 0 (by omega) :: zigBT k 1 (k - 3) (by omega)) =
      insert s(botV (k - 1) (by omega), botV 0 (by omega))
        (insert s(botV 0 (by omega), botV 1 (by omega))
          (pathEdges (zigBT k 1 (k - 3) (by omega)))) := by
    have hsplit : botV (k - 1) (by omega) :: botV 0 (by omega) :: zigBT k 1 (k - 3) (by omega) =
        [botV (k - 1) (by omega), botV 0 (by omega)] ++ zigBT k 1 (k - 3) (by omega) := rfl
    rw [hsplit, pathEdges_append _ _ (by simp) hzig, zigBT_head]
    ext x; simp only [pathEdges_pair, List.getLast_cons_cons, List.getLast_singleton,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  rw [hpath, pathEdges_pair]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl | hz) | rfl)
    · left; exact Sym2.eq_swap
    · right; left; rfl
    · rcases mem_pathEdges_zigBT _ hz with ⟨i, h1, h2, _, _, rfl⟩ | ⟨i, h1, h2, hi1, hi2, rfl⟩
      · right; right; left; exact ⟨i, h1, h2, rfl⟩
      · right; right; right; exact ⟨i, h1, h2, hi1, by omega, rfl⟩
    · right; right; left; exact ⟨0, by omega, by omega, Sym2.eq_swap⟩
  · rintro (rfl | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, hi1, hi2, rfl⟩)
    · left; left; exact Sym2.eq_swap
    · left; right; left; rfl
    · by_cases hi0 : i = 0
      · subst hi0; right; exact Sym2.eq_swap
      · left; right; right
        have hmem : ∀ a n (ha : a + n < k - 1), a ≤ i → i ≤ a + n →
            s(topV i h1, botV i h2) ∈ pathEdges (zigBT k a n ha) := by
          intro a n
          induction n generalizing a with
          | zero =>
            intro ha hia1 hia2
            have : i = a := by omega
            subst this; simp [zigBT, Sym2.eq_swap]
          | succ n ih =>
            intro ha hia1 hia2
            rw [zigBT, pathEdges, pathEdges_cons_ne_nil _ _ (zigBT_ne_nil _), zigBT_head,
              Finset.mem_insert, Finset.mem_insert]
            by_cases hia : i = a
            · subst hia; left; exact Sym2.eq_swap
            · right; right; exact ih (a + 1) (by omega) (by omega) (by omega)
        exact hmem 1 (k - 3) (by omega) (by omega) (by omega)
    · left; right; right
      have hmem : ∀ a n (ha : a + n < k - 1), a ≤ i → i < a + n →
          s(topV i h1, botV (i + 1) h2) ∈ pathEdges (zigBT k a n ha) := by
        intro a n
        induction n generalizing a with
        | zero => intro _ _ _; omega
        | succ n ih =>
          intro ha hia1 hia2
          rw [zigBT, pathEdges, pathEdges_cons_ne_nil _ _ (zigBT_ne_nil _), zigBT_head,
            Finset.mem_insert, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia; right; left; rfl
          · right; right; exact ih (a + 1) (by omega) (by omega) (by omega)
      exact hmem 1 (k - 3) (by omega) hi1 (by omega)

/-- **Sharper `J` Theorem (ALL `k ≥ 3`):** State `J` is realized by 4 explicit valid open tours of
`antiprismStrip k` (weight `1/4` each) such that **every** internal edge has load **identically `= 1/2`**. -/
theorem antiprism_J_exact_half (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 4 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .J t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e = 1 / 2) := by
  -- Prove J1 valid
  have hJ1 : IsValidOpenTour k hk .J (tourJ1 k hk) := by
    let A := botV 0 (by omega) :: topV 0 (by omega) :: botSeg k 1 (k - 2) (by omega)
    let B := topSeg k 0 (k - 2) (by omega)
    have hdisj : Disjoint (pathEdges A) (pathEdges B) := by
      rw [Finset.disjoint_left]
      intro e hA hB
      rcases mem_pathEdges_topSeg _ hB with ⟨_, _, _, _, _, rfl⟩
      have hsplit : A = [botV 0 (by omega), topV 0 (by omega)] ++ botSeg k 1 (k - 2) (by omega) := rfl
      rw [hsplit, pathEdges_append _ _ (by simp) (botSeg_ne_nil _), botSeg_head] at hA
      simp only [pathEdges, List.getLast_cons_cons, List.getLast_singleton,
        Finset.mem_insert, Finset.mem_union] at hA
      rcases hA with h | h | h
      · simp [topV, botV] at h
      · simp [topV, botV] at h
      · rcases mem_pathEdges_botSeg _ h with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
    have hAnd : A.Nodup := by
      simp only [A, List.nodup_cons, List.mem_cons, mem_botSeg_iff]
      refine ⟨?_, ?_, botSeg_nodup _⟩
      · rintro (h | ⟨j, heq, hj, _⟩)
        · simp [topV, botV] at h
        · simp [botV, Fin.ext_iff] at heq; omega
      · rintro ⟨_, heq, _, _⟩; simp [topV] at heq
    have hAch : A.IsChain (antiprismStrip k hk).Adj := by
      have hsplit : A = [botV 0 (by omega), topV 0 (by omega)] ++ botSeg k 1 (k - 2) (by omega) := rfl
      rw [hsplit]
      refine isChain_append (by simp) (botSeg_ne_nil _)
        (by simp [antiprismStrip, antiprismAdj]) (botSeg_chain hk _) ?_
      rw [botSeg_head]; simp [antiprismStrip, antiprismAdj]
    have hAlen : 2 ≤ A.length := by simp [A]
    have hBlen : 2 ≤ B.length := by rw [topSeg_length]; omega
    have hAhead : A.head (by intro h; simp [h] at hAlen) = botV 0 (by omega) := rfl
    have hAlast : A.getLast (by intro h; simp [h] at hAlen) = botV (k - 1) (by omega) := by
      simp only [A, List.getLast_cons_cons, List.getLast_cons (botSeg_ne_nil _), botSeg_getLast]
      simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact pathEdges_subset_of_chain hAch e h1
      · exact pathEdges_subset_of_chain (topSeg_chain hk _) e h2
    · intro v
      rw [tourJ1, edgeDeg_union_disjoint hdisj v,
        edgeDeg_pathEdges A hAnd hAlen v,
        edgeDeg_pathEdges B (topSeg_nodup _) hBlen v,
        stripPortDeg_allFour hk (Or.inl rfl) v,
        hAhead, hAlast, topSeg_head, topSeg_getLast]
      cases v with
      | inl i =>
        have hBin : Sum.inl i ∈ B := (mem_topSeg_iff _ _).mpr ⟨i, rfl, Nat.zero_le _, by omega⟩
        by_cases hi0 : i.val = 0
        · have hi_eq : (Sum.inl i : StripVertex k) = topV 0 (by omega) := by
            simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact hi0
          have hAin : topV 0 (by omega) ∈ A := by simp [A]
          have hBin' : topV 0 (by omega) ∈ B := by rw [← hi_eq]; exact hBin
          right
          rw [hi_eq]
          simp only [hAin, hBin', ↓reduceIte, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV, zero_add, reduceCtorEq,
            or_false, true_or]
        · have hAout : Sum.inl i ∉ A := by
            simp only [A, List.mem_cons, mem_botSeg_iff, not_or]
            refine ⟨by simp [botV], by simp [topV, Fin.ext_iff]; omega, ?_⟩
            rintro ⟨_, h, _, _⟩; cases h
          left
          simp only [hAout, hBin, ↓reduceIte, zero_add, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq, or_false,
            Sum.inl.injEq, Fin.ext_iff, hi0, false_or]
          split_ifs <;> omega
      | inr j =>
        have hBout : Sum.inr j ∉ B := by rw [mem_topSeg_iff]; rintro ⟨_, h, _, _⟩; cases h
        have hAin : Sum.inr j ∈ A := by
          simp only [A, List.mem_cons, mem_botSeg_iff]
          by_cases hj0 : j.val = 0
          · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj0
          · right; right; exact ⟨j, rfl, by omega, by omega⟩
        left
        simp only [hAin, hBout, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1,
          stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq, false_or,
          Sum.inr.injEq, Fin.ext_iff]
        split_ifs <;> omega
    · -- Connected: every vertex reaches topV 0
      have hall : ∀ v : StripVertex k, EdgeReach (tourJ1 k hk) v (topV 0 (by omega)) := by
        intro v
        cases v with
        | inl i =>
          exact edgeReach_mono Finset.subset_union_right
            (edgeReach_pathEdges ((mem_topSeg_iff _ _).mpr ⟨i, rfl, by omega, by omega⟩)
              ((mem_topSeg_iff _ _).mpr ⟨⟨0, by omega⟩, rfl, by omega, by omega⟩))
        | inr j =>
          have hjA : Sum.inr j ∈ A := by
            simp only [A, List.mem_cons, mem_botSeg_iff]
            by_cases hj0 : j.val = 0
            · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj0
            · right; right; exact ⟨j, rfl, by omega, by omega⟩
          exact edgeReach_mono Finset.subset_union_left
            (edgeReach_pathEdges hjA (by simp))
      intro u v
      exact (hall u).trans (edgeReach_symm (hall v))
  -- Prove J3 valid
  have hJ3 : IsValidOpenTour k hk .J (tourJ3 k hk) := by
    let A := botV (k - 1) (by omega) :: botV 0 (by omega) :: zigBT k 1 (k - 3) (by omega)
    let B : List (StripVertex k) := [botV 0 (by omega), topV 0 (by omega)]
    have hdisj : Disjoint (pathEdges A) (pathEdges B) := by
      rw [Finset.disjoint_left]
      intro e hA hB
      simp only [B, pathEdges_pair, Finset.mem_singleton] at hB
      subst hB
      have hsplit : A = [botV (k - 1) (by omega), botV 0 (by omega)] ++ zigBT k 1 (k - 3) (by omega) := rfl
      rw [hsplit, pathEdges_append _ _ (by simp) (zigBT_ne_nil _), zigBT_head] at hA
      simp only [pathEdges_pair, List.getLast_cons_cons, List.getLast_singleton,
        Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hA
      rcases hA with h | h | h
      · simp [topV, botV] at h
      · simp [topV, botV] at h
      · rcases mem_pathEdges_zigBT _ h with ⟨i, _, _, hi, _, heq⟩ | ⟨i, _, _, hi, _, heq⟩ <;>
          simp [topV, botV, Fin.ext_iff] at heq
        omega
    have hAnd : A.Nodup := by
      simp only [A, List.nodup_cons, List.mem_cons, mem_zigBT_iff]
      refine ⟨?_, ?_, zigBT_nodup _⟩
      · rintro (h | ⟨_, heq, _, _⟩ | ⟨j, heq, _, hj⟩)
        · simp [botV, Fin.ext_iff] at h; omega
        · simp [botV] at heq
        · simp [botV, Fin.ext_iff] at heq; omega
      · rintro (⟨_, heq, _, _⟩ | ⟨j, heq, hj, _⟩)
        · simp [botV] at heq
        · simp [botV, Fin.ext_iff] at heq; omega
    have hAch : A.IsChain (antiprismStrip k hk).Adj := by
      have hsplit : A = [botV (k - 1) (by omega), botV 0 (by omega)] ++ zigBT k 1 (k - 3) (by omega) := rfl
      rw [hsplit]
      refine isChain_append (by simp) (zigBT_ne_nil _)
        (by simp [antiprismStrip, antiprismAdj]) (zigBT_chain hk _) ?_
      rw [zigBT_head]; simp [antiprismStrip, antiprismAdj]
    have hBnd : B.Nodup := by simp [B, topV, botV]
    have hBch : B.IsChain (antiprismStrip k hk).Adj := by simp [B, antiprismStrip, antiprismAdj]
    have hAlen : 2 ≤ A.length := by simp [A]
    have hAhead : A.head (by intro h; simp [h] at hAlen) = botV (k - 1) (by omega) := rfl
    have hAlast : A.getLast (by intro h; simp [h] at hAlen) = topV (k - 2) (by omega) := by
      simp only [A, List.getLast_cons_cons, List.getLast_cons (zigBT_ne_nil _), zigBT_getLast]
      simp only [topV, Sum.inl.injEq, Fin.ext_iff]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact pathEdges_subset_of_chain hAch e h1
      · exact pathEdges_subset_of_chain hBch e h2
    · intro v
      rw [tourJ3, edgeDeg_union_disjoint hdisj v,
        edgeDeg_pathEdges A hAnd hAlen v,
        edgeDeg_pathEdges B hBnd (by simp [B]) v,
        stripPortDeg_allFour hk (Or.inl rfl) v,
        hAhead, hAlast]
      cases v with
      | inl i =>
        by_cases hi0 : i.val = 0
        · have hi_eq : (Sum.inl i : StripVertex k) = topV 0 (by omega) := by
            simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact hi0
          have hAout : topV 0 (by omega) ∉ A := by
            simp only [A, List.mem_cons, mem_zigBT_iff, not_or]
            refine ⟨by simp [topV, botV], by simp [topV, botV], ?_, ?_⟩
            · rintro ⟨i', heq, hi', _⟩; simp [topV, Fin.ext_iff] at heq; omega
            · rintro ⟨_, heq, _, _⟩; simp [topV] at heq
          have hBin : topV 0 (by omega) ∈ B := by simp [B]
          left
          rw [hi_eq]
          simp only [hAout, hBin, ↓reduceIte, zero_add, B, List.head_cons, List.getLast_cons_cons,
            List.getLast_singleton, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV, or_true, true_or]
        · have hAin : Sum.inl i ∈ A := by
            simp only [A, List.mem_cons, mem_zigBT_iff]
            right; right; left; exact ⟨i, rfl, by omega, by omega⟩
          have hBout : Sum.inl i ∉ B := by
            simp [B, topV, botV, Fin.ext_iff, hi0]
          left
          simp only [hAin, hBout, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV,
            reduceCtorEq, false_or, or_false, Sum.inl.injEq, Fin.ext_iff, hi0]
          split_ifs <;> omega
      | inr j =>
        have hAin : Sum.inr j ∈ A := by
          simp only [A, List.mem_cons, mem_zigBT_iff]
          by_cases hj0 : j.val = 0
          · right; left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj0
          · by_cases hjk : j.val = k - 1
            · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hjk
            · right; right; right; exact ⟨j, rfl, by omega, by omega⟩
        by_cases hj0 : j.val = 0
        · have hj_eq : (Sum.inr j : StripVertex k) = botV 0 (by omega) := by
            simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj0
          have hAin' : botV 0 (by omega) ∈ A := by simp [A]
          have hBin : botV 0 (by omega) ∈ B := by simp [B]
          right
          rw [hj_eq]
          simp only [hAin', hBin, ↓reduceIte, B, List.head_cons, List.getLast_cons_cons,
            List.getLast_singleton, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq,
            or_false, or_true, Sum.inr.injEq, Fin.ext_iff]
          have hne : (0 : ℕ) ≠ k - 1 := by omega
          simp [hne]
        · have hBout : Sum.inr j ∉ B := by
            simp [B, topV, botV, Fin.ext_iff, hj0]
          left
          simp only [hAin, hBout, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1,
            stripPortVertex_2, stripPortVertex_3, topV, botV,
            reduceCtorEq, false_or, or_false, Sum.inr.injEq, Fin.ext_iff, hj0]
          split_ifs <;> omega
    · have hall : ∀ v : StripVertex k, EdgeReach (tourJ3 k hk) v (botV 0 (by omega)) := by
        intro v
        cases v with
        | inl i =>
          by_cases hi0 : i.val = 0
          · have hi_eq : (Sum.inl i : StripVertex k) = topV 0 (by omega) := by
              simp only [topV, Sum.inl.injEq, Fin.ext_iff]; exact hi0
            rw [hi_eq]
            exact edgeReach_mono Finset.subset_union_right
              (edgeReach_pathEdges (by simp) (by simp))
          · have hiA : Sum.inl i ∈ A := by
              simp only [A, List.mem_cons, mem_zigBT_iff]
              right; right; left; exact ⟨i, rfl, by omega, by omega⟩
            exact edgeReach_mono Finset.subset_union_left
              (edgeReach_pathEdges hiA (by simp))
        | inr j =>
          have hjA : Sum.inr j ∈ A := by
            simp only [A, List.mem_cons, mem_zigBT_iff]
            by_cases hj0 : j.val = 0
            · right; left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hj0
            · by_cases hjk : j.val = k - 1
              · left; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hjk
              · right; right; right; exact ⟨j, rfl, by omega, by omega⟩
          exact edgeReach_mono Finset.subset_union_left
            (edgeReach_pathEdges hjA (by simp))
      intro u v
      exact (hall u).trans (edgeReach_symm (hall v))
  have hJ2 : IsValidOpenTour k hk .J (tourJ2 k hk) := isValidOpenTour_reflect hk hJ1
  have hJ4 : IsValidOpenTour k hk .J (tourJ4 k hk) := isValidOpenTour_reflect hk hJ3
  refine ⟨[(tourJ1 k hk, 1 / 4), (tourJ2 k hk, 1 / 4),
           (tourJ3 k hk, 1 / 4), (tourJ4 k hk, 1 / 4)], rfl, ?_, by norm_num, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, hJ1⟩
    · exact ⟨by norm_num, hJ2⟩
    · exact ⟨by norm_num, hJ3⟩
    · exact ⟨by norm_num, hJ4⟩
  · intro e he
    have h2of4 : ∀ (b1 b2 b3 b4 : Prop) [Decidable b1] [Decidable b2] [Decidable b3] [Decidable b4],
        (b1 ↔ e ∈ tourJ1 k hk) → (b2 ↔ e ∈ tourJ2 k hk) →
        (b3 ↔ e ∈ tourJ3 k hk) → (b4 ↔ e ∈ tourJ4 k hk) →
        ((if b1 then (1 : ℕ) else 0) + (if b2 then 1 else 0) +
         (if b3 then 1 else 0) + (if b4 then 1 else 0) = 2) →
        edgeLoad [(tourJ1 k hk, (1 : ℚ) / 4), (tourJ2 k hk, 1 / 4),
                  (tourJ3 k hk, 1 / 4), (tourJ4 k hk, 1 / 4)] e = 1 / 2 := by
      intro b1 b2 b3 b4 _ _ _ _ h1 h2 h3 h4 hcnt
      unfold edgeLoad
      by_cases c1 : b1 <;> by_cases c2 : b2 <;> by_cases c3 : b3 <;> by_cases c4 : b4 <;>
        (simp only [c1, c2, c3, c4, ↓reduceIte] at hcnt;
         first
         | omega
         | (have m1 : (e ∈ tourJ1 k hk) ↔ b1 := h1.symm
            have m2 : (e ∈ tourJ2 k hk) ↔ b2 := h2.symm
            have m3 : (e ∈ tourJ3 k hk) ↔ b3 := h3.symm
            have m4 : (e ∈ tourJ4 k hk) ↔ b4 := h4.symm
            simp [m1, m2, m3, m4, c1, c2, c3, c4]; norm_num))
    rcases antiprism_edge_cases hk he with
      ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩ | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
    · -- Top rail i: in J1 and J2, not in J3 or J4
      have m1 : s(topV i h1, topV (i + 1) h2) ∈ tourJ1 k hk :=
        (mem_tourJ1_cases hk).mpr (Or.inl ⟨i, h1, h2, rfl⟩)
      have m2 : s(topV i h1, topV (i + 1) h2) ∈ tourJ2 k hk := by
        rw [tourJ2, mem_reflectTour_iff, mem_tourJ1_cases hk]
        left
        refine ⟨k - 3 - i, by omega, by omega, ?_⟩
        simp only [reflectEdge_mk, reflectV, topV, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff]
        right; exact ⟨by omega, by omega⟩
      have m3 : s(topV i h1, topV (i + 1) h2) ∉ tourJ3 k hk := by
        rw [mem_tourJ3_cases hk]
        rintro (h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩) <;> simp [topV, botV] at h
      have m4 : s(topV i h1, topV (i + 1) h2) ∉ tourJ4 k hk := by
        rw [tourJ4, mem_reflectTour_iff, mem_tourJ3_cases hk]
        rintro (h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩) <;>
          simp [reflectV, topV, botV] at h
      exact h2of4 True True False False (by simp [m1]) (by simp [m2]) (by simp [m3]) (by simp [m4]) rfl
    · -- Bottom rail j: split j = 0, j = k - 2, or middle
      have hJ1_iff : s(botV j h1, botV (j + 1) h2) ∈ tourJ1 k hk ↔ 1 ≤ j := by
        rw [mem_tourJ1_cases hk]
        constructor
        · rintro (⟨_, _, _, h⟩ | ⟨j', _, _, hj', h⟩ | h | h)
          · simp [topV, botV] at h
          · simp [botV, Fin.ext_iff] at h; omega
          · simp [topV, botV] at h
          · simp [topV, botV] at h
        · intro hj; right; left; exact ⟨j, h1, h2, hj, rfl⟩
      have hJ2_iff : s(botV j h1, botV (j + 1) h2) ∈ tourJ2 k hk ↔ j < k - 2 := by
        rw [tourJ2, mem_reflectTour_iff, mem_tourJ1_cases hk]
        constructor
        · rintro (⟨_, _, _, h⟩ | ⟨j', _, _, hj', h⟩ | h | h)
          · simp [reflectV, topV, botV] at h
          · simp [reflectV, botV, Fin.ext_iff] at h; omega
          · simp [reflectV, topV, botV] at h
          · simp [reflectV, topV, botV] at h
        · intro hj; right; left
          refine ⟨k - 2 - j, by omega, by omega, by omega, ?_⟩
          simp only [reflectEdge_mk, reflectV, botV, Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff]
          right; exact ⟨by omega, by omega⟩
      have hJ3_iff : s(botV j h1, botV (j + 1) h2) ∈ tourJ3 k hk ↔ j = 0 := by
        rw [mem_tourJ3_cases hk]
        constructor
        · rintro (h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩)
          · simp [botV, Fin.ext_iff] at h; omega
          · simp [botV, Fin.ext_iff] at h; omega
          · simp [topV, botV] at h
          · simp [topV, botV] at h
        · rintro rfl; right; left; rfl
      have hJ4_iff : s(botV j h1, botV (j + 1) h2) ∈ tourJ4 k hk ↔ j = k - 2 := by
        rw [tourJ4, mem_reflectTour_iff, mem_tourJ3_cases hk]
        constructor
        · rintro (h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩)
          · simp [reflectV, botV, Fin.ext_iff] at h; omega
          · simp [reflectV, botV, Fin.ext_iff] at h; omega
          · simp [reflectV, topV, botV] at h
          · simp [reflectV, topV, botV] at h
        · rintro rfl; right; left
          simp only [reflectEdge_mk, reflectV, botV, Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff]
          right; exact ⟨by omega, by omega⟩
      exact h2of4 (1 ≤ j) (j < k - 2) (j = 0) (j = k - 2)
        hJ1_iff.symm hJ2_iff.symm hJ3_iff.symm hJ4_iff.symm (by split_ifs <;> omega)
    · -- Bottom wrap: not in J1, J2; in J3, J4
      have m1 : s(botV 0 (by omega), botV (k - 1) (by omega)) ∉ tourJ1 k hk := by
        rw [mem_tourJ1_cases hk]
        rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | h | h)
        · simp [topV, botV] at h
        · simp [botV, Fin.ext_iff] at h; omega
        · simp [topV, botV] at h
        · simp [topV, botV] at h
      have m2 : s(botV 0 (by omega), botV (k - 1) (by omega)) ∉ tourJ2 k hk := by
        rw [tourJ2, mem_reflectTour_iff, mem_tourJ1_cases hk]
        rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | h | h)
        · simp [reflectV, topV, botV] at h
        · simp [reflectV, botV, Fin.ext_iff] at h; omega
        · simp [reflectV, topV, botV] at h
        · simp [reflectV, topV, botV] at h
      have m3 : s(botV 0 (by omega), botV (k - 1) (by omega)) ∈ tourJ3 k hk :=
        (mem_tourJ3_cases hk).mpr (Or.inl rfl)
      have m4 : s(botV 0 (by omega), botV (k - 1) (by omega)) ∈ tourJ4 k hk := by
        rw [tourJ4, mem_reflectTour_iff, mem_tourJ3_cases hk]
        left
        simp only [reflectEdge_mk, reflectV, botV, Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff]
        right; exact ⟨by omega, by omega⟩
      exact h2of4 False False True True (by simp [m1]) (by simp [m2]) (by simp [m3]) (by simp [m4]) rfl
    · -- Left diagonal i: in J1 iff i=0, in J2 iff i=k-2, in J3 always, in J4 iff 0 < i < k-2
      have hJ1_iff : s(topV i h1, botV i h2) ∈ tourJ1 k hk ↔ i = 0 := by
        rw [mem_tourJ1_cases hk]
        constructor
        · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | h | h) <;>
            simp [topV, botV, Fin.ext_iff] at h
          all_goals omega
        · rintro rfl; right; right; left; rfl
      have hJ2_iff : s(topV i h1, botV i h2) ∈ tourJ2 k hk ↔ i = k - 2 := by
        rw [tourJ2, mem_reflectTour_iff, mem_tourJ1_cases hk]
        constructor
        · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | h | h) <;>
            simp [reflectEdge_mk, reflectV, topV, botV, Fin.ext_iff] at h
          all_goals omega
        · rintro rfl; right; right; right
          simp only [reflectEdge_mk, reflectV, topV, botV, Sym2.eq_iff,
            Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff]
          left; exact ⟨by omega, by omega⟩
      have hJ3_iff : s(topV i h1, botV i h2) ∈ tourJ3 k hk ↔ True := by
        simp [(mem_tourJ3_cases hk).mpr (Or.inr (Or.inr (Or.inl ⟨i, h1, h2, rfl⟩)))]
      have hJ4_iff : s(topV i h1, botV i h2) ∈ tourJ4 k hk ↔ 1 ≤ i ∧ i < k - 2 := by
        rw [tourJ4, mem_reflectTour_iff, mem_tourJ3_cases hk]
        constructor
        · rintro (h | h | ⟨_, _, _, h⟩ | ⟨i', _, _, hi1, hi2, h⟩) <;>
            simp [reflectEdge_mk, reflectV, topV, botV, Fin.ext_iff] at h
          all_goals omega
        · rintro ⟨hi1, hi2⟩; right; right; right
          refine ⟨k - 2 - i, by omega, by omega, by omega, by omega, ?_⟩
          simp [reflectEdge_mk, reflectV, topV, botV, Fin.ext_iff]; omega
      exact h2of4 (i = 0) (i = k - 2) True (1 ≤ i ∧ i < k - 2)
        hJ1_iff.symm hJ2_iff.symm hJ3_iff.symm hJ4_iff.symm (by split_ifs <;> omega)
    · -- Right diagonal i: in J1 iff i=0, in J2 iff i=k-2, in J3 iff 1 ≤ i < k-2, in J4 always
      have hJ1_iff : s(topV i h1, botV (i + 1) h2) ∈ tourJ1 k hk ↔ i = 0 := by
        rw [mem_tourJ1_cases hk]
        constructor
        · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | h | h) <;>
            simp [topV, botV, Fin.ext_iff] at h
          omega
        · rintro rfl; right; right; right; rfl
      have hJ2_iff : s(topV i h1, botV (i + 1) h2) ∈ tourJ2 k hk ↔ i = k - 2 := by
        rw [tourJ2, mem_reflectTour_iff, mem_tourJ1_cases hk]
        constructor
        · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | h | h) <;>
            simp [reflectEdge_mk, reflectV, topV, botV, Fin.ext_iff] at h
          all_goals omega
        · rintro rfl; right; right; left
          simp only [reflectEdge_mk, reflectV, topV, botV, Sym2.eq_iff,
            Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff]
          left; exact ⟨by omega, by omega⟩
      have hJ3_iff : s(topV i h1, botV (i + 1) h2) ∈ tourJ3 k hk ↔ 1 ≤ i ∧ i < k - 2 := by
        rw [mem_tourJ3_cases hk]
        constructor
        · rintro (h | h | ⟨_, _, _, h⟩ | ⟨i', _, _, hi1, hi2, h⟩) <;>
            simp [topV, botV, Fin.ext_iff] at h
          all_goals omega
        · rintro ⟨hi1, hi2⟩; right; right; right; exact ⟨i, h1, h2, hi1, hi2, rfl⟩
      have hJ4_iff : s(topV i h1, botV (i + 1) h2) ∈ tourJ4 k hk ↔ True := by
        simp only [tourJ4, mem_reflectTour_iff, mem_tourJ3_cases hk, iff_true]
        right; right; left
        refine ⟨k - 2 - i, by omega, by omega, ?_⟩
        simp [reflectEdge_mk, reflectV, topV, botV, Fin.ext_iff]; omega
      exact h2of4 (i = 0) (i = k - 2) (1 ≤ i ∧ i < k - 2) True
        hJ1_iff.symm hJ2_iff.symm hJ3_iff.symm hJ4_iff.symm (by split_ifs <;> omega)

/-! ## 6. State `s14` (and `s23 = σ(s14)`) for ALL `k ≥ 3` (3 Hamiltonian Paths, Load `≤ 2/3`) -/

theorem antiprism_s14 (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 3 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .s14 t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 2 / 3) := by
  have hact : ∀ p : Fin 4, portActive .s14 p = true ↔ p = 0 ∨ p = 3 := fun p => by
    fin_cases p <;> decide
  let L1 := topSeg k 0 (k - 2) (by omega) ++ (botSeg k 0 (k - 1) (by omega)).reverse
  let L2 := zigTT k 0 (k - 3) (by omega) ++
    [topV (k - 2) (by omega), botV (k - 2) (by omega), botV (k - 1) (by omega), botV 0 (by omega)]
  let L3 := zigTT k 0 (k - 2) (by omega) ++ [botV (k - 1) (by omega), botV 0 (by omega)]
  have hT1 : IsValidOpenTour k hk .s14 (pathEdges L1) := by
    refine valid_hamPath_twoPort hk (by decide) (by decide) hact L1 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [List.nodup_append]
      refine ⟨topSeg_nodup _, List.nodup_reverse.mpr (botSeg_nodup _), ?_⟩
      intro u hu v hv heq; subst heq
      rw [mem_topSeg_iff] at hu; rw [List.mem_reverse, mem_botSeg_iff] at hv
      rcases hu with ⟨_, rfl, _, _⟩; rcases hv with ⟨_, h, _, _⟩; cases h
    · refine isChain_append (topSeg_ne_nil _) (by simp [botSeg_ne_nil])
        (topSeg_chain hk _) (isChain_reverse_symm (fun h => (antiprismStrip k hk).symm.symm _ _ h) (botSeg_chain hk _)) ?_
      rw [topSeg_getLast, List.head_reverse, botSeg_getLast]
      simp [antiprismStrip, antiprismAdj]; omega
    · intro v
      rw [List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff]
      cases v with
      | inl i => left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
      | inr j => right; exact ⟨j, rfl, Nat.zero_le _, by omega⟩
    · simp only [L1, List.length_append, List.length_reverse]
      have h1 : 1 ≤ (topSeg k 0 (k - 2) (by omega)).length :=
        List.length_pos_of_ne_nil (topSeg_ne_nil _)
      have h2 : 1 ≤ (botSeg k 0 (k - 1) (by omega)).length :=
        List.length_pos_of_ne_nil (botSeg_ne_nil _)
      omega
    · rw [List.head_append_of_ne_nil (topSeg_ne_nil _), topSeg_head]; rfl
    · rw [List.getLast_append_of_ne_nil _ (by simp [botSeg_ne_nil]), List.getLast_reverse, botSeg_head]
      rfl
  have hT2 : IsValidOpenTour k hk .s14 (pathEdges L2) := by
    refine valid_hamPath_twoPort hk (by decide) (by decide) hact L2 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [List.nodup_append]
      refine ⟨zigTT_nodup _, ?_, ?_⟩
      · simp [topV, botV, Fin.ext_iff]; omega
      · intro u hu v hv heq; subst heq
        rw [mem_zigTT_iff] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hu with ⟨i, rfl, _, hi⟩ | ⟨j, rfl, hj1, hj2⟩
        · rcases hv with h | h | h | h
          · simp [topV, Fin.ext_iff] at h; omega
          · simp [botV] at h
          · simp [botV] at h
          · simp [botV] at h
        · rcases hv with h | h | h | h
          · simp [topV] at h
          · simp [botV, Fin.ext_iff] at h; omega
          · simp [botV, Fin.ext_iff] at h; omega
          · simp [botV, Fin.ext_iff] at h; omega
    · refine isChain_append (zigTT_ne_nil _) (by simp) (zigTT_chain hk _) ?_ ?_
      · simp [antiprismStrip, antiprismAdj]; omega
      · rw [zigTT_getLast]; simp [antiprismStrip, antiprismAdj]; omega
    · intro v
      rw [List.mem_append, mem_zigTT_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      cases v with
      | inl i =>
        by_cases hi : i.val = k - 2
        · right; left; congr 1; ext; exact hi
        · left; left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
      | inr j =>
        by_cases h0 : j.val = 0
        · right; right; right; right; congr 1; ext; exact h0
        · by_cases hk1 : j.val = k - 1
          · right; right; right; left; congr 1; ext; exact hk1
          · by_cases hk2 : j.val = k - 2
            · right; right; left; congr 1; ext; exact hk2
            · left; right; exact ⟨j, rfl, by omega, by omega⟩
    · simp [L2]
    · rw [List.head_append_of_ne_nil (zigTT_ne_nil _), zigTT_head]; rfl
    · simp [L2, stripPortVertex]
  have hT3 : IsValidOpenTour k hk .s14 (pathEdges L3) := by
    refine valid_hamPath_twoPort hk (by decide) (by decide) hact L3 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [List.nodup_append]
      refine ⟨zigTT_nodup _, by simp [botV, Fin.ext_iff]; omega, ?_⟩
      intro u hu v hv heq; subst heq
      rw [mem_zigTT_iff] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hu with ⟨i, rfl, _, _⟩ | ⟨j, rfl, hj1, hj2⟩
      · rcases hv with h | h <;> simp [botV] at h
      · rcases hv with h | h <;> (simp [botV, Fin.ext_iff] at h; omega)
    · refine isChain_append (zigTT_ne_nil _) (by simp) (zigTT_chain hk _)
        (by simp [antiprismStrip, antiprismAdj]) ?_
      rw [zigTT_getLast]; simp [antiprismStrip, antiprismAdj]; omega
    · intro v
      rw [List.mem_append, mem_zigTT_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      cases v with
      | inl i => left; left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
      | inr j =>
        by_cases h0 : j.val = 0
        · right; right; congr 1; ext; exact h0
        · by_cases hk1 : j.val = k - 1
          · right; left; congr 1; ext; exact hk1
          · left; right; exact ⟨j, rfl, by omega, by omega⟩
    · simp [L3]
    · rw [List.head_append_of_ne_nil (zigTT_ne_nil _), zigTT_head]; rfl
    · simp [L3, stripPortVertex]
  refine ⟨[(pathEdges L1, 1 / 3), (pathEdges L2, 1 / 3), (pathEdges L3, 1 / 3)],
    rfl, ?_, by norm_num, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
  · intro e he
    apply edgeLoad_three_le_two_thirds
    have hE1 : pathEdges L1 = insert s(topV (k - 2) (by omega), botV (k - 1) (by omega))
        (pathEdges (topSeg k 0 (k - 2) (by omega)) ∪ pathEdges (botSeg k 0 (k - 1) (by omega))) := by
      dsimp [L1]
      rw [pathEdges_append _ _ (topSeg_ne_nil _) (by simp [botSeg_ne_nil]),
        topSeg_getLast, List.head_reverse, botSeg_getLast, pathEdges_reverse]
      congr 1; simp [topV, botV]
    have hE3 : pathEdges L3 = insert s(topV (k - 2) (by omega), botV (k - 1) (by omega))
        (pathEdges (zigTT k 0 (k - 2) (by omega)) ∪
          {s(botV (k - 1) (by omega), botV 0 (by omega))}) := by
      dsimp [L3]
      rw [pathEdges_append _ _ (zigTT_ne_nil _) (by simp), zigTT_getLast]
      simp [pathEdges, topV, botV]
    rcases antiprism_edge_cases hk he with
      ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩ | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
    · -- top rail not in L3
      right; right; rw [hE3]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨by simp [topV, botV], ?_, by simp [topV, botV]⟩
      intro hm; rcases mem_pathEdges_zigTT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
        simp [topV, botV] at heq
    · -- bottom rail not in L3
      right; right; rw [hE3]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨by simp [topV, botV], ?_, by simp [botV, Fin.ext_iff]; omega⟩
      intro hm; rcases mem_pathEdges_zigTT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
        simp [topV, botV] at heq
    · -- bottom wrap not in L1
      left; rw [hE1]
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨by simp [topV, botV], ?_, ?_⟩
      · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
      · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [botV, Fin.ext_iff] at heq; omega
    · -- left diag not in L1
      left; rw [hE1]
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨by simp [topV, botV, Fin.ext_iff]; omega, ?_, ?_⟩
      · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
      · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
    · -- right diag: if i < k - 2 not in L1; if i = k - 2 not in L2
      by_cases hik : i = k - 2
      · right; left
        subst hik
        dsimp [L2]
        rw [pathEdges_append _ _ (zigTT_ne_nil _) (by simp), zigTT_getLast]
        simp only [pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
        refine ⟨by simp [topV, botV], ?_,
          by simp [topV, botV, Fin.ext_iff],
          by simp [topV, botV],
          by simp [topV, botV]⟩
        intro hm
        rcases mem_pathEdges_zigTT _ hm with ⟨i', _, _, _, hi2', heq⟩ | ⟨i', _, _, _, _, heq⟩ <;>
          (simp [topV, botV, Fin.ext_iff] at heq; omega)
      · left; rw [hE1]
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        refine ⟨by simp [topV, botV, Fin.ext_iff]; omega, ?_, ?_⟩
        · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
        · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq

/-! ## 7. State `s34` for ALL `k ≥ 3` (Odd and Even `k`, 3 Hamiltonian Paths, Load `≤ 2/3`) -/

theorem antiprism_s34 (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 3 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .s34 t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 2 / 3) := by
  have hact : ∀ p : Fin 4, portActive .s34 p = true ↔ p = 3 ∨ p = 2 := fun p => by
    fin_cases p <;> decide
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even k ≥ 4: k = 2 * m = 4 + 2 * (m - 2)
    let r := m - 2
    have hkr : 3 + 2 * r = k - 1 := by omega
    have hkr_lt : 3 + 2 * r < k := by omega
    have h4 : 4 ≤ k := by omega
    let preA : List (StripVertex k) :=
      [botV 0 (by omega), botV 1 (by omega), topV 0 (by omega),
       topV 1 (by omega), topV 2 (by omega), botV 2 (by omega)]
    let preB : List (StripVertex k) :=
      [botV 0 (by omega), topV 0 (by omega), topV 1 (by omega),
       botV 1 (by omega), botV 2 (by omega), topV 2 (by omega)]
    let preC : List (StripVertex k) :=
      [botV 0 (by omega), topV 0 (by omega), botV 1 (by omega),
       botV 2 (by omega), topV 1 (by omega), topV 2 (by omega)]
    let La := preA ++ snakeA k 3 r hkr_lt
    let Lb := preB ++ snakeB k 3 r hkr_lt
    let Lc := preC ++ snakeC k 3 r hkr_lt
    have hTa : IsValidOpenTour k hk .s34 (pathEdges La) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact La ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.nodup_append]
        refine ⟨by simp [preA, topV, botV, Fin.ext_iff], snakeA_nodup _, ?_⟩
        intro u hu v hv heq; subst heq
        rw [mem_snakeA_iff] at hv
        simp only [preA, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hv with ⟨i, rfl, hi, _⟩ | ⟨j, rfl, hj, _⟩ <;>
          (rcases hu with h | h | h | h | h | h <;> simp [topV, botV, Fin.ext_iff] at h <;> omega)
      · refine isChain_append (by simp [preA]) (snakeA_ne_nil _)
          (by simp [preA, antiprismStrip, antiprismAdj]) (snakeA_chain hk _) ?_
        rw [snakeA_head]; simp [preA, antiprismStrip, antiprismAdj]
      · intro v
        rw [List.mem_append, mem_snakeA_iff]
        simp only [preA, List.mem_cons, List.not_mem_nil, or_false]
        cases v with
        | inl i =>
          by_cases h0 : i.val = 0
          · left; right; right; left; congr 1; ext; exact h0
          · by_cases h1 : i.val = 1
            · left; right; right; right; left; congr 1; ext; exact h1
            · by_cases h2 : i.val = 2
              · left; right; right; right; right; left; congr 1; ext; exact h2
              · right; left; exact ⟨i, rfl, by omega, by omega⟩
        | inr j =>
          by_cases h0 : j.val = 0
          · left; left; congr 1; ext; exact h0
          · by_cases h1 : j.val = 1
            · left; right; left; congr 1; ext; exact h1
            · by_cases h2 : j.val = 2
              · left; right; right; right; right; right; congr 1; ext; exact h2
              · right; right; exact ⟨j, rfl, by omega, by omega⟩
      · simp [La, preA]
      · simp [La, preA, stripPortVertex]
      · rw [List.getLast_append_of_ne_nil _ (snakeA_ne_nil _), snakeA_getLast]
        simp [stripPortVertex, botV, Fin.ext_iff]; omega
    have hTb : IsValidOpenTour k hk .s34 (pathEdges Lb) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact Lb ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.nodup_append]
        refine ⟨by simp [preB, topV, botV, Fin.ext_iff], snakeB_nodup _, ?_⟩
        intro u hu v hv heq; subst heq
        rw [mem_snakeB_iff] at hv
        simp only [preB, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hv with ⟨i, rfl, hi, _⟩ | ⟨j, rfl, hj, _⟩ <;>
          (rcases hu with h | h | h | h | h | h <;> simp [topV, botV, Fin.ext_iff] at h <;> omega)
      · refine isChain_append (by simp [preB]) (snakeB_ne_nil _)
          (by simp [preB, antiprismStrip, antiprismAdj]) (snakeB_chain hk _) ?_
        rw [snakeB_head]; simp [preB, antiprismStrip, antiprismAdj]
      · intro v
        rw [List.mem_append, mem_snakeB_iff]
        simp only [preB, List.mem_cons, List.not_mem_nil, or_false]
        cases v with
        | inl i =>
          by_cases h0 : i.val = 0
          · left; right; left; congr 1; ext; exact h0
          · by_cases h1 : i.val = 1
            · left; right; right; left; congr 1; ext; exact h1
            · by_cases h2 : i.val = 2
              · left; right; right; right; right; right; congr 1; ext; exact h2
              · right; left; exact ⟨i, rfl, by omega, by omega⟩
        | inr j =>
          by_cases h0 : j.val = 0
          · left; left; congr 1; ext; exact h0
          · by_cases h1 : j.val = 1
            · left; right; right; right; left; congr 1; ext; exact h1
            · by_cases h2 : j.val = 2
              · left; right; right; right; right; left; congr 1; ext; exact h2
              · right; right; exact ⟨j, rfl, by omega, by omega⟩
      · simp [Lb, preB]
      · simp [Lb, preB, stripPortVertex]
      · rw [List.getLast_append_of_ne_nil _ (snakeB_ne_nil _), snakeB_getLast]
        simp [stripPortVertex, botV, Fin.ext_iff]; omega
    have hTc : IsValidOpenTour k hk .s34 (pathEdges Lc) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact Lc ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.nodup_append]
        refine ⟨by simp [preC, topV, botV, Fin.ext_iff], snakeC_nodup _, ?_⟩
        intro u hu v hv heq; subst heq
        rw [mem_snakeC_iff] at hv
        simp only [preC, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hv with ⟨i, rfl, hi, _⟩ | ⟨j, rfl, hj, _⟩ <;>
          (rcases hu with h | h | h | h | h | h <;> simp [topV, botV, Fin.ext_iff] at h <;> omega)
      · refine isChain_append (by simp [preC]) (snakeC_ne_nil _)
          (by simp [preC, antiprismStrip, antiprismAdj]) (snakeC_chain hk _) ?_
        rw [snakeC_head]; simp [preC, antiprismStrip, antiprismAdj]
      · intro v
        rw [List.mem_append, mem_snakeC_iff]
        simp only [preC, List.mem_cons, List.not_mem_nil, or_false]
        cases v with
        | inl i =>
          by_cases h0 : i.val = 0
          · left; right; left; congr 1; ext; exact h0
          · by_cases h1 : i.val = 1
            · left; right; right; right; right; left; congr 1; ext; exact h1
            · by_cases h2 : i.val = 2
              · left; right; right; right; right; right; congr 1; ext; exact h2
              · right; left; exact ⟨i, rfl, by omega, by omega⟩
        | inr j =>
          by_cases h0 : j.val = 0
          · left; left; congr 1; ext; exact h0
          · by_cases h1 : j.val = 1
            · left; right; right; left; congr 1; ext; exact h1
            · by_cases h2 : j.val = 2
              · left; right; right; right; left; congr 1; ext; exact h2
              · right; right; exact ⟨j, rfl, by omega, by omega⟩
      · simp [Lc, preC]
      · simp [Lc, preC, stripPortVertex]
      · rw [List.getLast_append_of_ne_nil _ (snakeC_ne_nil _), snakeC_getLast]
        simp [stripPortVertex, botV, Fin.ext_iff]; omega
    refine ⟨[(pathEdges La, 1 / 3), (pathEdges Lb, 1 / 3), (pathEdges Lc, 1 / 3)],
      rfl, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e he
      apply edgeLoad_three_le_two_thirds
      have hEa : pathEdges La = insert s(botV 2 (by omega), botV 3 (by omega))
          (pathEdges preA ∪ pathEdges (snakeA k 3 r hkr_lt)) := by
        dsimp [La]; rw [pathEdges_append _ _ (by simp [preA]) (snakeA_ne_nil _), snakeA_head]; rfl
      have hEb : pathEdges Lb = insert s(topV 2 (by omega), botV 3 (by omega))
          (pathEdges preB ∪ pathEdges (snakeB k 3 r hkr_lt)) := by
        dsimp [Lb]; rw [pathEdges_append _ _ (by simp [preB]) (snakeB_ne_nil _), snakeB_head]; rfl
      have hEc : pathEdges Lc = insert s(topV 2 (by omega), botV 3 (by omega))
          (pathEdges preC ∪ pathEdges (snakeC k 3 r hkr_lt)) := by
        dsimp [Lc]; rw [pathEdges_append _ _ (by simp [preC]) (snakeC_ne_nil _), snakeC_head]; rfl
      rcases antiprism_edge_cases hk he with
        ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩ | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
      · -- top rail i: if i = 1 not in Lb; else not in Lc
        by_cases hi1 : i = 1
        · subst hi1; right; left; rw [hEb]
          simp only [preB, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [topV, botV],
            ⟨by simp [topV, botV], by simp [topV, Fin.ext_iff],
             by simp [topV, botV], by simp [topV, botV],
             by simp [topV, botV]⟩, ?_⟩
          intro hm; rcases mem_pathEdges_snakeB _ hm with
            ⟨_, _, _, _, heq⟩ | ⟨_, _, _, hi', heq⟩ | ⟨_, _, _, _, heq⟩ <;>
            simp [topV, botV, Fin.ext_iff] at heq
          omega
        · right; right; rw [hEc]
          simp only [preC, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [topV, botV],
            ⟨by simp [topV, botV], by simp [topV, botV],
             by simp [topV, botV], by simp [topV, botV],
             by simp [topV, Fin.ext_iff]; omega⟩, ?_⟩
          intro hm; rcases mem_pathEdges_snakeC _ hm with
            ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
            simp [topV, botV] at heq
      · -- bottom rail j: if j = 1 not in La; else not in Lc
        by_cases hj1 : j = 1
        · subst hj1; left; rw [hEa]
          simp only [preA, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [botV, Fin.ext_iff],
            ⟨by simp [botV, Fin.ext_iff], by simp [topV, botV],
             by simp [topV, botV], by simp [topV, botV],
             by simp [topV, botV]⟩, ?_⟩
          intro hm; rcases mem_pathEdges_snakeA _ hm with
            ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, hj', heq⟩ <;>
            simp [topV, botV, Fin.ext_iff] at heq
          omega
        · right; right; rw [hEc]
          simp only [preC, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [topV, botV],
            ⟨by simp [topV, botV], by simp [topV, botV],
             by simp [botV, Fin.ext_iff]; omega,
             by simp [topV, botV], by simp [topV, botV]⟩, ?_⟩
          intro hm; rcases mem_pathEdges_snakeC _ hm with
            ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
            simp [topV, botV] at heq
      · -- bottom wrap not in Lc
        right; right; rw [hEc]
        simp only [preC, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
        refine ⟨by simp [topV, botV],
          ⟨by simp [topV, botV], by simp [topV, botV],
           by simp [botV, Fin.ext_iff],
           by simp [topV, botV], by simp [topV, botV]⟩, ?_⟩
        intro hm; rcases mem_pathEdges_snakeC _ hm with
          ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · -- left diag i: if i = 0 not in La; if i = 2 not in Lc; else not in Lb
        by_cases hi0 : i = 0
        · subst hi0; left; rw [hEa]
          simp only [preA, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [topV, botV],
            ⟨by simp [topV, botV], by simp [topV, botV, Fin.ext_iff],
             by simp [topV, botV], by simp [topV, botV],
             by simp [topV, botV, Fin.ext_iff]⟩, ?_⟩
          intro hm; rcases mem_pathEdges_snakeA _ hm with
            ⟨_, _, _, hi', heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
            simp [topV, botV, Fin.ext_iff] at heq
          omega
        · by_cases hi2 : i = 2
          · subst hi2; right; right; rw [hEc]
            simp only [preC, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
            refine ⟨by simp [topV, botV, Fin.ext_iff],
              ⟨by simp [topV, botV, Fin.ext_iff],
               by simp [topV, botV, Fin.ext_iff],
               by simp [topV, botV],
               by simp [topV, botV, Fin.ext_iff],
               by simp [topV, botV]⟩, ?_⟩
            intro hm; rcases mem_pathEdges_snakeC _ hm with
              ⟨_, _, _, hi', heq⟩ | ⟨_, _, _, _, heq⟩ <;>
              (simp [topV, botV, Fin.ext_iff] at heq; omega)
          · by_cases hi1 : i = 1
            · subst hi1; left; rw [hEa]
              simp only [preA, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
              refine ⟨by simp [topV, botV],
                ⟨by simp [topV, botV], by simp [topV, botV, Fin.ext_iff],
                 by simp [topV, botV], by simp [topV, botV],
                 by simp [topV, botV, Fin.ext_iff]⟩, ?_⟩
              intro hm; rcases mem_pathEdges_snakeA _ hm with
                ⟨_, _, _, hi', heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
                simp [topV, botV, Fin.ext_iff] at heq
              omega
            · right; left; rw [hEb]
              simp only [preB, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
              refine ⟨by simp [topV, botV, Fin.ext_iff]; omega,
                ⟨by simp [topV, botV, Fin.ext_iff]; omega,
                 by simp [topV, botV],
                 by simp [topV, botV, Fin.ext_iff]; omega,
                 by simp [topV, botV],
                 by simp [topV, botV, Fin.ext_iff]; omega⟩, ?_⟩
              intro hm; rcases mem_pathEdges_snakeB _ hm with
                ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
                simp [topV, botV, Fin.ext_iff] at heq
              omega
      · -- right diag i: if i = 0 not in Lb; else not in La
        by_cases hi0 : i = 0
        · subst hi0; right; left; rw [hEb]
          simp only [preB, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [topV, botV, Fin.ext_iff],
            ⟨by simp [topV, botV, Fin.ext_iff],
             by simp [topV, botV],
             by simp [topV, botV, Fin.ext_iff],
             by simp [topV, botV],
             by simp [topV, botV, Fin.ext_iff]⟩, ?_⟩
          intro hm; rcases mem_pathEdges_snakeB _ hm with
            ⟨_, _, _, hi', heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
            simp [topV, botV, Fin.ext_iff] at heq
          omega
        · left; rw [hEa]
          simp only [preA, pathEdges, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [topV, botV],
            ⟨by simp [topV, botV],
             by simp [topV, botV, Fin.ext_iff]; omega,
             by simp [topV, botV],
             by simp [topV, botV],
             by simp [topV, botV, Fin.ext_iff]; omega⟩, ?_⟩
          intro hm; rcases mem_pathEdges_snakeA _ hm with
            ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
            simp [topV, botV, Fin.ext_iff] at heq
          omega
  · -- Odd k ≥ 3: k = 2 * m + 1, m ≥ 1
    have h2m : 0 + 2 * m < k := by omega
    let La := snakeA k 0 m h2m
    let Lb := snakeB k 0 m h2m
    let Lc := snakeC k 0 m h2m
    have hm1 : 1 ≤ m := by omega
    have hlenA : 2 ≤ La.length := by rw [snakeA_length]; omega
    have hlenB : 2 ≤ Lb.length := by rw [snakeB_length]; omega
    have hlenC : 2 ≤ Lc.length := by rw [snakeC_length]; omega
    have hTa : IsValidOpenTour k hk .s34 (pathEdges La) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact La
        (snakeA_nodup _) (snakeA_chain hk _) ?_ hlenA ?_ ?_
      · intro v; rw [mem_snakeA_iff]
        cases v with
        | inl i => left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
        | inr j => right; exact ⟨j, rfl, Nat.zero_le _, by omega⟩
      · rw [snakeA_head]; rfl
      · rw [snakeA_getLast]; simp [stripPortVertex, botV, Fin.ext_iff]; omega
    have hTb : IsValidOpenTour k hk .s34 (pathEdges Lb) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact Lb
        (snakeB_nodup _) (snakeB_chain hk _) ?_ hlenB ?_ ?_
      · intro v; rw [mem_snakeB_iff]
        cases v with
        | inl i => left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
        | inr j => right; exact ⟨j, rfl, Nat.zero_le _, by omega⟩
      · rw [snakeB_head]; rfl
      · rw [snakeB_getLast]; simp [stripPortVertex, botV, Fin.ext_iff]; omega
    have hTc : IsValidOpenTour k hk .s34 (pathEdges Lc) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact Lc
        (snakeC_nodup _) (snakeC_chain hk _) ?_ hlenC ?_ ?_
      · intro v; rw [mem_snakeC_iff]
        cases v with
        | inl i => left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
        | inr j => right; exact ⟨j, rfl, Nat.zero_le _, by omega⟩
      · rw [snakeC_head]; rfl
      · rw [snakeC_getLast]; simp [stripPortVertex, botV, Fin.ext_iff]; omega
    refine ⟨[(pathEdges La, 1 / 3), (pathEdges Lb, 1 / 3), (pathEdges Lc, 1 / 3)],
      rfl, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e he
      apply edgeLoad_three_le_two_thirds
      rcases antiprism_edge_cases hk he with
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · right; right; intro hm
        rcases mem_pathEdges_snakeC _ hm with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · right; right; intro hm
        rcases mem_pathEdges_snakeC _ hm with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · right; right; intro hm
        rcases mem_pathEdges_snakeC _ hm with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · right; left; intro hm
        rcases mem_pathEdges_snakeB _ hm with
          ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
          simp [topV, botV, Fin.ext_iff] at heq
        omega
      · left; intro hm
        rcases mem_pathEdges_snakeA _ hm with
          ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;>
          simp [topV, botV, Fin.ext_iff] at heq
        omega

/-! ## 8. Remaining States (`P2`, `s12`, `s13`) for `k = 3` (`W_5`) and `k ≥ 4` -/

/-! ### 8.1 State `P2 = (14|23)` for ALL `k ≥ 3` -/

theorem antiprism_P2 (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length ≤ 3 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .P2 t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 2 / 3) := by
  by_cases hk3 : k = 3
  · -- k = 3 (W_5): 2 edge-disjoint tours of weight 1/2 each!
    subst hk3
    let u0 : StripVertex 3 := topV 0 (by decide)
    let u1 : StripVertex 3 := topV 1 (by decide)
    let w0 : StripVertex 3 := botV 0 (by decide)
    let w1 : StripVertex 3 := botV 1 (by decide)
    let w2 : StripVertex 3 := botV 2 (by decide)
    let T1 : Finset (Sym2 (StripVertex 3)) := pathEdges [u0, w0] ∪ pathEdges [u1, w1, w2]
    let T2 : Finset (Sym2 (StripVertex 3)) := pathEdges [u0, w1, w0] ∪ pathEdges [u1, w2]
    have hT1 : IsValidOpenTour 3 hk .P2 T1 := by
      have hd : Disjoint (pathEdges [u0, w0]) (pathEdges [u1, w1, w2]) := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact pathEdges_subset_of_chain (by simp [u0, w0, antiprismStrip, antiprismAdj]) e h1
        · exact pathEdges_subset_of_chain (by simp [u1, w1, w2, antiprismStrip, antiprismAdj]) e h2
      · intro v; left
        rw [edgeDeg_union_disjoint hd v,
          edgeDeg_pathEdges [u0, w0] (by decide) (by simp) v,
          edgeDeg_pathEdges [u1, w1, w2] (by decide) (by simp) v,
          stripPortDeg_allFour hk (Or.inr (Or.inr rfl)) v]
        simp only [stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3]
        rcases v with i | j
        · fin_cases i <;> simp [u0, u1, w0, w1, w2, topV, botV]
        · fin_cases j <;> simp [u0, u1, w0, w1, w2, topV, botV]
      · exact edgeReach_mono Finset.subset_union_left
          (edgeReach_pathEdges (by simp [u0]) (by simp [w0]))
      · exact edgeReach_mono Finset.subset_union_right
          (edgeReach_pathEdges (by simp [u1]) (by simp [w2]))
      · intro hbad
        have hinv := edgeReach_invariant (fun v : StripVertex 3 => v = u0 ∨ v = w0) (by
          intro x y hxy
          simp only [T1, pathEdges, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false, Sym2.eq_iff] at hxy
          rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [u0, u1, w0, w1, w2, topV, botV]) hbad
        have : stripPortVertex 3 hk 1 = u0 ∨ stripPortVertex 3 hk 1 = w0 :=
          hinv.mp (Or.inl rfl)
        simp [stripPortVertex_1, u0, w0, topV, botV] at this
      · intro v
        rcases v with ⟨i, hi⟩ | ⟨j, hj⟩
        · interval_cases i
          · left; exact Relation.ReflTransGen.refl
          · right; exact Relation.ReflTransGen.refl
        · interval_cases j
          · left; exact edgeReach_mono Finset.subset_union_left
              (edgeReach_pathEdges (by simp [w0]) (by simp [u0]))
          · right; exact edgeReach_mono Finset.subset_union_right
              (edgeReach_pathEdges (by simp [w1]) (by simp [u1]))
          · right; exact edgeReach_mono Finset.subset_union_right
              (edgeReach_pathEdges (by simp [w2]) (by simp [u1]))
    have hT2 : IsValidOpenTour 3 hk .P2 T2 := by
      have hd : Disjoint (pathEdges [u0, w1, w0]) (pathEdges [u1, w2]) := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact pathEdges_subset_of_chain (by simp [u0, w1, w0, antiprismStrip, antiprismAdj]) e h1
        · exact pathEdges_subset_of_chain (by simp [u1, w2, antiprismStrip, antiprismAdj]) e h2
      · intro v; left
        rw [edgeDeg_union_disjoint hd v,
          edgeDeg_pathEdges [u0, w1, w0] (by decide) (by simp) v,
          edgeDeg_pathEdges [u1, w2] (by decide) (by simp) v,
          stripPortDeg_allFour hk (Or.inr (Or.inr rfl)) v]
        simp only [stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3]
        rcases v with i | j
        · fin_cases i <;> simp [u0, u1, w0, w1, w2, topV, botV]
        · fin_cases j <;> simp [u0, u1, w0, w1, w2, topV, botV]
      · exact edgeReach_mono Finset.subset_union_left
          (edgeReach_pathEdges (by simp [u0]) (by simp [w0]))
      · exact edgeReach_mono Finset.subset_union_right
          (edgeReach_pathEdges (by simp [u1]) (by simp [w2]))
      · intro hbad
        have hinv := edgeReach_invariant (fun v : StripVertex 3 => v = u0 ∨ v = w1 ∨ v = w0) (by
          intro x y hxy
          simp only [T2, pathEdges, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false, Sym2.eq_iff] at hxy
          rcases hxy with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [u0, u1, w0, w1, w2, topV, botV]) hbad
        have : stripPortVertex 3 hk 1 = u0 ∨ stripPortVertex 3 hk 1 = w1 ∨
            stripPortVertex 3 hk 1 = w0 := hinv.mp (Or.inl rfl)
        simp [stripPortVertex_1, u0, w0, w1, topV, botV] at this
      · intro v
        rcases v with ⟨i, hi⟩ | ⟨j, hj⟩
        · interval_cases i
          · left; exact Relation.ReflTransGen.refl
          · right; exact Relation.ReflTransGen.refl
        · interval_cases j
          · left; exact edgeReach_mono Finset.subset_union_left
              (edgeReach_pathEdges (by simp [w0]) (by simp [u0]))
          · left; exact edgeReach_mono Finset.subset_union_left
              (edgeReach_pathEdges (by simp [w1]) (by simp [u0]))
          · right; exact edgeReach_mono Finset.subset_union_right
              (edgeReach_pathEdges (by simp [w2]) (by simp [u1]))
    refine ⟨[(T1, 1 / 2), (T2, 1 / 2)], by simp, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e _
      have hdisj : e ∉ T1 ∨ e ∉ T2 := by
        by_contra h
        push Not at h
        have : e ∈ T1 ∩ T2 := Finset.mem_inter.mpr h
        have hempty : T1 ∩ T2 = ∅ := by decide
        rw [hempty] at this
        exact Finset.notMem_empty e this
      have hhalf := edgeLoad_two_le_half T1 T2 e hdisj
      linarith
  · -- k ≥ 4: Q1 (top-pinch), Q2 (bottom-pinch), Q3 (right-end U-turn)
    have hk4 : 4 ≤ k := by omega
    let Q1_top := topSeg k 0 (k - 3) (by omega)
    let Q1_zig := zigBT k 0 (k - 3) (by omega)
    let Q1_R : List (StripVertex k) :=
      [topV (k - 2) (by omega), botV (k - 2) (by omega), botV (k - 1) (by omega)]
    let Q1 := (pathEdges Q1_top ∪ pathEdges Q1_zig) ∪ pathEdges Q1_R
    let Q2_bot := botSeg k 0 (k - 2) (by omega)
    let Q2_zig := zigTT k 0 (k - 3) (by omega) ++ [botV (k - 2) (by omega)]
    let Q2_R : List (StripVertex k) := [topV (k - 2) (by omega), botV (k - 1) (by omega)]
    let Q2 := (pathEdges Q2_bot ∪ pathEdges Q2_zig) ∪ pathEdges Q2_R
    let Q3_L := topSeg k 0 (k - 3) (by omega) ++ (botSeg k 0 (k - 2) (by omega)).reverse
    let Q3_R : List (StripVertex k) := [topV (k - 2) (by omega), botV (k - 1) (by omega)]
    let Q3 := pathEdges Q3_L ∪ pathEdges Q3_R
    -- Q1 valid
    have hQ1 : IsValidOpenTour k hk .P2 Q1 := by
      have hd1 : Disjoint (pathEdges Q1_top) (pathEdges Q1_zig) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases mem_pathEdges_topSeg _ h1 with ⟨_, _, _, _, _, rfl⟩
        rcases mem_pathEdges_zigBT _ h2 with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      have hd2 : Disjoint (pathEdges Q1_top ∪ pathEdges Q1_zig) (pathEdges Q1_R) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Q1_R, pathEdges, Finset.mem_insert] at h2
        rcases Finset.mem_union.mp h1 with ht | hz
        · rcases mem_pathEdges_topSeg _ ht with ⟨_, _, _, _, _, rfl⟩
          rcases h2 with h | h <;> simp [topV, botV] at h
        · rcases mem_pathEdges_zigBT _ hz with ⟨i, _, _, _, hi2, rfl⟩ | ⟨i, _, _, _, hi2, rfl⟩ <;>
            (rcases h2 with h | h <;> simp [topV, botV, Fin.ext_iff] at h; omega)
      have htop_len : 2 ≤ Q1_top.length := by rw [topSeg_length]; omega
      have hzig_len : 2 ≤ Q1_zig.length := by rw [zigBT_length]; omega
      have hR_nd : Q1_R.Nodup := by simp [Q1_R, topV, botV, Fin.ext_iff]; omega
      have hR_ch : Q1_R.IsChain (antiprismStrip k hk).Adj := by
        simp [Q1_R, antiprismStrip, antiprismAdj]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with hL | hR
        · rcases Finset.mem_union.mp hL with h1 | h2
          · exact pathEdges_subset_of_chain (topSeg_chain hk _) e h1
          · exact pathEdges_subset_of_chain (zigBT_chain hk _) e h2
        · exact pathEdges_subset_of_chain hR_ch e hR
      · intro v
        rw [edgeDeg_union_disjoint hd2 v, edgeDeg_union_disjoint hd1 v,
          edgeDeg_pathEdges Q1_top (topSeg_nodup _) htop_len v,
          edgeDeg_pathEdges Q1_zig (zigBT_nodup _) hzig_len v,
          edgeDeg_pathEdges Q1_R hR_nd (by simp [Q1_R]) v,
          stripPortDeg_allFour hk (Or.inr (Or.inr rfl)) v,
          topSeg_head, topSeg_getLast, zigBT_head, zigBT_getLast]
        cases v with
        | inl i =>
          by_cases hik : i.val = k - 2
          · have h1 : Sum.inl i ∉ Q1_top := by
              rw [mem_topSeg_iff]; rintro ⟨i', heq, _, hi2⟩; simp at heq; subst heq; omega
            have h2 : Sum.inl i ∉ Q1_zig := by
              rw [mem_zigBT_iff]; rintro (⟨i', heq, _, hi2⟩ | ⟨_, h, _, _⟩)
              · simp at heq; subst heq; omega
              · cases h
            have h3 : Sum.inl i ∈ Q1_R := by
              simp [Q1_R, topV, Fin.ext_iff, hik]
            left
            simp only [h1, h2, h3, ↓reduceIte, zero_add, Q1_R, List.head_cons,
              List.getLast_cons_cons, List.getLast_singleton, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
              reduceCtorEq, or_false, Sum.inl.injEq, Fin.ext_iff, hik, or_true]
          · have h1 : Sum.inl i ∈ Q1_top := (mem_topSeg_iff _ _).mpr ⟨i, rfl, Nat.zero_le _, by omega⟩
            have h2 : Sum.inl i ∈ Q1_zig := (mem_zigBT_iff _ _).mpr (Or.inl ⟨i, rfl, Nat.zero_le _, by omega⟩)
            have h3 : Sum.inl i ∉ Q1_R := by simp [Q1_R, topV, botV, Fin.ext_iff, hik]
            simp only [h1, h2, h3, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
              zero_add, reduceCtorEq, or_false, false_or, Sum.inl.injEq, Fin.ext_iff, hik]
            split_ifs <;> omega
        | inr j =>
          have h1 : Sum.inr j ∉ Q1_top := by rw [mem_topSeg_iff]; rintro ⟨_, h, _, _⟩; cases h
          by_cases hjk : j.val = k - 2 ∨ j.val = k - 1
          · have h2 : Sum.inr j ∉ Q1_zig := by
              rw [mem_zigBT_iff]; rintro (⟨_, h, _, _⟩ | ⟨j', heq, _, hj2⟩)
              · cases h
              · simp at heq; subst heq; omega
            have h3 : Sum.inr j ∈ Q1_R := by
              simp only [Q1_R, List.mem_cons, List.not_mem_nil, or_false, topV, botV, reduceCtorEq,
                false_or, Sum.inr.injEq, Fin.ext_iff]
              exact hjk
            left
            simp only [h1, h2, h3, ↓reduceIte, zero_add, Q1_R, List.head_cons,
              List.getLast_cons_cons, List.getLast_singleton, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
              reduceCtorEq, false_or, Sum.inr.injEq, Fin.ext_iff]
            split_ifs <;> omega
          · have h2 : Sum.inr j ∈ Q1_zig := (mem_zigBT_iff _ _).mpr (Or.inr ⟨j, rfl, Nat.zero_le _, by omega⟩)
            have h3 : Sum.inr j ∉ Q1_R := by
              simp only [Q1_R, List.mem_cons, List.not_mem_nil, or_false, topV, botV, reduceCtorEq,
                false_or, Sum.inr.injEq, Fin.ext_iff]; exact hjk
            left
            simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
              reduceCtorEq, false_or, or_false, Sum.inr.injEq, Fin.ext_iff]
            split_ifs <;> omega
      · exact edgeReach_mono (Finset.subset_union_right.trans Finset.subset_union_left)
          (edgeReach_pathEdges ((mem_zigBT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
            ((mem_zigBT_iff _ _).mpr (Or.inr ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)))
      · exact edgeReach_mono Finset.subset_union_right
          (edgeReach_pathEdges (by simp [Q1_R]) (by simp [Q1_R]))
      · intro hbad
        have hinv := edgeReach_invariant (fun v : StripVertex k => v ∈ Q1_zig) (by
          intro x y hxy
          rcases Finset.mem_union.mp hxy with hL | hR
          · rcases Finset.mem_union.mp hL with ht | hz
            · rcases mem_pathEdges_topSeg _ ht with ⟨i, _, _, _, hi2, heq⟩
              rw [Sym2.eq_iff] at heq
              have hx1 : topV i (by omega) ∈ Q1_zig :=
                (mem_zigBT_iff _ _).mpr (Or.inl ⟨⟨i, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)
              have hx2 : topV (i + 1) (by omega) ∈ Q1_zig :=
                (mem_zigBT_iff _ _).mpr (Or.inl ⟨⟨i + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx1, hx2]
            · exact ⟨fun _ => mem_pathEdges_endpoints hz (Sym2.mem_mk_right x y),
                     fun _ => mem_pathEdges_endpoints hz (Sym2.mem_mk_left x y)⟩
          · have hnotR : ∀ w ∈ Q1_R, w ∉ Q1_zig := by
              intro w hw hmem
              rw [mem_zigBT_iff] at hmem
              simp only [Q1_R, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hmem with ⟨i, rfl, _, hi⟩ | ⟨j, rfl, _, hj⟩ <;>
                (rcases hw with h | h | h <;> simp [topV, botV, Fin.ext_iff] at h)
              all_goals omega
            have hx := hnotR x (mem_pathEdges_endpoints hR (Sym2.mem_mk_left x y))
            have hy := hnotR y (mem_pathEdges_endpoints hR (Sym2.mem_mk_right x y))
            simp [hx, hy]) hbad
        have h0in : stripPortVertex k hk 0 ∈ Q1_zig :=
          (mem_zigBT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)
        have h1out : stripPortVertex k hk 1 ∉ Q1_zig := by
          rw [mem_zigBT_iff]; rintro (⟨i, heq, _, hi⟩ | ⟨_, h, _, _⟩)
          · simp [topV, Fin.ext_iff] at heq; omega
          · cases h
        exact h1out (hinv.mp h0in)
      · intro v
        cases v with
        | inl i =>
          by_cases hik : i.val = k - 2
          · right
            have : (Sum.inl i : StripVertex k) = stripPortVertex k hk 1 := by
              simp [topV, Fin.ext_iff, hik]
            rw [this]; exact Relation.ReflTransGen.refl
          · left
            exact edgeReach_mono (Finset.subset_union_right.trans Finset.subset_union_left)
              (edgeReach_pathEdges ((mem_zigBT_iff _ _).mpr (Or.inl ⟨i, rfl, by omega, by omega⟩))
                ((mem_zigBT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)))
        | inr j =>
          by_cases hjk : j.val = k - 2 ∨ j.val = k - 1
          · right
            have hv : Sum.inr j ∈ Q1_R := by
              simp only [Q1_R, List.mem_cons, List.not_mem_nil, or_false, topV, botV, reduceCtorEq,
                false_or, Sum.inr.injEq, Fin.ext_iff]; exact hjk
            exact edgeReach_mono Finset.subset_union_right
              (edgeReach_pathEdges hv (by simp [Q1_R]))
          · left
            exact edgeReach_mono (Finset.subset_union_right.trans Finset.subset_union_left)
              (edgeReach_pathEdges ((mem_zigBT_iff _ _).mpr (Or.inr ⟨j, rfl, by omega, by omega⟩))
                ((mem_zigBT_iff _ _).mpr (Or.inl ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)))
    -- Q2 valid
    have hQ2 : IsValidOpenTour k hk .P2 Q2 := by
      have hQ2zig_edges : pathEdges Q2_zig =
          insert s(topV (k - 3) (by omega), botV (k - 2) (by omega))
            (pathEdges (zigTT k 0 (k - 3) (by omega))) := by
        dsimp [Q2_zig]
        rw [pathEdges_append _ _ (zigTT_ne_nil _) (by simp), zigTT_getLast]
        simp [pathEdges, topV, botV]
      have hd1 : Disjoint (pathEdges Q2_bot) (pathEdges Q2_zig) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases mem_pathEdges_botSeg _ h1 with ⟨_, _, _, _, _, rfl⟩
        rw [hQ2zig_edges] at h2
        simp only [Finset.mem_insert] at h2
        rcases h2 with heq | hz
        · simp [topV, botV] at heq
        · rcases mem_pathEdges_zigTT _ hz with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
            simp [topV, botV] at heq
      have hd2 : Disjoint (pathEdges Q2_bot ∪ pathEdges Q2_zig) (pathEdges Q2_R) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Q2_R, pathEdges_pair, Finset.mem_singleton] at h2
        subst h2
        rcases Finset.mem_union.mp h1 with hb | hz
        · rcases mem_pathEdges_botSeg _ hb with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
        · rw [hQ2zig_edges] at hz
          simp only [Finset.mem_insert] at hz
          rcases hz with heq | hz'
          · simp [topV, botV, Fin.ext_iff] at heq; omega
          · rcases mem_pathEdges_zigTT _ hz' with ⟨_, _, _, _, hi2, heq⟩ | ⟨_, _, _, _, hi2, heq⟩ <;>
              (simp [topV, botV, Fin.ext_iff] at heq; omega)
      have hbot_len : 2 ≤ Q2_bot.length := by rw [botSeg_length]; omega
      have hzig_nd : Q2_zig.Nodup := by
        rw [List.nodup_append]
        refine ⟨zigTT_nodup _, by simp, ?_⟩
        intro u hu v hv heq; subst heq
        simp only [List.mem_singleton] at hv; subst hv
        rw [mem_zigTT_iff] at hu
        rcases hu with ⟨_, h, _, _⟩ | ⟨j, heq, _, hj2⟩
        · simp [botV] at h
        · simp [botV, Fin.ext_iff] at heq; omega
      have hzig_ch : Q2_zig.IsChain (antiprismStrip k hk).Adj := by
        refine isChain_append (zigTT_ne_nil _) (by simp) (zigTT_chain hk _) (by simp) ?_
        rw [zigTT_getLast]; simp [antiprismStrip, antiprismAdj]; omega
      have hzig_len : 2 ≤ Q2_zig.length := by
        simp only [Q2_zig, List.length_append, List.length_singleton]
        have := List.length_pos_of_ne_nil (zigTT_ne_nil (k := k) (a := 0) (n := k - 3) (by omega))
        omega
      have hzig_head : Q2_zig.head (by intro h; simp [h] at hzig_len) = topV 0 (by omega) := by
        rw [List.head_append_of_ne_nil (zigTT_ne_nil _), zigTT_head]
      have hzig_last : Q2_zig.getLast (by intro h; simp [h] at hzig_len) = botV (k - 2) (by omega) := by
        simp [Q2_zig]
      have hR_nd : Q2_R.Nodup := by simp [Q2_R, topV, botV]
      have hR_ch : Q2_R.IsChain (antiprismStrip k hk).Adj := by
        simp [Q2_R, antiprismStrip, antiprismAdj]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with hL | hR
        · rcases Finset.mem_union.mp hL with h1 | h2
          · exact pathEdges_subset_of_chain (botSeg_chain hk _) e h1
          · exact pathEdges_subset_of_chain hzig_ch e h2
        · exact pathEdges_subset_of_chain hR_ch e hR
      · intro v
        rw [edgeDeg_union_disjoint hd2 v, edgeDeg_union_disjoint hd1 v,
          edgeDeg_pathEdges Q2_bot (botSeg_nodup _) hbot_len v,
          edgeDeg_pathEdges Q2_zig hzig_nd hzig_len v,
          edgeDeg_pathEdges Q2_R hR_nd (by simp [Q2_R]) v,
          stripPortDeg_allFour hk (Or.inr (Or.inr rfl)) v,
          botSeg_head, botSeg_getLast, hzig_head, hzig_last]
        cases v with
        | inl i =>
          have h1 : Sum.inl i ∉ Q2_bot := by rw [mem_botSeg_iff]; rintro ⟨_, h, _, _⟩; cases h
          by_cases hik : i.val = k - 2
          · have h2 : Sum.inl i ∉ Q2_zig := by
              simp only [Q2_zig, List.mem_append, mem_zigTT_iff, List.mem_singleton, not_or]
              refine ⟨⟨?_, ?_⟩, by simp [botV]⟩
              · rintro ⟨i', heq, _, hi2⟩; simp at heq; subst heq; omega
              · rintro ⟨_, h, _, _⟩; cases h
            have h3 : Sum.inl i ∈ Q2_R := by simp [Q2_R, topV, Fin.ext_iff, hik]
            left
            simp only [h1, h2, h3, ↓reduceIte, zero_add, Q2_R, List.head_cons,
              List.getLast_cons_cons, List.getLast_singleton, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
              reduceCtorEq, or_false, Sum.inl.injEq, Fin.ext_iff, hik, or_true]
          · have h2 : Sum.inl i ∈ Q2_zig := by
              simp only [Q2_zig, List.mem_append, mem_zigTT_iff]
              left; left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
            have h3 : Sum.inl i ∉ Q2_R := by simp [Q2_R, topV, botV, Fin.ext_iff, hik]
            left
            simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
              reduceCtorEq, or_false, Sum.inl.injEq, Fin.ext_iff, hik]
            split_ifs <;> omega
        | inr j =>
          by_cases hjk : j.val = k - 1
          · have h1 : Sum.inr j ∉ Q2_bot := by
              rw [mem_botSeg_iff]; rintro ⟨j', heq, _, hj2⟩; simp at heq; subst heq; omega
            have h2 : Sum.inr j ∉ Q2_zig := by
              simp only [Q2_zig, List.mem_append, mem_zigTT_iff, List.mem_singleton, not_or]
              refine ⟨⟨?_, ?_⟩, by simp [botV, Fin.ext_iff]; omega⟩
              · rintro ⟨_, h, _, _⟩; cases h
              · rintro ⟨j', heq, _, hj2⟩; simp at heq; subst heq; omega
            have h3 : Sum.inr j ∈ Q2_R := by simp [Q2_R, botV, Fin.ext_iff, hjk]
            left
            simp only [h1, h2, h3, ↓reduceIte, zero_add, Q2_R, List.head_cons,
              List.getLast_cons_cons, List.getLast_singleton, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
              reduceCtorEq, Sum.inr.injEq, Fin.ext_iff, hjk, or_true, true_or]
          · have h1 : Sum.inr j ∈ Q2_bot := (mem_botSeg_iff _ _).mpr ⟨j, rfl, Nat.zero_le _, by omega⟩
            have h3 : Sum.inr j ∉ Q2_R := by simp [Q2_R, topV, botV, Fin.ext_iff, hjk]
            by_cases hj0 : j.val = 0
            · have h2 : Sum.inr j ∉ Q2_zig := by
                simp only [Q2_zig, List.mem_append, mem_zigTT_iff, List.mem_singleton, not_or]
                refine ⟨⟨?_, ?_⟩, by simp [botV, Fin.ext_iff]; omega⟩
                · rintro ⟨_, h, _, _⟩; cases h
                · rintro ⟨j', heq, hj1, _⟩; simp at heq; subst heq; omega
              left
              simp only [h1, h2, h3, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV,
                reduceCtorEq, Sum.inr.injEq, Fin.ext_iff, hj0, true_or, or_true]
            · have h2 : Sum.inr j ∈ Q2_zig := by
                simp only [Q2_zig, List.mem_append, mem_zigTT_iff, List.mem_singleton]
                by_cases hjk2 : j.val = k - 2
                · right; simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hjk2
                · left; right; exact ⟨j, rfl, by omega, by omega⟩
              simp only [h1, h2, h3, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1,
                stripPortVertex_2, stripPortVertex_3, topV, botV,
                zero_add, reduceCtorEq, false_or, Sum.inr.injEq, Fin.ext_iff, hj0, hjk]
              split_ifs <;> omega
      · -- e1 = topV 0 reaches e4 = botV 0 via botV (k - 2)
        have hr1 : EdgeReach Q2 (topV 0 (by omega)) (botV (k - 2) (by omega)) :=
          edgeReach_mono (Finset.subset_union_right.trans Finset.subset_union_left)
            (edgeReach_pathEdges
              (by simp only [Q2_zig, List.mem_append, mem_zigTT_iff]; left; left;
                  exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)
              (by simp [Q2_zig]))
        have hr2 : EdgeReach Q2 (botV (k - 2) (by omega)) (botV 0 (by omega)) :=
          edgeReach_mono (Finset.subset_union_left.trans Finset.subset_union_left)
            (edgeReach_pathEdges
              ((mem_botSeg_iff _ _).mpr ⟨⟨k - 2, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)
              ((mem_botSeg_iff _ _).mpr ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
        exact hr1.trans hr2
      · exact edgeReach_mono Finset.subset_union_right
          (edgeReach_pathEdges (by simp [Q2_R]) (by simp [Q2_R]))
      · intro hbad
        have hinv := edgeReach_invariant (fun v : StripVertex k => v ∉ Q2_R) (by
          intro x y hxy
          rcases Finset.mem_union.mp hxy with hL | hR
          · have hnotR : ∀ w, w ∈ Q2_bot ∨ w ∈ Q2_zig → w ∉ Q2_R := by
              intro w hw
              rcases hw with hb | hz
              · rw [mem_botSeg_iff] at hb; rcases hb with ⟨j, rfl, _, hj⟩
                simp [Q2_R, topV, botV, Fin.ext_iff]; omega
              · simp only [Q2_zig, List.mem_append, mem_zigTT_iff, List.mem_singleton] at hz
                rcases hz with (⟨i, rfl, _, hi⟩ | ⟨j, rfl, _, hj⟩) | rfl <;>
                  (simp [Q2_R, topV, botV, Fin.ext_iff]; omega)
            rcases Finset.mem_union.mp hL with hb | hz
            · simp [hnotR x (Or.inl (mem_pathEdges_endpoints hb (Sym2.mem_mk_left x y))),
                    hnotR y (Or.inl (mem_pathEdges_endpoints hb (Sym2.mem_mk_right x y)))]
            · simp [hnotR x (Or.inr (mem_pathEdges_endpoints hz (Sym2.mem_mk_left x y))),
                    hnotR y (Or.inr (mem_pathEdges_endpoints hz (Sym2.mem_mk_right x y)))]
          · simp [mem_pathEdges_endpoints hR (Sym2.mem_mk_left x y),
                  mem_pathEdges_endpoints hR (Sym2.mem_mk_right x y)]) hbad
        have h0out : stripPortVertex k hk 0 ∉ Q2_R := by
          simp [Q2_R, topV, botV, Fin.ext_iff]; omega
        have h1in : stripPortVertex k hk 1 ∈ Q2_R := by simp [Q2_R]
        exact (hinv.mp h0out) h1in
      · intro v
        cases v with
        | inl i =>
          by_cases hik : i.val = k - 2
          · right
            have : (Sum.inl i : StripVertex k) = stripPortVertex k hk 1 := by
              simp [topV, Fin.ext_iff, hik]
            rw [this]; exact Relation.ReflTransGen.refl
          · left
            exact edgeReach_mono (Finset.subset_union_right.trans Finset.subset_union_left)
              (edgeReach_pathEdges
                (by simp only [Q2_zig, List.mem_append, mem_zigTT_iff]; left; left;
                    exact ⟨i, rfl, by omega, by omega⟩)
                (by simp only [Q2_zig, List.mem_append, mem_zigTT_iff, stripPortVertex_0]; left; left;
                    exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
        | inr j =>
          by_cases hjk : j.val = k - 1
          · right
            have : (Sum.inr j : StripVertex k) = botV (k - 1) (by omega) := by
              simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hjk
            rw [this]
            exact edgeReach_mono Finset.subset_union_right
              (edgeReach_pathEdges (by simp [Q2_R]) (by simp [Q2_R]))
          · left
            have hr1 : EdgeReach Q2 (Sum.inr j) (botV (k - 2) (by omega)) :=
              edgeReach_mono (Finset.subset_union_left.trans Finset.subset_union_left)
                (edgeReach_pathEdges ((mem_botSeg_iff _ _).mpr ⟨j, rfl, by omega, by omega⟩)
                  ((mem_botSeg_iff _ _).mpr ⟨⟨k - 2, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
            have hr2 : EdgeReach Q2 (botV (k - 2) (by omega)) (stripPortVertex k hk 0) :=
              edgeReach_mono (Finset.subset_union_right.trans Finset.subset_union_left)
                (edgeReach_pathEdges (by simp [Q2_zig])
                  (by simp only [Q2_zig, List.mem_append, mem_zigTT_iff, stripPortVertex_0];
                      left; left; exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
            exact hr1.trans hr2
    -- Q3 valid
    have hQ3 : IsValidOpenTour k hk .P2 Q3 := by
      have hL_nd : Q3_L.Nodup := by
        rw [List.nodup_append]
        refine ⟨topSeg_nodup _, List.nodup_reverse.mpr (botSeg_nodup _), ?_⟩
        intro u hu v hv heq; subst heq
        rw [mem_topSeg_iff] at hu; rw [List.mem_reverse, mem_botSeg_iff] at hv
        rcases hu with ⟨_, rfl, _, _⟩; rcases hv with ⟨_, h, _, _⟩; cases h
      have hL_ch : Q3_L.IsChain (antiprismStrip k hk).Adj := by
        refine isChain_append (topSeg_ne_nil _) (by simp [botSeg_ne_nil])
          (topSeg_chain hk _) (isChain_reverse_symm (fun h => (antiprismStrip k hk).symm.symm _ _ h) (botSeg_chain hk _)) ?_
        rw [topSeg_getLast, List.head_reverse, botSeg_getLast]
        simp [antiprismStrip, antiprismAdj]; omega
      have hL_len : 2 ≤ Q3_L.length := by
        simp only [Q3_L, List.length_append, List.length_reverse]
        have h1 := List.length_pos_of_ne_nil (topSeg_ne_nil (k := k) (a := 0) (n := k - 3) (by omega))
        have h2 := List.length_pos_of_ne_nil (botSeg_ne_nil (k := k) (a := 0) (n := k - 2) (by omega))
        omega
      have hL_head : Q3_L.head (by intro h; simp [h] at hL_len) = topV 0 (by omega) := by
        rw [List.head_append_of_ne_nil (topSeg_ne_nil _), topSeg_head]
      have hL_last : Q3_L.getLast (by intro h; simp [h] at hL_len) = botV 0 (by omega) := by
        rw [List.getLast_append_of_ne_nil _ (by simp [botSeg_ne_nil]), List.getLast_reverse, botSeg_head]
      have hR_nd : Q3_R.Nodup := by simp [Q3_R, topV, botV]
      have hR_ch : Q3_R.IsChain (antiprismStrip k hk).Adj := by
        simp [Q3_R, antiprismStrip, antiprismAdj]; omega
      have hd : Disjoint (pathEdges Q3_L) (pathEdges Q3_R) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Q3_R, pathEdges_pair, Finset.mem_singleton] at h2
        subst h2
        have hmem := mem_pathEdges_endpoints h1 (Sym2.mem_mk_left (topV (k - 2) (by omega)) (botV (k - 1) (by omega)))
        simp only [Q3_L, List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff] at hmem
        rcases hmem with ⟨i, heq, _, hi⟩ | ⟨_, h, _, _⟩
        · simp [topV, Fin.ext_iff] at heq; omega
        · simp [topV] at h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact pathEdges_subset_of_chain hL_ch e h1
        · exact pathEdges_subset_of_chain hR_ch e h2
      · intro v; left
        rw [edgeDeg_union_disjoint hd v,
          edgeDeg_pathEdges Q3_L hL_nd hL_len v,
          edgeDeg_pathEdges Q3_R hR_nd (by simp [Q3_R]) v,
          stripPortDeg_allFour hk (Or.inr (Or.inr rfl)) v, hL_head, hL_last]
        cases v with
        | inl i =>
          by_cases hik : i.val = k - 2
          · have h1 : Sum.inl i ∉ Q3_L := by
              simp only [Q3_L, List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff, not_or]
              refine ⟨?_, ?_⟩
              · rintro ⟨i', heq, _, hi⟩; simp at heq; subst heq; omega
              · rintro ⟨_, h, _, _⟩; cases h
            have h2 : Sum.inl i ∈ Q3_R := by simp [Q3_R, topV, Fin.ext_iff, hik]
            simp only [h1, h2, ↓reduceIte, zero_add, Q3_R, List.head_cons, List.getLast_cons_cons,
              List.getLast_singleton, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq, or_false,
              Sum.inl.injEq, Fin.ext_iff, hik, or_true]
          · have h1 : Sum.inl i ∈ Q3_L := by
              simp only [Q3_L, List.mem_append, mem_topSeg_iff]
              left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
            have h2 : Sum.inl i ∉ Q3_R := by simp [Q3_R, topV, botV, Fin.ext_iff, hik]
            simp only [h1, h2, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq,
              or_false, Sum.inl.injEq, Fin.ext_iff, hik]
            split_ifs <;> omega
        | inr j =>
          by_cases hjk : j.val = k - 1
          · have h1 : Sum.inr j ∉ Q3_L := by
              simp only [Q3_L, List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff, not_or]
              refine ⟨?_, ?_⟩
              · rintro ⟨_, h, _, _⟩; cases h
              · rintro ⟨j', heq, _, hj⟩; simp at heq; subst heq; omega
            have h2 : Sum.inr j ∈ Q3_R := by simp [Q3_R, botV, Fin.ext_iff, hjk]
            simp only [h1, h2, ↓reduceIte, zero_add, Q3_R, List.head_cons, List.getLast_cons_cons,
              List.getLast_singleton, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq,
              Sum.inr.injEq, Fin.ext_iff, hjk, or_true, true_or]
          · have h1 : Sum.inr j ∈ Q3_L := by
              simp only [Q3_L, List.mem_append, List.mem_reverse, mem_botSeg_iff]
              right; exact ⟨j, rfl, Nat.zero_le _, by omega⟩
            have h2 : Sum.inr j ∉ Q3_R := by simp [Q3_R, topV, botV, Fin.ext_iff, hjk]
            simp only [h1, h2, ↓reduceIte, add_zero, stripPortVertex_0, stripPortVertex_1, stripPortVertex_2, stripPortVertex_3, topV, botV, reduceCtorEq,
              false_or, Sum.inr.injEq, Fin.ext_iff, hjk]
            split_ifs <;> omega
      · exact edgeReach_mono Finset.subset_union_left
          (edgeReach_pathEdges
            (by simp only [Q3_L, List.mem_append, mem_topSeg_iff, stripPortVertex_0];
                left; exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩)
            (by simp only [Q3_L, List.mem_append, List.mem_reverse, mem_botSeg_iff, stripPortVertex_3];
                right; exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
      · exact edgeReach_mono Finset.subset_union_right
          (edgeReach_pathEdges (by simp [Q3_R]) (by simp [Q3_R]))
      · intro hbad
        have hinv := edgeReach_invariant (fun v : StripVertex k => v ∈ Q3_L) (by
          intro x y hxy
          rcases Finset.mem_union.mp hxy with h1 | h2
          · exact ⟨fun _ => mem_pathEdges_endpoints h1 (Sym2.mem_mk_right x y),
                   fun _ => mem_pathEdges_endpoints h1 (Sym2.mem_mk_left x y)⟩
          · have hnotL : ∀ w ∈ Q3_R, w ∉ Q3_L := by
              intro w hw hmem
              simp only [Q3_R, List.mem_cons, List.not_mem_nil, or_false] at hw
              simp only [Q3_L, List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff] at hmem
              rcases hw with rfl | rfl <;>
                (rcases hmem with ⟨i, heq, _, hi⟩ | ⟨j, heq, _, hj⟩ <;>
                  simp [topV, botV, Fin.ext_iff] at heq)
              all_goals omega
            simp [hnotL x (mem_pathEdges_endpoints h2 (Sym2.mem_mk_left x y)),
                  hnotL y (mem_pathEdges_endpoints h2 (Sym2.mem_mk_right x y))]) hbad
        have h0in : stripPortVertex k hk 0 ∈ Q3_L := by
          simp only [Q3_L, List.mem_append, mem_topSeg_iff, stripPortVertex_0]
          left; exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
        have h1out : stripPortVertex k hk 1 ∉ Q3_L := by
          simp only [Q3_L, List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff, not_or]
          refine ⟨?_, ?_⟩
          · rintro ⟨i, heq, _, hi⟩; simp [topV, Fin.ext_iff] at heq; omega
          · rintro ⟨_, h, _, _⟩; cases h
        exact h1out (hinv.mp h0in)
      · intro v
        cases v with
        | inl i =>
          by_cases hik : i.val = k - 2
          · right
            have : (Sum.inl i : StripVertex k) = stripPortVertex k hk 1 := by
              simp [topV, Fin.ext_iff, hik]
            rw [this]; exact Relation.ReflTransGen.refl
          · left
            exact edgeReach_mono Finset.subset_union_left
              (edgeReach_pathEdges
                (by simp only [Q3_L, List.mem_append, mem_topSeg_iff]; left; exact ⟨i, rfl, by omega, by omega⟩)
                (by simp only [Q3_L, List.mem_append, mem_topSeg_iff, stripPortVertex_0]; left;
                    exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
        | inr j =>
          by_cases hjk : j.val = k - 1
          · right
            have : (Sum.inr j : StripVertex k) = botV (k - 1) (by omega) := by
              simp only [botV, Sum.inr.injEq, Fin.ext_iff]; exact hjk
            rw [this]
            exact edgeReach_mono Finset.subset_union_right
              (edgeReach_pathEdges (by simp [Q3_R]) (by simp [Q3_R]))
          · left
            exact edgeReach_mono Finset.subset_union_left
              (edgeReach_pathEdges
                (by simp only [Q3_L, List.mem_append, List.mem_reverse, mem_botSeg_iff];
                    right; exact ⟨j, rfl, by omega, by omega⟩)
                (by simp only [Q3_L, List.mem_append, mem_topSeg_iff, stripPortVertex_0];
                    left; exact ⟨⟨0, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩))
    -- Edge loads across {Q1, Q2, Q3}
    refine ⟨[(Q1, 1 / 3), (Q2, 1 / 3), (Q3, 1 / 3)], by simp, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e he
      apply edgeLoad_three_le_two_thirds
      have hQ2zig_edges : pathEdges Q2_zig =
          insert s(topV (k - 3) (by omega), botV (k - 2) (by omega))
            (pathEdges (zigTT k 0 (k - 3) (by omega))) := by
        dsimp [Q2_zig]
        rw [pathEdges_append _ _ (zigTT_ne_nil _) (by simp), zigTT_getLast]
        simp [pathEdges, topV, botV]
      have hQ3L_edges : pathEdges Q3_L =
          insert s(topV (k - 3) (by omega), botV (k - 2) (by omega))
            (pathEdges (topSeg k 0 (k - 3) (by omega)) ∪ pathEdges (botSeg k 0 (k - 2) (by omega))) := by
        dsimp [Q3_L]
        rw [pathEdges_append _ _ (topSeg_ne_nil _) (by simp [botSeg_ne_nil]),
          topSeg_getLast, List.head_reverse, botSeg_getLast, pathEdges_reverse]
        congr 1; simp [topV, botV]
      rcases antiprism_edge_cases hk he with
        ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩ | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
      · -- top rail not in Q2
        right; left
        simp only [Q2, Q2_R, hQ2zig_edges, pathEdges, Finset.mem_union, Finset.mem_insert,
          not_or]
        refine ⟨⟨?_, by simp [topV, botV], ?_⟩, by simp [topV, botV]⟩
        · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
        · intro hm; rcases mem_pathEdges_zigTT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
            simp [topV, botV] at heq
      · -- bottom rail j: if j ≤ k - 3 not in Q1; if j = k - 2 not in Q3
        by_cases hjk : j = k - 2
        · subst hjk; right; right
          simp only [Q3, Q3_R, hQ3L_edges, pathEdges, Finset.mem_union, Finset.mem_insert,
            not_or]
          refine ⟨⟨by simp [topV, botV], ?_, ?_⟩, by simp [topV, botV]⟩
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
          · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨j', _, _, _, hj2, heq⟩
            simp [botV, Fin.ext_iff] at heq; omega
        · left
          simp only [Q1, Q1_R, pathEdges, Finset.mem_union, Finset.mem_insert,
            not_or]
          refine ⟨⟨?_, ?_⟩, by simp [topV, botV],
            by simp [botV, Fin.ext_iff]; omega⟩
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
          · intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
              simp [topV, botV] at heq
      · -- bottom wrap not in Q1
        left
        simp only [Q1, Q1_R, pathEdges, Finset.mem_union, Finset.mem_insert,
          not_or]
        refine ⟨⟨?_, ?_⟩, by simp [topV, botV],
          by simp [botV, Fin.ext_iff]; omega⟩
        · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
        · intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
            simp [topV, botV] at heq
      · -- left diag not in Q3
        right; right
        simp only [Q3, Q3_R, hQ3L_edges, pathEdges, Finset.mem_union, Finset.mem_insert,
          not_or]
        refine ⟨⟨by simp [topV, botV, Fin.ext_iff]; omega, ?_, ?_⟩,
          by simp [topV, botV, Fin.ext_iff]; omega⟩
        · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
        · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
      · -- right diag i: if i ≤ k - 4 not in Q3; if i ≥ k - 3 not in Q1
        by_cases hi : i < k - 3
        · right; right
          simp only [Q3, Q3_R, hQ3L_edges, pathEdges, Finset.mem_union, Finset.mem_insert,
            not_or]
          refine ⟨⟨by simp [topV, botV, Fin.ext_iff]; omega, ?_, ?_⟩,
            by simp [topV, botV, Fin.ext_iff]; omega⟩
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
          · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
        · left
          simp only [Q1, Q1_R, pathEdges, Finset.mem_union, Finset.mem_insert,
            not_or]
          refine ⟨⟨?_, ?_⟩, by simp [topV, botV, Fin.ext_iff]; omega,
            by simp [topV, botV]⟩
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
          · intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨i', _, _, _, hi2, heq⟩ <;>
              (simp [topV, botV, Fin.ext_iff] at heq; omega)

/-! ### 8.2 State `s12` for ALL `k ≥ 3` -/

theorem antiprism_s12 (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 3 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .s12 t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 2 / 3) := by
  have hact : ∀ p : Fin 4, portActive .s12 p = true ↔ p = 0 ∨ p = 1 := fun p => by
    fin_cases p <;> decide
  by_cases hk3 : k = 3
  · subst hk3
    let u0 : StripVertex 3 := topV 0 (by omega)
    let u1 : StripVertex 3 := topV 1 (by omega)
    let w0 : StripVertex 3 := botV 0 (by omega)
    let w1 : StripVertex 3 := botV 1 (by omega)
    let w2 : StripVertex 3 := botV 2 (by omega)
    let L1 : List (StripVertex 3) := [u0, w0, w2, w1, u1]
    let L2 : List (StripVertex 3) := [u0, w1, w0, w2, u1]
    let L3 : List (StripVertex 3) := [u0, w0, w1, w2, u1]
    have hcov3 : ∀ L : List (StripVertex 3), u0 ∈ L → u1 ∈ L → w0 ∈ L → w1 ∈ L → w2 ∈ L →
        ∀ v : StripVertex 3, v ∈ L := by
      intro L h0 h1 hw0 hw1 hw2 v
      rcases v with ⟨i, hi⟩ | ⟨j, hj⟩
      · interval_cases i <;> assumption
      · interval_cases j <;> assumption
    have hT1 : IsValidOpenTour 3 hk .s12 (pathEdges L1) :=
      valid_hamPath_twoPort hk (by decide) (by decide) hact L1 (by decide)
        (by simp [L1, u0, u1, w0, w1, w2, antiprismStrip, antiprismAdj])
        (hcov3 L1 (by simp [L1]) (by simp [L1]) (by simp [L1]) (by simp [L1]) (by simp [L1]))
        (by simp [L1]) rfl rfl
    have hT2 : IsValidOpenTour 3 hk .s12 (pathEdges L2) :=
      valid_hamPath_twoPort hk (by decide) (by decide) hact L2 (by decide)
        (by simp [L2, u0, u1, w0, w1, w2, antiprismStrip, antiprismAdj])
        (hcov3 L2 (by simp [L2]) (by simp [L2]) (by simp [L2]) (by simp [L2]) (by simp [L2]))
        (by simp [L2]) rfl rfl
    have hT3 : IsValidOpenTour 3 hk .s12 (pathEdges L3) :=
      valid_hamPath_twoPort hk (by decide) (by decide) hact L3 (by decide)
        (by simp [L3, u0, u1, w0, w1, w2, antiprismStrip, antiprismAdj])
        (hcov3 L3 (by simp [L3]) (by simp [L3]) (by simp [L3]) (by simp [L3]) (by simp [L3]))
        (by simp [L3]) rfl rfl
    refine ⟨[(pathEdges L1, 1 / 3), (pathEdges L2, 1 / 3), (pathEdges L3, 1 / 3)],
      rfl, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e _
      apply edgeLoad_three_le_two_thirds
      by_contra h
      push Not at h
      have hmem : e ∈ pathEdges L1 ∩ (pathEdges L2 ∩ pathEdges L3) :=
        Finset.mem_inter.mpr ⟨h.1, Finset.mem_inter.mpr ⟨h.2.1, h.2.2⟩⟩
      have hempty : pathEdges L1 ∩ (pathEdges L2 ∩ pathEdges L3) = ∅ := by decide
      rw [hempty] at hmem
      exact Finset.notMem_empty e hmem
  · -- k ≥ 4: T1, T2 = σ(T1), T3
    have hk4 : 4 ≤ k := by omega
    let L1 := [topV 0 (by omega), botV 0 (by omega)] ++
      (botSeg k 1 (k - 2) (by omega)).reverse ++ topSeg k 1 (k - 3) (by omega)
    let L3 := [topV 0 (by omega), botV 0 (by omega)] ++
      zigBT k 1 (k - 4) (by omega) ++
      [botV (k - 2) (by omega), botV (k - 1) (by omega), topV (k - 2) (by omega)]
    have hT1 : IsValidOpenTour k hk .s12 (pathEdges L1) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact L1 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨by simp [topV, botV], List.nodup_reverse.mpr (botSeg_nodup _), ?_⟩,
                topSeg_nodup _, ?_⟩
        · intro u hu v hv heq; subst heq
          rw [List.mem_reverse, mem_botSeg_iff] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hv with ⟨j, rfl, hj1, _⟩
          rcases hu with h | h
          · simp [topV] at h
          · simp [botV, Fin.ext_iff] at h; omega
        · intro u hu v hv heq; subst heq
          rw [mem_topSeg_iff] at hv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_reverse, mem_botSeg_iff] at hu
          rcases hv with ⟨i, rfl, hi1, _⟩
          rcases hu with (h | h) | ⟨_, h, _, _⟩
          · simp [topV, Fin.ext_iff] at h; omega
          · simp [botV] at h
          · cases h
      · have hch1 : ([topV 0 (by omega), botV 0 (by omega)] ++
            (botSeg k 1 (k - 2) (by omega)).reverse).IsChain (antiprismStrip k hk).Adj := by
          refine isChain_append (by simp) (by simp [botSeg_ne_nil])
            (by simp [antiprismStrip, antiprismAdj])
            (isChain_reverse_symm (fun h => (antiprismStrip k hk).symm.symm _ _ h) (botSeg_chain hk _)) ?_
          rw [List.head_reverse, botSeg_getLast]; simp [antiprismStrip, antiprismAdj]; omega
        refine isChain_append (by simp) (topSeg_ne_nil _) hch1 (topSeg_chain hk _) ?_
        rw [List.getLast_append_of_ne_nil _ (by simp [botSeg_ne_nil]),
          List.getLast_reverse, botSeg_head, topSeg_head]
        simp [antiprismStrip, antiprismAdj]
      · intro v
        simp only [L1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_reverse, mem_botSeg_iff, mem_topSeg_iff]
        cases v with
        | inl i =>
          by_cases h0 : i.val = 0
          · left; left; left; congr 1; ext; exact h0
          · right; exact ⟨i, rfl, by omega, by omega⟩
        | inr j =>
          by_cases h0 : j.val = 0
          · left; left; right; congr 1; ext; exact h0
          · left; right; exact ⟨j, rfl, by omega, by omega⟩
      · simp [L1]
      · simp [L1, stripPortVertex]
      · rw [List.getLast_append_of_ne_nil _ (topSeg_ne_nil _), topSeg_getLast]
        simp [stripPortVertex, topV, Fin.ext_iff]; omega
    have hT2 : IsValidOpenTour k hk .s12 (reflectTour k (pathEdges L1)) :=
      isValidOpenTour_reflect hk hT1
    have hT3 : IsValidOpenTour k hk .s12 (pathEdges L3) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact L3 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨by simp [topV, botV], zigBT_nodup _, ?_⟩,
                by simp [topV, botV, Fin.ext_iff]; omega, ?_⟩
        · intro u hu v hv heq; subst heq
          rw [mem_zigBT_iff] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hv with ⟨i, rfl, hi1, _⟩ | ⟨j, rfl, hj1, _⟩ <;>
            (rcases hu with h | h <;> simp [topV, botV, Fin.ext_iff] at h; omega)
        · intro u hu v hv heq; subst heq
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_zigBT_iff] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · rcases hu with (h | h) | (⟨_, h, _, _⟩ | ⟨j, heq, _, hj2⟩)
            · simp [topV, botV] at h
            · simp [botV, Fin.ext_iff] at h; omega
            · simp [botV] at h
            · simp [botV, Fin.ext_iff] at heq; omega
          · rcases hu with (h | h) | (⟨_, h, _, _⟩ | ⟨j, heq, _, hj2⟩)
            · simp [topV, botV] at h
            · simp [botV, Fin.ext_iff] at h; omega
            · simp [botV] at h
            · simp [botV, Fin.ext_iff] at heq; omega
          · rcases hu with (h | h) | (⟨i, heq, _, hi2⟩ | ⟨_, h, _, _⟩)
            · simp [topV, Fin.ext_iff] at h; omega
            · simp [topV, botV] at h
            · simp [topV, Fin.ext_iff] at heq; omega
            · simp [topV] at h
      · have hch1 : ([topV 0 (by omega), botV 0 (by omega)] ++
            zigBT k 1 (k - 4) (by omega)).IsChain (antiprismStrip k hk).Adj := by
          refine isChain_append (by simp) (zigBT_ne_nil _)
            (by simp [antiprismStrip, antiprismAdj]) (zigBT_chain hk _) ?_
          rw [zigBT_head]; simp [antiprismStrip, antiprismAdj]
        refine isChain_append (by simp) (by simp) hch1
          (by simp [antiprismStrip, antiprismAdj]; omega) ?_
        rw [List.getLast_append_of_ne_nil _ (zigBT_ne_nil _), zigBT_getLast]
        simp [antiprismStrip, antiprismAdj]; omega
      · intro v
        simp only [L3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_zigBT_iff]
        cases v with
        | inl i =>
          by_cases h0 : i.val = 0
          · left; left; left; congr 1; ext; exact h0
          · by_cases hk2 : i.val = k - 2
            · right; right; right; congr 1; ext; exact hk2
            · left; right; left; exact ⟨i, rfl, by omega, by omega⟩
        | inr j =>
          by_cases h0 : j.val = 0
          · left; left; right; congr 1; ext; exact h0
          · by_cases hk2 : j.val = k - 2
            · right; left; congr 1; ext; exact hk2
            · by_cases hk1 : j.val = k - 1
              · right; right; left; congr 1; ext; exact hk1
              · left; right; right; exact ⟨j, rfl, by omega, by omega⟩
      · simp [L3]
      · simp [L3, stripPortVertex]
      · simp [L3, stripPortVertex]
    refine ⟨[(pathEdges L1, 1 / 3), (reflectTour k (pathEdges L1), 1 / 3), (pathEdges L3, 1 / 3)],
      rfl, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e he
      apply edgeLoad_three_le_two_thirds
      have hE1 : pathEdges L1 =
          insert s(botV 1 (by omega), topV 1 (by omega))
            (insert s(botV 0 (by omega), botV (k - 1) (by omega))
              ({s(topV 0 (by omega), botV 0 (by omega))} ∪
                pathEdges (botSeg k 1 (k - 2) (by omega))) ∪
              pathEdges (topSeg k 1 (k - 3) (by omega))) := by
        change pathEdges (([topV 0 (by omega), botV 0 (by omega)] ++
          (botSeg k 1 (k - 2) (by omega)).reverse) ++ topSeg k 1 (k - 3) (by omega)) = _
        rw [pathEdges_append _ _ (by simp) (topSeg_ne_nil _),
          List.getLast_append_of_ne_nil _ (by simp [botSeg_ne_nil]),
          List.getLast_reverse, botSeg_head, topSeg_head,
          pathEdges_append _ _ (by simp) (by simp [botSeg_ne_nil]),
          List.head_reverse, botSeg_getLast, pathEdges_reverse]
        have h1k : (⟨1 + (k - 2), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [pathEdges, topV, botV, h1k]
      have hE3 : pathEdges L3 =
          insert s(topV (k - 3) (by omega), botV (k - 2) (by omega))
            (insert s(botV 0 (by omega), botV 1 (by omega))
              ({s(topV 0 (by omega), botV 0 (by omega))} ∪
                pathEdges (zigBT k 1 (k - 4) (by omega))) ∪
              {s(botV (k - 2) (by omega), botV (k - 1) (by omega)),
               s(botV (k - 1) (by omega), topV (k - 2) (by omega))}) := by
        change pathEdges (([topV 0 (by omega), botV 0 (by omega)] ++
          zigBT k 1 (k - 4) (by omega)) ++
          [botV (k - 2) (by omega), botV (k - 1) (by omega), topV (k - 2) (by omega)]) = _
        rw [pathEdges_append _ _ (by simp) (by simp),
          List.getLast_append_of_ne_nil _ (zigBT_ne_nil _), zigBT_getLast,
          pathEdges_append _ _ (by simp) (zigBT_ne_nil _), zigBT_head]
        have h1k : (⟨1 + (k - 4), by omega⟩ : Fin (k - 1)) = ⟨k - 3, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [pathEdges, topV, botV, h1k]
      have hnoR_L1 : ∀ i (h1 : i < k - 1) (h2 : i + 1 < k),
          s(topV i h1, botV (i + 1) h2) ∉ pathEdges L1 := by
        intro i h1 h2 hm
        rw [hE1] at hm
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hm
        rcases hm with h | ((h | h | hb) | ht)
        · simp [topV, botV, Fin.ext_iff] at h; omega
        · simp [topV, botV] at h
        · simp [topV, botV, Fin.ext_iff] at h
        · rcases mem_pathEdges_botSeg _ hb with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
        · rcases mem_pathEdges_topSeg _ ht with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
      rcases antiprism_edge_cases hk he with
        ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩ | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
      · -- top rail not in L3
        right; right; rw [hE3]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
        refine ⟨by simp [topV, botV],
          ⟨by simp [topV, botV], by simp [topV, botV], ?_⟩,
          by simp [topV, botV], by simp [topV, botV]⟩
        intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · -- bottom rail j: if j = 0 not in L1; if j = k - 2 not in σ(L1); else not in L3
        by_cases hj0 : j = 0
        · subst hj0; left; rw [hE1]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
          refine ⟨by simp [topV, botV],
            ⟨by simp [botV, Fin.ext_iff]; omega,
             by simp [topV, botV], ?_⟩, ?_⟩
          · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨j', _, _, hj', _, heq⟩
            simp [botV, Fin.ext_iff] at heq; omega
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
        · by_cases hjk : j = k - 2
          · subst hjk; right; left; rw [mem_reflectTour_iff, hE1]
            simp only [reflectEdge_mk, reflectV, Finset.mem_insert,
              Finset.mem_union, Finset.mem_singleton, not_or]
            refine ⟨by simp [topV, botV],
              ⟨by simp [botV, Fin.ext_iff]; omega,
               by simp [topV, botV], ?_⟩, ?_⟩
            · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨j', _, _, hj', _, heq⟩
              simp [botV, Fin.ext_iff] at heq; omega
            · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
              simp [topV] at heq
          · right; right; rw [hE3]
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
            refine ⟨by simp [topV, botV],
              ⟨by simp [botV, Fin.ext_iff]; omega,
               by simp [topV, botV], ?_⟩,
              by simp [botV, Fin.ext_iff]; omega,
              by simp [topV, botV]⟩
            intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
              simp [topV, botV] at heq
      · -- bottom wrap not in L3
        right; right; rw [hE3]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
        refine ⟨by simp [topV, botV],
          ⟨by simp [botV, Fin.ext_iff]; omega,
           by simp [topV, botV], ?_⟩,
          by simp [botV, Fin.ext_iff]; omega,
          by simp [topV, botV]⟩
        intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · -- left diag not in σ(L1)
        right; left; rw [mem_reflectTour_iff]
        have heq : reflectEdge k s(topV i h1, botV i h2) =
            s(topV (k - 2 - i) (by omega), botV ((k - 2 - i) + 1) (by omega)) := by
          simp [reflectEdge_mk, reflectV, topV, botV, Fin.ext_iff]; omega
        rw [heq]
        exact hnoR_L1 (k - 2 - i) (by omega) (by omega)
      · -- right diag not in L1
        left; exact hnoR_L1 i h1 h2

/-! ### 8.3 State `s13` (and `s24 = σ(s13)`) for ALL `k ≥ 3` -/

theorem antiprism_s13 (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 3 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .s13 t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 2 / 3) := by
  have hact : ∀ p : Fin 4, portActive .s13 p = true ↔ p = 0 ∨ p = 2 := fun p => by
    fin_cases p <;> decide
  by_cases hk3 : k = 3
  · subst hk3
    let u0 : StripVertex 3 := topV 0 (by decide)
    let u1 : StripVertex 3 := topV 1 (by decide)
    let w0 : StripVertex 3 := botV 0 (by decide)
    let w1 : StripVertex 3 := botV 1 (by decide)
    let w2 : StripVertex 3 := botV 2 (by decide)
    let L1 : List (StripVertex 3) := [u0, u1, w1, w0, w2]
    let L2 : List (StripVertex 3) := [u0, w0, w1, u1, w2]
    -- T3 = 4-cycle u0-u1-w2-w0-u0 plus path u0-w1-w2 (exact Wave 13C Table 3.1 witness!)
    let T3 : Finset (Sym2 (StripVertex 3)) :=
      pathEdges [u0, u1, w2, w0] ∪ insert s(w0, u0) (pathEdges [u0, w1, w2])
    have hcov3 : ∀ L : List (StripVertex 3), u0 ∈ L → u1 ∈ L → w0 ∈ L → w1 ∈ L → w2 ∈ L →
        ∀ v : StripVertex 3, v ∈ L := by
      intro L h0 h1 hw0 hw1 hw2 v
      rcases v with ⟨i, hi⟩ | ⟨j, hj⟩
      · interval_cases i <;> assumption
      · interval_cases j <;> assumption
    have hT1 : IsValidOpenTour 3 hk .s13 (pathEdges L1) :=
      valid_hamPath_twoPort hk (by decide) (by decide) hact L1 (by decide)
        (by simp [L1, u0, u1, w0, w1, w2, antiprismStrip, antiprismAdj])
        (hcov3 L1 (by simp [L1]) (by simp [L1]) (by simp [L1]) (by simp [L1]) (by simp [L1]))
        (by simp [L1]) rfl rfl
    have hT2 : IsValidOpenTour 3 hk .s13 (pathEdges L2) :=
      valid_hamPath_twoPort hk (by decide) (by decide) hact L2 (by decide)
        (by simp [L2, u0, u1, w0, w1, w2, antiprismStrip, antiprismAdj])
        (hcov3 L2 (by simp [L2]) (by simp [L2]) (by simp [L2]) (by simp [L2]) (by simp [L2]))
        (by simp [L2]) rfl rfl
    have hT3 : IsValidOpenTour 3 hk .s13 T3 := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        have hsub : T3 ⊆ (antiprismStrip 3 (by decide)).edgeFinset := by decide
        exact hsub he
      · intro v
        rcases v with i | j
        · fin_cases i
          · right; exact (by decide : edgeDeg T3 (Sum.inl 0) + stripPortDeg 3 (by decide) .s13 (Sum.inl 0) = 4)
          · left; exact (by decide : edgeDeg T3 (Sum.inl 1) + stripPortDeg 3 (by decide) .s13 (Sum.inl 1) = 2)
        · fin_cases j
          · left; exact (by decide : edgeDeg T3 (Sum.inr 0) + stripPortDeg 3 (by decide) .s13 (Sum.inr 0) = 2)
          · left; exact (by decide : edgeDeg T3 (Sum.inr 1) + stripPortDeg 3 (by decide) .s13 (Sum.inr 1) = 2)
          · right; exact (by decide : edgeDeg T3 (Sum.inr 2) + stripPortDeg 3 (by decide) .s13 (Sum.inr 2) = 4)
      · -- Connected via path [u0, w1, w2] and [u0, u1, w2, w0]
        have hall : ∀ v : StripVertex 3, EdgeReach T3 v u0 := by
          intro v
          rcases v with ⟨i, hi⟩ | ⟨j, hj⟩
          · interval_cases i
            · exact Relation.ReflTransGen.refl
            · exact edgeReach_mono Finset.subset_union_left
                (edgeReach_pathEdges (by simp [u1]) (by simp [u0]))
          · interval_cases j
            · exact edgeReach_mono Finset.subset_union_left
                (edgeReach_pathEdges (by simp [w0]) (by simp [u0]))
            · exact edgeReach_mono
                ((Finset.subset_insert _ _).trans Finset.subset_union_right)
                (edgeReach_pathEdges (by simp [w1]) (by simp [u0]))
            · exact edgeReach_mono Finset.subset_union_left
                (edgeReach_pathEdges (by simp [w2]) (by simp [u0]))
        intro x y; exact (hall x).trans (edgeReach_symm (hall y))
    refine ⟨[(pathEdges L1, 1 / 3), (pathEdges L2, 1 / 3), (T3, 1 / 3)],
      rfl, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e _
      apply edgeLoad_three_le_two_thirds
      by_contra h
      push Not at h
      have hmem : e ∈ pathEdges L1 ∩ (pathEdges L2 ∩ T3) :=
        Finset.mem_inter.mpr ⟨h.1, Finset.mem_inter.mpr ⟨h.2.1, h.2.2⟩⟩
      have hempty : pathEdges L1 ∩ (pathEdges L2 ∩ T3) = ∅ := by decide
      rw [hempty] at hmem
      exact Finset.notMem_empty e hmem
  · -- k ≥ 4: T1 (Ham path), T2 (Ham path + closing edge w_{k-2} w_{k-1}), T3 (Ham path)
    have hk4 : 4 ≤ k := by omega
    let L1 := topSeg k 0 (k - 2) (by omega) ++
      (botSeg k 0 (k - 2) (by omega)).reverse ++ [botV (k - 1) (by omega)]
    let P2 := [topV 0 (by omega), botV 0 (by omega), botV (k - 1) (by omega)] ++
      (topSeg k 1 (k - 3) (by omega)).reverse ++ botSeg k 1 (k - 3) (by omega)
    let closingEdge : Sym2 (StripVertex k) := s(botV (k - 2) (by omega), botV (k - 1) (by omega))
    let T2 := insert closingEdge (pathEdges P2)
    let L3 := [topV 0 (by omega), botV 0 (by omega)] ++
      zigBT k 1 (k - 3) (by omega) ++ [botV (k - 1) (by omega)]
    have hT1 : IsValidOpenTour k hk .s13 (pathEdges L1) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact L1 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨topSeg_nodup _, List.nodup_reverse.mpr (botSeg_nodup _), ?_⟩, by simp, ?_⟩
        · intro u hu v hv heq; subst heq
          rw [mem_topSeg_iff] at hu; rw [List.mem_reverse, mem_botSeg_iff] at hv
          rcases hu with ⟨_, rfl, _, _⟩; rcases hv with ⟨_, h, _, _⟩; cases h
        · intro u hu v hv heq; subst heq
          simp only [List.mem_singleton] at hv; subst hv
          simp only [List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff] at hu
          rcases hu with ⟨_, h, _, _⟩ | ⟨j, heq, _, hj⟩
          · simp [botV] at h
          · simp [botV, Fin.ext_iff] at heq; omega
      · have hch1 : (topSeg k 0 (k - 2) (by omega) ++
            (botSeg k 0 (k - 2) (by omega)).reverse).IsChain (antiprismStrip k hk).Adj := by
          refine isChain_append (topSeg_ne_nil _) (by simp [botSeg_ne_nil])
            (topSeg_chain hk _) (isChain_reverse_symm (fun h => (antiprismStrip k hk).symm.symm _ _ h) (botSeg_chain hk _)) ?_
          rw [topSeg_getLast, List.head_reverse, botSeg_getLast]
          simp [antiprismStrip, antiprismAdj]
        refine isChain_append (by simp [topSeg_ne_nil]) (by simp) hch1 (by simp) ?_
        rw [List.getLast_append_of_ne_nil _ (by simp [botSeg_ne_nil]),
          List.getLast_reverse, botSeg_head]
        simp [antiprismStrip, antiprismAdj]
      · intro v
        simp only [L1, List.mem_append, mem_topSeg_iff, List.mem_reverse, mem_botSeg_iff,
          List.mem_singleton]
        cases v with
        | inl i => left; left; exact ⟨i, rfl, Nat.zero_le _, by omega⟩
        | inr j =>
          by_cases hjk : j.val = k - 1
          · right; congr 1; ext; exact hjk
          · left; right; exact ⟨j, rfl, Nat.zero_le _, by omega⟩
      · simp only [L1, List.length_append, List.length_singleton]
        have := List.length_pos_of_ne_nil (topSeg_ne_nil (k := k) (a := 0) (n := k - 2) (by omega))
        omega
      · rw [List.head_append_of_ne_nil (by simp [topSeg_ne_nil]),
          List.head_append_of_ne_nil (topSeg_ne_nil _), topSeg_head]; rfl
      · simp [L1, stripPortVertex]
    have hP2_edges : pathEdges P2 =
        insert s(topV 1 (by omega), botV 1 (by omega))
          (insert s(botV (k - 1) (by omega), topV (k - 2) (by omega))
            ({s(topV 0 (by omega), botV 0 (by omega)),
              s(botV 0 (by omega), botV (k - 1) (by omega))} ∪
              pathEdges (topSeg k 1 (k - 3) (by omega))) ∪
            pathEdges (botSeg k 1 (k - 3) (by omega))) := by
      change pathEdges (([topV 0 (by omega), botV 0 (by omega), botV (k - 1) (by omega)] ++
        (topSeg k 1 (k - 3) (by omega)).reverse) ++ botSeg k 1 (k - 3) (by omega)) = _
      rw [pathEdges_append _ _ (by simp) (botSeg_ne_nil _),
        List.getLast_append_of_ne_nil _ (by simp [topSeg_ne_nil]),
        List.getLast_reverse, topSeg_head, botSeg_head,
        pathEdges_append _ _ (by simp) (by simp [topSeg_ne_nil]),
        List.head_reverse, topSeg_getLast, pathEdges_reverse]
      simp only [pathEdges, List.getLast_cons_cons, List.getLast_singleton]
      have h1k : (⟨1 + (k - 3), by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      congr 1; simp [topV, botV, h1k]
    have hclosing_notMem : closingEdge ∉ pathEdges P2 := by
      rw [hP2_edges]
      simp only [closingEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨by simp [topV, botV],
        ⟨by simp [topV, botV],
         ⟨by simp [topV, botV], by simp [botV, Fin.ext_iff]; omega⟩, ?_⟩, ?_⟩
      · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
        simp [topV, botV] at heq
      · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨j, _, _, _, hj2, heq⟩
        simp [botV, Fin.ext_iff] at heq; omega
    have hT2 : IsValidOpenTour k hk .s13 T2 := by
      have hP2_nd : P2.Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨by simp [topV, botV, Fin.ext_iff]; omega,
                 List.nodup_reverse.mpr (topSeg_nodup _), ?_⟩,
                botSeg_nodup _, ?_⟩
        · intro u hu v hv heq; subst heq
          rw [List.mem_reverse, mem_topSeg_iff] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hv with ⟨i, rfl, hi1, _⟩
          rcases hu with h | h | h
          · simp [topV, Fin.ext_iff] at h; omega
          · simp [botV] at h
          · simp [botV] at h
        · intro u hu v hv heq; subst heq
          rw [mem_botSeg_iff] at hv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_reverse, mem_topSeg_iff] at hu
          rcases hv with ⟨j, rfl, hj1, hj2⟩
          rcases hu with (h | h | h) | ⟨_, h, _, _⟩
          · simp [topV] at h
          · simp [botV, Fin.ext_iff] at h; omega
          · simp [botV, Fin.ext_iff] at h; omega
          · cases h
      have hP2_ch : P2.IsChain (antiprismStrip k hk).Adj := by
        have hch1 : ([topV 0 (by omega), botV 0 (by omega), botV (k - 1) (by omega)] ++
            (topSeg k 1 (k - 3) (by omega)).reverse).IsChain (antiprismStrip k hk).Adj := by
          refine isChain_append (by simp) (by simp [topSeg_ne_nil])
            (by simp [antiprismStrip, antiprismAdj])
            (isChain_reverse_symm (fun h => (antiprismStrip k hk).symm.symm _ _ h) (topSeg_chain hk _)) ?_
          rw [List.head_reverse, topSeg_getLast]; simp [antiprismStrip, antiprismAdj]; omega
        refine isChain_append (by simp) (botSeg_ne_nil _) hch1 (botSeg_chain hk _) ?_
        rw [List.getLast_append_of_ne_nil _ (by simp [topSeg_ne_nil]),
          List.getLast_reverse, topSeg_head, botSeg_head]
        simp [antiprismStrip, antiprismAdj]
      have hP2_cov : ∀ v : StripVertex k, v ∈ P2 := by
        intro v
        simp only [P2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_reverse, mem_topSeg_iff, mem_botSeg_iff]
        cases v with
        | inl i =>
          by_cases h0 : i.val = 0
          · left; left; left; congr 1; ext; exact h0
          · left; right; exact ⟨i, rfl, by omega, by omega⟩
        | inr j =>
          by_cases h0 : j.val = 0
          · left; left; right; left; congr 1; ext; exact h0
          · by_cases hk1 : j.val = k - 1
            · left; left; right; right; congr 1; ext; exact hk1
            · right; exact ⟨j, rfl, by omega, by omega⟩
      have hP2_len : 2 ≤ P2.length := by simp [P2]
      have hP2_head : P2.head (by intro h; simp [h] at hP2_len) = topV 0 (by omega) := rfl
      have hP2_last : P2.getLast (by intro h; simp [h] at hP2_len) = botV (k - 2) (by omega) := by
        rw [List.getLast_append_of_ne_nil _ (botSeg_ne_nil _), botSeg_getLast]
        simp only [botV, Sum.inr.injEq, Fin.ext_iff]; omega
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp only [T2, Finset.mem_insert] at he
        rcases he with rfl | hrest
        · rw [SimpleGraph.mem_edgeFinset]; simp [closingEdge, antiprismStrip, antiprismAdj]; omega
        · exact pathEdges_subset_of_chain hP2_ch e hrest
      · intro v
        rw [edgeDeg_insert_of_notMem hclosing_notMem v,
          edgeDeg_pathEdges P2 hP2_nd hP2_len v,
          stripPortDeg_eq_twoPort hk (by decide) hact v, hP2_head, hP2_last]
        simp only [hP2_cov v, ↓reduceIte, closingEdge, Sym2.mem_iff,
          stripPortVertex_0, stripPortVertex_2]
        by_cases hv1 : v = topV 0 (by omega)
        · left; subst hv1; simp [topV, botV]
        · by_cases hv2 : v = botV (k - 2) (by omega)
          · left; subst hv2; simp [topV, botV, Fin.ext_iff]; omega
          · by_cases hv3 : v = botV (k - 1) (by omega)
            · right; subst hv3; simp [topV, botV, Fin.ext_iff]; split_ifs <;> omega
            · left; simp [hv1, hv2, hv3]
      · intro u v
        exact edgeReach_mono (Finset.subset_insert _ _) (edgeReach_pathEdges (hP2_cov u) (hP2_cov v))
    have hT3 : IsValidOpenTour k hk .s13 (pathEdges L3) := by
      refine valid_hamPath_twoPort hk (by decide) (by decide) hact L3 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨by simp [topV, botV], zigBT_nodup _, ?_⟩, by simp, ?_⟩
        · intro u hu v hv heq; subst heq
          rw [mem_zigBT_iff] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hv with ⟨i, rfl, hi1, _⟩ | ⟨j, rfl, hj1, _⟩ <;>
            (rcases hu with h | h <;> simp [topV, botV, Fin.ext_iff] at h; omega)
        · intro u hu v hv heq; subst heq
          simp only [List.mem_singleton] at hv; subst hv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_zigBT_iff] at hu
          rcases hu with (h | h) | (⟨_, h, _, _⟩ | ⟨j, heq, _, hj2⟩)
          · simp [topV, botV] at h
          · simp [botV, Fin.ext_iff] at h; omega
          · simp [botV] at h
          · simp [botV, Fin.ext_iff] at heq; omega
      · have hch1 : ([topV 0 (by omega), botV 0 (by omega)] ++
            zigBT k 1 (k - 3) (by omega)).IsChain (antiprismStrip k hk).Adj := by
          refine isChain_append (by simp) (zigBT_ne_nil _)
            (by simp [antiprismStrip, antiprismAdj]) (zigBT_chain hk _) ?_
          rw [zigBT_head]; simp [antiprismStrip, antiprismAdj]
        refine isChain_append (by simp) (by simp) hch1 (by simp) ?_
        rw [List.getLast_append_of_ne_nil _ (zigBT_ne_nil _), zigBT_getLast]
        simp [antiprismStrip, antiprismAdj]; omega
      · intro v
        simp only [L3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_zigBT_iff]
        cases v with
        | inl i =>
          by_cases h0 : i.val = 0
          · left; left; left; congr 1; ext; exact h0
          · left; right; left; exact ⟨i, rfl, by omega, by omega⟩
        | inr j =>
          by_cases h0 : j.val = 0
          · left; left; right; congr 1; ext; exact h0
          · by_cases hk1 : j.val = k - 1
            · right; congr 1; ext; exact hk1
            · left; right; right; exact ⟨j, rfl, by omega, by omega⟩
      · simp [L3]
      · simp [L3, stripPortVertex]
      · simp [L3, stripPortVertex]
    refine ⟨[(pathEdges L1, 1 / 3), (T2, 1 / 3), (pathEdges L3, 1 / 3)],
      rfl, ?_, by norm_num, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by assumption⟩
    · intro e he
      apply edgeLoad_three_le_two_thirds
      have hE1 : pathEdges L1 =
          insert s(botV 0 (by omega), botV (k - 1) (by omega))
            (insert s(topV (k - 2) (by omega), botV (k - 2) (by omega))
              (pathEdges (topSeg k 0 (k - 2) (by omega)) ∪
                pathEdges (botSeg k 0 (k - 2) (by omega)))) := by
        dsimp [L1]
        rw [pathEdges_append _ _ (by simp [topSeg_ne_nil]) (by simp),
          List.getLast_append_of_ne_nil _ (by simp [botSeg_ne_nil]),
          List.getLast_reverse, botSeg_head,
          pathEdges_append _ _ (topSeg_ne_nil _) (by simp [botSeg_ne_nil]),
          topSeg_getLast, List.head_reverse, botSeg_getLast, pathEdges_reverse]
        simp [pathEdges, topV, botV]
      have hE3 : pathEdges L3 =
          insert s(topV (k - 2) (by omega), botV (k - 1) (by omega))
            (insert s(botV 0 (by omega), botV 1 (by omega))
              ({s(topV 0 (by omega), botV 0 (by omega))} ∪
                pathEdges (zigBT k 1 (k - 3) (by omega)))) := by
        change pathEdges (([topV 0 (by omega), botV 0 (by omega)] ++
          zigBT k 1 (k - 3) (by omega)) ++ [botV (k - 1) (by omega)]) = _
        rw [pathEdges_append _ _ (by simp) (by simp),
          List.getLast_append_of_ne_nil _ (zigBT_ne_nil _), zigBT_getLast,
          pathEdges_append _ _ (by simp) (zigBT_ne_nil _), zigBT_head]
        have h1k : (⟨1 + (k - 3), by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [pathEdges, topV, botV, h1k]
      rcases antiprism_edge_cases hk he with
        ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩ | rfl | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
      · -- top rail not in L3
        right; right; rw [hE3]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
        refine ⟨by simp [topV, botV], by simp [topV, botV],
          by simp [topV, botV], ?_⟩
        intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · -- bottom rail j: if j = 0 not in T2; if j ≥ 1 not in L3
        by_cases hj0 : j = 0
        · subst hj0; right; left; dsimp [T2]; rw [hP2_edges]
          simp only [closingEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
          refine ⟨by simp [botV, Fin.ext_iff]; omega,
            by simp [topV, botV],
            ⟨by simp [topV, botV],
             ⟨by simp [topV, botV], by simp [botV, Fin.ext_iff]; omega⟩, ?_⟩, ?_⟩
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
          · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨j', _, _, hj', _, heq⟩
            simp [botV, Fin.ext_iff] at heq; omega
        · right; right; rw [hE3]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
          refine ⟨by simp [topV, botV],
            by simp [botV, Fin.ext_iff]; omega,
            by simp [topV, botV], ?_⟩
          intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
            simp [topV, botV] at heq
      · -- bottom wrap not in L3
        right; right; rw [hE3]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
        refine ⟨by simp [topV, botV],
          by simp [botV, Fin.ext_iff]; omega,
          by simp [topV, botV], ?_⟩
        intro hm; rcases mem_pathEdges_zigBT _ hm with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ <;>
          simp [topV, botV] at heq
      · -- left diag i: if i = k - 2 not in T2; else not in L1
        by_cases hik : i = k - 2
        · subst hik; right; left; dsimp [T2]; rw [hP2_edges]
          simp only [closingEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
          refine ⟨by simp [topV, botV],
            by simp [topV, botV, Fin.ext_iff]; omega,
            ⟨by simp [topV, botV, Fin.ext_iff]; omega,
             ⟨by simp [topV, botV, Fin.ext_iff]; omega,
              by simp [topV, botV]⟩, ?_⟩, ?_⟩
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
          · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
        · left; rw [hE1]
          simp only [Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨by simp [topV, botV],
            by simp [topV, botV, Fin.ext_iff]; omega, ?_, ?_⟩
          · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
          · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
            simp [topV, botV] at heq
      · -- right diag not in L1
        left; rw [hE1]
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        refine ⟨by simp [topV, botV],
          by simp [topV, botV, Fin.ext_iff]; omega, ?_, ?_⟩
        · intro hm; rcases mem_pathEdges_topSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq
        · intro hm; rcases mem_pathEdges_botSeg _ hm with ⟨_, _, _, _, _, heq⟩
          simp [topV, botV] at heq

/-! ## 9. Headline Theorem 4: Infinite Full-Simplex Antiprism Theorem (`P_{A_k - v}^{open}(1/3) = Δ_9`) -/

/-- **Wave 14A Theorem 1 (Infinite Full-Simplex Antiprism Theorem — Pure States):**
For **every** `k ≥ 3` and **every** boundary state `s : BoundaryState`, there exists a finite
rational probability distribution `tours` of length `≤ 4` supported on valid open binary tours
`IsValidOpenTour k hk s` of `antiprismStrip k hk` such that every internal edge of
`antiprismStrip k hk` has total load `≤ 2/3`. -/
theorem antiprism_full_simplex (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length ≤ 4 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk s t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 2 / 3) := by
  cases s with
  | P1 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_P1_half k hk
    exact ⟨tours, by omega, hval, hsum, fun e he => (hload e he).trans (by norm_num)⟩
  | J =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_J_exact_half k hk
    exact ⟨tours, by omega, hval, hsum, fun e he => by rw [hload e he]; norm_num⟩
  | P2 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_P2 k hk
    exact ⟨tours, by omega, hval, hsum, hload⟩
  | s14 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_s14 k hk
    exact ⟨tours, by omega, hval, hsum, hload⟩
  | s23 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_s14 k hk
    refine ⟨tours.map (fun t => (reflectTour k t.1, t.2)), by simp [hlen], ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨t', ht', rfl⟩
      exact ⟨(hval t' ht').1, isValidOpenTour_reflect hk (hval t' ht').2⟩
    · simpa [List.map_map, Function.comp_def] using hsum
    · intro e he
      rw [edgeLoad_reflectTour]
      exact hload _ ((reflect_mem_edgeFinset hk e).mpr he)
  | s12 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_s12 k hk
    exact ⟨tours, by omega, hval, hsum, hload⟩
  | s34 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_s34 k hk
    exact ⟨tours, by omega, hval, hsum, hload⟩
  | s13 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_s13 k hk
    exact ⟨tours, by omega, hval, hsum, hload⟩
  | s24 =>
    obtain ⟨tours, hlen, hval, hsum, hload⟩ := antiprism_s13 k hk
    refine ⟨tours.map (fun t => (reflectTour k t.1, t.2)), by simp [hlen], ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨t', ht', rfl⟩
      exact ⟨(hval t' ht').1, isValidOpenTour_reflect hk (hval t' ht').2⟩
    · simpa [List.map_map, Function.comp_def] using hsum
    · intro e he
      rw [edgeLoad_reflectTour]
      exact hload _ ((reflect_mem_edgeFinset hk e).mpr he)

/-! ### Full Convex Polytope Corollary: `P_{A_k - v}^{open}(1/3) = Δ_9` -/

/-- Boundary-state marginal of a joint `(state, tour, weight)` distribution on `antiprismStrip k`. -/
def stripStateMass {k : ℕ}
    (dist : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ)) (s : BoundaryState) : ℚ :=
  ((dist.filter fun t => t.1 == s).map fun t => t.2.2).sum

/-- Internal edge load of a joint `(state, tour, weight)` distribution on `antiprismStrip k`. -/
def stripEdgeLoad {k : ℕ}
    (dist : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ))
    (e : Sym2 (StripVertex k)) : ℚ :=
  ((dist.filter fun t => decide (e ∈ t.2.1)).map fun t => t.2.2).sum

private theorem stripStateMass_append {k : ℕ}
    (l₁ l₂ : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ)) (s : BoundaryState) :
    stripStateMass (l₁ ++ l₂) s = stripStateMass l₁ s + stripStateMass l₂ s := by
  simp [stripStateMass, List.filter_append, List.map_append, List.sum_append]

private theorem stripEdgeLoad_append {k : ℕ}
    (l₁ l₂ : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ))
    (e : Sym2 (StripVertex k)) :
    stripEdgeLoad (l₁ ++ l₂) e = stripEdgeLoad l₁ e + stripEdgeLoad l₂ e := by
  simp [stripEdgeLoad, List.filter_append, List.map_append, List.sum_append]

private theorem sum_map_mul_left {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ tl ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, mul_add]

/-- **Full-Simplex Corollary (`P_{A_k - v}^{open}(1/3) = Δ_9` for ALL `k ≥ 3`):**
For every `k ≥ 3` and **every** boundary-state probability law `μ : BoundaryState → ℚ`,
there exists a finite open-tour distribution on `antiprismStrip k hk` realizing exact marginal
`μ s` for every `s : BoundaryState` and internal edge load `≤ 2/3` on every internal edge. -/
theorem antiprism_full_simplex_convex (k : ℕ) (hk : 3 ≤ k)
    (μ : BoundaryState → ℚ) (hμ : IsProbLaw μ) :
    ∃ dist : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ),
      (∀ t ∈ dist, 0 ≤ t.2.2 ∧ IsValidOpenTour k hk t.1 t.2.1) ∧
      (∀ s : BoundaryState, stripStateMass dist s = μ s) ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, stripEdgeLoad dist e ≤ 2 / 3) := by
  choose tours hlen hvalid hsum hload using antiprism_full_simplex k hk
  let piece (s : BoundaryState) : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ) :=
    (tours s).map fun t => (s, t.1, μ s * t.2)
  let dist :=
    piece .s12 ++ piece .s23 ++ piece .s34 ++ piece .s14 ++ piece .s13 ++
    piece .s24 ++ piece .J ++ piece .P1 ++ piece .P2
  have hpiece_valid : ∀ s, ∀ t ∈ piece s, 0 ≤ t.2.2 ∧ IsValidOpenTour k hk t.1 t.2.1 := by
    intro s t ht
    rcases List.mem_map.mp ht with ⟨t', ht', rfl⟩
    exact ⟨mul_nonneg (hμ.1 s) (hvalid s t' ht').1, (hvalid s t' ht').2⟩
  have hpiece_mass : ∀ s s', stripStateMass (piece s) s' = if s = s' then μ s else 0 := by
    intro s s'
    unfold stripStateMass piece
    rw [List.filter_map]
    by_cases hss : s = s'
    · subst hss
      simp only [Function.comp_def, beq_self_eq_true, List.filter_true, List.map_map, ↓reduceIte]
      change ((tours s).map fun t => μ s * t.2).sum = μ s
      rw [sum_map_mul_left, hsum s, mul_one]
    · have hbeq : (s == s') = false := beq_false_of_ne hss
      simp [Function.comp_def, hbeq, hss]
  have hpiece_load : ∀ s e, stripEdgeLoad (piece s) e = μ s * edgeLoad (tours s) e := by
    intro s e
    unfold stripEdgeLoad edgeLoad piece
    rw [List.filter_map, List.map_map]
    exact sum_map_mul_left _ (μ s) Prod.snd
  refine ⟨dist, ?_, ?_, ?_⟩
  · intro t ht
    simp only [dist, List.mem_append] at ht
    rcases ht with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> exact hpiece_valid _ t h
  · intro s
    simp only [dist, stripStateMass_append, hpiece_mass]
    cases s <;> simp
  · intro e he
    simp only [dist, stripEdgeLoad_append, hpiece_load]
    have hle : ∀ s : BoundaryState, μ s * edgeLoad (tours s) e ≤ μ s * (2 / 3) := fun s =>
      mul_le_mul_of_nonneg_left (hload s e he) (hμ.1 s)
    have htot := hμ.2
    rw [sum_boundaryState] at htot
    linarith [hle .s12, hle .s23, hle .s34, hle .s14, hle .s13, hle .s24, hle .J, hle .P1, hle .P2]

end TSP.Wave17
