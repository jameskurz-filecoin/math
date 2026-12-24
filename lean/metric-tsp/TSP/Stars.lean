module
public import TSP.Interfaces
@[expose] public section
noncomputable section
namespace TSP.Graph
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E)

def outside (v : V) (e : E) := (G.starAt v).erase e

/-- Degree cuts rule out parallel edges. In particular the two outside
stars are disjoint and their union is exactly the two-vertex cut. -/
theorem stars (g : G.DegreeCut) (n : 5 ≤ Fintype.card V) (e : E) :
    Disjoint (G.outside (G.a e) e) (G.outside (G.b e) e) ∧
    G.outside (G.a e) e ∪ G.outside (G.b e) e = G.cut {G.a e,G.b e} := by
  let S : Finset V := {G.a e,G.b e}
  have hs : S.card = 2 := by simp [S,G.loopless e]
  have hpr : Proper S := ⟨card_pos.mp (by omega),fun h => by rw [h,card_univ] at hs; omega⟩
  have hc := g.large S hpr
    (fun v h => by rw [h,card_singleton] at hs; omega)
    (fun v h => by rw [h,card_compl,card_singleton] at hs; omega)
  have hq := g.regular
  unfold Quartic at hq
  have hd := G.handshake S (fun _ => 1)
  simp [deg,hq,hs] at hd
  have hi : (G.inside S).card ≤ 1 := by
    have hc' : (6:ℝ) ≤ (G.cut S).card := by exact_mod_cast hc
    exact_mod_cast (show ((G.inside S).card : ℝ) ≤ 1 by linarith)
  have he : e ∈ G.inside S := by simp [inside,S]
  have hu (i : E) (h : i ∈ G.starAt (G.a e)) (h' : i ∈ G.starAt (G.b e)) : i = e := by
    have hm : i ∈ G.inside S := by
      rw [G.mem_star] at h h'
      simp [inside,S]; grind [loopless]
    exact card_le_one.mp hi i hm e he
  constructor
  · rw [disjoint_left]
    intro i h h'
    exact (mem_erase.mp h).1 (hu i (mem_erase.mp h).2 (mem_erase.mp h').2)
  · ext i
    specialize hu i
    simp only [outside,mem_union,mem_erase,mem_star,cut,mem_filter,mem_univ,true_and,
      mem_insert,mem_singleton] at hu ⊢
    grind [loopless]

omit [Fintype V] in
private theorem unmatched {M : Finset E} (hm : ∀ v, G.deg (bit M) v ≤ 1)
    {v : V} {e i : E} (he : e ∈ M) (hv : e ∈ G.starAt v) (hi : i ∈ G.outside v e) :
    i ∉ M := by
  intro h
  have ht := hm v
  unfold deg bit at ht
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ht
  norm_cast at ht
  obtain ⟨hne,hv'⟩ := mem_erase.mp hi
  exact hne (card_le_one.mp ht i (mem_filter.mpr ⟨hv',h⟩) e (mem_filter.mpr ⟨hv,he⟩))

omit [Fintype V] in
private theorem shifted {T : Finset E} {e : E} (he : e ∈ T) {v : V} (hv : e ∈ G.starAt v) :
    G.sign T v = paritySign (G.outside v e) T := by
  have h : G.outside v e ∩ T = (G.starAt v ∩ T).erase e := by
    ext i; simp [outside]
  have h1 := card_erase_add_one (mem_inter.mpr ⟨hv,he⟩)
  unfold sign paritySign
  rw [h]
  simp only [Nat.odd_iff]
  split_ifs <;> first | rfl | omega

/-- Unit marginal forces membership on every outcome of positive weight. -/
private theorem forced {P : Law G.Trees} {e : E} (ht : P.avg (fun t => bit t.val e) = 1)
    {f g : G.Trees → ℝ} (h : ∀ t, e ∈ t.val → f t = g t) : P.avg f = P.avg g := by
  apply sum_congr rfl
  intro t ht'
  by_cases he : e ∈ t.val
  · rw [h t he]
  have hn (u : G.Trees) (_ : u ∈ P.support) : 0 ≤ P.w u * (1-bit u.val e) := by
    apply mul_nonneg (P.nn u)
    unfold bit; split <;> norm_num
  have hz : P.avg (fun u => 1 - bit u.val e) = 0 := by rw [P.sub,P.const,ht,sub_self]
  have h0 := (sum_eq_zero_iff_of_nonneg hn).mp hz t ht'
  simp [bit,he] at h0
  simp [h0]

theorem current_of_transfer (z : Rates (Fintype.card V)) (g : G.DegreeCut)
    {M : Finset E} (hm : G.Matching z M) {P : Law G.Trees}
    (ht : ∀ i, P.avg (fun t => bit t.val i) = mix z.s M i)
    (hp : G.Transfer (mix z.s M) P) (e : E) (he : e ∈ M) : G.Current P e z.d := by
  have hn : 5 ≤ Fintype.card V := by exact_mod_cast z.size
  obtain ⟨hdis,hu⟩ := G.stars g hn e
  have ha : e ∈ G.starAt (G.a e) := (G.mem_star _ _).mpr (.inl rfl)
  have hb : e ∈ G.starAt (G.b e) := (G.mem_star _ _).mpr (.inr rfl)
  have h3 (v) (hv : e ∈ G.starAt v) : (G.outside v e).card = 3 := by
    rw [outside,card_erase_of_mem hv,g.regular]
  have hr : ∀ i ∈ G.outside (G.a e) e ∪ G.outside (G.b e) e, mix z.s M i = z.s := by
    intro i hi
    have h : i ∉ M := (mem_union.mp hi).elim
      (G.unmatched hm.2 he ha) (G.unmatched hm.2 he hb)
    simp [mix,bit,h]
  obtain ⟨K,hk,hd,hc,h1,h2,h12⟩ := hp _ _ _ (h3 _ ha) (h3 _ hb) hdis hr
  have ht' : P.avg (fun t => bit t.val e) = 1 := by rw [ht]; simp [mix,bit,he]
  rw [hu] at hc
  exact ⟨K,hk,fun i => by rw [hd,Rates.d]; ring,hc,
    (G.forced ht' fun _ h => G.shifted h ha).trans h1,
    (G.forced ht' fun _ h => G.shifted h hb).trans h2,
    (G.forced ht' fun _ h => congrArg₂ (· * ·) (G.shifted h ha) (G.shifted h hb)).trans h12⟩
end TSP.Graph
