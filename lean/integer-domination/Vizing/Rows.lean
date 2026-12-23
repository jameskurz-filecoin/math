module

public import Vizing.Product
public import Vizing.Scalar

/-! Uncovered columns and residual mass after removing the first unit of every
positive entry of a packed row. The packing controls how much demand can be lost. -/

@[expose] public section

namespace Vizing
open Finset
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}

def Cap (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) :=
  ∀ v, ∑ u ∈ closedNbhd G v, w u ≤ 60

def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :=
  ∀ w, Cap G w → 1000 * ∑ v, w v ≤ 60 * r * gamma G

def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : ℕ) :=
  ∀ v, (closedNbhd G v ∩ U).card ≤ i

def Small (G : SimpleGraph V) [DecidableRel G.Adj] (_ : Bool) := Bound G 367

lemma sparse_bound {r i : ℕ} (h : Bound G r) {U : Finset V}
    (hu : Sparse G U i) (c : ℕ) (hc : c*i = 60) :
    1000 * (c * U.card) ≤ 60 * r * gamma G := by
  let w := fun v => if v ∈ U then c else 0
  have hw : Cap G w := by
    intro v
    unfold w
    rw [← sum_filter, show (closedNbhd G v).filter (fun u => u ∈ U) = closedNbhd G v ∩ U by ext; simp, sum_const, smul_eq_mul, mul_comm]
    exact (Nat.mul_le_mul_left c (hu v)).trans hc.le
  simpa [w, ← sum_filter, mul_comm c] using h w hw

lemma bound_two {r : ℕ} (h : Bound G r) : 1000*rho2 G ≤ 2*r*gamma G := by
  obtain ⟨w,hw,he⟩ := twoMax G univ
  have hc : Cap G (fun v => 30*w v) := by
    intro v
    rw [← mul_sum]
    have := hw.1 v
    omega
  have hh := h _ hc
  rw [← mul_sum, he] at hh
  unfold rho2
  linarith

lemma peel (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) (U : Finset V) :
    ∃ T, T ⊆ U ∧ Sparse G T i ∧ (i+1)*gammaSet G U + T.card ≤ U.card + (i+1)*gammaSet G T := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : Sparse G U i
    · exact ⟨U,Subset.rfl,hu,by omega⟩
    unfold Sparse at hu
    push Not at hu
    obtain ⟨v,hv⟩ := hu
    let A := closedNbhd G v ∩ U
    have hsub : A ⊆ U := inter_subset_right
    have he := card_sdiff_add_card_eq_card hsub
    change i < A.card at hv
    obtain ⟨T,ts,ht,hh⟩ := ih (U \ A) (ssubset_iff_of_subset (sdiff_subset (t := A)) |>.mpr
      (by obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
          exact ⟨u,hsub hu,fun h => (mem_sdiff.mp h).2 hu⟩))
    obtain ⟨S,hs,es⟩ := exists_min_cover G (U \ A)
    have hcov : Covers G (insert v S) U := by
      intro u hu
      by_cases ha : u ∈ A
      · exact mem_closedNbhdSet.mpr ⟨v,mem_insert_self _ _,(mem_inter.mp ha).1⟩
      obtain ⟨x,hx,he⟩ := mem_closedNbhdSet.mp (hs (mem_sdiff.mpr ⟨hu,ha⟩))
      exact mem_closedNbhdSet.mpr ⟨x,mem_insert_of_mem hx,he⟩
    have hl := (gammaSet_le_card hcov).trans (card_insert_le _ _)
    rw [es] at hl
    exact ⟨T,ts.trans sdiff_subset,ht,by nlinarith [Nat.mul_le_mul_left (i+1) hl]⟩

lemma higher {r : ℕ} (h : Bound G r) (U : Finset V) :
    3000*gammaSet G U ≤ 1000*U.card + 2*r*gamma G ∧
    12000*gammaSet G U ≤ 3000*U.card + 11*r*gamma G ∧
    60000*gammaSet G U ≤ 10000*U.card + 77*r*gamma G := by
  have h3 (T : Finset V) : 3000*gammaSet G T ≤ 1000*T.card + 2*r*gamma G := by
    linarith! [three_mul_gammaSet_le G T, rho2Set_mono G (subset_univ T), bound_two h]
  have h4 (T : Finset V) : 12000*gammaSet G T ≤ 3000*T.card + 11*r*gamma G := by
    obtain ⟨D,_,hd,he⟩ := peel G 3 T
    linarith [h3 D,sparse_bound h hd 20 rfl]
  refine ⟨h3 U,h4 U,?_⟩
  obtain ⟨T,_,ht,et⟩ := peel G 5 U
  obtain ⟨D,_,hd,ed⟩ := peel G 4 T
  linarith [h4 D,sparse_bound h hd 15 rfl,sparse_bound h ht 12 rfl]

lemma extend (H : SimpleGraph W) [DecidableRel H.Adj] (C : Finset W) :
    gamma H ≤ C.card + gammaSet H (misses H C) := by
  let U := misses H C
  obtain ⟨S,hS,e⟩ := exists_min_cover H U
  have hc : Covers H (C ∪ S) univ := by
    intro h hh
    by_cases he : h ∈ closedNbhdSet H C
    · obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp he
      exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ hv,hv'⟩
    obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp (hS (mem_sdiff.mpr ⟨hh,he⟩))
    exact mem_closedNbhdSet.mpr ⟨v,mem_union_right _ hv,hv'⟩
  have he : gamma H ≤ C.card + S.card := (gammaSet_le_card hc).trans (card_union_le _ _)
  rwa [e] at he

lemma seventh {r : ℕ} (h : Bound G r) (U : Finset V) :
    840000*gammaSet G U ≤ 120000*U.card + 1198*r*gamma G := by
  obtain ⟨D,_,hd,he⟩ := peel G 6 U
  linarith [(higher h D).2.2,sparse_bound h hd 10 rfl]

lemma layer {b : Bool} (hs : Small H b) (C : Finset W) :
    let m := (misses H C).card
    let n := gamma H
    n ≤ C.card + m ∧
    1633*n ≤ 2000*C.card + 1000*m ∧
    2266*n ≤ 3000*C.card + 1000*m ∧
    265*n ≤ 400*C.card + 100*m ∧
    base b*n ≤ 700*C.card + 100*m := by
  have he := extend H C
  have h0 := gammaSet_le_card (covers_self H (misses H C))
  obtain ⟨T,_,ht,hp⟩ := peel H 1 (misses H C)
  have ht0 := gammaSet_le_card (covers_self H T)
  unfold Small at hs
  obtain ⟨h3,h4,h6⟩ := higher hs (misses H C)
  have hh := sparse_bound hs ht 60 rfl
  have h7 := seventh hs (misses H C)
  unfold base
  omega

def remF (F : V × W → ℕ) (w : V → ℕ) (g : V) (h : W) :=
  F (g,h) - if w g = 0 then 0 else 1
def mass (F : V × W → ℕ) (g : V) := ∑ h, F (g,h)
def rest (F : V × W → ℕ) (w : V → ℕ) (g : V) := ∑ h, remF F w g h
def flag (w : V → ℕ) (g : V) : ℕ := if w g = 0 then 0 else 1

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
lemma rest_eq (F : V × W → ℕ) (w : V → ℕ) (g : V) :
    rest F w g + (if w g = 0 then 0 else (supp F g).card) = mass F g := by
  unfold rest mass supp
  rw [card_filter]
  by_cases h : w g = 0
  · simp [remF,h]
  rw [ite_eq_right h, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [remF, ite_eq_right h]
  split <;> omega

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
lemma mass_ge (F : V × W → ℕ) (g : V) : (supp F g).card ≤ mass F g := by
  unfold supp mass
  rw [card_filter]
  exact sum_le_sum fun i _ => by split <;> omega

def near (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (g : V) :=
  ∑ u ∈ (closedNbhd G g).erase g, flag w u

lemma near_le (hw : IsTwoPacking G w) (g : V) : near G w g + w g ≤ 2 := by
  apply le_trans _ (hw g)
  rw [← sum_erase_add _ _ (self_mem_closedNbhd G g)]
  exact Nat.add_le_add_right (sum_le_sum fun u _ => by unfold flag; split <;> omega) _

lemma rem_miss (hf : Good G H F) (w : V → ℕ) (g : V) {h : W}
    (hh : h ∈ misses H (supp F g)) :
    4 - near G w g ≤ ∑ u ∈ (closedNbhd G g).erase g, remF F w u h := by
  rw [Nat.sub_le_iff_le_add, near, ← sum_add_distrib]
  apply (hf.miss hh).trans
  exact sum_le_sum fun u _ => by unfold flag remF; omega

lemma rem_total (hf : Good G H F) (w : V → ℕ) (g : V) :
    (4 - near G w g) * (misses H (supp F g)).card ≤
      ∑ u ∈ (closedNbhd G g).erase g, rest F w u := by
  calc
    _ = ∑ _h ∈ misses H (supp F g), (4 - near G w g) := by simp [Nat.mul_comm]
    _ ≤ ∑ h ∈ misses H (supp F g), ∑ u ∈ (closedNbhd G g).erase g, remF F w u h :=
      sum_le_sum fun _ hh => rem_miss hf w g hh
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun u _ => sum_le_sum_of_subset (subset_univ _)

end
end Vizing
