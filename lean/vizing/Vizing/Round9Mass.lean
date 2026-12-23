module

public import Vizing.Round9Data
public import Vizing.Round9Rows

@[expose] public section

namespace Vizing.VizingData
open Vizing.Round9
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (d : VizingData G H (3503/5000))

def deficit := (∑ h ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h).card : ℝ))) / (d.m*d.n)
def reserve := d.KVal - d.deficit
def bd := (∑ h ∈ d.PH, ((d.R h ∩ d.BG).card : ℝ)) / (d.m*d.n)
def core := max 0 (d.vVal - d.y*d.zVal - d.reserve + d.VVal - d.x*d.ZVal - d.swap.reserve - d.Q0)
def pt : Point := ⟨d.x,d.y,d.lVal,d.kVal,d.LVal,d.KVal,d.zVal,d.ZVal,d.Eval,
  d.vVal,d.VVal,d.wVal,d.WVal,d.swap.reserve,d.reserve,d.slack,d.Q0,d.bd,d.swap.bd,d.core⟩

lemma twice : d.swap.swap = d := by
  cases d
  simp [swap, image_image, Function.comp_def]

lemma swap_Q : d.swap.Q0 = d.Q0 := by
  unfold Q0
  change (((d.D.image Prod.swap).filter (fun p => p.1 ∈ d.WH ∧ p.2 ∈ d.WG)).card : ℝ) /
    (d.n*d.m) = _
  rw [card_filter_swap, mul_comm d.n]
  simp [and_comm]

lemma swap_slack : d.swap.slack = d.slack := by
  unfold slack pi eG eH
  rw [d.swap_Q, d.swap_W0, d.swap_w0, d.swap_x, d.swap_y, d.swap_zVal, d.swap_ZVal]
  ring

lemma swap_core : d.swap.core = d.core := by
  unfold core
  rw [d.twice,d.swap_Q,d.swap_vVal,d.swap_VVal,d.swap_x,d.swap_y,d.swap_zVal,d.swap_ZVal]
  congr 1
  ring

lemma swap_pt : d.swap.pt = d.pt.flip := by
  unfold Point.flip pt
  simp only [d.twice,d.swap_x,d.swap_y,d.swap_lVal,d.swap_LVal,d.swap_kVal,d.swap_KVal,
    d.swap_zVal,d.swap_ZVal,d.swap_Eval,d.swap_vVal,d.swap_VVal,d.swap_wVal,d.swap_WVal,
    d.swap_Q,d.swap_slack,d.swap_core]

def cell (g : V) (h : W) := ((d.D.filter (fun p => p.1 = g ∧ p.2 = h)).card : ℝ)
def qRaw (g : V) := ((d.D.filter (fun p => p.1 = g ∧ p.2 ∈ d.WH)).card : ℝ)
def delta (g : V) := max 0 (d.tG g - d.qRaw g / d.n - d.y)
def θ (g : V) := d.rG g / d.y
def high (g : V) := if d.y ≤ d.tauG g then (1:ℝ) else 0
def mass (α : V → ℝ) := (∑ g ∈ d.WG, α g * d.qRaw g) / (d.m*d.n)
def rawL (h : W) := ∑ g ∈ d.WG, d.tauG g * d.cell g h

lemma def_nn : 0 ≤ d.deficit := by
  apply div_nonneg _ d.hmn_pos.le
  apply sum_nonneg
  intro h hh
  rw [d.hPG_card]
  exact sub_nonneg.mpr (Nat.cast_le.mpr (card_le_rhoSet (subset_univ _) (d.hR_pack h hh)))

lemma delta_le : (∑ g ∈ d.WG, d.delta g) / d.m ≤ d.reserve := by
  have h : (∑ h ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h).card : ℝ))) +
      (∑ g ∈ d.WG, d.n * d.delta g) ≤ ∑ h ∈ d.PH, kayH (G := G) (H := H) d.D h :=
    (duplicate_witness_eq12 d.hD d.hn d.hPG_card d.hPH d.hPH_card d.R d.hR_sub d.hR_2m).2
  rw [← mul_sum] at h
  unfold reserve deficit KVal
  rw [← sub_div, div_le_div_iff₀ d.hm_pos d.hmn_pos]
  linarith only [mul_le_mul_of_nonneg_right h d.hm_pos.le]

lemma res_nn : 0 ≤ d.reserve :=
  le_trans (div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) d.hm_pos.le) d.delta_le

lemma tau_nn (g : V) : 0 ≤ d.tauG g :=
  le_min (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le) (sub_nonneg.mpr d.hy_le1)

lemma θ_bounds (g : V) : 0 ≤ d.θ g ∧ d.θ g ≤ 1 := by
  refine ⟨div_nonneg (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le) d.hy_pos.le, ?_⟩
  unfold θ rG
  rw [div_le_one d.hy_pos]
  unfold y
  rw [← d.hPH_card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) d.hn_pos.le

lemma qsum (g : V) : ∑ h ∈ d.WH, d.cell g h = d.qRaw g := by
  unfold cell qRaw
  norm_cast
  rw [← card_biUnion (show Set.PairwiseDisjoint (d.WH : Set W)
    (fun h => d.D.filter (fun p => p.1 = g ∧ p.2 = h)) from by
      intro h _ i _ ne; rw [Function.onFun,disjoint_left]
      intro p hp hq; exact ne ((mem_filter.mp hp).2.2.symm.trans (mem_filter.mp hq).2.2))]
  congr 1; ext p; simp [and_assoc, and_left_comm, and_comm]

lemma qtotal : (∑ g ∈ d.WG, d.qRaw g) / (d.m*d.n) = d.Q0 := by
  unfold Q0 qRaw
  congr 1
  norm_cast
  rw [← card_biUnion (show Set.PairwiseDisjoint (d.WG : Set V)
    (fun g => d.D.filter (fun p => p.1 = g ∧ p.2 ∈ d.WH)) from by
      intro g _ i _ ne; rw [Function.onFun,disjoint_left]
      intro p hp hq; exact ne ((mem_filter.mp hp).2.1.symm.trans (mem_filter.mp hq).2.1))]
  congr 1; ext p; simp [and_left_comm]

lemma qtranspose (h : W) : ∑ g ∈ d.WG, d.cell g h = d.swap.qRaw h := by
  rw [← d.swap.qsum]
  apply sum_congr (show d.WG = d.swap.WH from rfl)
  intro g _
  unfold cell
  change _ = (((d.D.image Prod.swap).filter (fun p => p.1 = h ∧ p.2 = g)).card : ℝ)
  rw [card_filter_swap]; simp [and_comm]

lemma mass_lb (α : V → ℝ) (hα : ∀ g, d.θ g * (d.tauG g - d.y) ≤
    α g * (d.qRaw g / d.n) + d.delta g) :
    d.vVal - d.y*d.zVal - d.reserve ≤ d.mass α := by
  have eq : ∀ g, d.rG g / d.y * (d.tauG g - d.y) =
      d.rG g * d.tauG g / d.y - d.rG g := by
    intro g; field_simp [d.hy_pos.ne']
  have h := sum_le_sum (s := d.WG) fun g _ => hα g
  simp only [θ, eq, sum_sub_distrib, sum_add_distrib, ← mul_div_assoc, ← sum_div] at h
  have h1 : d.vVal - d.y*d.zVal ≤ d.mass α + (∑ g ∈ d.WG, d.delta g) / d.m := by
    unfold vVal zVal mass
    convert div_le_div_of_nonneg_right h d.hm_pos.le using 1 <;>
      field_simp [d.hm_pos.ne',d.hn_pos.ne',d.hy_pos.ne']
  linarith [d.delta_le]

lemma τ_le (g : V) : d.tauG g - d.y ≤ d.qRaw g / d.n + d.delta g := by
  unfold tauG delta
  linarith [min_le_left (d.tG g) (1-d.y), le_max_right (0:ℝ) (d.tG g-d.qRaw g/d.n-d.y)]

lemma weighted : d.vVal - d.y*d.zVal - d.reserve ≤ d.mass d.θ := by
  apply d.mass_lb
  intro g
  obtain ⟨h0,h1⟩ := d.θ_bounds g
  linarith only [mul_le_mul_of_nonneg_left (d.τ_le g) h0,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ d.delta g from le_max_left _ _)]

lemma shared : 0 ≤ d.pt.shared := by
  have h : d.mass d.θ ≤ d.Q0 := by
    rw [← d.qtotal]
    apply div_le_div_of_nonneg_right _ d.hmn_pos.le
    exact sum_le_sum fun g _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (d.θ_bounds g).2
  change 0 ≤ d.Q0 - d.vVal + d.y*d.zVal + d.reserve
  linarith [d.weighted]

lemma common_mass : d.y*d.core ≤ (∑ h ∈ d.WH, d.swap.θ h * d.rawL h) / (d.m*d.n) := by
  have ht : d.vVal - d.y*d.zVal - d.reserve ≤ d.mass d.high := by
    apply d.mass_lb
    intro g
    obtain ⟨h0,h1⟩ := d.θ_bounds g
    unfold high; split
    · rw [one_mul]
      exact (mul_le_of_le_one_left (by linarith) h1).trans (d.τ_le g)
    · rw [zero_mul,zero_add]
      exact (mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)).trans (le_max_left _ _)
  have hw := d.swap.weighted
  rw [d.swap_vVal,d.swap_y,d.swap_zVal] at hw
  have hpt (g : V) (h : W) : d.y*(d.high g + d.swap.θ h - 1) ≤ d.swap.θ h*d.tauG g := by
    have hθ := d.swap.θ_bounds h
    unfold high; split
    · linarith [mul_le_mul_of_nonneg_left (show d.y ≤ d.tauG g by assumption) hθ.1]
    · linarith [mul_le_mul_of_nonneg_left hθ.2 d.hy_pos.le, mul_nonneg hθ.1 (d.tau_nn g)]
  have hp : d.y * (d.mass d.high + d.swap.mass d.swap.θ - d.Q0) ≤
      (∑ h ∈ d.WH, d.swap.θ h * d.rawL h) / (d.m*d.n) := by
    rw [← d.qtotal]
    unfold mass rawL
    change d.y * (_ + (∑ h ∈ d.WH, d.swap.θ h * d.swap.qRaw h) / (d.n*d.m) - _) ≤ _
    rw [mul_comm d.n, ← add_div, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ d.hmn_pos.le
    simp_rw [← d.qsum, ← d.qtranspose, Finset.mul_sum]
    rw [sum_comm (s := d.WG) (t := d.WH), sum_comm (s := d.WG) (t := d.WH),
      ← sum_add_distrib, ← sum_sub_distrib, Finset.mul_sum]
    apply sum_le_sum; intro h _
    rw [← sum_add_distrib, ← sum_sub_distrib, Finset.mul_sum]
    apply sum_le_sum; intro g _
    linarith only [mul_le_mul_of_nonneg_right (hpt g h) (show 0 ≤ d.cell g h from Nat.cast_nonneg _)]
  unfold core
  rw [mul_max_of_nonneg _ _ d.hy_pos.le, mul_zero]
  refine max_le (div_nonneg (sum_nonneg fun h _ => mul_nonneg (d.swap.θ_bounds h).1
    (sum_nonneg fun g _ => mul_nonneg (d.tau_nn g) (Nat.cast_nonneg _))) d.hmn_pos.le) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) d.hy_pos.le) hp

end
end Vizing.VizingData
