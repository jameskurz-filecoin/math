module

public import Vizing.Round9Cells

@[expose] public section

/-! Summation of the central cell inequality in the original units. -/
namespace Vizing.VizingData
open Vizing.Round9
open Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (d : VizingData G H (3503/5000))

def tiles := ∑ h ∈ d.PH, ∑ p ∈ d.PG, ((d.tile p h).card : ℝ)
def lines := ∑ h ∈ d.PH, ∑ p ∈ d.PG, ((d.line p h).card : ℝ)
def caps := ∑ h ∈ d.PH, ∑ p ∈ d.PG, (d.capN p h : ℝ)
def centers := ∑ h ∈ d.PH, ∑ p ∈ d.PG, (d.kept p h : ℝ)
def blocks := ∑ h ∈ d.PH, ((sliceH d.D (closedNbhd H h)).card : ℝ)
def layers := ∑ h ∈ d.PH, ((layerH d.D h).card : ℝ)
def residual := ∑ h ∈ d.PH, ((d.R h).card : ℝ)
def white (h : W) := d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)
def whites := ∑ h ∈ d.PH, ((d.white h).card : ℝ)

lemma block_card (D : Finset (V × W)) :
    (sliceH D (closedNbhdSet H d.PH)).card =
      ∑ h ∈ d.PH, (sliceH D (closedNbhd H h)).card := by
  simp_rw [← card_sliceG_swap]
  exact card_filter_closedNbhdSet_of_packing _ d.hPH

lemma sum_p (P : W → Prop) [DecidablePred P] :
    (∑ p ∈ d.PG, (d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ P q.2)).card) =
      (d.D.filter (fun q => q.1 ∈ closedNbhdSet G d.PG ∧ P q.2)).card := by
  have h := card_filter_closedNbhdSet_of_packing (d.D.filter (fun q => P q.2)) d.hPG
  simpa only [sliceG,filter_filter,and_comm] using h.symm

lemma total_tiles : d.tiles + (d.D.card : ℝ) =
    d.blocks + d.swap.blocks + ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card : ℝ) := by
  have ht : d.tiles =
      ((d.D.filter (fun q => q.1 ∈ closedNbhdSet G d.PG ∧ q.2 ∈ closedNbhdSet H d.PH)).card : ℝ) := by
    unfold tiles tile
    norm_cast
    have hl (h : W) := d.sum_p (fun j => j ∈ closedNbhd H h)
    simp_rw [hl]
    have h := d.block_card (sliceG d.D (closedNbhdSet G d.PG))
    simpa only [sliceG,sliceH,filter_filter] using h.symm
  have hb : d.blocks = ((sliceH d.D (closedNbhdSet H d.PH)).card : ℝ) := by
    unfold blocks; rw [d.block_card]; push_cast; rfl
  have hb' : d.swap.blocks = ((sliceG d.D (closedNbhdSet G d.PG)).card : ℝ) := by
    change (∑ p ∈ d.PG, ((sliceH (d.D.image Prod.swap) (closedNbhd G p)).card : ℝ)) = _
    simp_rw [card_sliceH_swap]
    norm_cast
    exact (card_filter_closedNbhdSet_of_packing _ d.hPG).symm
  rw [ht,hb,hb']
  norm_cast
  unfold WG WH sliceH sliceG
  simp only [mem_sdiff,mem_univ,true_and,card_filter]
  rw [show d.D.card = ∑ _q ∈ d.D, 1 by simp, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  split_ifs <;> simp_all only [and_self,not_true_eq_false] <;> grind

lemma total_open : d.tiles + d.layers + d.whites = d.lines + d.blocks := by
  unfold tiles layers whites lines blocks
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  unfold tile line white WG sliceH
  norm_cast
  rw [d.sum_p (fun j => j ∈ closedNbhd H h),d.sum_p (fun j => j = h),card_layerH]
  simp only [card_filter,mem_sdiff,mem_univ,true_and]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  have hn : q.2 = h → q.2 ∈ closedNbhd H h := by
    intro he; rw [he]; exact self_mem_closedNbhd _ _
  split_ifs <;> grind

lemma total_cap (hc : d.clear) :
    2 * (d.PH.card : ℝ) * d.m ≤ 2*d.layers + d.residual + d.whites + d.caps := by
  unfold layers residual whites caps m
  norm_cast
  rw [show 2*d.PH.card*gamma G = ∑ _h ∈ d.PH, 2*gamma G by simp; ring, Finset.mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro h hh
  have hs : (univ \ closedNbhdSet G (layerH d.D h)) ∩ d.WG ⊆ (d.white h).image Prod.fst := by
    intro g hg
    obtain ⟨hu,hw⟩ := mem_inter.mp hg
    obtain ⟨j,hj,ne,hm⟩ := d.witness h g hu
    exact mem_image.mpr ⟨(g,j),mem_filter.mpr ⟨hm,hw,hj,ne⟩,rfl⟩
  exact le_trans (hc h hh).1 (Nat.add_le_add_right
    (Nat.add_le_add_left ((card_le_card hs).trans card_image_le) _) _)

lemma total_centers : d.centers + (d.bd + d.y*d.zVal)*(d.m*d.n) = d.residual := by
  rw [d.y_mul_z_eq]
  unfold bd centers residual
  rw [← add_div, div_mul_cancel₀ _ d.hmn_pos.ne', ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  unfold kept
  norm_cast
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have he : d.PG.filter (fun p => p ∈ d.R h) = d.R h ∩ d.PG := by ext p; simp [and_comm]
  rw [he]
  let U := closedNbhdSet G d.PG
  have he' : d.R h ∩ d.BG = (d.R h ∩ U) \ d.PG := by
    ext g; simp [BG,U,and_assoc]
  have he'' : d.R h ∩ d.WG = d.R h \ U := by ext g; simp [WG,U]
  have hs : (d.R h ∩ U) ∩ d.PG = d.R h ∩ d.PG := by
    ext g; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,subset_closedNbhdSet G _ h.2⟩,h.2⟩⟩
  rw [he',he'']
  have h1 := card_sdiff_add_card_inter (d.R h ∩ U) d.PG
  rw [hs] at h1
  have h2 := card_sdiff_add_card_inter (d.R h) U
  omega

lemma sum_cells (hc : d.clear) (hc' : d.swap.clear) :
    4*d.lines + 4*d.swap.lines + 3*d.caps + 3*d.swap.caps + d.centers + d.swap.centers ≤
      3*(d.PG.card : ℝ)*(d.PH.card : ℝ) + 5*d.tiles := by
  have hs := sum_le_sum (s := d.PH) fun h hh => sum_le_sum (s := d.PG) fun p hp =>
    d.cell_bound hc hc' hp hh
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
  unfold lines caps centers tiles
  rw [sum_comm (s := d.swap.PH) (t := d.swap.PG),
    sum_comm (s := d.swap.PH) (t := d.swap.PG),sum_comm (s := d.swap.PH) (t := d.swap.PG)]
  norm_cast
  rw [show 3*d.PG.card*d.PH.card = d.PG.card*(d.PH.card*3) by ring]
  exact hs

lemma block_mass : d.blocks = (d.LVal+d.y)*(d.m*d.n) := by
  have hc : (d.PH.card:ℝ) = d.n*d.y := by rw [d.hPH_card]; unfold y; field_simp [d.hn_pos.ne']
  unfold LVal
  rw [add_mul,div_mul_cancel₀ _ d.hmn_pos.ne']
  unfold ellH blocks m
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc]
  ring

lemma tiles_eq : d.tiles = (d.LVal+d.lVal+d.x+d.y-d.cAct+d.Q0)*(d.m*d.n) := by
  have h := d.total_tiles
  rw [d.block_mass,d.swap.block_mass,d.swap_LVal,d.swap_y] at h
  change _ = _ + (d.lVal+d.x)*(d.n*d.m) + _ at h
  have he : d.cAct*(d.m*d.n) = (d.D.card : ℝ) := div_mul_cancel₀ _ d.hmn_pos.ne'
  have he' : d.Q0*(d.m*d.n) = ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card : ℝ) :=
    div_mul_cancel₀ _ d.hmn_pos.ne'
  linarith only [h,he,he']

lemma payment (hc : d.clear) :
    4*d.tiles + (-2*d.reserve - 2*d.LVal + 2*d.eH - d.bd)*(d.m*d.n) ≤
      4*d.lines + 3*d.caps + d.centers := by
  have hw : d.whites = d.w0*(d.m*d.n) := by
    rw [d.w0_eq_sum_Vh,div_mul_cancel₀ _ d.hmn_pos.ne']; rfl
  have hdef : d.deficit*(d.m*d.n) = (d.PH.card:ℝ)*d.PG.card - d.residual := by
    unfold deficit residual
    rw [div_mul_cancel₀ _ d.hmn_pos.ne',sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hk : d.KVal*(d.m*d.n) =
      d.blocks + d.layers - (d.PH.card:ℝ)*(2*d.m-(d.PG.card:ℝ)) := by
    unfold KVal kayH blocks layers sliceH
    rw [div_mul_cancel₀ _ d.hmn_pos.ne',sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,d.hPG_card]
    rfl
  have hc' : (d.PH.card:ℝ) = d.n*d.y := by rw [d.hPH_card]; unfold y; field_simp [d.hn_pos.ne']
  have hpay : d.tiles - d.lines - d.caps ≤ d.reserve*(d.m*d.n) := by
    unfold reserve
    linarith only [hdef,hk,d.total_cap hc,d.total_open]
  have hbal : d.lines + d.centers =
      d.tiles + (d.reserve - 2*d.LVal + 2*d.eH - d.bd)*(d.m*d.n) := by
    unfold reserve eH
    linarith only [d.total_open,d.total_centers,d.block_mass,hk,hdef,hw,
      congrArg (fun z => z*d.m) hc']
  linarith only [hpay,hbal]

lemma boundary (hc : d.clear) (hc' : d.swap.clear) : 0 ≤ d.pt.boundary := by
  have hs := d.sum_cells hc hc'
  have h := d.swap.payment hc'
  have he : d.swap.eH = d.eG := by unfold eH eG; rw [d.swap_w0,d.swap_y,d.swap_zVal]
  have hact : d.swap.cAct = d.cAct := by
    change ((d.D.image Prod.swap).card : ℝ)/(d.n*d.m) = _
    rw [card_image_of_injective _ Prod.swap_injective,mul_comm]; rfl
  have ht : d.swap.tiles = d.tiles := by
    rw [d.swap.tiles_eq,d.tiles_eq,d.swap_Q,d.swap_x,d.swap_y,d.swap_LVal,d.swap_lVal,hact]
    change _ * (d.n*d.m) = _
    ring
  rw [ht,he,d.swap_LVal] at h
  change 4*d.tiles + _*(d.n*d.m) ≤ _ at h
  have hxy : (d.PG.card:ℝ)*d.PH.card = d.x*d.y*(d.m*d.n) := by
    rw [d.hPG_card,d.hPH_card]; unfold x y; field_simp [d.hm_pos.ne',d.hn_pos.ne']
  have step : 3*d.tiles + (-2*(d.reserve+d.swap.reserve) - 2*(d.lVal+d.LVal) +
      2*(d.eG+d.eH) - d.bd - d.swap.bd)*(d.m*d.n) ≤ 3*d.x*d.y*(d.m*d.n) := by
    linarith only [hs,h,d.payment hc,hxy]
  rw [d.tiles_eq] at step
  have hnorm : 0 ≤ 3*d.x*d.y - 3*(d.LVal+d.lVal+d.x+d.y-d.cAct+d.Q0) -
      (-2*(d.reserve+d.swap.reserve)-2*(d.lVal+d.LVal)+2*(d.eG+d.eH)-d.bd-d.swap.bd) := by
    apply nonneg_of_mul_nonneg_left _ d.hmn_pos
    linarith only [step]
  dsimp only [Point.boundary,Point.E₀,Point.C,Point.π,pt,slack,pi]
  linarith only [hnorm,d.hcAct_le]

end
end Vizing.VizingData
