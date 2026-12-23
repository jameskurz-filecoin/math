module

public import Vizing.Cert070
public import Vizing.Round6Core
public import Vizing.MixedCover
public import Vizing.ThinningJ3

@[expose] public section

/-!
# Complete End-to-End Lean 4 Kernel Proof of Vizing's Conjecture ≥ 7/10

Proves for ALL finite simple undirected graphs `G` and `H`:
  `7 * gamma G * gamma H ≤ 10 * gamma (boxProd G H)`
with only standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`).

Architecture:
1. `VizingData G H D`: bundles a counterexample with `10 * |D| ≤ 7 * γ(G) * γ(H)`,
   maximum packings `PG, PH`, and chosen residual packings `R : W → Finset V`, `R' : V → Finset W`,
   plus `VizingData.swap` giving `G ↔ H` symmetry.
2. `buildRow_sound`: proves that for every `spec : Cert070.RowSpec`, whenever all side conditions
   in `(buildRow spec).2` are nonnegative at `(x, y)`, the exact integer `Poly22` row sum
   `∑ j : Fin 12, ((buildRow spec).1 j).eval x y * X j` is nonnegative.
3. `vizing_seven_tenths`: combines `Cert070.strip_covered`, `Cert070.box0_ok..box9_ok`, and
   `Bernstein.checkBox12_sound` to derive `False` from `10 * |D| < 7 * γ(G) * γ(H)`.
-/

namespace Vizing

open Finset
open Vizing.Bernstein
open Vizing.Cert070

section MainProof

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- If `gamma G > 0` then `rho G > 0` (every nonempty finite graph has a packing of size ≥ 1). -/
lemma rho_pos_of_gamma_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 0 < gamma G) :
    0 < rho G := by
  by_contra h0
  have hrho0 : rho G = 0 := by omega
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdom : IsDomSet G ∅ := fun v hv => by rw [hemp] at hv; exact absurd hv (notMem_empty v)
    have hle : gamma G ≤ (∅ : Finset V).card := gammaSet_le_card hdom
    simp at hle; omega
  obtain ⟨v, _⟩ := hne
  have hp : IsPacking G {v} := by
    intro a ha b hb hne'
    rw [mem_singleton.mp ha, mem_singleton.mp hb] at hne'
    exact absurd rfl hne'
  have hle : ({v} : Finset V).card ≤ rho G :=
    card_le_rhoSet (subset_univ {v}) hp
  simp at hle; omega

/-- Helper: `Poly11` `⟨0, 0, 0, 1⟩` evaluates to `u * v`. -/
lemma eval_poly11_XY (u v : ℝ) : (⟨0, 0, 0, 1⟩ : Poly11).eval u v = u * v := by
  simp only [Poly11.eval]; push_cast; ring

/-- Helper: `Poly11` `⟨1, 0, 0, 0⟩` evaluates to `(1 - u) * (1 - v)`. -/
lemma eval_poly11_p11 (u v : ℝ) : (⟨1, 0, 0, 0⟩ : Poly11).eval u v = (1 - u) * (1 - v) := by
  simp only [Poly11.eval]; push_cast; ring

/-- Helper: `Poly11` `⟨0, 0, 1, 0⟩` evaluates to `u * (1 - v)`. -/
lemma eval_poly11_u1v (u v : ℝ) : (⟨0, 0, 1, 0⟩ : Poly11).eval u v = u * (1 - v) := by
  simp only [Poly11.eval]; push_cast; ring

/-- Helper: `Poly11` `⟨0, 1, 0, 0⟩` evaluates to `(1 - u) * v`. -/
lemma eval_poly11_1uv (u v : ℝ) : (⟨0, 1, 0, 0⟩ : Poly11).eval u v = (1 - u) * v := by
  simp only [Poly11.eval]; push_cast; ring

/-- Horizontal slice `D ∩ (V × S)`. -/
def sliceH (D : Finset (V × W)) (S : Finset W) : Finset (V × W) :=
  D.filter (fun p => p.2 ∈ S)

lemma layerG_swap (D : Finset (V × W)) (h : W) :
    layerG (D.image Prod.swap) h = layerH D h := by
  ext v
  simp only [layerG, layerH, mem_image, mem_filter]
  constructor
  · rintro ⟨q, ⟨⟨r, hrD, rfl⟩, hq1⟩, rfl⟩
    exact ⟨r, ⟨hrD, hq1⟩, rfl⟩
  · rintro ⟨r, ⟨hrD, hr2⟩, rfl⟩
    exact ⟨r.swap, ⟨⟨r, hrD, rfl⟩, hr2⟩, rfl⟩

lemma layerH_swap (D : Finset (V × W)) (g : V) :
    layerH (D.image Prod.swap) g = layerG D g := by
  ext w
  simp only [layerH, layerG, mem_image, mem_filter]
  constructor
  · rintro ⟨q, ⟨⟨r, hrD, rfl⟩, hq2⟩, rfl⟩
    exact ⟨r, ⟨hrD, hq2⟩, rfl⟩
  · rintro ⟨r, ⟨hrD, hr1⟩, rfl⟩
    exact ⟨r.swap, ⟨⟨r, hrD, rfl⟩, hr1⟩, rfl⟩

lemma card_sliceG_swap (D : Finset (V × W)) (S : Finset W) :
    (sliceG (D.image Prod.swap) S).card = (sliceH D S).card := by
  refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
  · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h2⟩
    rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2⟩
  · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
  · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h2⟩
    exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2⟩, by simp⟩

lemma card_sliceH_swap (D : Finset (V × W)) (S : Finset V) :
    (sliceH (D.image Prod.swap) S).card = (sliceG D S).card := by
  refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
  · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h2⟩
    rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2⟩
  · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
  · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h2⟩
    exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2⟩, by simp⟩

/-- Transposed block excess `ℓ_h = |D ∩ (V × N[h])| - γ(G)`. -/
noncomputable def ellH {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (D : Finset (V × W)) (h : W) : ℝ :=
  ((sliceH D (closedNbhd H h)).card : ℝ) - (gamma G : ℝ)

lemma ellH_nonneg {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (h : W) :
    0 ≤ ellH (G := G) (H := H) D h := by
  dsimp only [ellH]
  have h1 := ellG_nonneg (isDomSet_swap hD) h
  unfold ellG at h1
  rw [card_sliceG_swap] at h1; exact h1

lemma kayH_nonneg {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (h : W) :
    0 ≤ kayH (G := G) (H := H) D h := by
  dsimp only [kayH]
  have h1 := kayG_nonneg (isDomSet_swap hD) h
  unfold kayG at h1
  rw [card_sliceG_swap, layerG_swap] at h1; exact h1

/-- Evaluation of a `Fin 12` linear form built by `mkCols false`. -/
lemma sum_mkCols_false (cl ck cL cK cz cZ ce cv cV cw cW cI : Poly22) (u v : ℝ) (X : Fin 12 → ℝ) :
    ∑ j : Fin 12, (mkCols false cl ck cL cK cz cZ ce cv cV cw cW cI j).eval u v * X j =
      cl.eval u v * X 0 + ck.eval u v * X 1 + cL.eval u v * X 2 + cK.eval u v * X 3 +
      cz.eval u v * X 4 + cZ.eval u v * X 5 + ce.eval u v * X 6 + cv.eval u v * X 7 +
      cV.eval u v * X 8 + cw.eval u v * X 9 + cW.eval u v * X 10 + cI.eval u v * X 11 := by
  rw [show (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, mkCols, Bool.not_false, ↓reduceIte,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num; ring

/-- Evaluation of a `Fin 12` linear form built by `mkCols true`. -/
lemma sum_mkCols_true (cl ck cL cK cz cZ ce cv cV cw cW cI : Poly22) (u v : ℝ) (X : Fin 12 → ℝ) :
    ∑ j : Fin 12, (mkCols true cl ck cL cK cz cZ ce cv cV cw cW cI j).eval u v * X j =
      cL.eval u v * X 0 + cK.eval u v * X 1 + cl.eval u v * X 2 + ck.eval u v * X 3 +
      cZ.eval u v * X 4 + cz.eval u v * X 5 + ce.eval u v * X 6 + cV.eval u v * X 7 +
      cv.eval u v * X 8 + cW.eval u v * X 9 + cw.eval u v * X 10 + cI.eval u v * X 11 := by
  rw [show (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, mkCols, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num; ring

/-- Normalized data for a dominating set `D` of `G □ H` with `|D| ≤ bound * γ(G) * γ(H)`
and `x ≤ 1/2`, `y ≤ 1/2`. Symmetric under `G ↔ H` via `VizingData.swap`. -/
structure VizingData (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (bound : ℝ := 7 / 10) where
  D : Finset (V × W)
  hD : IsDomSet (boxProd G H) D
  hm : 0 < gamma G
  hn : 0 < gamma H
  hle : (D.card : ℝ) ≤ bound * (gamma G : ℝ) * (gamma H : ℝ)
  PG : Finset V
  hPG : IsPacking G PG
  hPG_card : PG.card = rho G
  PH : Finset W
  hPH : IsPacking H PH
  hPH_card : PH.card = rho H
  hx_half : (rho G : ℝ) / (gamma G : ℝ) ≤ 1 / 2
  hy_half : (rho H : ℝ) / (gamma H : ℝ) ≤ 1 / 2
  R : W → Finset V
  hR_sub : ∀ h ∈ PH, R h ⊆ Finset.univ \ closedNbhdSet G (layerH D h)
  hR_pack : ∀ h ∈ PH, IsPacking G (R h)
  hR_2m : ∀ h ∈ PH, 2 * gamma G ≤ 2 * (layerH D h).card +
    (Finset.univ \ closedNbhdSet G (layerH D h)).card + (R h).card
  hR_eq11 : ∀ h ∈ PH, 2 * gamma G ≤ 2 * (layerH D h).card +
    2 * (PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH D h))).card +
    (D.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet G PG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card +
    (R h ∩ (Finset.univ \ closedNbhdSet G PG)).card
  hR_leV : ∀ h ∈ PH, (R h ∩ (Finset.univ \ closedNbhdSet G PG)).card ≤
    (D.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet G PG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card
  R' : V → Finset W
  hR'_sub : ∀ p ∈ PG, R' p ⊆ Finset.univ \ closedNbhdSet H (layerG D p)
  hR'_pack : ∀ p ∈ PG, IsPacking H (R' p)
  hR'_2n : ∀ p ∈ PG, 2 * gamma H ≤ 2 * (layerG D p).card +
    (Finset.univ \ closedNbhdSet H (layerG D p)).card + (R' p).card
  hR'_eq11 : ∀ p ∈ PG, 2 * gamma H ≤ 2 * (layerG D p).card +
    2 * (PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG D p))).card +
    (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ Finset.univ \ closedNbhdSet H PH)).card +
    (R' p ∩ (Finset.univ \ closedNbhdSet H PH)).card
  hR'_leV : ∀ p ∈ PG, (R' p ∩ (Finset.univ \ closedNbhdSet H PH)).card ≤
    (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ Finset.univ \ closedNbhdSet H PH)).card

namespace VizingData

section SharedData
variable {bound : ℝ} (d : VizingData G H bound)

noncomputable def m (_d : VizingData G H bound) : ℝ := (gamma G : ℝ)
noncomputable def n (_d : VizingData G H bound) : ℝ := (gamma H : ℝ)
noncomputable def x (d : VizingData G H bound) : ℝ := (rho G : ℝ) / d.m
noncomputable def y (d : VizingData G H bound) : ℝ := (rho H : ℝ) / d.n
noncomputable def cAct (d : VizingData G H bound) : ℝ := (d.D.card : ℝ) / (d.m * d.n)
noncomputable def pi (d : VizingData G H bound) : ℝ := (1 - d.x) * (1 - d.y)

def BG : Finset V := closedNbhdSet G d.PG \ d.PG
def WG : Finset V := Finset.univ \ closedNbhdSet G d.PG
def BH : Finset W := closedNbhdSet H d.PH \ d.PH
def WH : Finset W := Finset.univ \ closedNbhdSet H d.PH

noncomputable def lVal : ℝ := (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) / (d.m * d.n)
noncomputable def kVal : ℝ := (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p) / (d.m * d.n)
noncomputable def LVal : ℝ := (∑ h ∈ d.PH, ellH (G := G) (H := H) d.D h) / (d.m * d.n)
noncomputable def KVal : ℝ := (∑ h ∈ d.PH, kayH (G := G) (H := H) d.D h) / (d.m * d.n)

noncomputable def rG (g : V) : ℝ := ((d.PH.filter (fun h => g ∈ d.R h)).card : ℝ) / d.n
noncomputable def rH (h : W) : ℝ := ((d.PG.filter (fun p => h ∈ d.R' p)).card : ℝ) / d.m
noncomputable def tG (g : V) : ℝ := ((layerG d.D g).card : ℝ) / d.n
noncomputable def tH (h : W) : ℝ := ((layerH d.D h).card : ℝ) / d.m
noncomputable def tauG (g : V) : ℝ := min (d.tG g) (1 - d.y)
noncomputable def tauH (h : W) : ℝ := min (d.tH h) (1 - d.x)
noncomputable def sG (g : V) : ℝ := ((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) / d.n
noncomputable def sH (h : W) : ℝ := ((d.D.filter (fun p => p.1 ∉ d.PG ∧ p.2 = h)).card : ℝ) / d.m

noncomputable def zVal : ℝ := (∑ g ∈ d.WG, d.rG g) / (d.m * d.y)
noncomputable def ZVal : ℝ := (∑ h ∈ d.WH, d.rH h) / (d.n * d.x)
noncomputable def vVal : ℝ := (∑ g ∈ d.WG, d.rG g * d.tauG g) / (d.m * d.y)
noncomputable def VVal : ℝ := (∑ h ∈ d.WH, d.rH h * d.tauH h) / (d.n * d.x)
noncomputable def wVal : ℝ := (∑ g ∈ d.WG, d.sG g * d.tauG g) / d.m
noncomputable def WVal : ℝ := (∑ h ∈ d.WH, d.sH h * d.tauH h) / d.n

noncomputable def w0 : ℝ := ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.BH)).card : ℝ) / (d.m * d.n)
noncomputable def W0 : ℝ := ((d.D.filter (fun p => p.1 ∈ d.BG ∧ p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)
noncomputable def Q0 : ℝ := ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)

noncomputable def eH : ℝ := (d.w0 - d.y * d.zVal) / 2
noncomputable def eG : ℝ := (d.W0 - d.x * d.ZVal) / 2
noncomputable def Eval : ℝ := d.eG - d.eH
noncomputable def eVal : ℝ := d.Eval + (bound - 1 + d.pi)

/-- The 12-variable certificate vector `(l, k, L, K, z, Z, e, v, V, w, W, 1)`. -/
noncomputable def vec : Fin 12 → ℝ := fun j =>
  match j.1 with
  | 0 => d.lVal | 1 => d.kVal | 2 => d.LVal | 3 => d.KVal
  | 4 => d.zVal | 5 => d.ZVal | 6 => d.eVal | 7 => d.vVal
  | 8 => d.VVal | 9 => d.wVal | 10 => d.WVal | _ => 1

@[simp] lemma vec_0 : d.vec 0 = d.lVal := rfl
@[simp] lemma vec_1 : d.vec 1 = d.kVal := rfl
@[simp] lemma vec_2 : d.vec 2 = d.LVal := rfl
@[simp] lemma vec_3 : d.vec 3 = d.KVal := rfl
@[simp] lemma vec_4 : d.vec 4 = d.zVal := rfl
@[simp] lemma vec_5 : d.vec 5 = d.ZVal := rfl
@[simp] lemma vec_6 : d.vec 6 = d.eVal := rfl
@[simp] lemma vec_7 : d.vec 7 = d.vVal := rfl
@[simp] lemma vec_8 : d.vec 8 = d.VVal := rfl
@[simp] lemma vec_9 : d.vec 9 = d.wVal := rfl
@[simp] lemma vec_10 : d.vec 10 = d.WVal := rfl
@[simp] lemma vec_11 : d.vec 11 = 1 := rfl

lemma hm_pos : 0 < d.m := Nat.cast_pos.mpr d.hm
lemma hn_pos : 0 < d.n := Nat.cast_pos.mpr d.hn
lemma hmn_pos : 0 < d.m * d.n := mul_pos d.hm_pos d.hn_pos
lemma hx_pos : 0 < d.x := div_pos (Nat.cast_pos.mpr (rho_pos_of_gamma_pos G d.hm)) d.hm_pos
lemma hy_pos : 0 < d.y := div_pos (Nat.cast_pos.mpr (rho_pos_of_gamma_pos H d.hn)) d.hn_pos
lemma x_le_half : d.x ≤ 1 / 2 := d.hx_half
lemma y_le_half : d.y ≤ 1 / 2 := d.hy_half
lemma hx_le1 : d.x ≤ 1 := le_trans d.x_le_half (by norm_num)
lemma hy_le1 : d.y ≤ 1 := le_trans d.y_le_half (by norm_num)
lemma hcAct_le : d.cAct ≤ bound := by
  dsimp only [cAct]; rw [div_le_iff₀ d.hmn_pos]; dsimp only [m, n]; linarith [d.hle]

/-- Swapping `G` and `H` gives a valid `VizingData H G`! -/
def swap : VizingData H G bound where
  D := d.D.image Prod.swap
  hD := isDomSet_swap d.hD
  hm := d.hn
  hn := d.hm
  hle := by
    rw [Finset.card_image_of_injective d.D Prod.swap_injective]
    linarith [d.hle]
  PG := d.PH
  hPG := d.hPH
  hPG_card := d.hPH_card
  PH := d.PG
  hPH := d.hPG
  hPH_card := d.hPG_card
  hx_half := d.hy_half
  hy_half := d.hx_half
  R := d.R'
  hR_sub := fun p hp => by
    have h := d.hR'_sub p hp
    have heq : layerH (d.D.image Prod.swap) p = layerG d.D p := layerH_swap d.D p
    rw [heq]; exact h
  hR_pack := d.hR'_pack
  hR_2m := fun p hp => by
    have h := d.hR'_2n p hp
    have heq : layerH (d.D.image Prod.swap) p = layerG d.D p := layerH_swap d.D p
    rw [heq]; exact h
  hR_eq11 := fun p hp => by
    have h := d.hR'_eq11 p hp
    have heq : layerH (d.D.image Prod.swap) p = layerG d.D p := layerH_swap d.D p
    have hf : ((d.D.image Prod.swap).filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet H d.PH ∧
        q.2 ∈ closedNbhd G p ∧ q.2 ≠ p)).card =
        (d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧
          q.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card := by
      refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
      · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2, h3⟩
        rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩
        exact mem_filter.mpr ⟨hrD, h2, h3, h1⟩
      · intro q₁ _ q₂ _ heq'; exact Prod.swap_injective heq'
      · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2, h3⟩
        exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h3, h1, h2⟩, by simp⟩
    rw [heq, hf]; exact h
  hR_leV := fun p hp => by
    have h := d.hR'_leV p hp
    have hf : ((d.D.image Prod.swap).filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet H d.PH ∧
        q.2 ∈ closedNbhd G p ∧ q.2 ≠ p)).card =
        (d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧
          q.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card := by
      refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
      · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2, h3⟩
        rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩
        exact mem_filter.mpr ⟨hrD, h2, h3, h1⟩
      · intro q₁ _ q₂ _ heq'; exact Prod.swap_injective heq'
      · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2, h3⟩
        exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h3, h1, h2⟩, by simp⟩
    rw [hf]; exact h
  R' := d.R
  hR'_sub := fun h hh => by
    have heq : layerG (d.D.image Prod.swap) h = layerH d.D h := layerG_swap d.D h
    rw [heq]; exact d.hR_sub h hh
  hR'_pack := d.hR_pack
  hR'_2n := fun h hh => by
    have heq : layerG (d.D.image Prod.swap) h = layerH d.D h := layerG_swap d.D h
    rw [heq]; exact d.hR_2m h hh
  hR'_eq11 := fun h hh => by
    have h11 := d.hR_eq11 h hh
    have heq : layerG (d.D.image Prod.swap) h = layerH d.D h := layerG_swap d.D h
    have hf : ((d.D.image Prod.swap).filter (fun q => q.1 ∈ closedNbhd H h ∧ q.1 ≠ h ∧
        q.2 ∈ Finset.univ \ closedNbhdSet G d.PG)).card =
        (d.D.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧
          q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card := by
      refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
      · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2, h3⟩
        rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩
        exact mem_filter.mpr ⟨hrD, h3, h1, h2⟩
      · intro q₁ _ q₂ _ heq'; exact Prod.swap_injective heq'
      · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2, h3⟩
        exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2, h3, h1⟩, by simp⟩
    rw [heq, hf]; exact h11
  hR'_leV := fun h hh => by
    have hlv := d.hR_leV h hh
    have hf : ((d.D.image Prod.swap).filter (fun q => q.1 ∈ closedNbhd H h ∧ q.1 ≠ h ∧
        q.2 ∈ Finset.univ \ closedNbhdSet G d.PG)).card =
        (d.D.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧
          q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card := by
      refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
      · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2, h3⟩
        rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩
        exact mem_filter.mpr ⟨hrD, h3, h1, h2⟩
      · intro q₁ _ q₂ _ heq'; exact Prod.swap_injective heq'
      · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2, h3⟩
        exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2, h3, h1⟩, by simp⟩
    rw [hf]; exact hlv

/-- Exact identity relating `y * z` to the sum over `PH` of `|R h ∩ WG|`. -/
lemma y_mul_z_eq :
    d.y * d.zVal = (∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ)) / (d.m * d.n) := by
  have hy_ne : d.y ≠ 0 := d.hy_pos.ne'
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  dsimp only [zVal, rG]
  rw [← Finset.sum_div]
  have hsum : ∑ g ∈ d.WG, ((d.PH.filter (fun h => g ∈ d.R h)).card : ℝ) =
      ∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ) := by
    have hnat : ∑ g ∈ d.WG, (d.PH.filter (fun h => g ∈ d.R h)).card =
        ∑ h ∈ d.PH, (d.R h ∩ d.WG).card := by
      calc ∑ g ∈ d.WG, (d.PH.filter (fun h => g ∈ d.R h)).card
          = ∑ g ∈ d.WG, ∑ h ∈ d.PH, if g ∈ d.R h then 1 else 0 := by
              refine Finset.sum_congr rfl fun g _ => by rw [Finset.sum_boole]; rfl
        _ = ∑ h ∈ d.PH, ∑ g ∈ d.WG, if g ∈ d.R h then 1 else 0 := Finset.sum_comm
        _ = ∑ h ∈ d.PH, (d.R h ∩ d.WG).card := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.sum_boole]; congr 2; ext g; simp [mem_inter, mem_filter, and_comm]
    exact_mod_cast hnat
  rw [hsum]; field_simp [hy_ne, hm_ne, hn_ne]

/-- Exact identity relating `w0` to the sum over `PH` of `V_h`. -/
lemma w0_eq_sum_Vh :
    d.w0 = (∑ h ∈ d.PH, ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) /
      (d.m * d.n) := by
  dsimp only [w0, BH]
  congr 1
  have hnat : (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ closedNbhdSet H d.PH \ d.PH)).card =
      ∑ h ∈ d.PH, (d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card := by
    have hdisj : Set.PairwiseDisjoint (d.PH : Set W)
        (fun h => d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)) := by
      intro h₁ hh₁ h₂ hh₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
      exact Finset.disjoint_left.mp (d.hPH h₁ hh₁ h₂ hh₂ hne) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [mem_filter, mem_biUnion, mem_sdiff, mem_closedNbhdSet]
    constructor
    · rintro ⟨hqD, hqW, ⟨h, hhPH, hqh⟩, hqNot⟩
      exact ⟨h, hhPH, hqD, hqW, hqh, fun heq => hqNot (heq ▸ hhPH)⟩
    · rintro ⟨h, hhPH, hqD, hqW, hqh, hqNe⟩
      refine ⟨hqD, hqW, ⟨h, hhPH, hqh⟩, fun hqPH => ?_⟩
      exact Finset.disjoint_left.mp (d.hPH h hhPH q.2 hqPH (Ne.symm hqNe)) hqh (self_mem_closedNbhd H q.2)
  exact_mod_cast hnat

/-- `eH ≥ 0` (from `|R h ∩ WG| ≤ V_h`). -/
lemma eH_nonneg : 0 ≤ d.eH := by
  dsimp only [eH]
  rw [d.w0_eq_sum_Vh, d.y_mul_z_eq]
  have hle : ∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ) ≤
      ∑ h ∈ d.PH, ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ) :=
    Finset.sum_le_sum fun h hh => by exact_mod_cast d.hR_leV h hh
  have hdiv : (∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ)) / (d.m * d.n) ≤
      (∑ h ∈ d.PH, ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) /
        (d.m * d.n) := div_le_div_of_nonneg_right hle d.hmn_pos.le
  linarith

/-- Eq. (13): `eH + eG ≤ cAct - 1 + pi - Q0`! -/
lemma eH_add_eG_le : d.eH + d.eG ≤ d.cAct - 1 + d.pi - d.Q0 := by
  have hhit := summed_block_hit_bound d.hD d.hPG d.hPH
  have hsum1 : 2 * (d.PH.card : ℝ) * d.m +
      (∑ h ∈ d.PH, ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) -
      (∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ)) ≤
      2 * ∑ h ∈ d.PH, (((layerH d.D h).card : ℝ) +
        ((d.PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH d.D h))).card : ℝ) +
        ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) := by
    have hpt : ∀ h ∈ d.PH,
        2 * d.m + ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ) -
        ((d.R h ∩ d.WG).card : ℝ) ≤
        2 * (((layerH d.D h).card : ℝ) +
          ((d.PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH d.D h))).card : ℝ) +
          ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) := by
      intro h hh
      have h11 : (2 : ℝ) * d.m ≤ 2 * ((layerH d.D h).card : ℝ) +
          2 * ((d.PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH d.D h))).card : ℝ) +
          ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ) +
          ((d.R h ∩ d.WG).card : ℝ) := by
        dsimp only [m, WG]; exact_mod_cast d.hR_eq11 h hh
      linarith
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
    linarith
  have hsum2 : 2 * (d.PG.card : ℝ) * d.n +
      (∑ p ∈ d.PG, ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) -
      (∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ)) ≤
      2 * ∑ p ∈ d.PG, (((layerG d.D p).card : ℝ) +
        ((d.PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG d.D p))).card : ℝ) +
        ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) := by
    have hpt : ∀ p ∈ d.PG,
        2 * d.n + ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ) -
        ((d.R' p ∩ d.WH).card : ℝ) ≤
        2 * (((layerG d.D p).card : ℝ) +
          ((d.PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG d.D p))).card : ℝ) +
          ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) := by
      intro p hp
      have h11 : (2 : ℝ) * d.n ≤ 2 * ((layerG d.D p).card : ℝ) +
          2 * ((d.PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG d.D p))).card : ℝ) +
          ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ) +
          ((d.R' p ∩ d.WH).card : ℝ) := by
        dsimp only [n, WH]; exact_mod_cast d.hR'_eq11 p hp
      linarith
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
    linarith
  have hhit_r :
      (∑ h ∈ d.PH, (((layerH d.D h).card : ℝ) +
        ((d.PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH d.D h))).card : ℝ) +
        ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ))) +
      (∑ p ∈ d.PG, (((layerG d.D p).card : ℝ) +
        ((d.PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG d.D p))).card : ℝ) +
        ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ))) ≤
      (d.PG.card : ℝ) * (d.PH.card : ℝ) + (d.D.card : ℝ) -
        ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card : ℝ) := by
    have hDWW_le : (d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card ≤ d.D.card :=
      Finset.card_le_card (filter_subset _ _)
    have hnat : (∑ h ∈ d.PH, ((layerH d.D h).card +
        (d.PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH d.D h))).card +
        (d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card)) +
      (∑ p ∈ d.PG, ((layerG d.D p).card +
        (d.PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG d.D p))).card +
        (d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card)) +
      (d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card ≤
      d.PG.card * d.PH.card + d.D.card := by
      have hhit' : (∑ h ∈ d.PH, ((layerH d.D h).card +
          (d.PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH d.D h))).card +
          (d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card)) +
        (∑ p ∈ d.PG, ((layerG d.D p).card +
          (d.PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG d.D p))).card +
          (d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card)) ≤
        d.PG.card * d.PH.card + d.D.card - (d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card := hhit
      omega
    have hreal : (∑ h ∈ d.PH, (((layerH d.D h).card : ℝ) +
        ((d.PG.filter (fun p => ∃ g ∈ closedNbhd G p, g ∉ closedNbhdSet G (layerH d.D h))).card : ℝ) +
        ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ))) +
      (∑ p ∈ d.PG, (((layerG d.D p).card : ℝ) +
        ((d.PH.filter (fun h => ∃ h' ∈ closedNbhd H h, h' ∉ closedNbhdSet H (layerG d.D p))).card : ℝ) +
        ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ))) +
      ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card : ℝ) ≤
      (d.PG.card : ℝ) * (d.PH.card : ℝ) + (d.D.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hcomb :
      2 * (d.PH.card : ℝ) * d.m + 2 * (d.PG.card : ℝ) * d.n +
      ((∑ h ∈ d.PH, ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) -
        (∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ))) +
      ((∑ p ∈ d.PG, ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) -
        (∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ))) ≤
      2 * ((d.PG.card : ℝ) * (d.PH.card : ℝ) + (d.D.card : ℝ) -
        ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card : ℝ)) := by linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (mul_pos (by norm_num : (0 : ℝ) < 2) d.hmn_pos).le
  -- Relate W0 and x*Z via swap!
  have hW0_eq : d.W0 =
      (∑ p ∈ d.PG, ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) /
        (d.m * d.n) := by
    dsimp only [W0, BG]; congr 1
    have hnat : (d.D.filter (fun p => p.1 ∈ closedNbhdSet G d.PG \ d.PG ∧ p.2 ∈ d.WH)).card =
        ∑ p ∈ d.PG, (d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card := by
      have hdisj : Set.PairwiseDisjoint (d.PG : Set V)
          (fun p => d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)) := by
        intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
        exact Finset.disjoint_left.mp (d.hPG p₁ hp₁ p₂ hp₂ hne) (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext q; simp only [mem_filter, mem_biUnion, mem_sdiff, mem_closedNbhdSet]
      constructor
      · rintro ⟨hqD, ⟨⟨p, hpPG, hqp⟩, hqNot⟩, hqW⟩
        exact ⟨p, hpPG, hqD, hqp, fun heq => hqNot (heq ▸ hpPG), hqW⟩
      · rintro ⟨p, hpPG, hqD, hqp, hqNe, hqW⟩
        refine ⟨hqD, ⟨⟨p, hpPG, hqp⟩, fun hqPG => ?_⟩, hqW⟩
        exact Finset.disjoint_left.mp (d.hPG p hpPG q.1 hqPG (Ne.symm hqNe)) hqp (self_mem_closedNbhd G q.1)
    exact_mod_cast hnat
  have hxZ_eq : d.x * d.ZVal = (∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ)) / (d.m * d.n) := by
    have hx_ne : d.x ≠ 0 := d.hx_pos.ne'
    have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
    have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
    dsimp only [ZVal, rH]; rw [← Finset.sum_div]
    have hsum : ∑ h ∈ d.WH, ((d.PG.filter (fun p => h ∈ d.R' p)).card : ℝ) =
        ∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ) := by
      have hnat : ∑ h ∈ d.WH, (d.PG.filter (fun p => h ∈ d.R' p)).card =
          ∑ p ∈ d.PG, (d.R' p ∩ d.WH).card := by
        calc ∑ h ∈ d.WH, (d.PG.filter (fun p => h ∈ d.R' p)).card
            = ∑ h ∈ d.WH, ∑ p ∈ d.PG, if h ∈ d.R' p then 1 else 0 := by
                refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_boole]; rfl
          _ = ∑ p ∈ d.PG, ∑ h ∈ d.WH, if h ∈ d.R' p then 1 else 0 := Finset.sum_comm
          _ = ∑ p ∈ d.PG, (d.R' p ∩ d.WH).card := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_boole]; congr 2; ext h; simp [mem_inter, mem_filter, and_comm]
      exact_mod_cast hnat
    rw [hsum]; field_simp [hx_ne, hm_ne, hn_ne]
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by
    rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hPHc : (d.PH.card : ℝ) = d.n * d.y := by
    rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
  dsimp only [eH, eG, cAct, pi, Q0] at *
  rw [d.w0_eq_sum_Vh, d.y_mul_z_eq, hW0_eq, hxZ_eq]
  rw [hPGc, hPHc] at hdiv
  have hsimp :
      (2 * (d.n * d.y) * d.m + 2 * (d.m * d.x) * d.n +
        ((∑ h ∈ d.PH, ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) -
          (∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ))) +
        ((∑ p ∈ d.PG, ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) -
          (∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ)))) / (2 * (d.m * d.n)) =
      d.y + d.x +
        ((∑ h ∈ d.PH, ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ closedNbhd H h ∧ q.2 ≠ h)).card : ℝ)) / (d.m * d.n) -
          (∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ)) / (d.m * d.n)) / 2 +
        ((∑ p ∈ d.PG, ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) / (d.m * d.n) -
          (∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ)) / (d.m * d.n)) / 2 := by
    field_simp [hm_ne, hn_ne]; try ring
  have hsimp2 :
      2 * (d.m * d.x * (d.n * d.y) + (d.D.card : ℝ) -
        ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card : ℝ)) / (2 * (d.m * d.n)) =
      d.x * d.y + (d.D.card : ℝ) / (d.m * d.n) -
        ((d.D.filter (fun q => q.1 ∈ d.WG ∧ q.2 ∈ d.WH)).card : ℝ) / (d.m * d.n) := by
    field_simp [hm_ne, hn_ne]; try ring
  rw [hsimp, hsimp2] at hdiv
  linarith

/-- `eG ≥ 0` (by symmetry). -/
lemma eG_nonneg : 0 ≤ d.eG := by
  have h := d.swap.eH_nonneg
  -- Direct proof matching eH_nonneg to avoid swap rewriting overhead:
  dsimp only [eG]
  have hW0_eq : d.W0 =
      (∑ p ∈ d.PG, ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ)) /
        (d.m * d.n) := by
    dsimp only [W0, BG]; congr 1
    have hnat : (d.D.filter (fun p => p.1 ∈ closedNbhdSet G d.PG \ d.PG ∧ p.2 ∈ d.WH)).card =
        ∑ p ∈ d.PG, (d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card := by
      have hdisj : Set.PairwiseDisjoint (d.PG : Set V)
          (fun p => d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)) := by
        intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
        exact Finset.disjoint_left.mp (d.hPG p₁ hp₁ p₂ hp₂ hne) (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext q; simp only [mem_filter, mem_biUnion, mem_sdiff, mem_closedNbhdSet]
      constructor
      · rintro ⟨hqD, ⟨⟨p, hpPG, hqp⟩, hqNot⟩, hqW⟩
        exact ⟨p, hpPG, hqD, hqp, fun heq => hqNot (heq ▸ hpPG), hqW⟩
      · rintro ⟨p, hpPG, hqD, hqp, hqNe, hqW⟩
        refine ⟨hqD, ⟨⟨p, hpPG, hqp⟩, fun hqPG => ?_⟩, hqW⟩
        exact Finset.disjoint_left.mp (d.hPG p hpPG q.1 hqPG (Ne.symm hqNe)) hqp (self_mem_closedNbhd G q.1)
    exact_mod_cast hnat
  have hxZ_eq : d.x * d.ZVal = (∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ)) / (d.m * d.n) := by
    have hx_ne : d.x ≠ 0 := d.hx_pos.ne'
    have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
    have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
    dsimp only [ZVal, rH]; rw [← Finset.sum_div]
    have hsum : ∑ h ∈ d.WH, ((d.PG.filter (fun p => h ∈ d.R' p)).card : ℝ) =
        ∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ) := by
      have hnat : ∑ h ∈ d.WH, (d.PG.filter (fun p => h ∈ d.R' p)).card =
          ∑ p ∈ d.PG, (d.R' p ∩ d.WH).card := by
        calc ∑ h ∈ d.WH, (d.PG.filter (fun p => h ∈ d.R' p)).card
            = ∑ h ∈ d.WH, ∑ p ∈ d.PG, if h ∈ d.R' p then 1 else 0 := by
                refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_boole]; rfl
          _ = ∑ p ∈ d.PG, ∑ h ∈ d.WH, if h ∈ d.R' p then 1 else 0 := Finset.sum_comm
          _ = ∑ p ∈ d.PG, (d.R' p ∩ d.WH).card := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_boole]; congr 2; ext h; simp [mem_inter, mem_filter, and_comm]
      exact_mod_cast hnat
    rw [hsum]; field_simp [hx_ne, hm_ne, hn_ne]
  rw [hW0_eq, hxZ_eq]
  have hle : ∑ p ∈ d.PG, ((d.R' p ∩ d.WH).card : ℝ) ≤
      ∑ p ∈ d.PG, ((d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ d.WH)).card : ℝ) :=
    Finset.sum_le_sum fun p hp => by exact_mod_cast d.hR'_leV p hp
  have hdiv := div_le_div_of_nonneg_right hle d.hmn_pos.le
  linarith

/-- Every component of `d.vec` is nonnegative! -/
lemma vec_nonneg : ∀ j : Fin 12, 0 ≤ d.vec j := by
  intro j
  have hQ0_nn : 0 ≤ d.Q0 := div_nonneg (Nat.cast_nonneg _) d.hmn_pos.le
  have he_nn : 0 ≤ d.eVal := by
    have h13 := d.eH_add_eG_le
    have h1 := d.eG_nonneg
    have hc := d.hcAct_le
    dsimp only [eVal, Eval]; linarith
  fin_cases j <;> dsimp only [vec]
  · exact div_nonneg (Finset.sum_nonneg fun p _ => ellG_nonneg d.hD p) d.hmn_pos.le
  · exact div_nonneg (Finset.sum_nonneg fun p _ => kayG_nonneg d.hD p) d.hmn_pos.le
  · exact div_nonneg (Finset.sum_nonneg fun h _ => ellH_nonneg d.hD h) d.hmn_pos.le
  · exact div_nonneg (Finset.sum_nonneg fun h _ => kayH_nonneg d.hD h) d.hmn_pos.le
  · exact div_nonneg (Finset.sum_nonneg fun g _ => div_nonneg (Nat.cast_nonneg _) d.hn_pos.le)
      (mul_pos d.hm_pos d.hy_pos).le
  · exact div_nonneg (Finset.sum_nonneg fun h _ => div_nonneg (Nat.cast_nonneg _) d.hm_pos.le)
      (mul_pos d.hn_pos d.hx_pos).le
  · exact he_nn
  · exact div_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le)
      (le_min (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le) (by linarith [d.hy_le1])))
      (mul_pos d.hm_pos d.hy_pos).le
  · exact div_nonneg (Finset.sum_nonneg fun h _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) d.hm_pos.le)
      (le_min (div_nonneg (Nat.cast_nonneg _) d.hm_pos.le) (by linarith [d.hx_le1])))
      (mul_pos d.hn_pos d.hx_pos).le
  · exact div_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le)
      (le_min (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le) (by linarith [d.hy_le1]))) d.hm_pos.le
  · exact div_nonneg (Finset.sum_nonneg fun h _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) d.hm_pos.le)
      (le_min (div_nonneg (Nat.cast_nonneg _) d.hm_pos.le) (by linarith [d.hx_le1]))) d.hn_pos.le
  · norm_num

-- ---- Symmetry equalities between `d` and `d.swap` ----

lemma swap_x : d.swap.x = d.y := rfl
lemma swap_y : d.swap.y = d.x := rfl
lemma swap_lVal : d.swap.lVal = d.LVal := by
  dsimp only [lVal, LVal, swap, m, n, ellG, ellH, sliceG, sliceH]
  rw [mul_comm (gamma H : ℝ) (gamma G : ℝ)]
  congr 1; refine Finset.sum_congr rfl fun h _ => ?_
  have hc : ((d.D.image Prod.swap).filter (fun p => p.1 ∈ closedNbhd H h)).card =
      (d.D.filter (fun p => p.2 ∈ closedNbhd H h)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h1⟩, by simp⟩
  rw [hc]

lemma swap_kVal : d.swap.kVal = d.KVal := by
  dsimp only [kVal, KVal, swap, m, n, kayG, kayH, sliceG, sliceH]
  rw [mul_comm (gamma H : ℝ) (gamma G : ℝ)]
  congr 1; refine Finset.sum_congr rfl fun h _ => ?_
  have hc1 : ((d.D.image Prod.swap).filter (fun p => p.1 ∈ closedNbhd H h)).card =
      (d.D.filter (fun p => p.2 ∈ closedNbhd H h)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h1⟩, by simp⟩
  have hc2 : (layerG (d.D.image Prod.swap) h).card = (layerH d.D h).card := by
    have heq : layerG (d.D.image Prod.swap) h = layerH d.D h := layerG_swap d.D h
    rw [heq]
  rw [hc1, hc2]

lemma swap_LVal : d.swap.LVal = d.lVal := by
  dsimp only [LVal, lVal, swap, m, n, ellH, ellG, sliceH, sliceG]
  rw [mul_comm (gamma H : ℝ) (gamma G : ℝ)]
  congr 1; refine Finset.sum_congr rfl fun p _ => ?_
  have hc : ((d.D.image Prod.swap).filter (fun q => q.2 ∈ closedNbhd G p)).card =
      (d.D.filter (fun q => q.1 ∈ closedNbhd G p)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h1⟩, by simp⟩
  rw [hc]

lemma swap_KVal : d.swap.KVal = d.kVal := by
  dsimp only [KVal, kVal, swap, m, n, kayH, kayG, sliceH, sliceG]
  rw [mul_comm (gamma H : ℝ) (gamma G : ℝ)]
  congr 1; refine Finset.sum_congr rfl fun p _ => ?_
  have hc1 : ((d.D.image Prod.swap).filter (fun q => q.2 ∈ closedNbhd G p)).card =
      (d.D.filter (fun q => q.1 ∈ closedNbhd G p)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h1⟩, by simp⟩
  have hc2 : (layerH (d.D.image Prod.swap) p).card = (layerG d.D p).card := by
    have heq : layerH (d.D.image Prod.swap) p = layerG d.D p := layerH_swap d.D p
    rw [heq]
  rw [hc1, hc2]

lemma swap_zVal : d.swap.zVal = d.ZVal := rfl
lemma swap_ZVal : d.swap.ZVal = d.zVal := rfl

lemma swap_vVal : d.swap.vVal = d.VVal := by
  dsimp only [vVal, VVal, swap, rG, rH, tauG, tauH, tG, tH, WG, WH, m, n, x, y]
  congr 1; refine Finset.sum_congr rfl fun h _ => ?_
  have hc : (layerG (d.D.image Prod.swap) h).card = (layerH d.D h).card := by
    have heq : layerG (d.D.image Prod.swap) h = layerH d.D h := layerG_swap d.D h
    rw [heq]
  rw [hc]

lemma swap_VVal : d.swap.VVal = d.vVal := by
  dsimp only [VVal, vVal, swap, rH, rG, tauH, tauG, tH, tG, WH, WG, m, n, x, y]
  congr 1; refine Finset.sum_congr rfl fun g _ => ?_
  have hc : (layerH (d.D.image Prod.swap) g).card = (layerG d.D g).card := by
    have heq : layerH (d.D.image Prod.swap) g = layerG d.D g := layerH_swap d.D g
    rw [heq]
  rw [hc]

lemma swap_wVal : d.swap.wVal = d.WVal := by
  dsimp only [wVal, WVal, swap, sG, sH, tauG, tauH, tG, tH, WG, WH, m, n, x, y]
  congr 1; refine Finset.sum_congr rfl fun h _ => ?_
  have hc1 : ((d.D.image Prod.swap).filter (fun p => p.1 = h ∧ p.2 ∉ d.PG)).card =
      (d.D.filter (fun p => p.1 ∉ d.PG ∧ p.2 = h)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2, h1⟩, by simp⟩
  have hc2 : (layerG (d.D.image Prod.swap) h).card = (layerH d.D h).card := by
    have heq : layerG (d.D.image Prod.swap) h = layerH d.D h := layerG_swap d.D h
    rw [heq]
  rw [hc1, hc2]

lemma swap_WVal : d.swap.WVal = d.wVal := by
  dsimp only [WVal, wVal, swap, sH, sG, tauH, tauG, tH, tG, WH, WG, m, n, x, y]
  congr 1; refine Finset.sum_congr rfl fun g _ => ?_
  have hc1 : ((d.D.image Prod.swap).filter (fun p => p.1 ∉ d.PH ∧ p.2 = g)).card =
      (d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2, h1⟩, by simp⟩
  have hc2 : (layerH (d.D.image Prod.swap) g).card = (layerG d.D g).card := by
    have heq : layerH (d.D.image Prod.swap) g = layerG d.D g := layerH_swap d.D g
    rw [heq]
  rw [hc1, hc2]

lemma swap_w0 : d.swap.w0 = d.W0 := by
  dsimp only [w0, W0, swap, WG, BH, WH, BG, m, n]
  rw [mul_comm (gamma H : ℝ) (gamma G : ℝ)]
  congr 1
  have hc : ((d.D.image Prod.swap).filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet H d.PH ∧
      p.2 ∈ closedNbhdSet G d.PG \ d.PG)).card =
      (d.D.filter (fun p => p.1 ∈ closedNbhdSet G d.PG \ d.PG ∧
        p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2, h1⟩, by simp⟩
  exact_mod_cast hc

lemma swap_W0 : d.swap.W0 = d.w0 := by
  dsimp only [W0, w0, swap, BG, WH, BH, WG, m, n]
  rw [mul_comm (gamma H : ℝ) (gamma G : ℝ)]
  congr 1
  have hc : ((d.D.image Prod.swap).filter (fun p => p.1 ∈ closedNbhdSet H d.PH \ d.PH ∧
      p.2 ∈ Finset.univ \ closedNbhdSet G d.PG)).card =
      (d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧
        p.2 ∈ closedNbhdSet H d.PH \ d.PH)).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h2, h1⟩, by simp⟩
  exact_mod_cast hc

lemma swap_Eval : d.swap.Eval = -d.Eval := by
  dsimp only [Eval, eG, eH]
  rw [d.swap_W0, d.swap_w0, d.swap_x, d.swap_y, d.swap_ZVal, d.swap_zVal]
  ring

end SharedData

variable (d : VizingData G H)

-- ---- The 11 Core Mathematical Row Soundness Lemmas (in canonical `dir = false` orientation) ----

/-- Row `e`: `0 ≤ 2*(7/10 - 1 + pi) - eVal`. -/
lemma row_e_sound : 0 ≤ 2 * ((7 / 10 : ℝ) - 1 + d.pi) - d.eVal := by
  have h13 := d.eH_add_eG_le
  have hQ0 : 0 ≤ d.Q0 := div_nonneg (Nat.cast_nonneg _) d.hmn_pos.le
  have heH := d.eH_nonneg
  have hc := d.hcAct_le
  dsimp only [eVal, Eval]; linarith

/-- Eq. (14) lower bounds on `P` and `T` in terms of `W0, w0, Q0, pi`. -/
lemma P_ge_white :
    2 * d.W0 + d.w0 + 3 * d.Q0 - 2 * d.pi ≤
    2 * d.x * d.ZVal + d.y * d.zVal + d.Eval - (3 - 3 * (7 / 10 : ℝ) - d.pi) := by
  have h13 := d.eH_add_eG_le
  have hc := d.hcAct_le
  dsimp only [Eval, eG, eH] at *
  linarith

lemma T_ge_white :
    3 * d.W0 + d.w0 + 4 * d.Q0 - 3 * d.pi ≤
    3 * d.x * d.ZVal + d.y * d.zVal + 2 * d.Eval - (4 - 4 * (7 / 10 : ℝ) - d.pi) := by
  have h13 := d.eH_add_eG_le
  have hc := d.hcAct_le
  dsimp only [Eval, eG, eH] at *
  linarith

/-- Row `first` (Eq. 15): `0 ≤ T + pi + L`. -/
lemma row_first_sound :
    0 ≤ (3 * d.x * d.ZVal + d.y * d.zVal + 2 * d.Eval - (4 - 4 * (7 / 10 : ℝ) - d.pi)) +
      d.pi + d.LVal := by
  have hPG_half : 2 * d.PG.card ≤ gamma G := by
    rw [d.hPG_card]
    have h1 : (rho G : ℝ) / (gamma G : ℝ) ≤ 1 / 2 := d.hx_half
    have h2 : (2 : ℝ) * (rho G : ℝ) ≤ (gamma G : ℝ) := by
      have := (div_le_iff₀ d.hm_pos).mp h1; dsimp only [m] at this; linarith
    exact_mod_cast h2
  have h15 := first_white_cover_eq15 d.hD d.hPG hPG_half d.hPH
  -- Show `|D| - |PH| * gamma G - |D ∩ (V × WH)| = ∑_{h ∈ PH} ellH D h`!
  have hL_eq : (d.D.card : ℝ) - (d.PH.card : ℝ) * (gamma G : ℝ) -
      ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) =
      ∑ h ∈ d.PH, ellH (G := G) (H := H) d.D h := by
    have hpart : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card +
        (d.D.filter (fun p => p.2 ∈ d.WH)).card = d.D.card := by
      have hd : Disjoint (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH))
          (d.D.filter (fun p => p.2 ∈ d.WH)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [WH, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have hbi : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card =
        ∑ h ∈ d.PH, (sliceH d.D (closedNbhd H h)).card := by
      have hd : Set.PairwiseDisjoint (d.PH : Set W) (fun h => sliceH d.D (closedNbhd H h)) := by
        intro h₁ hh₁ h₂ hh₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact Finset.disjoint_left.mp (d.hPH h₁ hh₁ h₂ hh₂ hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← Finset.card_biUnion hd]
      congr 1; ext p; simp only [sliceH, mem_filter, mem_biUnion, mem_closedNbhdSet]
      constructor
      · rintro ⟨hpD, h, hh, hph⟩; exact ⟨h, hh, hpD, hph⟩
      · rintro ⟨h, hh, hpD, hph⟩; exact ⟨hpD, h, hh, hph⟩
    have hnat : (∑ h ∈ d.PH, (sliceH d.D (closedNbhd H h)).card) +
        (d.D.filter (fun p => p.2 ∈ d.WH)).card = d.D.card := by rw [← hbi, hpart]
    have hreal : (∑ h ∈ d.PH, ((sliceH d.D (closedNbhd H h)).card : ℝ)) +
        ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) = (d.D.card : ℝ) := by exact_mod_cast hnat
    simp only [ellH, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hdiv := div_le_div_of_nonneg_right h15 d.hmn_pos.le
  have hL_eq' : (d.D.card : ℝ) - (d.PH.card : ℝ) * (gamma G : ℝ) -
      ((d.D.filter (fun p => p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card : ℝ) =
      ∑ h ∈ d.PH, ellH (G := G) (H := H) d.D h := hL_eq
  rw [hL_eq'] at hdiv
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
  have h2pi : 2 * ((gamma G : ℝ) - (d.PG.card : ℝ)) * ((gamma H : ℝ) - (d.PH.card : ℝ)) / (d.m * d.n) =
      2 * d.pi := by
    change 2 * (d.m - (d.PG.card : ℝ)) * (d.n - (d.PH.card : ℝ)) / (d.m * d.n) = 2 * d.pi
    rw [hPGc, hPHc]; dsimp only [pi]; field_simp [hm_ne, hn_ne]; try ring
  have hrhs : (3 * ((d.D.filter (fun p => p.1 ∈ closedNbhdSet G d.PG \ d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card : ℝ) +
      ((d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ closedNbhdSet H d.PH \ d.PH)).card : ℝ) +
      4 * ((d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card : ℝ) +
      ∑ h ∈ d.PH, ellH (G := G) (H := H) d.D h) / (d.m * d.n) =
      3 * d.W0 + d.w0 + 4 * d.Q0 + d.LVal := by
    have hc1 : (d.D.filter (fun p => p.1 ∈ closedNbhdSet G d.PG \ d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card =
        (d.D.filter (fun p => p.1 ∈ d.BG ∧ p.2 ∈ d.WH)).card := by congr 1
    have hc2 : (d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ closedNbhdSet H d.PH \ d.PH)).card =
        (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.BH)).card := by congr 1
    have hc3 : (d.D.filter (fun p => p.1 ∈ Finset.univ \ closedNbhdSet G d.PG ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card =
        (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.WH)).card := by congr 1
    rw [hc1, hc2, hc3]; dsimp only [W0, w0, Q0, LVal]; field_simp [hm_ne, hn_ne]
  rw [h2pi, hrhs] at hdiv
  linarith [d.T_ge_white]

/-- Row `cap`: `0 ≤ x - z`. -/
lemma row_cap_sound : 0 ≤ d.x - d.zVal := by
  have hyz := d.y_mul_z_eq
  have hle : ∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ) ≤ (d.PH.card : ℝ) * (rho G : ℝ) := by
    calc ∑ h ∈ d.PH, ((d.R h ∩ d.WG).card : ℝ)
        ≤ ∑ _h ∈ d.PH, (rho G : ℝ) := by
          apply Finset.sum_le_sum; intro h hh
          have h1 : (d.R h ∩ d.WG).card ≤ (d.R h).card := Finset.card_le_card inter_subset_left
          have h2 : (d.R h).card ≤ rho G := card_le_rhoSet (subset_univ _) (d.hR_pack h hh)
          exact_mod_cast le_trans h1 h2
      _ = (d.PH.card : ℝ) * (rho G : ℝ) := by simp
  have hdiv := div_le_div_of_nonneg_right hle d.hmn_pos.le
  rw [← hyz] at hdiv
  have hxy : (d.PH.card : ℝ) * (rho G : ℝ) / (d.m * d.n) = d.y * d.x := by
    rw [d.hPH_card]; dsimp only [x, y]; field_simp [d.hm_pos.ne', d.hn_pos.ne']
  rw [hxy] at hdiv
  nlinarith [d.hy_pos]

/-- Row `D` (Eq. 6): `0 ≤ (1/10 + y - x) - l - k`. -/
lemma row_D_sound : 0 ≤ (1 / 10 : ℝ) + d.y - d.x - d.lVal - d.kVal := by
  have hpot := packing_potential_A2 d.hD d.hn d.hPG
  have hA_pos : 0 < 2 - d.y := by linarith [d.hy_le1]
  have hphi_nn : 0 ≤ d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g) :=
    mul_nonneg d.hn_pos.le (Finset.sum_nonneg fun g _ =>
      phi_nonneg hA_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le))
  have hdiv := div_le_div_of_nonneg_right hpot d.hmn_pos.le
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hrhs : (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) /
      (d.m * d.n) = 3 * d.cAct - 2 + d.y - d.x := by
    rw [hPGc]; dsimp only [cAct, y]; field_simp [hm_ne, hn_ne]; try ring
  have hlhs : ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
      d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) =
      d.lVal + d.kVal + (d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) := by
    dsimp only [lVal, kVal]; ring
  change ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
      d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) ≤
    (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) / (d.m * d.n) at hdiv
  rw [hlhs, hrhs] at hdiv
  have hphi_div : 0 ≤ (d.n * ∑ g ∈ d.WG, phi (2 - d.y) 2 (d.tG g)) / (d.m * d.n) :=
    div_nonneg hphi_nn d.hmn_pos.le
  linarith [d.hcAct_le]

/-- Admissibility of `J_U = 3 - 2 * (7/10 - x) / (1 - x)` with `j = 3`. -/
lemma JU_pos : 0 < 3 - 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x) := by
  have h1x : 0 < 1 - d.x := by linarith [d.x_le_half]
  rw [sub_pos, div_lt_iff₀ h1x]
  linarith [d.x_le_half]

lemma JU_adm (C : Finset W) :
    (3 - 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x)) * (gamma H : ℝ) - 3 * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
  have htp := two_packing_dom_bound d.hD d.hPG
  have hPG_le : d.PG.card ≤ gamma G := packing_le_gammaSet (subset_univ _) d.hPG
  have htp_r : 2 * (d.PG.card : ℝ) * d.n + (d.m - (d.PG.card : ℝ)) * (rho2 H : ℝ) ≤ 2 * (d.D.card : ℝ) := by
    have hnat : 2 * d.PG.card * gamma H + (gamma G - d.PG.card) * rho2 H ≤ 2 * d.D.card := htp
    have hcast : (2 : ℝ) * (d.PG.card : ℝ) * (gamma H : ℝ) + ((gamma G - d.PG.card : ℕ) : ℝ) * (rho2 H : ℝ) ≤
        2 * (d.D.card : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hPG_le] at hcast; exact hcast
  have h1x : 0 < 1 - d.x := by linarith [d.x_le_half]
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hrho2_le : (rho2 H : ℝ) / d.n ≤ 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x) := by
    rw [div_le_div_iff₀ d.hn_pos h1x]
    have hdiv := div_le_div_of_nonneg_right htp_r d.hmn_pos.le
    rw [hPGc] at hdiv
    have h1 : (2 * (d.m * d.x) * d.n + (d.m - d.m * d.x) * (rho2 H : ℝ)) / (d.m * d.n) =
        2 * d.x + (1 - d.x) * ((rho2 H : ℝ) / d.n) := by field_simp [hm_ne, hn_ne]; try ring
    have h2 : 2 * (d.D.card : ℝ) / (d.m * d.n) = 2 * d.cAct := by dsimp only [cAct]; ring
    rw [h1, h2] at hdiv
    have h3 : (1 - d.x) * ((rho2 H : ℝ) / d.n) ≤ 2 * ((7 / 10 : ℝ) - d.x) := by linarith [d.hcAct_le]
    have h4 := mul_le_mul_of_nonneg_right h3 d.hn_pos.le
    have h5 : (1 - d.x) * ((rho2 H : ℝ) / d.n) * d.n = (rho2 H : ℝ) * (1 - d.x) := by
      field_simp [hn_ne]; try ring
    linarith
  have hadm := admissible_J2 d.hn C
  have hmul : (3 - 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x)) * d.n ≤ (3 - (rho2 H : ℝ) / d.n) * d.n :=
    mul_le_mul_of_nonneg_right (by linarith) d.hn_pos.le
  dsimp only [n] at hmul; linarith

/-- Admissibility of `J_3 = 3 - 2*(x + 1/10)/(2 - x) - 3*y/2` with `j = 3`. -/
lemma J3_pos : 0 < 3 - 2 * (d.x + 1 / 10) / (2 - d.x) - 3 * d.y / 2 := by
  have h2x : 0 < 2 - d.x := by linarith [d.x_le_half]
  have hfrac : 2 * (d.x + 1 / 10) / (2 - d.x) ≤ 4 / 5 := by
    rw [div_le_iff₀ h2x]; linarith [d.x_le_half]
  linarith [d.y_le_half]

lemma J3_le_3A_half : 2 * (3 - 2 * (d.x + 1 / 10) / (2 - d.x) - 3 * d.y / 2) ≤ 3 * (2 - d.y) := by
  have h2x : 0 < 2 - d.x := by linarith [d.x_le_half]
  have hpos : 0 ≤ 2 * (d.x + 1 / 10) / (2 - d.x) := div_nonneg (by linarith [d.hx_pos]) h2x.le
  linarith

lemma J3_adm (C : Finset W) :
    (3 - 2 * (d.x + 1 / 10) / (2 - d.x) - 3 * d.y / 2) * (gamma H : ℝ) - 3 * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
  have hsr := small_ratio_two_packing_bound d.hD d.hm
  have h2x : 0 < 2 - d.x := by linarith [d.x_le_half]
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hdiv := div_le_div_of_nonneg_right hsr d.hmn_pos.le
  have hlhs : (4 * (2 * d.m - (rho G : ℝ)) * d.n + (2 * d.m - (rho G : ℝ)) * (rho2 H : ℝ)) / (d.m * d.n) =
      4 * (2 - d.x) + (2 - d.x) * ((rho2 H : ℝ) / d.n) := by
    dsimp only [x]; field_simp [hm_ne, hn_ne]; try ring
  have hrhs : 12 * (d.D.card : ℝ) / (d.m * d.n) = 12 * d.cAct := by dsimp only [cAct]; ring
  change (4 * (2 * d.m - (rho G : ℝ)) * d.n + (2 * d.m - (rho G : ℝ)) * (rho2 H : ℝ)) / (d.m * d.n) ≤
    12 * (d.D.card : ℝ) / (d.m * d.n) at hdiv
  rw [hlhs, hrhs] at hdiv
  have hrho2_le : (rho2 H : ℝ) / (2 * d.n) ≤ 2 * (d.x + 1 / 10) / (2 - d.x) := by
    have h1 : (2 - d.x) * ((rho2 H : ℝ) / d.n) ≤ 4 * (d.x + 1 / 10) := by linarith [d.hcAct_le]
    rw [show (rho2 H : ℝ) / (2 * d.n) = ((rho2 H : ℝ) / d.n) / 2 by ring,
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2x]
    linarith
  have hadm := admissible_J3 d.hn C
  have hy_eq : 3 * (rho H : ℝ) / (2 * d.n) = 3 * d.y / 2 := by dsimp only [y]; ring
  have hmul : (3 - 2 * (d.x + 1 / 10) / (2 - d.x) - 3 * d.y / 2) * d.n ≤
      (3 - (rho2 H : ℝ) / (2 * d.n) - 3 * (rho H : ℝ) / (2 * d.n)) * d.n := by
    rw [hy_eq]; exact mul_le_mul_of_nonneg_right (by linarith) d.hn_pos.le
  dsimp only [n] at hmul; linarith

/-- Helper: general `j = 3` packing potential bound `0 ≤ (28/10 - J - (4 - y - J)*x) - 2*l - k`. -/
lemma j3_potential_norm {J : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - 3 * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ)) :
    0 ≤ (28 / 10 : ℝ) - J - (4 - d.y - J) * d.x - 2 * d.lVal - d.kVal := by
  have hpot := packing_potential_j3 d.hD d.hn d.hPG J hJ hJ_adm
  have hphi_nn : 0 ≤ d.n * ∑ g ∈ d.WG, phi J 3 (d.tG g) :=
    mul_nonneg d.hn_pos.le (Finset.sum_nonneg fun g _ =>
      phi_nonneg hJ (by norm_num) (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le))
  have hdiv := div_le_div_of_nonneg_right hpot d.hmn_pos.le
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hlhs : (2 * (∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) +
      (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
      d.n * ∑ g ∈ d.WG, phi J 3 (d.tG g)) / (d.m * d.n) =
      2 * d.lVal + d.kVal + (d.n * ∑ g ∈ d.WG, phi J 3 (d.tG g)) / (d.m * d.n) := by
    dsimp only [lVal, kVal]; ring
  have hrhs : (4 * (d.D.card : ℝ) - J * d.m * d.n - (4 * d.n - (rho H : ℝ) - J * d.n) * (d.PG.card : ℝ)) /
      (d.m * d.n) = 4 * d.cAct - J - (4 - d.y - J) * d.x := by
    rw [hPGc]; dsimp only [cAct, y]; field_simp [hm_ne, hn_ne]; try ring
  change (2 * (∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) +
      (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
      d.n * ∑ g ∈ d.WG, phi J 3 (d.tG g)) / (d.m * d.n) ≤
    (4 * (d.D.card : ℝ) - J * d.m * d.n - (4 * d.n - (rho H : ℝ) - J * d.n) * (d.PG.card : ℝ)) /
      (d.m * d.n) at hdiv
  rw [hlhs, hrhs] at hdiv
  have hphi_div : 0 ≤ (d.n * ∑ g ∈ d.WG, phi J 3 (d.tG g)) / (d.m * d.n) :=
    div_nonneg hphi_nn d.hmn_pos.le
  linarith [d.hcAct_le]

/-- Row `thin` (Eq. 16 at `q = 1/4`). -/
lemma row_thin_sound :
    let J3 : ℝ := 3 - 2 * (d.x + 1 / 10) / (2 - d.x) - 3 * d.y / 2
    let A : ℝ := 2 - d.y
    let T : ℝ := 3 * d.x * d.ZVal + d.y * d.zVal + 2 * d.Eval - (4 - 4 * (7 / 10 : ℝ) - d.pi)
    let b0 : ℝ := d.x * d.y + 2 * d.lVal - d.kVal
    let a0 : ℝ := (28 / 10 : ℝ) - J3 - (4 - d.y - J3) * d.x - 2 * d.lVal - d.kVal
    0 ≤ ((21 / 8 : ℝ) * A - J3) * T + (5 / 2 : ℝ) * d.wVal +
      (1 - d.y) * ((21 / 4 : ℝ) * b0 + 4 * (a0 - (1 / 6 : ℝ) * d.wVal)) := by
  intro J3 A T b0 a0
  have h16 := j3_thinning_eq16 d.hD d.hn d.hPG d.hPH d.J3_pos d.J3_le_3A_half d.J3_adm
  have hdiv := div_le_div_of_nonneg_right h16 (mul_pos d.hmn_pos d.hn_pos).le
  rw [zero_div] at hdiv
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
  -- Exact identity: |D ∩ (BG × W)| / (m * n) = x * y + 2 * l - k = b0!
  have hb0_eq : ((sliceG d.D d.BG).card : ℝ) / (d.m * d.n) = b0 := by
    have hsplit : (sliceG d.D (closedNbhdSet G d.PG)).card =
        (sliceG d.D d.PG).card + (sliceG d.D d.BG).card := by
      have hd : Disjoint (sliceG d.D d.PG) (sliceG d.D d.BG) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [sliceG, BG, mem_union, mem_filter, mem_sdiff]
      constructor
      · intro ⟨hpD, hpN⟩
        by_cases hpP : p.1 ∈ d.PG
        · exact Or.inl ⟨hpD, hpP⟩
        · exact Or.inr ⟨hpD, hpN, hpP⟩
      · rintro (⟨hpD, hpP⟩ | ⟨hpD, hpN, _⟩)
        · exact ⟨hpD, subset_closedNbhdSet G d.PG hpP⟩
        · exact ⟨hpD, hpN⟩
    have hNR : ((sliceG d.D (closedNbhdSet G d.PG)).card : ℝ) =
        ∑ p ∈ d.PG, ((sliceG d.D (closedNbhd G p)).card : ℝ) := by
      exact_mod_cast card_filter_closedNbhdSet_of_packing d.D d.hPG
    have hPR : ((sliceG d.D d.PG).card : ℝ) = ∑ p ∈ d.PG, ((layerG d.D p).card : ℝ) := by
      exact_mod_cast card_filter_mem_eq_sum_layerG d.D d.PG
    have hell : ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p =
        (∑ p ∈ d.PG, ((sliceG d.D (closedNbhd G p)).card : ℝ)) - (d.PG.card : ℝ) * d.n := by
      simp only [ellG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
    have hkay : ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p =
        (∑ p ∈ d.PG, ((sliceG d.D (closedNbhd G p)).card : ℝ)) +
        (∑ p ∈ d.PG, ((layerG d.D p).card : ℝ)) - (d.PG.card : ℝ) * (2 * d.n - (rho H : ℝ)) := by
      simp only [kayG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n]; ring
    have hBG_r : ((sliceG d.D d.BG).card : ℝ) =
        (d.PG.card : ℝ) * (rho H : ℝ) +
        2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) -
        (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p) := by
      have hsp_r : ((sliceG d.D (closedNbhdSet G d.PG)).card : ℝ) =
          ((sliceG d.D d.PG).card : ℝ) + ((sliceG d.D d.BG).card : ℝ) := by exact_mod_cast hsplit
      linarith
    rw [hBG_r, hPGc]; dsimp only [b0, lVal, kVal, y]; field_simp [hm_ne, hn_ne]; try ring
  -- Relate `wSum / (m * n)` to `d.wVal`!
  have hw_eq : (∑ g ∈ d.WG, ((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) *
      min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y)) / (d.m * d.n) = d.wVal := by
    dsimp only [wVal, sG, tauG, tG]
    have hpt : ∀ g ∈ d.WG, ((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) / d.n *
        min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y) =
        (((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) *
          min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y)) / d.n := fun g _ => by ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, div_div, mul_comm d.n d.m]
  -- Relate `a0_raw / (m * n) ≤ a0`!
  have ha0_le : (4 * (d.D.card : ℝ) - J3 * d.m * d.n - (4 * d.n - (rho H : ℝ) - J3 * d.n) * (d.PG.card : ℝ) -
      2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) - (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p)) /
      (d.m * d.n) ≤ a0 := by
    rw [hPGc]
    have heq : (4 * (d.D.card : ℝ) - J3 * d.m * d.n - (4 * d.n - (rho H : ℝ) - J3 * d.n) * (d.m * d.x) -
        2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) - (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p)) /
        (d.m * d.n) =
        4 * d.cAct - J3 - (4 - d.y - J3) * d.x - 2 * d.lVal - d.kVal := by
      dsimp only [cAct, y, lVal, kVal]; field_simp [hm_ne, hn_ne]; try ring
    rw [heq]; dsimp only [a0]; linarith [d.hcAct_le]
  have hD3_pos : 0 < (21 / 8 : ℝ) * A - J3 := by dsimp only [A, J3]; linarith [d.J3_le_3A_half, d.hy_le1]
  have hT_ge : 3 * d.W0 + d.w0 + 4 * d.Q0 - 3 * d.pi ≤ T := d.T_ge_white
  -- Rewrite normalized hdiv cleanly!
  set wSum : ℝ := ∑ g ∈ d.WG,
    ((d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card : ℝ) *
    min (((layerG d.D g).card : ℝ) / d.n) (1 - d.y)
  set a0_raw : ℝ := 4 * (d.D.card : ℝ) - J3 * d.m * d.n -
    (4 * d.n - (rho H : ℝ) - J3 * d.n) * (d.PG.card : ℝ) -
    2 * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p) - (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p)
  have hnorm :
      (((21 / 8 : ℝ) * A - J3) * d.n *
        (3 * ((d.D.filter (fun p => p.1 ∈ d.BG ∧ p.2 ∈ d.WH)).card : ℝ) +
         ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.BH)).card : ℝ) +
         4 * ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.WH)).card : ℝ) -
         3 * (d.m - (d.PG.card : ℝ)) * (d.n - (d.PH.card : ℝ))) +
        (5 / 2 : ℝ) * d.n * wSum +
        (d.n - (d.PH.card : ℝ)) * ((21 / 4 : ℝ) * ((sliceG d.D d.BG).card : ℝ) +
          4 * (a0_raw - (1 / 6 : ℝ) * wSum))) / (d.m * d.n * d.n) =
      ((21 / 8 : ℝ) * A - J3) * (3 * d.W0 + d.w0 + 4 * d.Q0 - 3 * d.pi) +
      (5 / 2 : ℝ) * (wSum / (d.m * d.n)) +
      (1 - d.y) * ((21 / 4 : ℝ) * (((sliceG d.D d.BG).card : ℝ) / (d.m * d.n)) +
        4 * (a0_raw / (d.m * d.n) - (1 / 6 : ℝ) * (wSum / (d.m * d.n)))) := by
    rw [hPGc, hPHc]; dsimp only [W0, w0, Q0, pi]; field_simp [hm_ne, hn_ne]; try ring
  change 0 ≤ (((21 / 8 : ℝ) * A - J3) * d.n *
        (3 * ((d.D.filter (fun p => p.1 ∈ d.BG ∧ p.2 ∈ d.WH)).card : ℝ) +
         ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.BH)).card : ℝ) +
         4 * ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 ∈ d.WH)).card : ℝ) -
         3 * (d.m - (d.PG.card : ℝ)) * (d.n - (d.PH.card : ℝ))) +
        (5 / 2 : ℝ) * d.n * wSum +
        (d.n - (d.PH.card : ℝ)) * ((21 / 4 : ℝ) * ((sliceG d.D d.BG).card : ℝ) +
          4 * (a0_raw - (1 / 6 : ℝ) * wSum))) / (d.m * d.n * d.n) at hdiv
  rw [hnorm, hb0_eq, hw_eq] at hdiv
  have h1y_nn : 0 ≤ 1 - d.y := by linarith [d.hy_le1]
  nlinarith

/-- Row `swap` (Eq. 19): unified for `j = 2` (`A`) and `j = 3` (`U`), when `s ≤ 2`, `B ≤ 1 - y`, `b ≥ 0`. -/
lemma row_swap_sound
    {j : ℕ} (hj : 2 ≤ j) {J r : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 1 ≤ r)
    (hs2 : (r ^ 2 - 1) / ((j : ℝ) - 1) ≤ 2)
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - d.y)
    (hb_nn : 0 ≤ ((j : ℝ) + 1 - d.y - J) -
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2)) :
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    let h : ℝ := s / 2
    let N : ℝ := (j : ℝ) + 1 - d.y - J
    let M : ℝ := ((j : ℝ) + 1) * (7 / 10 : ℝ) - J - N * d.x
    let a : ℝ := ((j : ℝ) - 1) * (1 - d.y) + B
    let b : ℝ := N - B
    0 ≤ d.y * (M + s * d.lVal - h * d.kVal + ((j : ℝ) - 1) * d.vVal - a * d.zVal) + b * d.KVal := by
  intro s B h N M a b
  have hmin_eq : min 1 (s / 2) = h := min_eq_right (by linarith)
  -- Sum inverse_swap_unified over h0 ∈ d.PH!
  have hpt : ∀ h0 ∈ d.PH,
      a * ((d.R h0 ∩ d.WG).card : ℝ) ≤
      (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) +
      s * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) -
      h * (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) +
      b * ((d.PG.card : ℝ) - ((d.R h0).card : ℝ)) +
      ((j : ℝ) - 1) * ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g := by
    intro h0 hh0
    have hsw := inverse_swap_unified d.hD d.hn d.hPG (d.hR_pack h0 hh0) hj hJ hJ_adm hr d.hy_half hB_le
    dsimp only at hsw
    rw [hmin_eq] at hsw
    exact hsw
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  -- Apply duplicate_witness_eq12 to bound ∑ (|PG| - |R h0|) ≤ ∑ kayH!
  have hdw := (duplicate_witness_eq12 d.hD d.hn d.hPG_card d.hPH d.hPH_card d.R d.hR_sub d.hR_2m).2
  have hdelta_nn : 0 ≤ ∑ g ∈ d.WG, d.n * max 0 (d.tG g - ((d.D.filter (fun p => p.1 = g ∧ p.2 ∈ d.WH)).card : ℝ) / d.n - d.y) :=
    Finset.sum_nonneg fun g _ => mul_nonneg d.hn_pos.le (le_max_left _ _)
  have hdef_le : ∑ h0 ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h0).card : ℝ)) ≤
      ∑ h0 ∈ d.PH, kayH (G := G) (H := H) d.D h0 := by
    dsimp only at hdw; dsimp only [WG, WH, tG, y, n] at hdelta_nn
    have hdelta_eq : ∑ g ∈ Finset.univ \ closedNbhdSet G d.PG, (gamma H : ℝ) *
        max 0 (((layerG d.D g).card : ℝ) / (gamma H : ℝ) -
          ((d.D.filter (fun p => p.1 = g ∧ p.2 ∈ Finset.univ \ closedNbhdSet H d.PH)).card : ℝ) / (gamma H : ℝ) -
          (rho H : ℝ) / (gamma H : ℝ)) ≥ 0 := hdelta_nn
    linarith
  have hb_def := mul_le_mul_of_nonneg_left hdef_le hb_nn
  -- Rewrite double sum of tauG over R h0 ∩ WG as d.m * d.n * d.y * d.vVal!
  have hv_sum : ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g = d.m * d.n * d.y * d.vVal := by
    have hswap : ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g =
        ∑ g ∈ d.WG, ((d.PH.filter (fun h0 => g ∈ d.R h0)).card : ℝ) * d.tauG g := by
      calc ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g
          = ∑ h0 ∈ d.PH, ∑ g ∈ d.WG, if g ∈ d.R h0 then d.tauG g else 0 := by
              refine Finset.sum_congr rfl fun h0 _ => ?_
              rw [← Finset.sum_filter]; congr 1; ext g; simp [mem_inter, mem_filter, and_comm]
        _ = ∑ g ∈ d.WG, ∑ h0 ∈ d.PH, if g ∈ d.R h0 then d.tauG g else 0 := Finset.sum_comm
        _ = ∑ g ∈ d.WG, ((d.PH.filter (fun h0 => g ∈ d.R h0)).card : ℝ) * d.tauG g := by
              refine Finset.sum_congr rfl fun g _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]; dsimp only [vVal, rG]
    have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
    have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
    have hy_ne : d.y ≠ 0 := d.hy_pos.ne'
    field_simp [hm_ne, hn_ne, hy_ne]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by field_simp [hn_ne]
  -- Divide by m * n!
  have hdiv := div_le_div_of_nonneg_right hsum d.hmn_pos.le
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
  have hLHS : a * (∑ h0 ∈ d.PH, ((d.R h0 ∩ d.WG).card : ℝ)) / (d.m * d.n) = d.y * (a * d.zVal) := by
    rw [mul_div_assoc, ← d.y_mul_z_eq]; ring
  have hRHS1 : (d.PH.card : ℝ) * (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) /
      (d.m * d.n) = d.y * (((j : ℝ) + 1) * d.cAct - J - N * d.x) := by
    rw [hPHc, hPGc]; dsimp only [cAct]; field_simp [hm_ne, hn_ne]; try ring
  have hRHS2 : (d.PH.card : ℝ) * (s * ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) =
      d.y * (s * d.lVal) := by
    rw [hPHc, ← Finset.sum_div]; dsimp only [lVal]; field_simp [hm_ne, hn_ne]; try ring
  have hRHS3 : (d.PH.card : ℝ) * (h * ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) =
      d.y * (h * d.kVal) := by
    rw [hPHc, ← Finset.sum_div]; dsimp only [kVal]; field_simp [hm_ne, hn_ne]; try ring
  have hRHS4 : b * (∑ h0 ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h0).card : ℝ))) / (d.m * d.n) ≤ b * d.KVal := by
    dsimp only [KVal]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hb_def d.hmn_pos.le
  have hRHS5 : ((j : ℝ) - 1) * (∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g) / (d.m * d.n) =
      d.y * (((j : ℝ) - 1) * d.vVal) := by
    rw [hv_sum]; field_simp [hm_ne, hn_ne]; try ring
  have hsplit_div :
      ((d.PH.card : ℝ) * (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) +
       (d.PH.card : ℝ) * (s * ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) -
       (d.PH.card : ℝ) * (h * ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) +
       b * ∑ h0 ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h0).card : ℝ)) +
       ((j : ℝ) - 1) * ∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g) / (d.m * d.n) =
      (d.PH.card : ℝ) * (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ)) / (d.m * d.n) +
      (d.PH.card : ℝ) * (s * ∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) -
      (d.PH.card : ℝ) * (h * ∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n) / (d.m * d.n) +
      b * (∑ h0 ∈ d.PH, ((d.PG.card : ℝ) - ((d.R h0).card : ℝ))) / (d.m * d.n) +
      ((j : ℝ) - 1) * (∑ h0 ∈ d.PH, ∑ g ∈ d.R h0 ∩ d.WG, d.tauG g) / (d.m * d.n) := by ring
  rw [hLHS, hsplit_div, hRHS1, hRHS2, hRHS3, hRHS5] at hdiv
  have hj1_pos : 0 ≤ (j : ℝ) + 1 := by positivity
  have hc_step : ((j : ℝ) + 1) * d.cAct ≤ ((j : ℝ) + 1) * (7 / 10 : ℝ) :=
    mul_le_mul_of_nonneg_left d.hcAct_le hj1_pos
  have hy_nn : 0 ≤ d.y := d.hy_pos.le
  dsimp only [M]; nlinarith

set_option maxHeartbeats 1200000 in
/-- Row `mix` (Eqs. 24–28): unified for `j = 2` (`A`) and `j = 3` (`U`). -/
lemma row_mix_sound
    {j : ℕ} (hj : 2 ≤ j) {J r t r0 : ℝ} (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ))
    (hr : 1 ≤ r)
    (hs2 : (r ^ 2 - 1) / ((j : ℝ) - 1) ≤ 2)
    (hB_le : ((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2 ≤ 1 - d.y)
    (ha_nn : 0 ≤ ((j : ℝ) - 1) * (1 - d.y) +
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2))
    (hb_nn : 0 ≤ ((j : ℝ) + 1 - d.y - J) -
      (((r ^ 2 - 1) / ((j : ℝ) - 1)) * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0_0 : 0 ≤ r0) (hr0_1 : r0 ≤ 1)
    (hcond1 :
      let s := (r ^ 2 - 1) / ((j : ℝ) - 1)
      let B := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
      let N := (j : ℝ) + 1 - d.y - J
      let M := ((j : ℝ) + 1) * (7 / 10 : ℝ) - J - N * d.x
      let a := ((j : ℝ) - 1) * (1 - d.y) + B
      let b := N - B
      let D := (1 / 10 : ℝ) + d.y - d.x
      let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
      let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
      0 ≤ J0 - 4 * r0 * a * d.x - cap)
    (hcond2 :
      let s := (r ^ 2 - 1) / ((j : ℝ) - 1)
      let B := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
      let N := (j : ℝ) + 1 - d.y - J
      let M := ((j : ℝ) + 1) * (7 / 10 : ℝ) - J - N * d.x
      let a := ((j : ℝ) - 1) * (1 - d.y) + B
      let b := N - B
      let D := (1 / 10 : ℝ) + d.y - d.x
      let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
      let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
      let T0 := J0 - 2 * a * d.x * (1 - (1 - r0) ^ 2)
      let u := 2 * t + t ^ 2
      0 ≤ t ^ 2 * T0 - (u - 1) * cap) :
    let s : ℝ := (r ^ 2 - 1) / ((j : ℝ) - 1)
    let B : ℝ := s * (1 - d.y) - J * ((r - 1) / ((j : ℝ) - 1)) ^ 2
    let h : ℝ := s / 2
    let N : ℝ := (j : ℝ) + 1 - d.y - J
    let M : ℝ := ((j : ℝ) + 1) * (7 / 10 : ℝ) - J - N * d.x
    let a : ℝ := ((j : ℝ) - 1) * (1 - d.y) + B
    let b : ℝ := N - B
    let D : ℝ := (1 / 10 : ℝ) + d.y - d.x
    let Dp : ℝ := (1 / 10 : ℝ) + d.x - d.y
    let m : ℝ := M + s * d.lVal - h * d.kVal
    let P : ℝ := 2 * d.x * d.ZVal + d.y * d.zVal + d.Eval - (3 - 3 * (7 / 10 : ℝ) - d.pi)
    let J0 : ℝ := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
    let T0 : ℝ := J0 - 2 * a * d.x * (1 - (1 - r0) ^ 2)
    let u : ℝ := 2 * t + t ^ 2
    let gain : ℝ := u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * T0) * d.ZVal -
      u * a * d.kVal - t ^ 2 * d.y * (s * (D - d.lVal) + h * d.kVal)
    0 ≤ (1 - d.y) * m + ((j : ℝ) - 1) * d.wVal + a * P + b * (Dp - d.LVal - d.KVal) - gain := by
  intro s B h N M a b D Dp m_lin P J0 T0 u gain
  have hmin_eq : min 1 (s / 2) = h := min_eq_right (by linarith)
  have h24 := mixed_weighted_cover_eq24 d.hD d.hm d.hn d.hPG d.hPG_card d.hPH d.hPH_card
    hj hJ hJ_adm hr d.hy_half hB_le ha_nn hb_nn
  dsimp only at h24
  rw [hmin_eq] at h24
  -- Relate `m0` in `h24` to `m_lin` and `Δ = Jcal - J0`!
  have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
  have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
  have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
  set m0 : ℝ := (((j : ℝ) + 1) * (d.D.card : ℝ) / d.n - J * d.m - N * (d.PG.card : ℝ) +
    s * (∑ p ∈ d.PG, ellG (G := G) (H := H) d.D p / d.n) -
    h * (∑ p ∈ d.PG, kayG (G := G) (H := H) d.D p / d.n)) / d.m
  have hm0_eq : m0 = ((j : ℝ) + 1) * d.cAct - J - N * d.x + s * d.lVal - h * d.kVal := by
    dsimp only [m0]; rw [hPGc, ← Finset.sum_div, ← Finset.sum_div]
    dsimp only [cAct, lVal, kVal]; field_simp [hm_ne, hn_ne]
  set Δ₁ : ℝ := s * (D - d.lVal) + h * d.kVal
  set Δ₂ : ℝ := ((j : ℝ) + 1) * ((7 / 10 : ℝ) - d.cAct)
  set Δ : ℝ := Δ₁ + Δ₂
  have hs0 : 0 ≤ s := by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact div_nonneg (by nlinarith only [hr]) (by linarith)
  have hh0 : 0 ≤ h := by dsimp only [h]; linarith
  have hD_l : 0 ≤ D - d.lVal := by
    have hD_ok := d.row_D_sound
    have hk_nn : 0 ≤ d.kVal := d.vec_nonneg 1
    dsimp only [D]; linarith
  have hΔ₁_nn : 0 ≤ Δ₁ := add_nonneg (mul_nonneg hs0 hD_l) (mul_nonneg hh0 (d.vec_nonneg 1))
  have hΔ₂_nn : 0 ≤ Δ₂ := mul_nonneg (by positivity) (by linarith [d.hcAct_le])
  have hΔ_nn : 0 ≤ Δ := add_nonneg hΔ₁_nn hΔ₂_nn
  set Jcal : ℝ := 2 * a * (1 - d.x) + b * (2 - d.x) - m0
  have hJcal_eq : Jcal = J0 + Δ := by
    dsimp only [Jcal, J0, Δ, Δ₁, Δ₂, M]; rw [hm0_eq]; ring
  -- Apply transposed duplicate_witness_eq12 (on d.swap) to get pointwise inequalities for h0 ∈ d.WH!
  have hdw' := duplicate_witness_eq12 d.swap.hD d.swap.hn d.swap.hPG_card d.swap.hPH d.swap.hPH_card
    d.swap.R d.swap.hR_sub d.swap.hR_2m
  -- Note: d.swap.WG = d.WH, d.swap.tG h0 = d.tH h0, etc.!
  let qH (h0 : W) : ℝ := ((d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 = h0)).card : ℝ) / d.m
  let pH (h0 : W) : ℝ := b * d.tH h0 + a * qH h0
  let FH (h0 : W) : ℝ := Jcal - b * d.tH h0 - a * (2 * d.sH h0 - qH h0)
  let etaH (h0 : W) : ℝ := if FH h0 ≤ pH h0 then 1 else pH h0 / FH h0
  let δH (h0 : W) : ℝ := max 0 (d.tH h0 - qH h0 - d.x)
  have hpt_dw' : ∀ h0 ∈ d.WH,
      d.rH h0 + qH h0 ≤ d.sH h0 ∧ d.rH h0 + d.tH h0 - d.sH h0 ≤ d.x ∧ d.rH h0 * d.tH h0 ≤ d.x * d.sH h0 := by
    intro h0 hh0
    have h1 := hdw'.1 h0 hh0
    have ht_eq : ((layerG (d.D.image Prod.swap) h0).card : ℝ) / d.m = d.tH h0 := by
      dsimp only [tH]; congr 1
      have heq : layerG (d.D.image Prod.swap) h0 = layerH d.D h0 := layerG_swap d.D h0
      rw [heq]
    have hq_eq : (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card : ℝ) / d.m = qH h0 := by
      dsimp only [qH]; congr 1
      have hc : ((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card =
          (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 = h0)).card := by
        refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
        · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1', h2'⟩
          rcases mem_image.mp hqI with ⟨r', hr'D, rfl⟩; exact mem_filter.mpr ⟨hr'D, h2', h1'⟩
        · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
        · intro r' hr'; rcases mem_filter.mp hr' with ⟨hr'D, h1', h2'⟩
          exact ⟨r'.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r', hr'D, rfl⟩, h2', h1'⟩, by simp⟩
      exact_mod_cast hc
    have hs_eq : (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m = d.sH h0 := by
      dsimp only [sH]; congr 1
      have hc : ((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card =
          (d.D.filter (fun p => p.1 ∉ d.PG ∧ p.2 = h0)).card := by
        refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
        · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1', h2'⟩
          rcases mem_image.mp hqI with ⟨r', hr'D, rfl⟩; exact mem_filter.mpr ⟨hr'D, h2', h1'⟩
        · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
        · intro r' hr'; rcases mem_filter.mp hr' with ⟨hr'D, h1', h2'⟩
          exact ⟨r'.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r', hr'D, rfl⟩, h2', h1'⟩, by simp⟩
      exact_mod_cast hc
    change d.rH h0 + (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card : ℝ) / d.m ≤
        (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m ∧
      d.rH h0 + ((layerG (d.D.image Prod.swap) h0).card : ℝ) / d.m -
        (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m ≤ d.x ∧
      d.rH h0 * (((layerG (d.D.image Prod.swap) h0).card : ℝ) / d.m) ≤
        d.x * ((((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∉ d.PG)).card : ℝ) / d.m) at h1
    rw [ht_eq, hq_eq, hs_eq] at h1
    exact h1
  -- Bound ∑_{h0 ∈ d.WH} δH h0 / d.n ≤ d.kVal (from hdw'.2)!
  have hdelta_sum : (∑ h0 ∈ d.WH, δH h0) / d.n ≤ d.kVal := by
    have h2 := hdw'.2
    have hdef_nn : 0 ≤ ∑ p ∈ d.PG, ((d.PH.card : ℝ) - ((d.R' p).card : ℝ)) := by
      apply Finset.sum_nonneg; intro p hp
      have hle : (d.R' p).card ≤ d.PH.card := by
        rw [d.hPH_card]; exact card_le_rhoSet (subset_univ _) (d.hR'_pack p hp)
      have hle_r : ((d.R' p).card : ℝ) ≤ (d.PH.card : ℝ) := by exact_mod_cast hle
      linarith
    have hdelta_eq : ∑ h0 ∈ d.WH, d.m * δH h0 =
        ∑ h0 ∈ d.swap.WG, (gamma G : ℝ) * max 0 (((layerG (d.D.image Prod.swap) h0).card : ℝ) / (gamma G : ℝ) -
          (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card : ℝ) / (gamma G : ℝ) -
          (rho G : ℝ) / (gamma G : ℝ)) := by
      refine Finset.sum_congr rfl fun h0 _ => ?_
      have ht_eq : ((layerG (d.D.image Prod.swap) h0).card : ℝ) / (gamma G : ℝ) = d.tH h0 := by
        dsimp only [tH, m]; congr 1
        have heq : layerG (d.D.image Prod.swap) h0 = layerH d.D h0 := layerG_swap d.D h0
        rw [heq]
      have hq_eq : (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card : ℝ) / (gamma G : ℝ) = qH h0 := by
        dsimp only [qH, m]; congr 1
        have hc : ((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card =
            (d.D.filter (fun p => p.1 ∈ d.WG ∧ p.2 = h0)).card := by
          refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
          · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1', h2'⟩
            rcases mem_image.mp hqI with ⟨r', hr'D, rfl⟩; exact mem_filter.mpr ⟨hr'D, h2', h1'⟩
          · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
          · intro r' hr'; rcases mem_filter.mp hr' with ⟨hr'D, h1', h2'⟩
            exact ⟨r'.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r', hr'D, rfl⟩, h2', h1'⟩, by simp⟩
        exact_mod_cast hc
      rw [ht_eq, hq_eq]; rfl
    have hK_eq : (∑ p ∈ d.PG, kayH (G := H) (H := G) (d.D.image Prod.swap) p) / (d.m * d.n) = d.kVal := by
      have hs := d.swap_KVal
      dsimp only [KVal, swap, m, n] at hs
      rw [mul_comm (gamma H : ℝ) (gamma G : ℝ)] at hs
      exact hs
    have hle_mn : ∑ h0 ∈ d.WH, d.m * δH h0 ≤ ∑ p ∈ d.PG, kayH (G := H) (H := G) (d.D.image Prod.swap) p := by
      have h2' : (∑ p ∈ d.PG, ((d.PH.card : ℝ) - ((d.R' p).card : ℝ))) +
          (∑ h0 ∈ d.swap.WG, (gamma G : ℝ) * max 0 (((layerG (d.D.image Prod.swap) h0).card : ℝ) / (gamma G : ℝ) -
            (((d.D.image Prod.swap).filter (fun p => p.1 = h0 ∧ p.2 ∈ d.WG)).card : ℝ) / (gamma G : ℝ) -
            (rho G : ℝ) / (gamma G : ℝ))) ≤
          ∑ p ∈ d.PG, kayH (G := H) (H := G) (d.D.image Prod.swap) p := h2
      rw [← hdelta_eq] at h2'
      linarith [h2', hdef_nn]
    have hdiv := div_le_div_of_nonneg_right hle_mn d.hmn_pos.le
    rw [hK_eq, ← Finset.mul_sum] at hdiv
    have hsimp : d.m * (∑ h0 ∈ d.WH, δH h0) / (d.m * d.n) = (∑ h0 ∈ d.WH, δH h0) / d.n := by
      field_simp [hm_ne, hn_ne]
    linarith
  -- Apply linear_savings_pointwise to EVERY h0 ∈ d.WH and sum!
  have hsav_pt : ∀ h0 ∈ d.WH,
      (d.rH h0 / d.x) * (u * ((a + b) * d.tauH h0 - a * d.x) - t ^ 2 * (T0 + Δ)) - u * a * δH h0 ≤
      pH h0 * etaH h0 := by
    intro h0 hh0
    have hdw_h := hpt_dw' h0 hh0
    have ht_nn : 0 ≤ d.tH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hq_nn : 0 ≤ qH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hs_nn : 0 ≤ d.sH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hr_nn : 0 ≤ d.rH h0 := div_nonneg (Nat.cast_nonneg _) d.hm_pos.le
    have hs_le_t : d.sH h0 ≤ d.tH h0 := by
      dsimp only [sH, tH]; apply div_le_div_of_nonneg_right _ d.hm_pos.le
      have hnat : (d.D.filter (fun p => p.1 ∉ d.PG ∧ p.2 = h0)).card ≤ (layerH d.D h0).card := by
        rw [card_layerH]
        exact Finset.card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
      exact_mod_cast hnat
    have hq_le_s : qH h0 ≤ d.sH h0 := by linarith [hdw_h.1]
    have hr_le_x : d.rH h0 ≤ d.x := by
      dsimp only [rH, x]
      apply div_le_div_of_nonneg_right _ d.hm_pos.le
      rw [← d.hPG_card]; exact_mod_cast Finset.card_le_card (filter_subset _ _)
    have hc1' : 4 * r0 * a * d.x + (b * (1 - d.x) + a * (1 - 2 * d.x)) ≤ J0 := by
      dsimp only at hcond1; dsimp only [J0, s, B, N, M, a, b, D] at *; linarith
    have hc2' : (2 * t + t ^ 2 - 1) * (b * (1 - d.x) + a * (1 - 2 * d.x)) ≤
        t ^ 2 * (J0 - 2 * a * d.x * (2 * r0 - r0 ^ 2)) := by
      have hident : 1 - (1 - r0) ^ 2 = 2 * r0 - r0 ^ 2 := by ring
      dsimp only at hcond2; rw [hident] at hcond2; dsimp only [J0, s, B, N, M, a, b, D] at *; linarith
    have hlin := linear_savings_pointwise ha_nn hb_nn d.hx_pos d.x_le_half hr0_0 hr0_1 ht0 hΔ_nn
      hc1' hc2' ht_nn hq_nn hr_nn hr_le_x hdw_h.1 hdw_h.2.1
    dsimp only at hlin
    have hT0_eq : J0 - 2 * a * d.x * (2 * r0 - r0 ^ 2) = T0 := by dsimp only [T0]; ring
    have hFH_eq : FH h0 = J0 + Δ - b * d.tH h0 - a * (2 * d.sH h0 - qH h0) := by
      dsimp only [FH]; rw [hJcal_eq]
    have heta_eq : etaH h0 = if J0 + Δ - b * d.tH h0 - a * (2 * d.sH h0 - qH h0) ≤ pH h0 then 1
        else pH h0 / (J0 + Δ - b * d.tH h0 - a * (2 * d.sH h0 - qH h0)) := by
      dsimp only [etaH]; rw [hFH_eq]
    rw [hT0_eq] at hlin
    rw [heta_eq]; exact hlin
  have hsav_sum := div_le_div_of_nonneg_right (Finset.sum_le_sum hsav_pt) d.hn_pos.le
  -- Compute LHS of hsav_sum cleanly!
  have hsav_lhs :
      (∑ h0 ∈ d.WH, ((d.rH h0 / d.x) * (u * ((a + b) * d.tauH h0 - a * d.x) - t ^ 2 * (T0 + Δ)) -
        u * a * δH h0)) / d.n =
      u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * (T0 + Δ)) * d.ZVal -
        u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n) := by
    have hpt_eq : ∀ h0 ∈ d.WH,
        (d.rH h0 / d.x) * (u * ((a + b) * d.tauH h0 - a * d.x) - t ^ 2 * (T0 + Δ)) - u * a * δH h0 =
        u * (a + b) * (d.rH h0 * d.tauH h0 / d.x) -
        (u * a * d.x + t ^ 2 * (T0 + Δ)) * (d.rH h0 / d.x) - u * a * δH h0 := fun h0 _ => by ring
    rw [Finset.sum_congr rfl hpt_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [VVal, ZVal]
    have hx_ne : d.x ≠ 0 := d.hx_pos.ne'
    rw [← Finset.sum_div, ← Finset.sum_div]
    field_simp [hn_ne, hx_ne]; try ring
  rw [hsav_lhs] at hsav_sum
  -- Bound the RHS of h24: `2*b*dH(WH) + b*dH(W \ PH) ≤ b*(3*cAct - 2 + x - y - L - K) + b*(2 - x) - b*(1 - y)`!
  -- Wait: exact identity for `2*dH(WH) + dH(W \ PH)` in terms of `cAct, LVal, KVal, x, y`!
  -- Let's check:
  --   dH(WH) = cAct - dH(N[PH]) = cAct - (y + LVal)
  --   dH(W \ PH) = cAct - dH(PH) = cAct - (y*(1 - x) + KVal - LVal)
  -- Wait: CHECK dH(PH)!!
  --   kayH h = dH(N[h]) + dH(h) - (2 - x) = ellH h + dH(h) - (1 - x)
  --   So dH(h) = (1 - x) + kayH h - ellH h!
  --   Summing over h ∈ PH (size n*y): dH(PH) = y*(1 - x) + KVal - LVal!
  --   So 2*dH(WH) + dH(W \ PH) = 2*(cAct - y - LVal) + (cAct - y*(1 - x) - KVal + LVal)
  --     = 3*cAct - 3*y + x*y - LVal - KVal
  --     = (3*cAct - 2 + x - y - LVal - KVal) + (2 - x - 2*y + x*y)
  --     = (3*cAct - 2 + x - y - LVal - KVal) + (2 - x)*(1 - y) !!
  -- OH!! WHAT AN EXACT IDENTITY!! Let's prove it in 10 lines!
  have hdH_ident :
      2 * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
      (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n)) =
      (3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) + (2 - d.x) * (1 - d.y) := by
    have hWH_part : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card +
        (d.D.filter (fun p => p.2 ∈ d.WH)).card = d.D.card := by
      have hd : Disjoint (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH))
          (d.D.filter (fun p => p.2 ∈ d.WH)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [WH, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have hPH_part : (d.D.filter (fun p => p.2 ∈ d.PH)).card +
        (d.D.filter (fun p => p.2 ∉ d.PH)).card = d.D.card := by
      have hd : Disjoint (d.D.filter (fun p => p.2 ∈ d.PH)) (d.D.filter (fun p => p.2 ∉ d.PH)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext p; simp only [mem_union, mem_filter]; tauto
    have hNPH_eq : ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) =
        ∑ h0 ∈ d.PH, ((sliceH d.D (closedNbhd H h0)).card : ℝ) := by
      have hd : Set.PairwiseDisjoint (d.PH : Set W) (fun h0 => sliceH d.D (closedNbhd H h0)) := by
        intro h₁ hh₁ h₂ hh₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact Finset.disjoint_left.mp (d.hPH h₁ hh₁ h₂ hh₂ hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hnat : (d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card =
          ∑ h0 ∈ d.PH, (sliceH d.D (closedNbhd H h0)).card := by
        rw [← Finset.card_biUnion hd]
        congr 1; ext p; simp only [sliceH, mem_filter, mem_biUnion, mem_closedNbhdSet]
        constructor
        · rintro ⟨hpD, h0, hh0, hph⟩; exact ⟨h0, hh0, hpD, hph⟩
        · rintro ⟨h0, hh0, hpD, hph⟩; exact ⟨hpD, h0, hh0, hph⟩
      exact_mod_cast hnat
    have hPH_eq : ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) =
        ∑ h0 ∈ d.PH, ((layerH d.D h0).card : ℝ) := by
      have hd : Set.PairwiseDisjoint (d.PH : Set W) (fun h0 => d.D.filter (fun p => p.2 = h0)) := by
        intro h₁ _ h₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hnat : (d.D.filter (fun p => p.2 ∈ d.PH)).card = ∑ h0 ∈ d.PH, (layerH d.D h0).card := by
        have h1 : d.D.filter (fun p => p.2 ∈ d.PH) = d.PH.biUnion (fun h0 => d.D.filter (fun p => p.2 = h0)) := by
          ext p; simp only [mem_filter, mem_biUnion]
          exact ⟨fun ⟨h1, h2⟩ => ⟨p.2, h2, h1, rfl⟩, fun ⟨h0, hh0, h1, h2⟩ => ⟨h1, h2 ▸ hh0⟩⟩
        rw [h1, Finset.card_biUnion hd]
        refine Finset.sum_congr rfl fun h0 _ => by rw [card_layerH]
      exact_mod_cast hnat
    have hL_sum : ∑ h0 ∈ d.PH, ellH (G := G) (H := H) d.D h0 =
        ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) - (d.PH.card : ℝ) * d.m := by
      simp only [ellH, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hNPH_eq]; rfl
    have hK_sum : ∑ h0 ∈ d.PH, kayH (G := G) (H := H) d.D h0 =
        ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) +
        ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) - (d.PH.card : ℝ) * (2 * d.m - (rho G : ℝ)) := by
      dsimp only [sliceH] at hNPH_eq
      simp only [kayH, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hNPH_eq, hPH_eq]
      dsimp only [m]; ring
    have hWH_r : ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) =
        (d.D.card : ℝ) - ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) := by
      have : ((d.D.filter (fun p => p.2 ∈ closedNbhdSet H d.PH)).card : ℝ) +
          ((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) = (d.D.card : ℝ) := by exact_mod_cast hWH_part
      linarith
    have hnotPH_r : ((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) =
        (d.D.card : ℝ) - ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) := by
      have : ((d.D.filter (fun p => p.2 ∈ d.PH)).card : ℝ) +
          ((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) = (d.D.card : ℝ) := by exact_mod_cast hPH_part
      linarith
    have hPHc : (d.PH.card : ℝ) = d.n * d.y := by rw [d.hPH_card]; dsimp only [y]; field_simp [hn_ne]
    rw [hWH_r, hnotPH_r]
    dsimp only [cAct, LVal, KVal]
    rw [hL_sum, hK_sum, hPHc]
    have hrhoG : (rho G : ℝ) = d.m * d.x := by dsimp only [x]; field_simp [hm_ne]
    rw [hrhoG]
    field_simp [hm_ne, hn_ne]; ring
  -- Combine `h24`, `hsav_sum`, `hdH_ident`, `P_ge_white`, `hdelta_sum`, and `Z ≤ y`!
  have hZ_le_y : d.ZVal ≤ d.y := by
    have h := d.swap.row_cap_sound
    rw [d.swap_x, d.swap_zVal] at h; linarith
  have hu_nn : 0 ≤ u := by dsimp only [u]; nlinarith only [ht0]
  have hdelta_err : u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n) ≤ u * a * d.kVal :=
    mul_le_mul_of_nonneg_left hdelta_sum (mul_nonneg hu_nn ha_nn)
  have hΔ₁_err : t ^ 2 * Δ₁ * d.ZVal ≤ t ^ 2 * d.y * Δ₁ := by
    have hnn : 0 ≤ t ^ 2 * Δ₁ := mul_nonneg (sq_nonneg t) hΔ₁_nn
    nlinarith only [hZ_le_y, hnn]
  have hΔ₂_good : 0 ≤ (1 - d.y - t ^ 2 * d.ZVal) * Δ₂ := by
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have hZ_nn : 0 ≤ d.ZVal := d.vec_nonneg 5
    have h1 : t ^ 2 * d.ZVal ≤ d.y := by nlinarith only [ht2_le1, hZ_nn, hZ_le_y]
    have h2 : 0 ≤ 1 - d.y - t ^ 2 * d.ZVal := by linarith only [h1, d.y_le_half]
    exact mul_nonneg h2 hΔ₂_nn
  have haP : a * (2 * d.W0 + d.w0 + 3 * d.Q0 - 2 * d.pi) ≤ a * P :=
    mul_le_mul_of_nonneg_left d.P_ge_white ha_nn
  have hbD : b * (3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) ≤ b * (Dp - d.LVal - d.KVal) :=
    mul_le_mul_of_nonneg_left (by dsimp only [Dp]; linarith [d.hcAct_le]) hb_nn
  -- Match h24 terms with our names:
  have h24_match : Jcal * (1 - d.y) + (∑ h0 ∈ d.WH, pH h0 * etaH h0) / d.n ≤
      2 * b * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
      b * (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n)) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal := h24
  have h24' : Jcal * (1 - d.y) + (∑ h0 ∈ d.WH, pH h0 * etaH h0) / d.n ≤
      b * (2 * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
        (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n))) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal := by
    have heq_r : 2 * b * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
        b * (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n)) +
        a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal =
        b * (2 * (((d.D.filter (fun p => p.2 ∈ d.WH)).card : ℝ) / (d.m * d.n)) +
          (((d.D.filter (fun p => p.2 ∉ d.PH)).card : ℝ) / (d.m * d.n))) +
        a * (2 * d.W0 + d.w0 + 3 * d.Q0) + ((j : ℝ) - 1) * d.wVal := by ring
    linarith only [h24_match, heq_r]
  rw [hdH_ident, hJcal_eq] at h24'
  have hm_rel : (1 - d.y) * (J0 + Δ₁) =
      2 * a * d.pi + b * (2 - d.x) * (1 - d.y) - (1 - d.y) * m_lin := by
    dsimp only [J0, Δ₁, pi, m_lin]; ring
  have hcomb : (J0 + Δ₁) * (1 - d.y) + (1 - d.y - t ^ 2 * d.ZVal) * Δ₂ +
      (u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * T0) * d.ZVal - t ^ 2 * Δ₁ * d.ZVal -
        u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n)) =
      (J0 + (Δ₁ + Δ₂)) * (1 - d.y) +
      (u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * (T0 + (Δ₁ + Δ₂))) * d.ZVal -
        u * a * ((∑ h0 ∈ d.WH, δH h0) / d.n)) := by ring
  have hgain_eq : gain = u * (a + b) * d.VVal - (u * a * d.x + t ^ 2 * T0) * d.ZVal -
      u * a * d.kVal - t ^ 2 * d.y * Δ₁ := rfl
  have hrhs_exp : b * ((3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) + (2 - d.x) * (1 - d.y)) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0) =
      b * (3 * d.cAct - 2 + d.x - d.y - d.LVal - d.KVal) + b * (2 - d.x) * (1 - d.y) +
      a * (2 * d.W0 + d.w0 + 3 * d.Q0 - 2 * d.pi) + 2 * a * d.pi := by ring
  dsimp only [Δ] at h24' hsav_sum
  linarith only [h24', hsav_sum, hdelta_err, hΔ₁_err, hΔ₂_good, haP, hbD, hm_rel, hcomb, hgain_eq, hrhs_exp]

/-- Row `tang` (Eq. 18): `0 ≤ A * (lam * A * z + al * (D - l - k) - v) - bt * w`. -/
lemma row_tang_sound {u bt : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hbt : 0 ≤ bt)
    (hal_ge : bt ≤ (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u))) :
    let A : ℝ := 2 - d.y
    let D : ℝ := (1 / 10 : ℝ) + d.y - d.x
    let lam : ℝ := u * (1 + bt * u ^ 2) / (2 - u)
    let al : ℝ := (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u))
    0 ≤ A * (lam * A * d.zVal + al * (D - d.lVal - d.kVal) - d.vVal) - bt * d.wVal := by
  intro A D lam al
  have hpt : ∀ g ∈ d.WG,
      0 ≤ A * (lam * A * (d.rG g / d.y) + al * phi A 2 (d.tG g) - (d.rG g / d.y) * d.tauG g) -
        bt * d.sG g * d.tauG g := by
    intro g hg
    have ht0 : 0 ≤ d.tG g := div_nonneg (Nat.cast_nonneg _) d.hn_pos.le
    have hs0 : 0 ≤ d.sG g := div_nonneg (Nat.cast_nonneg _) d.hn_pos.le
    have hst : d.sG g ≤ d.tG g := by
      dsimp only [sG, tG]; apply div_le_div_of_nonneg_right _ d.hn_pos.le
      have hnat : (d.D.filter (fun p => p.1 = g ∧ p.2 ∉ d.PH)).card ≤ (layerG d.D g).card := by
        rw [card_layerG, sliceG]
        exact Finset.card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, mem_singleton.mpr (mem_filter.mp hp).2.1⟩
      exact_mod_cast hnat
    have hr0 : 0 ≤ d.rG g := div_nonneg (Nat.cast_nonneg _) d.hn_pos.le
    have hry : d.rG g ≤ d.y := by
      dsimp only [rG, y]; apply div_le_div_of_nonneg_right _ d.hn_pos.le
      rw [← d.hPH_card]; exact_mod_cast Finset.card_le_card (filter_subset _ _)
    exact tangent_eq18_pointwise hu0 hu1 hbt d.hy_pos d.hy_le1 ht0 hs0 hst hr0 hry hal_ge
  have hsum := div_le_div_of_nonneg_right (Finset.sum_nonneg hpt) d.hm_pos.le
  rw [zero_div] at hsum
  -- Sum of phi A 2 (tG g) / m ≤ D - l - k (from packing_potential_A2)!
  have hphi_le : (∑ g ∈ d.WG, phi A 2 (d.tG g)) / d.m ≤ D - d.lVal - d.kVal := by
    have hpot := packing_potential_A2 d.hD d.hn d.hPG
    have hdiv := div_le_div_of_nonneg_right hpot d.hmn_pos.le
    have hm_ne : d.m ≠ 0 := d.hm_pos.ne'
    have hn_ne : d.n ≠ 0 := d.hn_pos.ne'
    have hPGc : (d.PG.card : ℝ) = d.m * d.x := by rw [d.hPG_card]; dsimp only [x]; field_simp [hm_ne]
    have hlhs : ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
        d.n * ∑ g ∈ d.WG, phi A 2 (d.tG g)) / (d.m * d.n) =
        d.lVal + d.kVal + (∑ g ∈ d.WG, phi A 2 (d.tG g)) / d.m := by
      dsimp only [lVal, kVal]; field_simp [hm_ne, hn_ne]; try ring
    have hrhs : (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) /
        (d.m * d.n) = 3 * d.cAct - 2 + d.y - d.x := by
      rw [hPGc]; dsimp only [cAct, y]; field_simp [hm_ne, hn_ne]; try ring
    change ((∑ g ∈ d.PG, ellG (G := G) (H := H) d.D g) + (∑ g ∈ d.PG, kayG (G := G) (H := H) d.D g) +
        d.n * ∑ g ∈ d.WG, phi A 2 (d.tG g)) / (d.m * d.n) ≤
      (3 * (d.D.card : ℝ) - 2 * d.m * d.n + d.m * (rho H : ℝ) - d.n * (d.PG.card : ℝ)) / (d.m * d.n) at hdiv
    rw [hlhs, hrhs] at hdiv
    dsimp only [D]; linarith [d.hcAct_le]
  -- Simplify hsum!
  have hsum_eq :
      (∑ g ∈ d.WG, (A * (lam * A * (d.rG g / d.y) + al * phi A 2 (d.tG g) - (d.rG g / d.y) * d.tauG g) -
        bt * d.sG g * d.tauG g)) / d.m =
      A * (lam * A * d.zVal + al * ((∑ g ∈ d.WG, phi A 2 (d.tG g)) / d.m) - d.vVal) - bt * d.wVal := by
    have hpt_rw : ∀ g ∈ d.WG,
        A * (lam * A * (d.rG g / d.y) + al * phi A 2 (d.tG g) - (d.rG g / d.y) * d.tauG g) -
          bt * d.sG g * d.tauG g =
        (A * lam * A) * (d.rG g / d.y) + (A * al) * phi A 2 (d.tG g) -
          A * (d.rG g * d.tauG g / d.y) - bt * (d.sG g * d.tauG g) := fun g _ => by ring
    rw [Finset.sum_congr rfl hpt_rw, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
    dsimp only [zVal, vVal, wVal]
    field_simp [d.hm_pos.ne', d.hy_pos.ne']; try ring
  rw [hsum_eq] at hsum
  have hA_pos : 0 < A := by dsimp only [A]; linarith [d.hy_le1]
  have hal_nn : 0 ≤ al := le_trans hbt hal_ge
  have hmul := mul_le_mul_of_nonneg_left hphi_le (mul_nonneg hA_pos.le hal_nn)
  linarith

/-- Row `moment` (Eq. 17): `0 ≤ w + t^2 * z - 2 * t * v`. -/
lemma row_moment_sound (t : ℝ) : 0 ≤ d.wVal + t ^ 2 * d.zVal - 2 * t * d.vVal := by
  have hdw := (duplicate_witness_eq12 d.hD d.hn d.hPG_card d.hPH d.hPH_card d.R d.hR_sub d.hR_2m).1
  have hprod : ∀ g ∈ d.WG, d.rG g * d.tauG g ≤ d.y * d.sG g := by
    intro g hg
    have h1 := (hdw g hg).2.2
    have htau_le : d.tauG g ≤ d.tG g := min_le_left _ _
    have hr_nn : 0 ≤ d.rG g := div_nonneg (Nat.cast_nonneg _) d.hn_pos.le
    calc d.rG g * d.tauG g ≤ d.rG g * d.tG g := mul_le_mul_of_nonneg_left htau_le hr_nn
      _ ≤ d.y * d.sG g := h1
  have h17 := moment_eq17 d.hy_pos
    (fun g _ => div_nonneg (Nat.cast_nonneg _) d.hn_pos.le)
    (fun g _ => div_nonneg (Nat.cast_nonneg _) d.hn_pos.le)
    (fun g _ => le_min (div_nonneg (Nat.cast_nonneg _) d.hn_pos.le) (by linarith [d.hy_le1]))
    hprod t
  have hdiv := div_le_div_of_nonneg_right h17 d.hm_pos.le
  rw [zero_div] at hdiv
  have heq : ((∑ g ∈ d.WG, d.sG g * d.tauG g) + t ^ 2 * ((∑ g ∈ d.WG, d.rG g) / d.y) -
      2 * t * ((∑ g ∈ d.WG, d.rG g * d.tauG g) / d.y)) / d.m =
      d.wVal + t ^ 2 * d.zVal - 2 * t * d.vVal := by
    dsimp only [wVal, zVal, vVal]; field_simp [d.hm_pos.ne', d.hy_pos.ne']
  have hdiv' : 0 ≤ ((∑ g ∈ d.WG, d.sG g * d.tauG g) + t ^ 2 * ((∑ g ∈ d.WG, d.rG g) / d.y) -
      2 * t * ((∑ g ∈ d.WG, d.rG g * d.tauG g) / d.y)) / d.m := hdiv
  rw [heq] at hdiv'; exact hdiv'

-- ---- Connect `buildRow` in `Cert070` to the 11 Soundness Lemmas! ----

/-- Evaluate `Poly11` expressions cleanly at `(u, v)`. -/
private lemma eval_p11_simp (u v : ℝ) :
    Poly11.varU.eval u v = u ∧ Poly11.varV.eval u v = v ∧
    (⟨0, 0, 0, 1⟩ : Poly11).eval u v = u * v ∧
    (⟨1, 0, 0, 0⟩ : Poly11).eval u v = (1 - u) * (1 - v) ∧
    (⟨0, 0, 1, 0⟩ : Poly11).eval u v = u * (1 - v) ∧
    (⟨0, 1, 0, 0⟩ : Poly11).eval u v = (1 - u) * v :=
  ⟨Poly11.eval_varU u v, Poly11.eval_varV u v, eval_poly11_XY u v,
   eval_poly11_p11 u v, eval_poly11_u1v u v, eval_poly11_1uv u v⟩

/-- Whether a `RowSpec` uses the transposed (`dir = true`) orientation. -/
def specDir : RowSpec → Bool
  | .e => false
  | .first b | .cap b | .D b | .U b | .J b | .thin b
  | .swap b _ _ _ | .mix b _ _ _ _ _ _ _ | .tang b _ _ _ _ | .moment b _ _ => b

set_option maxHeartbeats 2400000 in
/-- Helper: `d.buildRow_sound_dir_false` proves soundness for EVERY `RowSpec` with `dir = false`! -/
lemma buildRow_sound_dir_false (spec : RowSpec)
    (hdir : specDir spec = false)
    (hcond : ∀ c ∈ (buildRow spec).2, 0 ≤ c.eval d.x d.y) :
    0 ≤ ∑ j : Fin 12, ((buildRow spec).1 j).eval d.x d.y * d.vec j := by
  have h1x : 0 < 1 - d.x := by linarith [d.x_le_half]
  have h2x : 0 < 2 - d.x := by linarith [d.x_le_half]
  cases spec with
  | e =>
    dsimp only [buildRow]
    rw [sum_mkCols_false]
    simp only [Poly22.eval_zero, Poly22.eval_const, Poly22.eval_sub, Poly22.eval_smul,
      Poly11.eval_mul4, Poly11.eval_sub, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV]
    have h := d.row_e_sound
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11] at *; dsimp only [pi] at *; push_cast; linarith
  | first b =>
    dsimp only [specDir] at hdir; subst hdir
    dsimp only [buildRow]
    rw [sum_mkCols_false]
    simp only [Bool.not_false, ↓reduceIte, Poly22.eval_zero, Poly22.eval_const, Poly22.eval_add,
      Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_sub,
      Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV]
    have h := d.row_first_sound
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11] at *; dsimp only [eVal, pi] at *; push_cast; linarith
  | cap b =>
    dsimp only [specDir] at hdir; subst hdir
    dsimp only [buildRow]
    rw [sum_mkCols_false]
    simp only [Bool.not_false, ↓reduceIte, Poly22.eval_zero, Poly22.eval_const,
      Poly11.eval_toPoly22x4, Poly11.eval_varU]
    have h := d.row_cap_sound
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11] at *; push_cast; linarith
  | D b =>
    dsimp only [specDir] at hdir; subst hdir
    dsimp only [buildRow]
    rw [sum_mkCols_false]
    simp only [Bool.not_false, ↓reduceIte, Poly22.eval_zero, Poly22.eval_const,
      Poly11.eval_toPoly22x4, Poly11.eval_sub, Poly11.eval_add, Poly11.eval_smul,
      Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV]
    have h := d.row_D_sound
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11] at *; push_cast; linarith
  | U b =>
    dsimp only [specDir] at hdir; subst hdir
    dsimp only [buildRow]
    rw [sum_mkCols_false]
    simp only [Bool.not_false, ↓reduceIte, Poly22.eval_zero, Poly22.eval_smul,
      Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub,
      Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, eval_poly11_XY]
    have h := d.j3_potential_norm d.JU_pos d.JU_adm
    have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) h1x.le) h
    have halg : 40 * (1 - d.x) * (28 / 10 - (3 - 2 * (7 / 10 - d.x) / (1 - d.x)) -
        (4 - d.y - (3 - 2 * (7 / 10 - d.x) / (1 - d.x))) * d.x - 2 * d.lVal - d.kVal) =
        (-20 : ℝ) * (4 * (1 - d.x)) * d.lVal + (-10) * (4 * (1 - d.x)) * d.kVal +
        4 * (1 - d.x) * (12 - 30 * d.x + 10 * (d.x * d.y)) := by
      field_simp [h1x.ne']; try ring
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; push_cast; linarith
  | J b =>
    dsimp only [specDir] at hdir; subst hdir
    dsimp only [buildRow]
    rw [sum_mkCols_false]
    simp only [Bool.not_false, ↓reduceIte, Poly22.eval_zero, Poly22.eval_sub, Poly22.eval_smul,
      Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub,
      Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV, eval_poly11_XY]
    have h := d.j3_potential_norm d.J3_pos d.J3_adm
    have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) h2x.le) h
    have halg : 40 * (2 - d.x) * (28 / 10 - (3 - 2 * (d.x + 1 / 10) / (2 - d.x) - 3 * d.y / 2) -
        (4 - d.y - (3 - 2 * (d.x + 1 / 10) / (2 - d.x) - 3 * d.y / 2)) * d.x - 2 * d.lVal - d.kVal) =
        (-20 : ℝ) * (4 * (2 - d.x)) * d.lVal + (-10) * (4 * (2 - d.x)) * d.kVal +
        (28 * (4 * (2 - d.x)) - 4 * (58 - 50 * d.x - 30 * d.y + 15 * (d.x * d.y)) -
          4 * d.x * (22 + 10 * d.x + 10 * d.y - 5 * (d.x * d.y))) := by
      field_simp [h2x.ne']; try ring
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; push_cast; linarith
  | thin b =>
    dsimp only [specDir] at hdir; subst hdir
    dsimp only [buildRow]
    rw [sum_mkCols_false]
    simp only [Bool.not_false, ↓reduceIte, Poly22.eval_zero, Poly22.eval_add, Poly22.eval_sub,
      Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add,
      Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV,
      eval_poly11_XY, eval_poly11_p11, eval_poly11_u1v]
    have h := d.row_thin_sound
    have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2400) h2x.le) h
    have halg : ∀ (x y l k z Z e w : ℝ), (2 - x ≠ 0) →
        let J3 := 3 - 2 * (x + 1 / 10) / (2 - x) - 3 * y / 2
        let A := 2 - y
        let pi := (1 - x) * (1 - y)
        let E := e - (7 / 10 - 1 + pi)
        let T := 3 * x * Z + y * z + 2 * E - (4 - 4 * (7 / 10) - pi)
        let b0 := x * y + 2 * l - k
        let a0 := 28 / 10 - J3 - (4 - y - J3) * x - 2 * l - k
        2400 * (2 - x) * (((21 / 8) * A - J3) * T + (5 / 2) * w +
          (1 - y) * ((21 / 4) * b0 + 4 * (a0 - (1 / 6) * w))) =
        1500 * (4 * (2 * (1 - y) - x * (1 - y))) * l +
        (-5550) * (4 * (2 * (1 - y) - x * (1 - y))) * k +
        15 * (4 * (188 - 10 * x - 90 * y + 45 * (x * y)) * y) * z +
        45 * (4 * (188 - 10 * x - 90 * y + 45 * (x * y)) * x) * Z +
        30 * (4 * (188 - 10 * x - 90 * y + 45 * (x * y))) * e +
        (1500 * (4 * (2 - x)) - 400 * (4 * (2 * (1 - y) - x * (1 - y)))) * w +
        (15 * (1 - 2 * 1) * (4 * (188 - 10 * x - 90 * y + 45 * (x * y)) * ((1 - x) * (1 - y))) +
         3 * (3 * 1 - 6) * (4 * (188 - 10 * x - 90 * y + 45 * (x * y))) +
         3150 * (4 * (2 * (1 - y) - x * (1 - y)) * (x * y)) +
         (6720 * (4 * (2 * (1 - y) - x * (1 - y))) -
          240 * (4 * (58 - 50 * x - 30 * y + 15 * (x * y)) * (1 - y)) -
          240 * (4 * (x * (1 - y)) * (22 + 10 * x + 10 * y - 5 * (x * y))))) := by
      intro x y l k z Z e w hne; dsimp only; field_simp [hne]; try ring
    have heq := halg d.x d.y d.lVal d.kVal d.zVal d.ZVal d.eVal d.wVal h2x.ne'
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11] at *; dsimp only [eVal, pi] at *; push_cast; linarith
  | swap b isU rn rd =>
    dsimp only [specDir] at hdir; subst hdir
    -- Unpack side conditions!
    have hlist : ∀ i (hi : i < (buildRow (.swap false isU rn rd)).2.length),
        0 ≤ ((buildRow (.swap false isU rn rd)).2[i]).eval d.x d.y :=
      fun i hi => hcond _ (List.getElem_mem hi)
    have hc0 := hlist 0 (by simp [buildRow])
    have hc1 := hlist 1 (by simp [buildRow])
    have hc2 := hlist 2 (by simp [buildRow])
    have hc3 := hlist 3 (by simp [buildRow])
    simp only [buildRow, List.getElem_cons_zero, List.getElem_cons_succ, Poly22.eval_const,
      Bool.not_false, ↓reduceIte, Poly11.eval_toPoly22x4, Poly11.eval_sub, Poly11.eval_smul,
      Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV, eval_poly11_p11] at hc0 hc1 hc2 hc3
    have hrd_pos : (0 : ℝ) < (rd : ℝ) := by push_cast at hc0; linarith
    set r : ℝ := (rn : ℝ) / (rd : ℝ)
    have hr1 : 1 ≤ r := by
      dsimp only [r]; rw [le_div_iff₀ hrd_pos]; push_cast at hc1; linarith
    cases isU with
    | false =>
      have hs2 : (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ) ≤ 2 := by
        dsimp only [r]; simp only [Bool.false_eq_true, ↓reduceIte] at hc2; push_cast at hc2 ⊢
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 - 1)]
        have : (rn : ℝ) ^ 2 / (rd : ℝ) ^ 2 - 1 = ((rn : ℝ) ^ 2 - (rd : ℝ) ^ 2) / (rd : ℝ) ^ 2 := by
          field_simp [hrd_pos.ne']
        rw [div_pow, this, div_le_iff₀ (sq_pos_of_pos hrd_pos)]; nlinarith only [hc2]
      have hB_le : ((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - d.y) -
          (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2 ≤ 1 - d.y := by
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Poly11.eval_toPoly22x4,
          Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
          Poly11.eval_varV, eval_poly11_p11] at hc3; push_cast at hc3
        have hscale : (4 : ℝ) * (10 * (2 * 1 * 1 * (rd : ℝ) * (rd : ℝ)) * (1 - d.y) -
            (10 * (2 * 1 * ((rn : ℝ) * (rn : ℝ) - (rd : ℝ) * (rd : ℝ))) * (1 - d.y) -
              2 * ((rn : ℝ) - (rd : ℝ)) * ((rn : ℝ) - (rd : ℝ)) * (20 - 10 * d.y))) =
            80 * (rd : ℝ) ^ 2 * ((1 - d.y) - (((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - d.y) -
              (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2)) := by
          dsimp only [r]; norm_num; field_simp [hrd_pos.ne']; ring
        nlinarith only [hc3, hscale, sq_pos_of_pos hrd_pos]
      have hb_nn : 0 ≤ (((2 : ℕ) : ℝ) + 1 - d.y - (2 - d.y)) -
          (((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - d.y) -
            (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2) := by
        have : 0 ≤ d.y := d.hy_pos.le; norm_num at *; linarith
      have hsw := d.row_swap_sound (le_refl 2) (by linarith [d.hy_le1] : 0 < 2 - d.y)
        (admissible_A2 d.hn) hr1 hs2 hB_le hb_nn
      dsimp only [buildRow]; rw [sum_mkCols_false]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero, Poly22.eval_smul,
        Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub,
        Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV]
      have hDr_pos : (0 : ℝ) < 80 * (rd : ℝ) ^ 2 := by positivity
      have hmul := mul_nonneg hDr_pos.le hsw
      have halg : ∀ (x y l k K z v rn rd : ℝ), rd ≠ 0 →
          let r := rn / rd
          let s := (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)
          let B := s * (1 - y) - (2 - y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
          let h := s / 2
          let N := ((2 : ℕ) : ℝ) + 1 - y - (2 - y)
          let M := (((2 : ℕ) : ℝ) + 1) * (7 / 10) - (2 - y) - N * x
          let a := ((2 : ℕ) - 1 : ℝ) * (1 - y) + B
          let b := N - B
          80 * rd ^ 2 * (y * (M + s * l - h * k + ((2 : ℕ) - 1 : ℝ) * v - a * z) + b * K) =
          10 * (2 * 1 * (rn * rn - rd * rd)) * (4 * y) * l +
          -(10 * (1 * (rn * rn - rd * rd))) * (4 * y) * k +
          4 * (2 * 1 * 1 * rd * rd * 10 - (10 * (2 * 1 * (rn * rn - rd * rd)) * (1 - y) -
            2 * (rn - rd) * (rn - rd) * (20 - 10 * y))) * K +
          -(4 * y * (10 * 1 * (2 * 1 * 1 * rd * rd) * (1 - y) +
            (10 * (2 * 1 * (rn * rn - rd * rd)) * (1 - y) - 2 * (rn - rd) * (rn - rd) * (20 - 10 * y)))) * z +
          10 * 1 * (2 * 1 * 1 * rd * rd) * (4 * y) * v +
          2 * 1 * 1 * rd * rd * (4 * y * (1 + 10 * y - 10 * x)) := by
        intro x y l k K z v rn rd hne; dsimp only; norm_num; field_simp [hne]; try ring
      have heq := halg d.x d.y d.lVal d.kVal d.KVal d.zVal d.vVal (rn : ℝ) (rd : ℝ) hrd_pos.ne'
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; push_cast; linarith
    | true =>
      set JU : ℝ := 3 - 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x)
      have hs2 : (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ) ≤ 2 := by
        dsimp only [r]; simp only [↓reduceIte] at hc2; push_cast at hc2 ⊢
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 - 1)]
        have : (rn : ℝ) ^ 2 / (rd : ℝ) ^ 2 - 1 = ((rn : ℝ) ^ 2 - (rd : ℝ) ^ 2) / (rd : ℝ) ^ 2 := by
          field_simp [hrd_pos.ne']
        rw [div_pow, this, div_le_iff₀ (sq_pos_of_pos hrd_pos)]; nlinarith only [hc2]
      have hB_le : ((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - d.y) -
          JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2 ≤ 1 - d.y := by
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Poly11.eval_toPoly22x4,
          Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
          Poly11.eval_varV, eval_poly11_p11] at hc3; push_cast at hc3
        have hscale : (4 : ℝ) * (10 * (2 * 2 * 2 * (rd : ℝ) * (rd : ℝ)) * ((1 - d.x) * (1 - d.y)) -
            (10 * (2 * 2 * ((rn : ℝ) * (rn : ℝ) - (rd : ℝ) * (rd : ℝ))) * ((1 - d.x) * (1 - d.y)) -
              2 * ((rn : ℝ) - (rd : ℝ)) * ((rn : ℝ) - (rd : ℝ)) * (16 - 10 * d.x))) =
            320 * (rd : ℝ) ^ 2 * (1 - d.x) * ((1 - d.y) - (((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - d.y) -
              JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2)) := by
          dsimp only [r, JU]; norm_num; field_simp [hrd_pos.ne', h1x.ne']; ring
        nlinarith only [hc3, hscale, mul_pos (sq_pos_of_pos hrd_pos) h1x]
      have hb_nn : 0 ≤ (((3 : ℕ) : ℝ) + 1 - d.y - JU) -
          (((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - d.y) -
            JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2) := by
        have hpos : 0 ≤ 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x) := div_nonneg (by linarith [d.x_le_half]) h1x.le
        dsimp only [JU] at *; norm_num at *; linarith
      have hsw := d.row_swap_sound (by omega : 2 ≤ 3) d.JU_pos d.JU_adm hr1 hs2 hB_le hb_nn
      dsimp only [buildRow]; rw [sum_mkCols_false]
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub,
        Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV, eval_poly11_XY,
        eval_poly11_p11, eval_poly11_1uv]
      have hDr_pos : (0 : ℝ) < 320 * (rd : ℝ) ^ 2 * (1 - d.x) := by positivity
      have hmul := mul_nonneg hDr_pos.le hsw
      have halg : ∀ (x y l k K z v rn rd : ℝ), rd ≠ 0 → 1 - x ≠ 0 →
          let JU := 3 - 2 * (7 / 10 - x) / (1 - x)
          let r := rn / rd
          let s := (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)
          let B := s * (1 - y) - JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
          let h := s / 2
          let N := ((3 : ℕ) : ℝ) + 1 - y - JU
          let M := (((3 : ℕ) : ℝ) + 1) * (7 / 10) - JU - N * x
          let a := ((3 : ℕ) - 1 : ℝ) * (1 - y) + B
          let b := N - B
          320 * rd ^ 2 * (1 - x) * (y * (M + s * l - h * k + ((3 : ℕ) - 1 : ℝ) * v - a * z) + b * K) =
          10 * (2 * 2 * (rn * rn - rd * rd)) * (4 * ((1 - x) * y)) * l +
          -(10 * (2 * (rn * rn - rd * rd))) * (4 * ((1 - x) * y)) * k +
          4 * (2 * 2 * 2 * rd * rd * (24 - 30 * x - 10 * y + 10 * (x * y)) -
            (10 * (2 * 2 * (rn * rn - rd * rd)) * ((1 - x) * (1 - y)) -
              2 * (rn - rd) * (rn - rd) * (16 - 10 * x))) * K +
          -(4 * y * (10 * 2 * (2 * 2 * 2 * rd * rd) * ((1 - x) * (1 - y)) +
            (10 * (2 * 2 * (rn * rn - rd * rd)) * ((1 - x) * (1 - y)) -
              2 * (rn - rd) * (rn - rd) * (16 - 10 * x)))) * z +
          10 * 2 * (2 * 2 * 2 * rd * rd) * (4 * ((1 - x) * y)) * v +
          2 * 2 * 2 * rd * rd * (4 * ((1 - x) * y) * (12 - 30 * x + 10 * (x * y))) := by
        intro x y l k K z v rn rd hne1 hne2; dsimp only; norm_num; field_simp [hne1, hne2]; try ring
      have heq := halg d.x d.y d.lVal d.kVal d.KVal d.zVal d.vVal (rn : ℝ) (rd : ℝ) hrd_pos.ne' h1x.ne'
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; push_cast; linarith
  | mix b isU rn rd tn td r0n r0d =>
    dsimp only [specDir] at hdir; subst hdir
    -- Extract all 14 side conditions!
    have hcs := hcond
    have hc0 : 0 ≤ (Poly22.const (rd - 1)).eval d.x d.y := hcs _ (by simp [buildRow])
    have hc1 : 0 ≤ (Poly22.const (rn - rd)).eval d.x d.y := hcs _ (by simp [buildRow])
    have hc4 : 0 ≤ (Poly22.const (td - 1)).eval d.x d.y := hcs _ (by simp [buildRow])
    have hc5 : 0 ≤ (Poly22.const tn).eval d.x d.y := hcs _ (by simp [buildRow])
    have hc6 : 0 ≤ (Poly22.const (td - tn)).eval d.x d.y := hcs _ (by simp [buildRow])
    have hc7 : 0 ≤ (Poly22.const (r0d - 1)).eval d.x d.y := hcs _ (by simp [buildRow])
    have hc8 : 0 ≤ (Poly22.const r0n).eval d.x d.y := hcs _ (by simp [buildRow])
    have hc9 : 0 ≤ (Poly22.const (r0d - r0n)).eval d.x d.y := hcs _ (by simp [buildRow])
    simp only [Poly22.eval_const] at hc0 hc1 hc4 hc5 hc6 hc7 hc8 hc9
    have hrd_pos : (0 : ℝ) < (rd : ℝ) := by push_cast at hc0; linarith
    have htd_pos : (0 : ℝ) < (td : ℝ) := by push_cast at hc4; linarith
    have hr0d_pos : (0 : ℝ) < (r0d : ℝ) := by push_cast at hc7; linarith
    set r : ℝ := (rn : ℝ) / (rd : ℝ)
    set t : ℝ := (tn : ℝ) / (td : ℝ)
    set r0 : ℝ := (r0n : ℝ) / (r0d : ℝ)
    have hr1 : 1 ≤ r := by dsimp only [r]; rw [le_div_iff₀ hrd_pos]; push_cast at hc1; linarith
    have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast hc5) htd_pos.le
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_iff₀ htd_pos]; push_cast at hc6; linarith
    have hr0_0 : 0 ≤ r0 := div_nonneg (by exact_mod_cast hc8) hr0d_pos.le
    have hr0_1 : r0 ≤ 1 := by dsimp only [r0]; rw [div_le_iff₀ hr0d_pos]; push_cast at hc9; linarith
    -- Helper: extract remaining 6 polynomial conditions directly by list index!
    have hlist : ∀ i (hi : i < (buildRow (.mix false isU rn rd tn td r0n r0d)).2.length),
        0 ≤ ((buildRow (.mix false isU rn rd tn td r0n r0d)).2[i]).eval d.x d.y :=
      fun i hi => hcs _ (List.getElem_mem hi)
    have hlen : (buildRow (.mix false isU rn rd tn td r0n r0d)).2.length = 14 := rfl
    have hc2 := hlist 2 (by omega)
    have hc3 := hlist 3 (by omega)
    have hc10 := hlist 10 (by omega)
    have hc11 := hlist 11 (by omega)
    have hc12 := hlist 12 (by omega)
    have hc13 := hlist 13 (by omega)
    cases isU with
    | false =>
      simp only [buildRow, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ,
        List.getElem_cons_zero, Poly22.eval_const, Poly22.eval_add, Poly22.eval_sub, Poly22.eval_smul,
        Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul,
        Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV] at hc2 hc3 hc10 hc11 hc12 hc13
      have hs2 : (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ) ≤ 2 := by
        dsimp only [r]; push_cast at hc2 ⊢
        rw [div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 2 - 1),
            show (rn : ℝ) ^ 2 / (rd : ℝ) ^ 2 - 1 = ((rn : ℝ) ^ 2 - (rd : ℝ) ^ 2) / (rd : ℝ) ^ 2 by
              field_simp [hrd_pos.ne'],
            div_le_iff₀ (sq_pos_of_pos hrd_pos)]; nlinarith
      have hB_le : ((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - d.y) -
          (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2 ≤ 1 - d.y := by
        push_cast at hc3
        have hsc : ∀ (y rn rd : ℝ), rd ≠ 0 →
            let r := rn / rd
            let B := ((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - y) -
              (2 - y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
            4 * (10 * (2 * 1 * 1 * rd * rd) * (1 - y) -
              (10 * (2 * 1 * (rn * rn - rd * rd)) * (1 - y) - 2 * (rn - rd) * (rn - rd) * (20 - 10 * y))) =
            80 * rd ^ 2 * (1 - y - B) := by intro y rn rd hne; dsimp only; norm_num; field_simp [hne]; try ring
        have := hsc d.y (rn : ℝ) (rd : ℝ) hrd_pos.ne'
        nlinarith [sq_pos_of_pos hrd_pos]
      have ha_nn : 0 ≤ ((2 : ℕ) - 1 : ℝ) * (1 - d.y) +
          (((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - d.y) -
            (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2) := by
        push_cast at hc10
        have hsc : ∀ (y rn rd : ℝ), rd ≠ 0 →
            let r := rn / rd
            let B := ((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - y) -
              (2 - y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
            4 * (10 * 1 * (2 * 1 * 1 * rd * rd) * (1 - y) +
              (10 * (2 * 1 * (rn * rn - rd * rd)) * (1 - y) - 2 * (rn - rd) * (rn - rd) * (20 - 10 * y))) =
            80 * rd ^ 2 * (((2 : ℕ) - 1 : ℝ) * (1 - y) + B) := by
          intro y rn rd hne; dsimp only; norm_num; field_simp [hne]; try ring
        have := hsc d.y (rn : ℝ) (rd : ℝ) hrd_pos.ne'
        nlinarith [sq_pos_of_pos hrd_pos]
      have hb_nn : 0 ≤ (((2 : ℕ) : ℝ) + 1 - d.y - (2 - d.y)) -
          (((r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)) * (1 - d.y) -
            (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2) := by
        norm_num at *; linarith [d.hy_pos]
      have hcond1 :
          let s := (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)
          let B := s * (1 - d.y) - (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
          let N := ((2 : ℕ) : ℝ) + 1 - d.y - (2 - d.y)
          let M := (((2 : ℕ) : ℝ) + 1) * (7 / 10 : ℝ) - (2 - d.y) - N * d.x
          let a := ((2 : ℕ) - 1 : ℝ) * (1 - d.y) + B
          let b := N - B
          let D := (1 / 10 : ℝ) + d.y - d.x
          let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
          let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
          0 ≤ J0 - 4 * r0 * a * d.x - cap := by
        push_cast at hc12
        have hsc : ∀ (x y rn rd r0n r0d : ℝ), rd ≠ 0 → r0d ≠ 0 →
            let r := rn / rd; let r0 := r0n / r0d
            let s := (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)
            let B := s * (1 - y) - (2 - y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
            let N := ((2 : ℕ) : ℝ) + 1 - y - (2 - y)
            let M := (((2 : ℕ) : ℝ) + 1) * (7 / 10) - (2 - y) - N * x
            let a := ((2 : ℕ) - 1 : ℝ) * (1 - y) + B; let b := N - B
            let D := 1 / 10 + y - x
            let J0 := 2 * a * (1 - x) + b * (2 - x) - M - s * D
            let cap := b * (1 - x) + a * (1 - 2 * x)
            let Dr := 2 * 1 * 1 * rd * rd
            let sR := 2 * 1 * (rn * rn - rd * rd)
            let qR := 2 * (rn - rd) * (rn - rd)
            let gB := 10 * sR * (1 - y) - qR * (20 - 10 * y)
            let ga := 10 * 1 * Dr * (1 - y) + gB
            let gb := Dr * 10 - gB
            let gJ0 := 2 * (4 * ga * (1 - x)) + 4 * gb * (2 - x) - Dr * (4 * 1 * (1 + 10 * y - 10 * x)) -
              sR * (4 * 1 * (1 + 10 * y - 10 * x))
            let gcap := 4 * gb * (1 - x) + 4 * ga * (1 - 2 * x)
            r0d * gJ0 - 4 * r0n * (4 * ga * x) - r0d * gcap =
            80 * rd ^ 2 * r0d * (J0 - 4 * r0 * a * x - cap) := by
          intro x y rn rd r0n r0d h1 h2; dsimp only; norm_num; field_simp [h1, h2]; try ring
        have := hsc d.x d.y (rn : ℝ) (rd : ℝ) (r0n : ℝ) (r0d : ℝ) hrd_pos.ne' hr0d_pos.ne'
        nlinarith [mul_pos (sq_pos_of_pos hrd_pos) hr0d_pos]
      have hcond2 :
          let s := (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)
          let B := s * (1 - d.y) - (2 - d.y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
          let N := ((2 : ℕ) : ℝ) + 1 - d.y - (2 - d.y)
          let M := (((2 : ℕ) : ℝ) + 1) * (7 / 10 : ℝ) - (2 - d.y) - N * d.x
          let a := ((2 : ℕ) - 1 : ℝ) * (1 - d.y) + B
          let b := N - B
          let D := (1 / 10 : ℝ) + d.y - d.x
          let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
          let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
          let T0 := J0 - 2 * a * d.x * (1 - (1 - r0) ^ 2)
          let u := 2 * t + t ^ 2
          0 ≤ t ^ 2 * T0 - (u - 1) * cap := by
        push_cast at hc13
        have hsc : ∀ (x y rn rd tn td r0n r0d : ℝ), rd ≠ 0 → td ≠ 0 → r0d ≠ 0 →
            let r := rn / rd; let t := tn / td; let r0 := r0n / r0d
            let s := (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)
            let B := s * (1 - y) - (2 - y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
            let N := ((2 : ℕ) : ℝ) + 1 - y - (2 - y)
            let M := (((2 : ℕ) : ℝ) + 1) * (7 / 10) - (2 - y) - N * x
            let a := ((2 : ℕ) - 1 : ℝ) * (1 - y) + B; let b := N - B
            let D := 1 / 10 + y - x
            let J0 := 2 * a * (1 - x) + b * (2 - x) - M - s * D
            let cap := b * (1 - x) + a * (1 - 2 * x)
            let T0 := J0 - 2 * a * x * (1 - (1 - r0) ^ 2); let u := 2 * t + t ^ 2
            let Dr := 2 * 1 * 1 * rd * rd
            let sR := 2 * 1 * (rn * rn - rd * rd)
            let qR := 2 * (rn - rd) * (rn - rd)
            let gB := 10 * sR * (1 - y) - qR * (20 - 10 * y)
            let ga := 10 * 1 * Dr * (1 - y) + gB; let gb := Dr * 10 - gB
            let gJ0 := 2 * (4 * ga * (1 - x)) + 4 * gb * (2 - x) - Dr * (4 * 1 * (1 + 10 * y - 10 * x)) -
              sR * (4 * 1 * (1 + 10 * y - 10 * x))
            let gcap := 4 * gb * (1 - x) + 4 * ga * (1 - 2 * x)
            let gT0 := (r0d * r0d) * gJ0 - 2 * (2 * r0n * r0d - r0n * r0n) * (4 * ga * x)
            (tn * tn) * gT0 - ((2 * tn * td + tn * tn - td * td) * (r0d * r0d)) * gcap =
            80 * rd ^ 2 * td ^ 2 * r0d ^ 2 * (t ^ 2 * T0 - (u - 1) * cap) := by
          intro x y rn rd tn td r0n r0d h1 h2 h3; dsimp only; norm_num; field_simp [h1, h2, h3]; try ring
        have := hsc d.x d.y (rn : ℝ) (rd : ℝ) (tn : ℝ) (td : ℝ) (r0n : ℝ) (r0d : ℝ)
          hrd_pos.ne' htd_pos.ne' hr0d_pos.ne'
        nlinarith [mul_pos (mul_pos (sq_pos_of_pos hrd_pos) (sq_pos_of_pos htd_pos)) (sq_pos_of_pos hr0d_pos)]
      have hmix := d.row_mix_sound (le_refl 2) (by linarith [d.hy_le1] : 0 < 2 - d.y)
        (admissible_A2 d.hn) hr1 hs2 hB_le ha_nn hb_nn ht0 ht1 hr0_0 hr0_1 hcond1 hcond2
      dsimp only [buildRow]; rw [sum_mkCols_false]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero, Poly22.eval_add,
        Poly22.eval_sub, Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4,
        Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
        Poly11.eval_varV, eval_poly11_p11]
      have hS_pos : (0 : ℝ) < 800 * (rd : ℝ) ^ 2 * (td : ℝ) ^ 2 * (r0d : ℝ) ^ 2 := by positivity
      have hmul := mul_nonneg hS_pos.le hmix
      have halg : ∀ (x y l k L K z Z e V w rn rd tn td r0n r0d : ℝ), rd ≠ 0 → td ≠ 0 → r0d ≠ 0 →
          let r := rn / rd; let t := tn / td; let r0 := r0n / r0d
          let s := (r ^ 2 - 1) / ((2 : ℕ) - 1 : ℝ)
          let B := s * (1 - y) - (2 - y) * ((r - 1) / ((2 : ℕ) - 1 : ℝ)) ^ 2
          let h := s / 2; let N := ((2 : ℕ) : ℝ) + 1 - y - (2 - y)
          let M := (((2 : ℕ) : ℝ) + 1) * (7 / 10) - (2 - y) - N * x
          let a := ((2 : ℕ) - 1 : ℝ) * (1 - y) + B; let b := N - B
          let D := 1 / 10 + y - x; let Dp := 1 / 10 + x - y
          let m := M + s * l - h * k
          let pi := (1 - x) * (1 - y); let E := e - (7 / 10 - 1 + pi)
          let P := 2 * x * Z + y * z + E - (3 - 3 * (7 / 10) - pi)
          let J0 := 2 * a * (1 - x) + b * (2 - x) - M - s * D
          let T0 := J0 - 2 * a * x * (1 - (1 - r0) ^ 2); let u := 2 * t + t ^ 2
          let gain := u * (a + b) * V - (u * a * x + t ^ 2 * T0) * Z - u * a * k -
            t ^ 2 * y * (s * (D - l) + h * k)
          let Dr := 2 * 1 * 1 * rd * rd; let sR := 2 * 1 * (rn * rn - rd * rd)
          let hR := 1 * (rn * rn - rd * rd); let qR := 2 * (rn - rd) * (rn - rd)
          let gB := 10 * sR * (1 - y) - qR * (20 - 10 * y)
          let ga := 10 * 1 * Dr * (1 - y) + gB; let gb := Dr * 10 - gB
          let gJ0 := 2 * (4 * ga * (1 - x)) + 4 * gb * (2 - x) - Dr * (4 * 1 * (1 + 10 * y - 10 * x)) -
            sR * (4 * 1 * (1 + 10 * y - 10 * x))
          let r2 := r0d * r0d; let tr2 := td * td * r2
          let uN := 2 * tn * td + tn * tn
          let gT0 := r2 * gJ0 - 2 * (2 * r0n * r0d - r0n * r0n) * (4 * ga * x)
          800 * rd ^ 2 * td ^ 2 * r0d ^ 2 * ((1 - y) * m + ((2 : ℕ) - 1 : ℝ) * w + a * P +
            b * (Dp - L - K) - gain) =
          10 * (10 * sR * tr2 * (4 * (1 - y)) - 10 * sR * tn * tn * r2 * (4 * y)) * l +
          10 * (-(10 * hR * tr2) * (4 * (1 - y)) + uN * r2 * (4 * ga) + 10 * hR * tn * tn * r2 * (4 * y)) * k +
          (-(10 * tr2)) * (4 * gb) * L + (-(10 * tr2)) * (4 * gb) * K +
          10 * tr2 * (4 * ga * y) * z +
          10 * ((2 * td * td + uN) * r2 * (4 * ga * x) + tn * tn * gT0) * Z +
          10 * 1 * tr2 * (4 * ga) * e +
          (-(10 * uN * r2)) * (4 * (ga + gb)) * V +
          100 * 1 * Dr * tr2 * (4 * 1) * w +
          (10 * Dr * tr2 * (4 * (1 - y) * (1 + 10 * y - 10 * x)) +
           10 * (1 - 1) * tr2 * (4 * ga * ((1 - x) * (1 - y))) +
           (3 * 1 - 9) * tr2 * (4 * ga) +
           tr2 * (4 * gb * (1 + 10 * x - 10 * y)) +
           10 * sR * tn * tn * r2 * (4 * y * (1 + 10 * y - 10 * x))) := by
        intro x y l k L K z Z e V w rn rd tn td r0n r0d h1 h2 h3
        dsimp only; norm_num; field_simp [h1, h2, h3]; try ring
      have heq := halg d.x d.y d.lVal d.kVal d.LVal d.KVal d.zVal d.ZVal d.eVal d.VVal d.wVal
        (rn : ℝ) (rd : ℝ) (tn : ℝ) (td : ℝ) (r0n : ℝ) (r0d : ℝ) hrd_pos.ne' htd_pos.ne' hr0d_pos.ne'
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11] at *; dsimp only [eVal, pi] at *; push_cast; linarith
    | true =>
      set JU : ℝ := 3 - 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x)
      simp only [buildRow, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.getElem_cons_succ, List.getElem_cons_zero, Poly22.eval_const, Poly22.eval_add,
        Poly22.eval_sub, Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4,
        Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
        Poly11.eval_varV, eval_poly11_XY, eval_poly11_p11, eval_poly11_1uv] at hc2 hc3 hc10 hc11 hc12 hc13
      have hs2 : (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ) ≤ 2 := by
        dsimp only [r]; push_cast at hc2 ⊢
        rw [div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 3 - 1),
            show (rn : ℝ) ^ 2 / (rd : ℝ) ^ 2 - 1 = ((rn : ℝ) ^ 2 - (rd : ℝ) ^ 2) / (rd : ℝ) ^ 2 by
              field_simp [hrd_pos.ne'],
            div_le_iff₀ (sq_pos_of_pos hrd_pos)]; nlinarith
      have hB_le : ((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - d.y) -
          JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2 ≤ 1 - d.y := by
        push_cast at hc3
        have hsc : ∀ (x y rn rd : ℝ), rd ≠ 0 → 1 - x ≠ 0 →
            let JU := 3 - 2 * (7 / 10 - x) / (1 - x); let r := rn / rd
            let B := ((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - y) -
              JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
            4 * (10 * (2 * 2 * 2 * rd * rd) * ((1 - x) * (1 - y)) -
              (10 * (2 * 2 * (rn * rn - rd * rd)) * ((1 - x) * (1 - y)) -
                2 * (rn - rd) * (rn - rd) * (16 - 10 * x))) =
            320 * rd ^ 2 * (1 - x) * (1 - y - B) := by
          intro x y rn rd h1 h2; dsimp only; norm_num; field_simp [h1, h2]; try ring
        have := hsc d.x d.y (rn : ℝ) (rd : ℝ) hrd_pos.ne' h1x.ne'
        nlinarith [mul_pos (sq_pos_of_pos hrd_pos) h1x]
      have ha_nn : 0 ≤ ((3 : ℕ) - 1 : ℝ) * (1 - d.y) +
          (((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - d.y) -
            JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2) := by
        push_cast at hc10
        have hsc : ∀ (x y rn rd : ℝ), rd ≠ 0 → 1 - x ≠ 0 →
            let JU := 3 - 2 * (7 / 10 - x) / (1 - x); let r := rn / rd
            let B := ((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - y) -
              JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
            4 * (10 * 2 * (2 * 2 * 2 * rd * rd) * ((1 - x) * (1 - y)) +
              (10 * (2 * 2 * (rn * rn - rd * rd)) * ((1 - x) * (1 - y)) -
                2 * (rn - rd) * (rn - rd) * (16 - 10 * x))) =
            320 * rd ^ 2 * (1 - x) * (((3 : ℕ) - 1 : ℝ) * (1 - y) + B) := by
          intro x y rn rd h1 h2; dsimp only; norm_num; field_simp [h1, h2]; try ring
        have := hsc d.x d.y (rn : ℝ) (rd : ℝ) hrd_pos.ne' h1x.ne'
        nlinarith [mul_pos (sq_pos_of_pos hrd_pos) h1x]
      have hb_nn : 0 ≤ (((3 : ℕ) : ℝ) + 1 - d.y - JU) -
          (((r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)) * (1 - d.y) -
            JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2) := by
        have hpos : 0 ≤ 2 * ((7 / 10 : ℝ) - d.x) / (1 - d.x) := div_nonneg (by linarith [d.x_le_half]) h1x.le
        dsimp only [JU] at *; norm_num at *; linarith
      have hcond1 :
          let s := (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)
          let B := s * (1 - d.y) - JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
          let N := ((3 : ℕ) : ℝ) + 1 - d.y - JU
          let M := (((3 : ℕ) : ℝ) + 1) * (7 / 10 : ℝ) - JU - N * d.x
          let a := ((3 : ℕ) - 1 : ℝ) * (1 - d.y) + B
          let b := N - B
          let D := (1 / 10 : ℝ) + d.y - d.x
          let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
          let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
          0 ≤ J0 - 4 * r0 * a * d.x - cap := by
        push_cast at hc12
        have hsc : ∀ (x y rn rd r0n r0d : ℝ), rd ≠ 0 → r0d ≠ 0 → 1 - x ≠ 0 →
            let JU := 3 - 2 * (7 / 10 - x) / (1 - x)
            let r := rn / rd; let r0 := r0n / r0d
            let s := (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)
            let B := s * (1 - y) - JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
            let N := ((3 : ℕ) : ℝ) + 1 - y - JU
            let M := (((3 : ℕ) : ℝ) + 1) * (7 / 10) - JU - N * x
            let a := ((3 : ℕ) - 1 : ℝ) * (1 - y) + B; let b := N - B
            let D := 1 / 10 + y - x
            let J0 := 2 * a * (1 - x) + b * (2 - x) - M - s * D
            let cap := b * (1 - x) + a * (1 - 2 * x)
            let Dr := 2 * 2 * 2 * rd * rd; let sR := 2 * 2 * (rn * rn - rd * rd)
            let qR := 2 * (rn - rd) * (rn - rd)
            let gB := 10 * sR * ((1 - x) * (1 - y)) - qR * (16 - 10 * x)
            let ga := 10 * 2 * Dr * ((1 - x) * (1 - y)) + gB
            let gb := Dr * (24 - 30 * x - 10 * y + 10 * (x * y)) - gB
            let gJ0 := 2 * (4 * ga * (1 - x)) + 4 * gb * (2 - x) -
              Dr * (4 * (1 - x) * (12 - 30 * x + 10 * (x * y))) -
              sR * (4 * (1 - x) * (1 + 10 * y - 10 * x))
            let gcap := 4 * gb * (1 - x) + 4 * ga * (1 - 2 * x)
            r0d * gJ0 - 4 * r0n * (4 * ga * x) - r0d * gcap =
            320 * rd ^ 2 * r0d * (1 - x) * (J0 - 4 * r0 * a * x - cap) := by
          intro x y rn rd r0n r0d h1 h2 h3; dsimp only; norm_num; field_simp [h1, h2, h3]; try ring
        have := hsc d.x d.y (rn : ℝ) (rd : ℝ) (r0n : ℝ) (r0d : ℝ) hrd_pos.ne' hr0d_pos.ne' h1x.ne'
        nlinarith [mul_pos (mul_pos (sq_pos_of_pos hrd_pos) hr0d_pos) h1x]
      have hcond2 :
          let s := (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)
          let B := s * (1 - d.y) - JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
          let N := ((3 : ℕ) : ℝ) + 1 - d.y - JU
          let M := (((3 : ℕ) : ℝ) + 1) * (7 / 10 : ℝ) - JU - N * d.x
          let a := ((3 : ℕ) - 1 : ℝ) * (1 - d.y) + B
          let b := N - B
          let D := (1 / 10 : ℝ) + d.y - d.x
          let J0 := 2 * a * (1 - d.x) + b * (2 - d.x) - M - s * D
          let cap := b * (1 - d.x) + a * (1 - 2 * d.x)
          let T0 := J0 - 2 * a * d.x * (1 - (1 - r0) ^ 2)
          let u := 2 * t + t ^ 2
          0 ≤ t ^ 2 * T0 - (u - 1) * cap := by
        push_cast at hc13
        have hsc : ∀ (x y rn rd tn td r0n r0d : ℝ), rd ≠ 0 → td ≠ 0 → r0d ≠ 0 → 1 - x ≠ 0 →
            let JU := 3 - 2 * (7 / 10 - x) / (1 - x)
            let r := rn / rd; let t := tn / td; let r0 := r0n / r0d
            let s := (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)
            let B := s * (1 - y) - JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
            let N := ((3 : ℕ) : ℝ) + 1 - y - JU
            let M := (((3 : ℕ) : ℝ) + 1) * (7 / 10) - JU - N * x
            let a := ((3 : ℕ) - 1 : ℝ) * (1 - y) + B; let b := N - B
            let D := 1 / 10 + y - x
            let J0 := 2 * a * (1 - x) + b * (2 - x) - M - s * D
            let cap := b * (1 - x) + a * (1 - 2 * x)
            let T0 := J0 - 2 * a * x * (1 - (1 - r0) ^ 2); let u := 2 * t + t ^ 2
            let Dr := 2 * 2 * 2 * rd * rd; let sR := 2 * 2 * (rn * rn - rd * rd)
            let qR := 2 * (rn - rd) * (rn - rd)
            let gB := 10 * sR * ((1 - x) * (1 - y)) - qR * (16 - 10 * x)
            let ga := 10 * 2 * Dr * ((1 - x) * (1 - y)) + gB
            let gb := Dr * (24 - 30 * x - 10 * y + 10 * (x * y)) - gB
            let gJ0 := 2 * (4 * ga * (1 - x)) + 4 * gb * (2 - x) -
              Dr * (4 * (1 - x) * (12 - 30 * x + 10 * (x * y))) -
              sR * (4 * (1 - x) * (1 + 10 * y - 10 * x))
            let gcap := 4 * gb * (1 - x) + 4 * ga * (1 - 2 * x)
            let gT0 := (r0d * r0d) * gJ0 - 2 * (2 * r0n * r0d - r0n * r0n) * (4 * ga * x)
            (tn * tn) * gT0 - ((2 * tn * td + tn * tn - td * td) * (r0d * r0d)) * gcap =
            320 * rd ^ 2 * td ^ 2 * r0d ^ 2 * (1 - x) * (t ^ 2 * T0 - (u - 1) * cap) := by
          intro x y rn rd tn td r0n r0d h1 h2 h3 h4; dsimp only; norm_num; field_simp [h1, h2, h3, h4]; try ring
        have := hsc d.x d.y (rn : ℝ) (rd : ℝ) (tn : ℝ) (td : ℝ) (r0n : ℝ) (r0d : ℝ)
          hrd_pos.ne' htd_pos.ne' hr0d_pos.ne' h1x.ne'
        have hpos : 0 < 320 * (rd : ℝ) ^ 2 * (td : ℝ) ^ 2 * (r0d : ℝ) ^ 2 * (1 - d.x) := by positivity
        nlinarith only [hc13, this, hpos]
      have hmix := d.row_mix_sound (by omega : 2 ≤ 3) d.JU_pos d.JU_adm
        hr1 hs2 hB_le ha_nn hb_nn ht0 ht1 hr0_0 hr0_1 hcond1 hcond2
      dsimp only [buildRow]; rw [sum_mkCols_false]
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_add, Poly22.eval_sub, Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4,
        Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
        Poly11.eval_varV, eval_poly11_XY, eval_poly11_p11, eval_poly11_1uv]
      have hS_pos : (0 : ℝ) < 3200 * (rd : ℝ) ^ 2 * (td : ℝ) ^ 2 * (r0d : ℝ) ^ 2 * (1 - d.x) := by positivity
      have hmul := mul_nonneg hS_pos.le hmix
      have halg : ∀ (x y l k L K z Z e V w rn rd tn td r0n r0d : ℝ), rd ≠ 0 → td ≠ 0 → r0d ≠ 0 → 1 - x ≠ 0 →
          let JU := 3 - 2 * (7 / 10 - x) / (1 - x)
          let r := rn / rd; let t := tn / td; let r0 := r0n / r0d
          let s := (r ^ 2 - 1) / ((3 : ℕ) - 1 : ℝ)
          let B := s * (1 - y) - JU * ((r - 1) / ((3 : ℕ) - 1 : ℝ)) ^ 2
          let h := s / 2; let N := ((3 : ℕ) : ℝ) + 1 - y - JU
          let M := (((3 : ℕ) : ℝ) + 1) * (7 / 10) - JU - N * x
          let a := ((3 : ℕ) - 1 : ℝ) * (1 - y) + B; let b := N - B
          let D := 1 / 10 + y - x; let Dp := 1 / 10 + x - y
          let m := M + s * l - h * k
          let pi := (1 - x) * (1 - y); let E := e - (7 / 10 - 1 + pi)
          let P := 2 * x * Z + y * z + E - (3 - 3 * (7 / 10) - pi)
          let J0 := 2 * a * (1 - x) + b * (2 - x) - M - s * D
          let T0 := J0 - 2 * a * x * (1 - (1 - r0) ^ 2); let u := 2 * t + t ^ 2
          let gain := u * (a + b) * V - (u * a * x + t ^ 2 * T0) * Z - u * a * k -
            t ^ 2 * y * (s * (D - l) + h * k)
          let Dr := 2 * 2 * 2 * rd * rd; let sR := 2 * 2 * (rn * rn - rd * rd)
          let hR := 2 * (rn * rn - rd * rd); let qR := 2 * (rn - rd) * (rn - rd)
          let gB := 10 * sR * ((1 - x) * (1 - y)) - qR * (16 - 10 * x)
          let ga := 10 * 2 * Dr * ((1 - x) * (1 - y)) + gB
          let gb := Dr * (24 - 30 * x - 10 * y + 10 * (x * y)) - gB
          let gJ0 := 2 * (4 * ga * (1 - x)) + 4 * gb * (2 - x) -
            Dr * (4 * (1 - x) * (12 - 30 * x + 10 * (x * y))) -
            sR * (4 * (1 - x) * (1 + 10 * y - 10 * x))
          let r2 := r0d * r0d; let tr2 := td * td * r2
          let uN := 2 * tn * td + tn * tn
          let gT0 := r2 * gJ0 - 2 * (2 * r0n * r0d - r0n * r0n) * (4 * ga * x)
          3200 * rd ^ 2 * td ^ 2 * r0d ^ 2 * (1 - x) * ((1 - y) * m + ((3 : ℕ) - 1 : ℝ) * w + a * P +
            b * (Dp - L - K) - gain) =
          10 * (10 * sR * tr2 * (4 * ((1 - x) * (1 - y))) - 10 * sR * tn * tn * r2 * (4 * ((1 - x) * y))) * l +
          10 * (-(10 * hR * tr2) * (4 * ((1 - x) * (1 - y))) + uN * r2 * (4 * ga) +
            10 * hR * tn * tn * r2 * (4 * ((1 - x) * y))) * k +
          (-(10 * tr2)) * (4 * gb) * L + (-(10 * tr2)) * (4 * gb) * K +
          10 * tr2 * (4 * ga * y) * z +
          10 * ((2 * td * td + uN) * r2 * (4 * ga * x) + tn * tn * gT0) * Z +
          10 * 1 * tr2 * (4 * ga) * e +
          (-(10 * uN * r2)) * (4 * (ga + gb)) * V +
          100 * 2 * Dr * tr2 * (4 * (1 - x)) * w +
          (10 * Dr * tr2 * (4 * ((1 - x) * (1 - y)) * (12 - 30 * x + 10 * (x * y))) +
           10 * (1 - 1) * tr2 * (4 * ga * ((1 - x) * (1 - y))) +
           (3 * 1 - 9) * tr2 * (4 * ga) +
           tr2 * (4 * gb * (1 + 10 * x - 10 * y)) +
           10 * sR * tn * tn * r2 * (4 * ((1 - x) * y) * (1 + 10 * y - 10 * x))) := by
        intro x y l k L K z Z e V w rn rd tn td r0n r0d h1 h2 h3 h4
        dsimp only; norm_num; field_simp [h1, h2, h3, h4]; try ring
      have heq := halg d.x d.y d.lVal d.kVal d.LVal d.KVal d.zVal d.ZVal d.eVal d.VVal d.wVal
        (rn : ℝ) (rd : ℝ) (tn : ℝ) (td : ℝ) (r0n : ℝ) (r0d : ℝ) hrd_pos.ne' htd_pos.ne' hr0d_pos.ne' h1x.ne'
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11] at *; dsimp only [eVal, pi] at *; push_cast; linarith
  | tang b un ud bn bd =>
    dsimp only [specDir] at hdir; subst hdir
    have hlist : ∀ i (hi : i < (buildRow (.tang false un ud bn bd)).2.length),
        0 ≤ ((buildRow (.tang false un ud bn bd)).2[i]).eval d.x d.y :=
      fun i hi => hcond _ (List.getElem_mem hi)
    have hc0 := hlist 0 (by simp [buildRow])
    have hc1 := hlist 1 (by simp [buildRow])
    have hc2 := hlist 2 (by simp [buildRow])
    have hc3 := hlist 3 (by simp [buildRow])
    have hc4 := hlist 4 (by simp [buildRow])
    have hc5 := hlist 5 (by simp [buildRow])
    simp only [buildRow, List.getElem_cons_zero, List.getElem_cons_succ, Poly22.eval_const] at hc0 hc1 hc2 hc3 hc4 hc5
    have hud_pos : (0 : ℝ) < (ud : ℝ) := by push_cast at hc0; linarith
    have hun_pos : (0 : ℝ) < (un : ℝ) := by push_cast at hc1; linarith
    have h2un_lt : 2 * (un : ℝ) < (ud : ℝ) := by push_cast at hc2; linarith
    have hbd_pos : (0 : ℝ) < (bd : ℝ) := by push_cast at hc3; linarith
    have hbn_nn : (0 : ℝ) ≤ (bn : ℝ) := by exact_mod_cast hc4
    set u : ℝ := (un : ℝ) / (ud : ℝ)
    set bt : ℝ := (bn : ℝ) / (bd : ℝ)
    have hu0 : 0 < u := div_pos hun_pos hud_pos
    have hu1 : u < 1 / 2 := by dsimp only [u]; rw [div_lt_iff₀ hud_pos]; linarith
    have hbt_nn : 0 ≤ bt := div_nonneg hbn_nn hbd_pos.le
    have h2ud_pos : (0 : ℝ) < 2 * (ud : ℝ) - (un : ℝ) := by linarith
    have hDt_pos : (0 : ℝ) < (bd : ℝ) * (un : ℝ) * (ud : ℝ) * (ud : ℝ) * (2 * (ud : ℝ) - (un : ℝ)) := by positivity
    have hal_ge : bt ≤ (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u)) := by
      push_cast at hc5
      have hsc : ∀ (un ud bn bd : ℝ), ud ≠ 0 → un ≠ 0 → bd ≠ 0 → 2 * ud - un ≠ 0 →
          let u := un / ud; let bt := bn / bd
          ud * (ud - un) * (ud - un) * (bd * ud + 2 * bn * un) -
          bn * un * ud * ud * (2 * ud - un) =
          bd * un * ud * ud * (2 * ud - un) * ((1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u)) - bt) := by
        intro un ud bn bd h1 h2 h3 h4; dsimp only
        have h4' : ud * 2 - un ≠ 0 := by rwa [mul_comm]
        have h2u : (2 : ℝ) - un / ud ≠ 0 := by
          intro h; apply h4; have := congrArg (· * ud) h; field_simp [h1] at this; linarith
        field_simp [h1, h2, h3, h4, h4', h2u]
      have := hsc (un : ℝ) (ud : ℝ) (bn : ℝ) (bd : ℝ) hud_pos.ne' hun_pos.ne' hbd_pos.ne' h2ud_pos.ne'
      nlinarith
    have htg := d.row_tang_sound hu0 hu1 hbt_nn hal_ge
    dsimp only [buildRow]; rw [sum_mkCols_false]
    simp only [Bool.not_false, ↓reduceIte, Poly22.eval_zero, Poly22.eval_const, Poly22.eval_smul,
      Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul,
      Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV]
    have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) hDt_pos.le) htg
    have halg : ∀ (x y l k z v w un ud bn bd : ℝ), ud ≠ 0 → un ≠ 0 → bd ≠ 0 → 2 * ud - un ≠ 0 →
        let u := un / ud; let bt := bn / bd
        let A := 2 - y; let D := 1 / 10 + y - x
        let lam := u * (1 + bt * u ^ 2) / (2 - u)
        let al := (1 - u) ^ 2 * (1 + 2 * bt * u) / (u * (2 - u))
        let Dt := bd * un * ud * ud * (2 * ud - un)
        let lamN := un * un * (bd * ud * ud + bn * un * un)
        let alN := ud * (ud - un) * (ud - un) * (bd * ud + 2 * bn * un)
        let btN := bn * un * ud * ud * (2 * ud - un)
        40 * Dt * (A * (lam * A * z + al * (D - l - k) - v) - bt * w) =
        -(10 * alN) * (4 * (2 - y)) * l + -(10 * alN) * (4 * (2 - y)) * k +
        10 * lamN * (4 * (2 - y) * (2 - y)) * z + -(10 * Dt) * (4 * (2 - y)) * v +
        -(40 * btN) * w + alN * (4 * (2 - y) * (1 + 10 * y - 10 * x)) := by
      intro x y l k z v w un ud bn bd h1 h2 h3 h4; dsimp only
      have h4' : ud * 2 - un ≠ 0 := by rwa [mul_comm]
      have h2u : (2 : ℝ) - un / ud ≠ 0 := by
        intro h; apply h4; have := congrArg (· * ud) h; field_simp [h1] at this; linarith
      field_simp [h1, h2, h3, h4, h4', h2u]; ring
    have heq := halg d.x d.y d.lVal d.kVal d.zVal d.vVal d.wVal (un : ℝ) (ud : ℝ) (bn : ℝ) (bd : ℝ)
      hud_pos.ne' hun_pos.ne' hbd_pos.ne' h2ud_pos.ne'
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; push_cast; linarith
  | moment b tn td =>
    dsimp only [specDir] at hdir; subst hdir
    have hc0 := hcond (Poly22.const (td - 1)) (by simp [buildRow])
    simp only [Poly22.eval_const] at hc0
    have htd_pos : (0 : ℝ) < (td : ℝ) := by push_cast at hc0; linarith
    have hm := d.row_moment_sound ((tn : ℝ) / (td : ℝ))
    dsimp only [buildRow]; rw [sum_mkCols_false]
    simp only [Poly22.eval_zero, Poly22.eval_const]
    have hmul := mul_nonneg (sq_nonneg (td : ℝ)) hm
    have halg : (td : ℝ) ^ 2 * (d.wVal + ((tn : ℝ) / (td : ℝ)) ^ 2 * d.zVal - 2 * ((tn : ℝ) / (td : ℝ)) * d.vVal) =
        ((tn : ℝ) * (tn : ℝ)) * d.zVal + (-(2 * (tn : ℝ) * (td : ℝ))) * d.vVal + ((td : ℝ) * (td : ℝ)) * d.wVal := by
      field_simp [htd_pos.ne']; try ring
    simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; push_cast; linarith

/-- Flip `dir : Bool` on a `RowSpec` (fixes `.e`). -/
def flipSpec : RowSpec → RowSpec
  | .e => .e
  | .first b => .first (!b)
  | .cap b => .cap (!b)
  | .D b => .D (!b)
  | .U b => .U (!b)
  | .J b => .J (!b)
  | .thin b => .thin (!b)
  | .swap b isU rn rd => .swap (!b) isU rn rd
  | .mix b isU rn rd tn td r0n r0d => .mix (!b) isU rn rd tn td r0n r0d
  | .tang b un ud bn bd => .tang (!b) un ud bn bd
  | .moment b tn td => .moment (!b) tn td

set_option maxHeartbeats 2400000 in
/-- Symmetry between `buildRow` at `dir = true` on `d` and `buildRow` at `dir = false` on `d.swap`!
Wait: notice how `eVal` transforms under swap:
`d.swap.Eval = -d.Eval`, so `d.swap.eVal = -d.Eval + (7/10 - 1 + pi) = 2*(7/10 - 1 + pi) - d.eVal`!
In `buildRow` for `dir = true`, `sgnE = -1` already accounts for `-E = -(e - (7/10 - 1 + pi))`!
So evaluating `buildRow (flipSpec spec)` on `d.swap` at `(y, x)` equals evaluating `buildRow spec` on `d` at `(x, y)`! -/
lemma buildRow_swap_eq (spec : RowSpec)
    (hdir : specDir spec = true) :
    (∀ c ∈ (buildRow (flipSpec spec)).2, ∃ c' ∈ (buildRow spec).2, c.eval d.swap.x d.swap.y = c'.eval d.x d.y) ∧
    (∑ j : Fin 12, ((buildRow spec).1 j).eval d.x d.y * d.vec j =
     ∑ j : Fin 12, ((buildRow (flipSpec spec)).1 j).eval d.swap.x d.swap.y * d.swap.vec j) := by
  have hx := d.swap_x
  have hy := d.swap_y
  have hl := d.swap_lVal
  have hk := d.swap_kVal
  have hL := d.swap_LVal
  have hK := d.swap_KVal
  have hz := d.swap_zVal
  have hZ := d.swap_ZVal
  have hv := d.swap_vVal
  have hV := d.swap_VVal
  have hw := d.swap_wVal
  have hW := d.swap_WVal
  have he : d.swap.eVal = 2 * ((7 / 10 : ℝ) - 1 + (1 - d.x) * (1 - d.y)) - d.eVal := by
    have hE := d.swap_Eval
    dsimp only [eVal, pi] at *; rw [hx, hy, hE]; ring
  cases spec with
  | e => exact absurd hdir (by decide)
  | first b =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc; simp [flipSpec, buildRow] at hc
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_const, Poly22.eval_add, Poly22.eval_smul, Poly11.eval_toPoly22x4,
        Poly11.eval_mul4, Poly11.eval_sub, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hL, hz, hZ, he]; push_cast; ring
  | cap b =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc; simp [flipSpec, buildRow] at hc
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_const, Poly11.eval_toPoly22x4, Poly11.eval_varU, Poly11.eval_varV]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hz]; push_cast; ring
  | D b =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc; simp [flipSpec, buildRow] at hc
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_const, Poly11.eval_toPoly22x4, Poly11.eval_add, Poly11.eval_sub,
        Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hk]; push_cast; ring
  | U b =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc; simp [flipSpec, buildRow] at hc
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add,
        Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV,
        eval_poly11_XY]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hk]; push_cast; ring
  | J b =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc; simp [flipSpec, buildRow] at hc
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_sub, Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4,
        Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
        Poly11.eval_varV, eval_poly11_XY]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hk]; push_cast; ring
  | thin b =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc; simp [flipSpec, buildRow] at hc
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_add, Poly22.eval_sub, Poly22.eval_smul, Poly11.eval_toPoly22x4,
        Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const,
        Poly11.eval_varU, Poly11.eval_varV, eval_poly11_XY, eval_poly11_p11, eval_poly11_u1v,
        eval_poly11_1uv]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hk, hz, hZ, he, hw]; push_cast; ring
  | swap b isU rn rd =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨(buildRow (.swap true isU rn rd)).2[i]'(by simpa [flipSpec, buildRow] using hi),
        List.getElem_mem _, ?_⟩
      have hi4 : i < 4 := by simpa [flipSpec, buildRow] using hi
      interval_cases i <;>
        (cases isU <;> simp only [flipSpec, buildRow, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ, Poly22.eval_const,
          Poly11.eval_toPoly22x4, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const,
          Poly11.eval_varU, Poly11.eval_varV, eval_poly11_p11, hx, hy] <;> push_cast <;> ring)
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      cases isU <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Poly22.eval_zero, Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4,
        Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
        Poly11.eval_varV, eval_poly11_XY, eval_poly11_p11, eval_poly11_u1v, eval_poly11_1uv] <;>
        (simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hk, hK, hz, hv]; push_cast; ring)
  | mix b isU rn rd tn td r0n r0d =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc
      -- Every element of (buildRow (flipSpec _)).2 matches the same index in (buildRow _).2!
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨(buildRow (.mix true isU rn rd tn td r0n r0d)).2[i]'(by simpa [flipSpec, buildRow] using hi),
        List.getElem_mem _, ?_⟩
      have hi14 : i < 14 := by simpa [flipSpec, buildRow] using hi
      interval_cases i <;>
        (cases isU <;> simp only [flipSpec, buildRow, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ, Poly22.eval_const,
          Poly22.eval_add, Poly22.eval_sub, Poly22.eval_smul, Poly11.eval_toPoly22x4,
          Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const,
          Poly11.eval_varU, Poly11.eval_varV, eval_poly11_XY, eval_poly11_p11, hx, hy] <;>
          push_cast <;> ring)
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      cases isU <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Poly22.eval_zero, Poly22.eval_add, Poly22.eval_sub, Poly22.eval_smul,
        Poly11.eval_toPoly22x4, Poly11.eval_mul4, Poly11.eval_add, Poly11.eval_sub,
        Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU, Poly11.eval_varV, eval_poly11_XY,
        eval_poly11_p11, eval_poly11_u1v, eval_poly11_1uv] <;>
        (simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hk, hL, hK, hz, hZ, he, hV, hw]; push_cast; ring)
  | tang b un ud bn bd =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨(buildRow (.tang true un ud bn bd)).2[i]'(by simpa [flipSpec, buildRow] using hi),
        List.getElem_mem _, ?_⟩
      have hi6 : i < 6 := by simpa [flipSpec, buildRow] using hi
      interval_cases i <;>
        simp [flipSpec, buildRow, Poly22.eval_const]
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Poly22.eval_zero,
        Poly22.eval_const, Poly22.eval_smul, Poly11.eval_toPoly22x4, Poly11.eval_mul4,
        Poly11.eval_add, Poly11.eval_sub, Poly11.eval_smul, Poly11.eval_const, Poly11.eval_varU,
        Poly11.eval_varV]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hx, hy, hl, hk, hz, hv, hw]; push_cast; ring
  | moment b tn td =>
    dsimp only [specDir] at hdir; subst hdir; constructor
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨(buildRow (.moment true tn td)).2[i]'(by simpa [flipSpec, buildRow] using hi),
        List.getElem_mem _, ?_⟩
      have hi1 : i < 1 := by simpa [flipSpec, buildRow] using hi
      interval_cases i; simp [flipSpec, buildRow, Poly22.eval_const]
    · simp only [flipSpec, Bool.not_true]; dsimp only [buildRow]; rw [sum_mkCols_true, sum_mkCols_false]
      simp only [Poly22.eval_zero, Poly22.eval_const]
      simp only [vec_0, vec_1, vec_2, vec_3, vec_4, vec_5, vec_6, vec_7, vec_8, vec_9, vec_10, vec_11]; rw [hz, hv, hw]; push_cast; ring

/-- Master Row Soundness: holds for EVERY `spec : RowSpec` (both `dir = false` AND `dir = true`)! -/
theorem buildRow_sound (spec : RowSpec)
    (hcond : ∀ c ∈ (buildRow spec).2, 0 ≤ c.eval d.x d.y) :
    0 ≤ ∑ j : Fin 12, ((buildRow spec).1 j).eval d.x d.y * d.vec j := by
  cases hfl : specDir spec with
  | false => exact d.buildRow_sound_dir_false spec hfl hcond
  | true =>
    obtain ⟨hcond_map, hsum_eq⟩ := d.buildRow_swap_eq spec hfl
    rw [hsum_eq]
    have hdir' : specDir (flipSpec spec) = false := by
      cases spec with
      | e => exact absurd hfl (by decide)
      | first b | cap b | D b | U b | J b | thin b | swap b _ _ _ | mix b _ _ _ _ _ _ _
      | tang b _ _ _ _ | moment b _ _ =>
        dsimp only [specDir] at hfl; subst hfl; rfl
    refine d.swap.buildRow_sound_dir_false (flipSpec spec) hdir' fun c hc => ?_
    obtain ⟨c', hc', heq⟩ := hcond_map c hc
    rw [heq]; exact hcond c' hc'

end VizingData

/-- **Core Oriented Contradiction Theorem:**
No dominating set `D` of `G □ H` with `γ(G) > 0`, `γ(H) > 0`, and `ρ(H)/γ(H) ≤ ρ(G)/γ(G)`
can satisfy `10 * |D| ≤ 7 * γ(G) * γ(H)`. -/
theorem no_counterexample_oriented
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hm : 0 < gamma G) (hn : 0 < gamma H)
    (hyx : (rho H : ℝ) / (gamma H : ℝ) ≤ (rho G : ℝ) / (gamma G : ℝ))
    (hle : (D.card : ℝ) ≤ (7 / 10 : ℝ) * (gamma G : ℝ) * (gamma H : ℝ)) : False := by
  classical
  -- Step 1: Pick maximum packings PG and PH!
  obtain ⟨PG, _, hPG, hPG_card⟩ := exists_max_packing G Finset.univ
  obtain ⟨PH, _, hPH, hPH_card⟩ := exists_max_packing H Finset.univ
  change PG.card = rho G at hPG_card
  change PH.card = rho H at hPH_card
  set m : ℝ := (gamma G : ℝ)
  set n : ℝ := (gamma H : ℝ)
  set x : ℝ := (rho G : ℝ) / m
  set y : ℝ := (rho H : ℝ) / n
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hmn_pos : 0 < m * n := mul_pos hm_pos hn_pos
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr (rho_pos_of_gamma_pos G hm)) hm_pos
  have hy_pos : 0 < y := div_pos (Nat.cast_pos.mpr (rho_pos_of_gamma_pos H hn)) hn_pos
  have hx_le1 : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet G Finset.univ))
  have hy_le1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (rhoSet_le_gammaSet H Finset.univ))
  have hc_le : (D.card : ℝ) / (m * n) ≤ 7 / 10 := by
    rw [div_le_iff₀ hmn_pos]; linarith
  -- Step 2: Deduce `x - y ≤ 1/10` from `packing_potential_A2`!
  have hxy : x - y ≤ 1 / 10 := by
    have hpot := packing_potential_A2 hD hn hPG
    have hl_nn : 0 ≤ ∑ g ∈ PG, ellG (G := G) (H := H) D g :=
      Finset.sum_nonneg fun g _ => ellG_nonneg hD g
    have hk_nn : 0 ≤ ∑ g ∈ PG, kayG (G := G) (H := H) D g :=
      Finset.sum_nonneg fun g _ => kayG_nonneg hD g
    have hA_pos : 0 < 2 - y := by linarith
    have hphi_nn : 0 ≤ n * ∑ g ∈ Finset.univ \ closedNbhdSet G PG,
        phi (2 - y) 2 (((layerG D g).card : ℝ) / n) :=
      mul_nonneg hn_pos.le (Finset.sum_nonneg fun g _ =>
        phi_nonneg hA_pos (le_refl 2) (div_nonneg (Nat.cast_nonneg _) hn_pos.le))
    have h0 : 0 ≤ 3 * (D.card : ℝ) - 2 * m * n + m * (rho H : ℝ) - n * (PG.card : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right h0 hmn_pos.le
    rw [zero_div, hPG_card] at hdiv
    have heq : (3 * (D.card : ℝ) - 2 * m * n + m * (rho H : ℝ) - n * (rho G : ℝ)) / (m * n) =
        3 * ((D.card : ℝ) / (m * n)) - 2 + y - x := by
      dsimp only [x, y]; field_simp [hm_pos.ne', hn_pos.ne']; try ring
    rw [heq] at hdiv; linarith
  -- Step 3: Deduce `x < 1/2` (and hence `x ≤ 1/2`, `y ≤ 1/2`) from `x ≤ 7/10` and `M_U ≥ 0`!
  have hx_lt_710 : x < 1 := by
    -- Wait: x * m * n = |PG| * n ≤ |D| ≤ (7/10) * m * n ⇒ x ≤ 7/10 < 1!
    have h1 : PG.card * gamma H ≤ D.card := by
      have hbi : (D.filter (fun p => p.1 ∈ closedNbhdSet G PG)).card =
          ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card := card_filter_closedNbhdSet_of_packing D hPG
      have hge : PG.card * gamma H ≤ ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card := by
        calc PG.card * gamma H = ∑ _p ∈ PG, gamma H := by simp
          _ ≤ ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card :=
              Finset.sum_le_sum fun p _ => gamma_le_slice_closedNbhd hD p
      have hleD : (D.filter (fun p => p.1 ∈ closedNbhdSet G PG)).card ≤ D.card :=
        Finset.card_le_card (filter_subset _ _)
      omega
    have h1r : (PG.card : ℝ) * n ≤ (D.card : ℝ) := by dsimp only [n]; exact_mod_cast h1
    rw [hPG_card] at h1r
    have hdiv := div_le_div_of_nonneg_right h1r hmn_pos.le
    have hx_eq : (rho G : ℝ) * n / (m * n) = x := by dsimp only [x]; field_simp [hm_pos.ne', hn_pos.ne']
    rw [hx_eq] at hdiv; linarith
  have hx_half : x ≤ 1 / 2 := by
    have h1x : 0 < 1 - x := by linarith
    set JU : ℝ := 3 - 2 * ((7 / 10 : ℝ) - x) / (1 - x)
    have hJU_pos : 0 < JU := by
      -- Since x ≤ 7/10 < 1: wait! Need x ≤ 7/10!
      have hx710 : x ≤ 7 / 10 := by
        have h1 : PG.card * gamma H ≤ D.card := by
          have hbi := card_filter_closedNbhdSet_of_packing D hPG
          have hge : PG.card * gamma H ≤ ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card := by
            calc PG.card * gamma H = ∑ _p ∈ PG, gamma H := by simp
              _ ≤ ∑ p ∈ PG, (sliceG D (closedNbhd G p)).card :=
                  Finset.sum_le_sum fun p _ => gamma_le_slice_closedNbhd hD p
          have hleD : (D.filter (fun p => p.1 ∈ closedNbhdSet G PG)).card ≤ D.card :=
            Finset.card_le_card (filter_subset _ _)
          omega
        have h1r : (rho G : ℝ) * n ≤ (D.card : ℝ) := by rw [← hPG_card]; dsimp only [n]; exact_mod_cast h1
        have hdiv := div_le_div_of_nonneg_right h1r hmn_pos.le
        have hx_eq : (rho G : ℝ) * n / (m * n) = x := by dsimp only [x]; field_simp [hm_pos.ne', hn_pos.ne']
        rw [hx_eq] at hdiv; linarith
      dsimp only [JU]; rw [sub_pos, div_lt_iff₀ h1x]; linarith
    have hJU_adm : ∀ C : Finset W, JU * n - 3 * (C.card : ℝ) ≤ ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
      intro C
      have htp := two_packing_dom_bound hD hPG
      have hPG_le : PG.card ≤ gamma G := packing_le_gammaSet (subset_univ _) hPG
      have htp_r : 2 * (PG.card : ℝ) * n + (m - (PG.card : ℝ)) * (rho2 H : ℝ) ≤ 2 * (D.card : ℝ) := by
        have hcast : (2 : ℝ) * (PG.card : ℝ) * n + ((gamma G - PG.card : ℕ) : ℝ) * (rho2 H : ℝ) ≤
            2 * (D.card : ℝ) := by dsimp only [n]; exact_mod_cast htp
        rw [Nat.cast_sub hPG_le] at hcast; exact hcast
      have hPGc : (PG.card : ℝ) = m * x := by rw [hPG_card]; dsimp only [x]; field_simp [hm_pos.ne']
      have hrho2_le : (rho2 H : ℝ) / n ≤ 2 * ((7 / 10 : ℝ) - x) / (1 - x) := by
        rw [div_le_div_iff₀ hn_pos h1x]
        have hdiv := div_le_div_of_nonneg_right htp_r hmn_pos.le
        rw [hPGc] at hdiv
        have h1 : (2 * (m * x) * n + (m - m * x) * (rho2 H : ℝ)) / (m * n) =
            2 * x + (1 - x) * ((rho2 H : ℝ) / n) := by field_simp [hm_pos.ne', hn_pos.ne']; try ring
        have h2 : 2 * (D.card : ℝ) / (m * n) = 2 * ((D.card : ℝ) / (m * n)) := by ring
        rw [h1, h2] at hdiv
        have h3 : (1 - x) * ((rho2 H : ℝ) / n) ≤ 2 * ((7 / 10 : ℝ) - x) := by linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hn_pos.le
        have h5 : (1 - x) * ((rho2 H : ℝ) / n) * n = (rho2 H : ℝ) * (1 - x) := by
          field_simp [hn_pos.ne']; try ring
        linarith
      have hadm := admissible_J2 hn C
      have hmul : JU * n ≤ (3 - (rho2 H : ℝ) / n) * n :=
        mul_le_mul_of_nonneg_right (by dsimp only [JU]; linarith) hn_pos.le
      dsimp only [n] at hmul; linarith
    have hpot := packing_potential_j3 hD hn hPG JU hJU_pos hJU_adm
    have hl_nn : 0 ≤ ∑ g ∈ PG, ellG (G := G) (H := H) D g := Finset.sum_nonneg fun g _ => ellG_nonneg hD g
    have hk_nn : 0 ≤ ∑ g ∈ PG, kayG (G := G) (H := H) D g := Finset.sum_nonneg fun g _ => kayG_nonneg hD g
    have hphi_nn : 0 ≤ n * ∑ g ∈ Finset.univ \ closedNbhdSet G PG,
        phi JU 3 (((layerG D g).card : ℝ) / n) :=
      mul_nonneg hn_pos.le (Finset.sum_nonneg fun g _ =>
        phi_nonneg hJU_pos (by norm_num) (div_nonneg (Nat.cast_nonneg _) hn_pos.le))
    have h0 : 0 ≤ 4 * (D.card : ℝ) - JU * m * n - (4 * n - (rho H : ℝ) - JU * n) * (PG.card : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right h0 hmn_pos.le
    rw [zero_div, hPG_card] at hdiv
    have hMU : (4 * (D.card : ℝ) - JU * m * n - (4 * n - (rho H : ℝ) - JU * n) * (rho G : ℝ)) / (m * n) =
        4 * ((D.card : ℝ) / (m * n)) - JU - (4 - y - JU) * x := by
      dsimp only [x, y]; field_simp [hm_pos.ne', hn_pos.ne']; try ring
    rw [hMU] at hdiv
    have hMU_val : (28 / 10 : ℝ) - JU - (4 - y - JU) * x = 6 / 5 - 3 * x + x * y := by
      dsimp only [JU]; field_simp [h1x.ne']; try ring
    have hquad : 0 ≤ 6 / 5 - 3 * x + x ^ 2 := by
      have hxy_mul : x * y ≤ x * x := mul_le_mul_of_nonneg_left hyx hx_pos.le
      nlinarith
    -- On [1/2, 1], 6/5 - 3x + x^2 = (x - 1/2)*(x - 5/2) - 1/20 < 0!
    by_contra hgt; push_neg at hgt
    have hneg : 6 / 5 - 3 * x + x ^ 2 = (x - 1 / 2) * (x - 5 / 2) - 1 / 20 := by ring
    nlinarith
  have hy_half : y ≤ 1 / 2 := le_trans hyx hx_half
  -- Step 4: Choose residual packings R (via exists_residual_packing_h) and R' (via swap)!
  choose R hR_spec using fun h => exists_residual_packing_h hD hPG h
  let D' := D.image Prod.swap
  have hD' : IsDomSet (boxProd H G) D' := isDomSet_swap hD
  choose R' hR'_spec using fun p => exists_residual_packing_h hD' hPH p
  have hlayer_swap : ∀ p : V, layerH D' p = layerG D p := fun p => layerH_swap D p
  have hV'_swap : ∀ p : V,
      (D'.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet H PH ∧ q.2 ∈ closedNbhd G p ∧ q.2 ≠ p)).card =
      (D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.1 ≠ p ∧ q.2 ∈ Finset.univ \ closedNbhdSet H PH)).card := by
    intro p
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hqI, h1, h2, h3⟩
      rcases mem_image.mp hqI with ⟨r, hrD, rfl⟩; exact mem_filter.mpr ⟨hrD, h2, h3, h1⟩
    · intro q₁ _ q₂ _ h'; exact Prod.swap_injective h'
    · intro r hr; rcases mem_filter.mp hr with ⟨hrD, h1, h2, h3⟩
      exact ⟨r.swap, mem_filter.mpr ⟨mem_image.mpr ⟨r, hrD, rfl⟩, h3, h1, h2⟩, by simp⟩
  let d : VizingData G H := {
    D := D, hD := hD, hm := hm, hn := hn, hle := hle,
    PG := PG, hPG := hPG, hPG_card := hPG_card,
    PH := PH, hPH := hPH, hPH_card := hPH_card,
    hx_half := hx_half, hy_half := hy_half,
    R := R,
    hR_sub := fun h _ => (hR_spec h).1,
    hR_pack := fun h _ => (hR_spec h).2.1,
    hR_2m := fun h _ => (hR_spec h).2.2.1,
    hR_eq11 := fun h _ => by convert (hR_spec h).2.2.2.1 using 2; simp [mem_sdiff, mem_univ],
    hR_leV := fun h _ => (hR_spec h).2.2.2.2,
    R' := R',
    hR'_sub := fun p _ => by have h := (hR'_spec p).1; rw [hlayer_swap p] at h; exact h,
    hR'_pack := fun p _ => (hR'_spec p).2.1,
    hR'_2n := fun p _ => by have h := (hR'_spec p).2.2.1; rw [hlayer_swap p] at h; exact h,
    hR'_eq11 := fun p _ => by
      have h := (hR'_spec p).2.2.2.1
      have h' : 2 * gamma H ≤ 2 * (layerH D' p).card +
          2 * (PH.filter (fun h0 => ∃ h' ∈ closedNbhd H h0, h' ∉ closedNbhdSet H (layerH D' p))).card +
          (D'.filter (fun q => q.1 ∈ Finset.univ \ closedNbhdSet H PH ∧ q.2 ∈ closedNbhd G p ∧ q.2 ≠ p)).card +
          (R' p ∩ (Finset.univ \ closedNbhdSet H PH)).card := by
        convert h using 2; simp [mem_sdiff, mem_univ]
      rw [hlayer_swap p, hV'_swap p] at h'; exact h',
    hR'_leV := fun p _ => by have h := (hR'_spec p).2.2.2.2; rw [hV'_swap p] at h; exact h
  }
  have hvalid : ∀ k : ℕ, (∀ c ∈ certConds k, 0 ≤ c.eval d.x d.y) →
      0 ≤ ∑ j : Fin 12, (certRows k j).eval d.x d.y * d.vec j :=
    fun k hc => d.buildRow_sound (rowSpecAt k) hc
  -- Step 5: Apply `strip_covered` and `checkBox12_sound` to derive `False`!
  have hcov := strip_covered hy_pos.le hyx hx_half hxy
  rcases hcov with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box0_ok
      h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box1_ok
      h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box2_ok
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box3_ok
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box4_ok
      h4.1 h4.2.1 h4.2.2.1 h4.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box5_ok
      h5.1 h5.2.1 h5.2.2.1 h5.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box6_ok
      h6.1 h6.2.1 h6.2.2.1 h6.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box7_ok
      h7.1 h7.2.1 h7.2.2.1 h7.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box8_ok
      h8.1 h8.2.1 h8.2.2.1 h8.2.2.2 d.vec_nonneg rfl hvalid
  · exact checkBox12_sound certRows certConds (by norm_num) (by norm_num) (by norm_num) box9_ok
      h9.1 h9.2.1 h9.2.2.1 h9.2.2.2 d.vec_nonneg rfl hvalid

/-- **Main Theorem (Strict Bound for Nonempty Graphs):**
For ALL finite simple graphs `G` and `H` with `γ(G) > 0` and `γ(H) > 0`:
`7 * γ(G) * γ(H) < 10 * γ(G □ H)`. -/
theorem vizing_seven_tenths_strict (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hm : 0 < gamma G) (hn : 0 < gamma H) :
    7 * gamma G * gamma H < 10 * gamma (boxProd G H) := by
  classical
  obtain ⟨D, hD, hDcard⟩ := exists_min_cover (boxProd G H) Finset.univ
  have hDdom : IsDomSet (boxProd G H) D := hD
  by_contra hnot
  have hle_nat : 10 * D.card ≤ 7 * gamma G * gamma H := by
    rw [hDcard]; exact Nat.le_of_not_lt hnot
  have hle : (D.card : ℝ) ≤ (7 / 10 : ℝ) * (gamma G : ℝ) * (gamma H : ℝ) := by
    have h1 : (10 : ℝ) * (D.card : ℝ) ≤ 7 * (gamma G : ℝ) * (gamma H : ℝ) := by exact_mod_cast hle_nat
    linarith
  by_cases hyx : (rho H : ℝ) / (gamma H : ℝ) ≤ (rho G : ℝ) / (gamma G : ℝ)
  · exact no_counterexample_oriented hDdom hm hn hyx hle
  · push_neg at hyx
    let D' := D.image Prod.swap
    have hD' : IsDomSet (boxProd H G) D' := isDomSet_swap hDdom
    have hle' : (D'.card : ℝ) ≤ (7 / 10 : ℝ) * (gamma H : ℝ) * (gamma G : ℝ) := by
      rw [Finset.card_image_of_injective D Prod.swap_injective]; linarith
    exact no_counterexample_oriented hD' hn hm hyx.le hle'

/-- **Main Theorem (Universal Weak Form for ALL Finite Simple Graphs, Including Empty Ones):**
For ALL finite simple graphs `G` and `H`:
`7 * γ(G) * γ(H) ≤ 10 * γ(G □ H)`. -/
theorem vizing_seven_tenths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    7 * gamma G * gamma H ≤ 10 * gamma (boxProd G H) := by
  by_cases hm : gamma G = 0
  · rw [hm]; simp
  · by_cases hn : gamma H = 0
    · rw [hn]; simp
    · exact Nat.le_of_lt (vizing_seven_tenths_strict G H (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))

end MainProof

end Vizing
