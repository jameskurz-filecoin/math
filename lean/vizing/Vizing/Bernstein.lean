module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Proved-Sound 2D Exact Integer Bernstein Certificate Verifier

This module proves the exact soundness of 2D degree-`(2, 2)` Bernstein subdivision and
bilinear-multiplier certification over arbitrary-precision integers `ℤ`, matching the
exact certificate format used for our Vizing universal lower bounds.

Key property: every check runs inside Lean's kernel using standard Lean axioms.
-/

namespace Vizing.Bernstein

/-- Quadratic Bernstein evaluation on `[0, 1]` for a triple `(a, b, c) : ℤ × ℤ × ℤ`:
`eval1 (a, b, c) t = a * (1 - t)^2 + 2 * b * t * (1 - t) + c * t^2`. -/
def eval1 (a b c : ℤ) (t : ℝ) : ℝ :=
  (a : ℝ) * (1 - t) ^ 2 + 2 * (b : ℝ) * t * (1 - t) + (c : ℝ) * t ^ 2

/-- Left-half subdivision on `[0, 1/2]` scaled by 4. -/
def splitL (a b c : ℤ) : ℤ × ℤ × ℤ :=
  (4 * a, 2 * (a + b), a + 2 * b + c)

/-- Right-half subdivision on `[1/2, 1]` scaled by 4. -/
def splitR (a b c : ℤ) : ℤ × ℤ × ℤ :=
  (a + 2 * b + c, 2 * (b + c), 4 * c)

lemma eval1_splitL (a b c : ℤ) (t : ℝ) :
    let (a', b', c') := splitL a b c
    eval1 a' b' c' (2 * t) = 4 * eval1 a b c t := by
  simp only [splitL, eval1]
  push_cast
  ring

lemma eval1_splitR (a b c : ℤ) (t : ℝ) :
    let (a', b', c') := splitR a b c
    eval1 a' b' c' (2 * t - 1) = 4 * eval1 a b c t := by
  simp only [splitR, eval1]
  push_cast
  ring

lemma eval1_nonneg {a b c : ℤ} {t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ eval1 a b c t := by
  unfold eval1
  have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  nlinarith [sq_nonneg (1 - t), sq_nonneg t, mul_nonneg ht0 (sub_nonneg.mpr ht1)]

/-- Degree-`(2, 2)` bivariate Bernstein matrix on `[0, 1]^2`. -/
structure Poly22 where
  c00 : ℤ
  c01 : ℤ
  c02 : ℤ
  c10 : ℤ
  c11 : ℤ
  c12 : ℤ
  c20 : ℤ
  c21 : ℤ
  c22 : ℤ
  deriving Repr, DecidableEq

/-- Evaluate a degree-`(2, 2)` Bernstein polynomial at `(u, v) ∈ [0, 1]^2`. -/
def Poly22.eval (p : Poly22) (u v : ℝ) : ℝ :=
  (1 - u) ^ 2 * eval1 p.c00 p.c01 p.c02 v +
  2 * u * (1 - u) * eval1 p.c10 p.c11 p.c12 v +
  u ^ 2 * eval1 p.c20 p.c21 p.c22 v

/-- Nonnegativity of all 9 Bernstein coefficients implies `p.eval u v ≥ 0` on `[0, 1]^2`. -/
def Poly22.allNonneg (p : Poly22) : Bool :=
  p.c00 ≥ 0 && p.c01 ≥ 0 && p.c02 ≥ 0 &&
  p.c10 ≥ 0 && p.c11 ≥ 0 && p.c12 ≥ 0 &&
  p.c20 ≥ 0 && p.c21 ≥ 0 && p.c22 ≥ 0

lemma Poly22.eval_nonneg_of_allNonneg {p : Poly22} (h : p.allNonneg = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ p.eval u v := by
  simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := h
  unfold eval
  have e0 := eval1_nonneg h00 h01 h02 hv0 hv1
  have e1 := eval1_nonneg h10 h11 h12 hv0 hv1
  have e2 := eval1_nonneg h20 h21 h22 hv0 hv1
  nlinarith [sq_nonneg (1 - u), sq_nonneg u, mul_nonneg hu0 (sub_nonneg.mpr hu1)]

/-- Degree-`(3, 3)` bivariate Bernstein tensor (without binomial weights; basis terms are
`u^a (1-u)^(3-a) v^b (1-v)^(3-b)` for `0 ≤ a, b ≤ 3`). -/
structure Poly33 where
  d00 : ℤ
  d01 : ℤ
  d02 : ℤ
  d03 : ℤ
  d10 : ℤ
  d11 : ℤ
  d12 : ℤ
  d13 : ℤ
  d20 : ℤ
  d21 : ℤ
  d22 : ℤ
  d23 : ℤ
  d30 : ℤ
  d31 : ℤ
  d32 : ℤ
  d33 : ℤ
  deriving Repr, DecidableEq

def eval3_row (d0 d1 d2 d3 : ℤ) (v : ℝ) : ℝ :=
  (d0 : ℝ) * (1 - v) ^ 3 + (d1 : ℝ) * v * (1 - v) ^ 2 +
  (d2 : ℝ) * v ^ 2 * (1 - v) + (d3 : ℝ) * v ^ 3

def Poly33.eval (q : Poly33) (u v : ℝ) : ℝ :=
  (1 - u) ^ 3 * eval3_row q.d00 q.d01 q.d02 q.d03 v +
  u * (1 - u) ^ 2 * eval3_row q.d10 q.d11 q.d12 q.d13 v +
  u ^ 2 * (1 - u) * eval3_row q.d20 q.d21 q.d22 q.d23 v +
  u ^ 3 * eval3_row q.d30 q.d31 q.d32 q.d33 v

def Poly33.allNeg (q : Poly33) : Bool :=
  q.d00 < 0 && q.d01 < 0 && q.d02 < 0 && q.d03 < 0 &&
  q.d10 < 0 && q.d11 < 0 && q.d12 < 0 && q.d13 < 0 &&
  q.d20 < 0 && q.d21 < 0 && q.d22 < 0 && q.d23 < 0 &&
  q.d30 < 0 && q.d31 < 0 && q.d32 < 0 && q.d33 < 0

lemma eval3_row_neg {d0 d1 d2 d3 : ℤ} {v : ℝ}
    (h0 : d0 < 0) (h1 : d1 < 0) (h2 : d2 < 0) (h3 : d3 < 0)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    eval3_row d0 d1 d2 d3 v < 0 := by
  unfold eval3_row
  have h0' : (d0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
  have h1' : (d1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
  have h2' : (d2 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h2
  have h3' : (d3 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h3
  have p0 : 0 ≤ (1 - v) ^ 3 := pow_nonneg (by linarith) 3
  have p1 : 0 ≤ v * (1 - v) ^ 2 := mul_nonneg hv0 (sq_nonneg _)
  have p2 : 0 ≤ v ^ 2 * (1 - v) := mul_nonneg (sq_nonneg _) (by linarith)
  have p3 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
  have hsum : (1 - v) ^ 3 + v * (1 - v) ^ 2 + v ^ 2 * (1 - v) + v ^ 3 ≥ 1 / 4 := by
    have h1 : (1 - v) ^ 3 + v ^ 3 = 1 - 3 * v * (1 - v) := by ring
    have h2 : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * v - 1)]
    nlinarith
  nlinarith

/-- **Main Bernstein Positivity/Negativity Soundness Theorem:**
If all 16 coefficients of a degree-`(3, 3)` tensor `q` are strictly negative integers,
then `q.eval u v < 0` on the ENTIRE closed square `[0, 1]^2` (including edges and corners!). -/
lemma Poly33.eval_neg_of_allNeg {q : Poly33} (h : q.allNeg = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    q.eval u v < 0 := by
  simp only [allNeg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h20⟩, h21⟩, h22⟩, h23⟩, h30⟩, h31⟩, h32⟩, h33⟩ := h
  have r0 := eval3_row_neg h00 h01 h02 h03 hv0 hv1
  have r1 := eval3_row_neg h10 h11 h12 h13 hv0 hv1
  have r2 := eval3_row_neg h20 h21 h22 h23 hv0 hv1
  have r3 := eval3_row_neg h30 h31 h32 h33 hv0 hv1
  unfold eval
  have p0 : 0 ≤ (1 - u) ^ 3 := pow_nonneg (by linarith) 3
  have p1 : 0 ≤ u * (1 - u) ^ 2 := mul_nonneg hu0 (sq_nonneg _)
  have p2 : 0 ≤ u ^ 2 * (1 - u) := mul_nonneg (sq_nonneg _) (by linarith)
  have p3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  have hsum : 0 < (1 - u) ^ 3 + u ^ 3 := by
    have h1 : (1 - u) ^ 3 + u ^ 3 = 1 - 3 * u * (1 - u) := by ring
    have h2 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u - 1)]
    linarith
  have hpos : 0 < (1 - u) ^ 3 ∨ 0 < u ^ 3 := by
    by_contra hnot
    push Not at hnot
    linarith
  rcases hpos with hpos0 | hpos3
  · nlinarith [mul_neg_of_pos_of_neg hpos0 r0, mul_nonpos_of_nonneg_of_nonpos p1 r1.le,
      mul_nonpos_of_nonneg_of_nonpos p2 r2.le, mul_nonpos_of_nonneg_of_nonpos p3 r3.le]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos p0 r0.le, mul_nonpos_of_nonneg_of_nonpos p1 r1.le,
      mul_nonpos_of_nonneg_of_nonpos p2 r2.le, mul_neg_of_pos_of_neg hpos3 r3]

/-- Bilinearly lift four corner degree-`(2, 2)` polynomials `(p00, p01, p10, p11)` into a
degree-`(3, 3)` tensor representing
`(1-u)(1-v)*p00(u,v) + (1-u)v*p01(u,v) + u(1-v)*p10(u,v) + u*v*p11(u,v)`. -/
def liftBilinear (p00 p01 p10 p11 : Poly22) : Poly33 where
  d00 := p00.c00
  d01 := 2 * p00.c01 + p01.c00
  d02 := p00.c02 + 2 * p01.c01
  d03 := p01.c02
  d10 := 2 * p00.c10 + p10.c00
  d11 := 4 * p00.c11 + 2 * p01.c10 + 2 * p10.c01 + p11.c00
  d12 := 2 * p00.c12 + 4 * p01.c11 + p10.c02 + 2 * p11.c01
  d13 := 2 * p01.c12 + p11.c02
  d20 := p00.c20 + 2 * p10.c10
  d21 := 2 * p00.c21 + p01.c20 + 4 * p10.c11 + 2 * p11.c10
  d22 := p00.c22 + 2 * p01.c21 + 2 * p10.c12 + 4 * p11.c11
  d23 := p01.c22 + 2 * p11.c12
  d30 := p10.c20
  d31 := 2 * p10.c21 + p11.c20
  d32 := p10.c22 + 2 * p11.c21
  d33 := p11.c22

lemma eval_liftBilinear (p00 p01 p10 p11 : Poly22) (u v : ℝ) :
    (liftBilinear p00 p01 p10 p11).eval u v =
      (1 - u) * (1 - v) * p00.eval u v +
      (1 - u) * v * p01.eval u v +
      u * (1 - v) * p10.eval u v +
      u * v * p11.eval u v := by
  simp only [liftBilinear, Poly33.eval, eval3_row, Poly22.eval, eval1]
  push_cast
  ring

/-- 1D quadratic Bernstein restriction to `[l/n0, r/n0]`, scaled by `n0^2`. -/
def restrict1 (n0 l r a b c : ℤ) : ℤ × ℤ × ℤ :=
  let bll := (n0 - l) * (n0 - l) * a + 2 * l * (n0 - l) * b + l * l * c
  let blr := (n0 - l) * (n0 - r) * a + (l * (n0 - r) + r * (n0 - l)) * b + l * r * c
  let brr := (n0 - r) * (n0 - r) * a + 2 * r * (n0 - r) * b + r * r * c
  (bll, blr, brr)

lemma eval1_restrict1 {n0 : ℤ} (hn0 : (n0 : ℝ) ≠ 0) (l r a b c : ℤ) (u : ℝ) :
    let (a', b', c') := restrict1 n0 l r a b c
    eval1 a' b' c' u =
      (n0 : ℝ) ^ 2 * eval1 a b c (((l : ℝ) + u * ((r : ℝ) - (l : ℝ))) / (n0 : ℝ)) := by
  simp only [restrict1, eval1]
  push_cast
  field_simp [hn0]
  ring

/-- 2D quadratic Bernstein restriction to `[lx/n0, rx/n0] × [ly/n0, ry/n0]`, scaled by `n0^4`. -/
def Poly22.restrict (n0 lx rx ly ry : ℤ) (p : Poly22) : Poly22 :=
  let (r00, r01, r02) := restrict1 n0 ly ry p.c00 p.c01 p.c02
  let (r10, r11, r12) := restrict1 n0 ly ry p.c10 p.c11 p.c12
  let (r20, r21, r22) := restrict1 n0 ly ry p.c20 p.c21 p.c22
  let (c00, c10, c20) := restrict1 n0 lx rx r00 r10 r20
  let (c01, c11, c21) := restrict1 n0 lx rx r01 r11 r21
  let (c02, c12, c22) := restrict1 n0 lx rx r02 r12 r22
  ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22⟩

lemma Poly22.eval_restrict {n0 : ℤ} (hn0 : (n0 : ℝ) ≠ 0) (lx rx ly ry : ℤ) (p : Poly22) (u v : ℝ) :
    (p.restrict n0 lx rx ly ry).eval u v =
      (n0 : ℝ) ^ 4 * p.eval
        (((lx : ℝ) + u * ((rx : ℝ) - (lx : ℝ))) / (n0 : ℝ))
        (((ly : ℝ) + v * ((ry : ℝ) - (ly : ℝ))) / (n0 : ℝ)) := by
  simp only [Poly22.restrict, Poly22.eval, restrict1, eval1]
  push_cast
  field_simp [hn0]
  ring

def Poly22.zero : Poly22 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Poly22.const (k : ℤ) : Poly22 := ⟨k, k, k, k, k, k, k, k, k⟩

def Poly22.add (p q : Poly22) : Poly22 :=
  ⟨p.c00 + q.c00, p.c01 + q.c01, p.c02 + q.c02,
   p.c10 + q.c10, p.c11 + q.c11, p.c12 + q.c12,
   p.c20 + q.c20, p.c21 + q.c21, p.c22 + q.c22⟩

def Poly22.sub (p q : Poly22) : Poly22 :=
  ⟨p.c00 - q.c00, p.c01 - q.c01, p.c02 - q.c02,
   p.c10 - q.c10, p.c11 - q.c11, p.c12 - q.c12,
   p.c20 - q.c20, p.c21 - q.c21, p.c22 - q.c22⟩

def Poly22.smul (k : ℤ) (p : Poly22) : Poly22 :=
  ⟨k * p.c00, k * p.c01, k * p.c02,
   k * p.c10, k * p.c11, k * p.c12,
   k * p.c20, k * p.c21, k * p.c22⟩

lemma Poly22.eval_zero (u v : ℝ) : Poly22.zero.eval u v = 0 := by
  simp only [Poly22.zero, Poly22.eval, eval1]; ring

lemma Poly22.eval_const (k : ℤ) (u v : ℝ) : (Poly22.const k).eval u v = (k : ℝ) := by
  simp only [Poly22.const, Poly22.eval, eval1]; ring

lemma Poly22.eval_add (p q : Poly22) (u v : ℝ) :
    (p.add q).eval u v = p.eval u v + q.eval u v := by
  simp only [Poly22.add, Poly22.eval, eval1]; push_cast; ring

lemma Poly22.eval_sub (p q : Poly22) (u v : ℝ) :
    (p.sub q).eval u v = p.eval u v - q.eval u v := by
  simp only [Poly22.sub, Poly22.eval, eval1]; push_cast; ring

lemma Poly22.eval_smul (k : ℤ) (p : Poly22) (u v : ℝ) :
    (p.smul k).eval u v = (k : ℝ) * p.eval u v := by
  simp only [Poly22.smul, Poly22.eval, eval1]; push_cast; ring

/-- Degree-`(1, 1)` bivariate Bernstein polynomial on `[0, 1]^2`. -/
structure Poly11 where
  a00 : ℤ
  a01 : ℤ
  a10 : ℤ
  a11 : ℤ
  deriving Repr, DecidableEq

def Poly11.eval (p : Poly11) (u v : ℝ) : ℝ :=
  (p.a00 : ℝ) * (1 - u) * (1 - v) + (p.a01 : ℝ) * (1 - u) * v +
  (p.a10 : ℝ) * u * (1 - v) + (p.a11 : ℝ) * u * v

def Poly11.const (k : ℤ) : Poly11 := ⟨k, k, k, k⟩
def Poly11.varU : Poly11 := ⟨0, 0, 1, 1⟩
def Poly11.varV : Poly11 := ⟨0, 1, 0, 1⟩

def Poly11.add (p q : Poly11) : Poly11 :=
  ⟨p.a00 + q.a00, p.a01 + q.a01, p.a10 + q.a10, p.a11 + q.a11⟩

def Poly11.sub (p q : Poly11) : Poly11 :=
  ⟨p.a00 - q.a00, p.a01 - q.a01, p.a10 - q.a10, p.a11 - q.a11⟩

def Poly11.smul (k : ℤ) (p : Poly11) : Poly11 :=
  ⟨k * p.a00, k * p.a01, k * p.a10, k * p.a11⟩

lemma Poly11.eval_const (k : ℤ) (u v : ℝ) : (Poly11.const k).eval u v = (k : ℝ) := by
  simp only [Poly11.const, Poly11.eval]; ring

lemma Poly11.eval_varU (u v : ℝ) : Poly11.varU.eval u v = u := by
  simp only [Poly11.varU, Poly11.eval]; ring

lemma Poly11.eval_varV (u v : ℝ) : Poly11.varV.eval u v = v := by
  simp only [Poly11.varV, Poly11.eval]; ring

lemma Poly11.eval_add (p q : Poly11) (u v : ℝ) :
    (p.add q).eval u v = p.eval u v + q.eval u v := by
  simp only [Poly11.add, Poly11.eval]; push_cast; ring

lemma Poly11.eval_sub (p q : Poly11) (u v : ℝ) :
    (p.sub q).eval u v = p.eval u v - q.eval u v := by
  simp only [Poly11.sub, Poly11.eval]; push_cast; ring

lemma Poly11.eval_smul (k : ℤ) (p : Poly11) (u v : ℝ) :
    (p.smul k).eval u v = (k : ℝ) * p.eval u v := by
  simp only [Poly11.smul, Poly11.eval]; push_cast; ring

/-- Degree elevation `4 * p(u, v)` from `Poly11` to `Poly22`. -/
def Poly11.toPoly22x4 (p : Poly11) : Poly22 :=
  ⟨4 * p.a00, 2 * (p.a00 + p.a01), 4 * p.a01,
   2 * (p.a00 + p.a10), p.a00 + p.a01 + p.a10 + p.a11, 2 * (p.a01 + p.a11),
   4 * p.a10, 2 * (p.a10 + p.a11), 4 * p.a11⟩

lemma Poly11.eval_toPoly22x4 (p : Poly11) (u v : ℝ) :
    p.toPoly22x4.eval u v = 4 * p.eval u v := by
  simp only [Poly11.toPoly22x4, Poly22.eval, eval1, Poly11.eval]; push_cast; ring

/-- Product `4 * p(u, v) * q(u, v)` of two `Poly11`s as an exact integer `Poly22`. -/
def Poly11.mul4 (p q : Poly11) : Poly22 :=
  ⟨4 * p.a00 * q.a00,
   2 * (p.a00 * q.a01 + p.a01 * q.a00),
   4 * p.a01 * q.a01,
   2 * (p.a00 * q.a10 + p.a10 * q.a00),
   p.a00 * q.a11 + p.a01 * q.a10 + p.a10 * q.a01 + p.a11 * q.a00,
   2 * (p.a01 * q.a11 + p.a11 * q.a01),
   4 * p.a10 * q.a10,
   2 * (p.a10 * q.a11 + p.a11 * q.a10),
   4 * p.a11 * q.a11⟩

lemma Poly11.eval_mul4 (p q : Poly11) (u v : ℝ) :
    (p.mul4 q).eval u v = 4 * p.eval u v * q.eval u v := by
  simp only [Poly11.mul4, Poly22.eval, eval1, Poly11.eval]; push_cast; ring

/-- Nonpositivity check for all 16 coefficients of a `Poly33`. -/
def Poly33.allNonpos (q : Poly33) : Bool :=
  q.d00 ≤ 0 && q.d01 ≤ 0 && q.d02 ≤ 0 && q.d03 ≤ 0 &&
  q.d10 ≤ 0 && q.d11 ≤ 0 && q.d12 ≤ 0 && q.d13 ≤ 0 &&
  q.d20 ≤ 0 && q.d21 ≤ 0 && q.d22 ≤ 0 && q.d23 ≤ 0 &&
  q.d30 ≤ 0 && q.d31 ≤ 0 && q.d32 ≤ 0 && q.d33 ≤ 0

lemma eval3_row_nonpos {d0 d1 d2 d3 : ℤ} {v : ℝ}
    (h0 : d0 ≤ 0) (h1 : d1 ≤ 0) (h2 : d2 ≤ 0) (h3 : d3 ≤ 0)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    eval3_row d0 d1 d2 d3 v ≤ 0 := by
  unfold eval3_row
  have h0' : (d0 : ℝ) ≤ 0 := by exact_mod_cast h0
  have h1' : (d1 : ℝ) ≤ 0 := by exact_mod_cast h1
  have h2' : (d2 : ℝ) ≤ 0 := by exact_mod_cast h2
  have h3' : (d3 : ℝ) ≤ 0 := by exact_mod_cast h3
  have p0 : 0 ≤ (1 - v) ^ 3 := pow_nonneg (by linarith) 3
  have p1 : 0 ≤ v * (1 - v) ^ 2 := mul_nonneg hv0 (sq_nonneg _)
  have p2 : 0 ≤ v ^ 2 * (1 - v) := mul_nonneg (sq_nonneg _) (by linarith)
  have p3 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
  nlinarith

lemma Poly33.eval_nonpos_of_allNonpos {q : Poly33} (h : q.allNonpos = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    q.eval u v ≤ 0 := by
  simp only [allNonpos, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h20⟩, h21⟩, h22⟩, h23⟩, h30⟩, h31⟩, h32⟩, h33⟩ := h
  have r0 := eval3_row_nonpos h00 h01 h02 h03 hv0 hv1
  have r1 := eval3_row_nonpos h10 h11 h12 h13 hv0 hv1
  have r2 := eval3_row_nonpos h20 h21 h22 h23 hv0 hv1
  have r3 := eval3_row_nonpos h30 h31 h32 h33 hv0 hv1
  unfold eval
  have p0 : 0 ≤ (1 - u) ^ 3 := pow_nonneg (by linarith) 3
  have p1 : 0 ≤ u * (1 - u) ^ 2 := mul_nonneg hu0 (sq_nonneg _)
  have p2 : 0 ≤ u ^ 2 * (1 - u) := mul_nonneg (sq_nonneg _) (by linarith)
  have p3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  nlinarith

variable {d : ℕ}

/-- Weighted sum of restricted column `j` across a sparse corner list. -/
def sumCornerCol (rows : ℕ → Fin (d + 1) → Poly22) (n0 lx rx ly ry : ℤ)
    (ws : List (ℕ × ℤ)) (j : Fin (d + 1)) : Poly22 :=
  ws.foldl (fun acc kw => acc.add (((rows kw.1 j).restrict n0 lx rx ly ry).smul kw.2)) Poly22.zero

lemma eval_sumCornerCol_foldl (rows : ℕ → Fin (d + 1) → Poly22) (n0 lx rx ly ry : ℤ)
    (ws : List (ℕ × ℤ)) (j : Fin (d + 1)) (acc : Poly22) (u v : ℝ) :
    (ws.foldl (fun a kw => a.add (((rows kw.1 j).restrict n0 lx rx ly ry).smul kw.2)) acc).eval u v =
      acc.eval u v +
      (ws.map (fun kw => (kw.2 : ℝ) * ((rows kw.1 j).restrict n0 lx rx ly ry).eval u v)).sum := by
  induction ws generalizing acc with
  | nil => simp
  | cons kw rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, Poly22.eval_add, Poly22.eval_smul]
    ring

lemma eval_sumCornerCol (rows : ℕ → Fin (d + 1) → Poly22) (n0 lx rx ly ry : ℤ)
    (ws : List (ℕ × ℤ)) (j : Fin (d + 1)) (u v : ℝ) :
    (sumCornerCol rows n0 lx rx ly ry ws j).eval u v =
      (ws.map (fun kw => (kw.2 : ℝ) * ((rows kw.1 j).restrict n0 lx rx ly ry).eval u v)).sum := by
  unfold sumCornerCol
  rw [eval_sumCornerCol_foldl, Poly22.eval_zero, zero_add]

/-- Check that every entry `(k, w)` in `ws` has `w ≥ 0` and all side conditions of row `k`
have all-nonnegative restricted Bernstein coefficients on `[lx, rx] × [ly, ry] / n0`. -/
def checkCornerWeights (conds : ℕ → List Poly22) (n0 lx rx ly ry : ℤ)
    (ws : List (ℕ × ℤ)) : Bool :=
  ws.all (fun kw => kw.2 ≥ 0 && (conds kw.1).all (fun c => (c.restrict n0 lx rx ly ry).allNonneg))

/-- Complete exact-integer Bernstein certificate checker for one closed rectangle
`[lx/n0, rx/n0] × [ly/n0, ry/n0]` inside `[0, 1]^2`. -/
def checkBox (rows : ℕ → Fin (d + 1) → Poly22) (conds : ℕ → List Poly22)
    (n0 lx rx ly ry : ℤ) (w00 w01 w10 w11 : List (ℕ × ℤ)) : Bool :=
  checkCornerWeights conds n0 lx rx ly ry w00 &&
  checkCornerWeights conds n0 lx rx ly ry w01 &&
  checkCornerWeights conds n0 lx rx ly ry w10 &&
  checkCornerWeights conds n0 lx rx ly ry w11 &&
  (List.finRange d).all (fun j =>
    let j' : Fin (d + 1) := j.castSucc
    (liftBilinear
      (sumCornerCol rows n0 lx rx ly ry w00 j')
      (sumCornerCol rows n0 lx rx ly ry w01 j')
      (sumCornerCol rows n0 lx rx ly ry w10 j')
      (sumCornerCol rows n0 lx rx ly ry w11 j')).allNonpos) &&
  (liftBilinear
    (sumCornerCol rows n0 lx rx ly ry w00 (Fin.last d))
    (sumCornerCol rows n0 lx rx ly ry w01 (Fin.last d))
    (sumCornerCol rows n0 lx rx ly ry w10 (Fin.last d))
    (sumCornerCol rows n0 lx rx ly ry w11 (Fin.last d))).allNeg

/-- **Master Soundness Theorem for `checkBox`:**
If `checkBox` returns `true` on `[lx/n0, rx/n0] × [ly/n0, ry/n0]` (with `n0 > 0`, `lx < rx`, `ly < ry`),
then for ANY `(s, t)` in that closed rectangle and ANY `X : Fin (d + 1) → ℝ` with `X (Fin.last d) = 1` and
`∀ j, 0 ≤ X j`, it is IMPOSSIBLE that every valid row `k` (whose side conditions are all `≥ 0` at `(s, t)`)
satisfies `∑ j : Fin (d + 1), (rows k j).eval s t * X j ≥ 0`! -/
theorem checkBox_sound
    (rows : ℕ → Fin (d + 1) → Poly22) (conds : ℕ → List Poly22)
    {n0 lx rx ly ry : ℤ} (hn0 : 0 < n0) (hlx : lx < rx) (hly : ly < ry)
    {w00 w01 w10 w11 : List (ℕ × ℤ)}
    (hchk : checkBox rows conds n0 lx rx ly ry w00 w01 w10 w11 = true)
    {s t : ℝ}
    (hs0 : (lx : ℝ) / (n0 : ℝ) ≤ s) (hs1 : s ≤ (rx : ℝ) / (n0 : ℝ))
    (ht0 : (ly : ℝ) / (n0 : ℝ) ≤ t) (ht1 : t ≤ (ry : ℝ) / (n0 : ℝ))
    {X : Fin (d + 1) → ℝ} (hXnn : ∀ j : Fin (d + 1), 0 ≤ X j) (hlast : X (Fin.last d) = 1)
    (hvalid : ∀ k : ℕ, (∀ c ∈ conds k, 0 ≤ c.eval s t) →
      0 ≤ ∑ j : Fin (d + 1), (rows k j).eval s t * X j) : False := by
  have hn0_pos : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast hn0
  have hn0_ne : (n0 : ℝ) ≠ 0 := hn0_pos.ne'
  have hdx_pos : (0 : ℝ) < (rx : ℝ) - (lx : ℝ) := by
    have : (lx : ℝ) < (rx : ℝ) := by exact_mod_cast hlx
    linarith
  have hdy_pos : (0 : ℝ) < (ry : ℝ) - (ly : ℝ) := by
    have : (ly : ℝ) < (ry : ℝ) := by exact_mod_cast hly
    linarith
  -- Local coordinates (u, v) ∈ [0, 1]^2 mapping to (s, t)
  set u : ℝ := ((n0 : ℝ) * s - (lx : ℝ)) / ((rx : ℝ) - (lx : ℝ))
  set v : ℝ := ((n0 : ℝ) * t - (ly : ℝ)) / ((ry : ℝ) - (ly : ℝ))
  have hu0 : 0 ≤ u := div_nonneg (by
    have := (div_le_iff₀ hn0_pos).mp hs0; linarith) hdx_pos.le
  have hu1 : u ≤ 1 := (div_le_one hdx_pos).mpr (by
    have := (le_div_iff₀ hn0_pos).mp hs1; linarith)
  have hv0 : 0 ≤ v := div_nonneg (by
    have := (div_le_iff₀ hn0_pos).mp ht0; linarith) hdy_pos.le
  have hv1 : v ≤ 1 := (div_le_one hdy_pos).mpr (by
    have := (le_div_iff₀ hn0_pos).mp ht1; linarith)
  have hs_eq : ((lx : ℝ) + u * ((rx : ℝ) - (lx : ℝ))) / (n0 : ℝ) = s := by
    dsimp only [u]; field_simp [hn0_ne, hdx_pos.ne']; ring
  have ht_eq : ((ly : ℝ) + v * ((ry : ℝ) - (ly : ℝ))) / (n0 : ℝ) = t := by
    dsimp only [v]; field_simp [hn0_ne, hdy_pos.ne']; ring
  -- Unpack checkBox
  unfold checkBox at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hw00, hw01⟩, hw10⟩, hw11⟩, hcols⟩, hconst⟩ := hchk
  -- Helper: any checked corner list gives a nonnegative weighted row sum at (u, v)!
  have corner_nonneg : ∀ ws : List (ℕ × ℤ),
      checkCornerWeights conds n0 lx rx ly ry ws = true →
      0 ≤ ∑ j : Fin (d + 1), (sumCornerCol rows n0 lx rx ly ry ws j).eval u v * X j := by
    intro ws hws
    simp only [checkCornerWeights, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hws
    simp_rw [eval_sumCornerCol]
    have hswap :
        ∑ j : Fin (d + 1),
          (ws.map (fun kw => (kw.2 : ℝ) * ((rows kw.1 j).restrict n0 lx rx ly ry).eval u v)).sum * X j =
        (ws.map (fun kw =>
          ∑ j : Fin (d + 1), (kw.2 : ℝ) * ((rows kw.1 j).restrict n0 lx rx ly ry).eval u v * X j)).sum := by
      clear hws
      induction ws with
      | nil => simp
      | cons kw rest ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
        rw [ih]
    rw [hswap]
    apply List.sum_nonneg
    intro val hval
    rw [List.mem_map] at hval
    obtain ⟨kw, hkw_mem, rfl⟩ := hval
    obtain ⟨hkw_nn, hkw_conds⟩ := hws kw hkw_mem
    have hcond_ok : ∀ c ∈ conds kw.1, 0 ≤ c.eval s t := by
      intro c hc
      have hnonneg := Poly22.eval_nonneg_of_allNonneg (hkw_conds c hc) hu0 hu1 hv0 hv1
      rw [Poly22.eval_restrict hn0_ne, hs_eq, ht_eq] at hnonneg
      have hn4 : (0 : ℝ) < (n0 : ℝ) ^ 4 := pow_pos hn0_pos 4
      nlinarith
    have hrow_ok := hvalid kw.1 hcond_ok
    have heq : ∑ j : Fin (d + 1), (kw.2 : ℝ) * ((rows kw.1 j).restrict n0 lx rx ly ry).eval u v * X j =
        (kw.2 : ℝ) * (n0 : ℝ) ^ 4 * (∑ j : Fin (d + 1), (rows kw.1 j).eval s t * X j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Poly22.eval_restrict hn0_ne, hs_eq, ht_eq]; ring
    rw [heq]
    have hkw_nn' : (0 : ℝ) ≤ (kw.2 : ℝ) := by exact_mod_cast hkw_nn
    exact mul_nonneg (mul_nonneg hkw_nn' (pow_nonneg hn0_pos.le 4)) hrow_ok
  have hc00 := corner_nonneg w00 hw00
  have hc01 := corner_nonneg w01 hw01
  have hc10 := corner_nonneg w10 hw10
  have hc11 := corner_nonneg w11 hw11
  -- Bilinearly combine the 4 corners: total sum ≥ 0!
  let Lcol : Fin (d + 1) → Poly33 := fun j =>
    liftBilinear
      (sumCornerCol rows n0 lx rx ly ry w00 j)
      (sumCornerCol rows n0 lx rx ly ry w01 j)
      (sumCornerCol rows n0 lx rx ly ry w10 j)
      (sumCornerCol rows n0 lx rx ly ry w11 j)
  have htot_nonneg : 0 ≤ ∑ j : Fin (d + 1), (Lcol j).eval u v * X j := by
    have heq : ∑ j : Fin (d + 1), (Lcol j).eval u v * X j =
        (1 - u) * (1 - v) * (∑ j : Fin (d + 1), (sumCornerCol rows n0 lx rx ly ry w00 j).eval u v * X j) +
        (1 - u) * v * (∑ j : Fin (d + 1), (sumCornerCol rows n0 lx rx ly ry w01 j).eval u v * X j) +
        u * (1 - v) * (∑ j : Fin (d + 1), (sumCornerCol rows n0 lx rx ly ry w10 j).eval u v * X j) +
        u * v * (∑ j : Fin (d + 1), (sumCornerCol rows n0 lx rx ly ry w11 j).eval u v * X j) := by
      simp only [Lcol, eval_liftBilinear, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1),
      mul_nonneg (sub_nonneg.mpr hu1) hv0,
      mul_nonneg hu0 (sub_nonneg.mpr hv1),
      mul_nonneg hu0 hv0]
  -- On the other hand, columns before the last are ≤ 0 (and X j ≥ 0), while column (Fin.last d) is < 0 (and X (Fin.last d) = 1)!
  have hlast_neg : (Lcol (Fin.last d)).eval u v * X (Fin.last d) < 0 := by
    rw [hlast, mul_one]
    exact Poly33.eval_neg_of_allNeg hconst hu0 hu1 hv0 hv1
  have hinit_nonpos : ∑ j : Fin d, (Lcol j.castSucc).eval u v * X j.castSucc ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    simp only [List.all_eq_true] at hcols
    have hj_ok := hcols j (List.mem_finRange j)
    have hle := Poly33.eval_nonpos_of_allNonpos hj_ok hu0 hu1 hv0 hv1
    exact mul_nonpos_of_nonpos_of_nonneg hle (hXnn j.castSucc)
  rw [Fin.sum_univ_castSucc] at htot_nonneg
  change (∑ j : Fin d, (Lcol j.castSucc).eval u v * X j.castSucc) + (Lcol (Fin.last d)).eval u v * X (Fin.last d) ≥ 0 at htot_nonneg
  linarith

/-- The original eleven-variable specialization. -/
def checkBox12 := @checkBox 11
theorem checkBox12_sound (rows : ℕ → Fin 12 → Poly22) (conds : ℕ → List Poly22)
    {n0 lx rx ly ry : ℤ} (hn0 : 0 < n0) (hlx : lx < rx) (hly : ly < ry)
    {w00 w01 w10 w11 : List (ℕ × ℤ)}
    (hchk : checkBox12 rows conds n0 lx rx ly ry w00 w01 w10 w11 = true)
    {s t : ℝ}
    (hs0 : (lx : ℝ) / (n0 : ℝ) ≤ s) (hs1 : s ≤ (rx : ℝ) / (n0 : ℝ))
    (ht0 : (ly : ℝ) / (n0 : ℝ) ≤ t) (ht1 : t ≤ (ry : ℝ) / (n0 : ℝ))
    {X : Fin 12 → ℝ} (hXnn : ∀ j : Fin 12, 0 ≤ X j) (hX11 : X 11 = 1)
    (hvalid : ∀ k : ℕ, (∀ c ∈ conds k, 0 ≤ c.eval s t) →
      0 ≤ ∑ j : Fin 12, (rows k j).eval s t * X j) : False :=
  checkBox_sound rows conds hn0 hlx hly hchk hs0 hs1 ht0 ht1 hXnn hX11 hvalid

end Vizing.Bernstein
