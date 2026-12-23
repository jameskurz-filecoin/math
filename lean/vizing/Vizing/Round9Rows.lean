module

public import Vizing.Cert07006

@[expose] public section

/-! Symbolic forms of the compact rows, before clearing the positive denominators. -/
namespace Vizing.Round9
open Bernstein
noncomputable section

structure Point where
  x : ℝ
  y : ℝ
  l : ℝ
  k : ℝ
  L : ℝ
  K : ℝ
  z : ℝ
  Z : ℝ
  E : ℝ
  v : ℝ
  V : ℝ
  w : ℝ
  W : ℝ
  f : ℝ
  F : ℝ
  S : ℝ
  Q : ℝ
  b : ℝ
  B : ℝ
  core : ℝ

namespace Point
variable (p : Point)
def flip : Point := ⟨p.y,p.x,p.L,p.K,p.l,p.k,p.Z,p.z,-p.E,p.V,p.v,p.W,p.w,
  p.F,p.f,p.S,p.Q,p.B,p.b,p.core⟩

def C : ℝ := 3503/5000
def π := (1 - p.x) * (1 - p.y)
def E₀ := C - 1 + p.π
def vec : Fin 19 → ℝ := ![p.l,p.k-p.f,p.L,p.K-p.F,p.z,p.Z,p.E+p.E₀,p.v,p.V,p.w,p.W,
  p.f,p.F,p.S,p.Q,p.b,p.B,p.core,1]
def D := 509/5000 + p.y - p.x
def A := 2 - p.y
def JU := 3 - 2 * (C - p.x) / (1 - p.x)
def J3 := 3 - 2 * (p.x + 509/5000) / (2 - p.x) - 3*p.y/2
def T := 3*p.x*p.Z + p.y*p.z + 2*p.E - (4 - 4*C - p.π)
def first := p.T + p.π + p.L
def cap := p.x - p.z
def thin := (21/8*p.A - p.J3)*p.T + 5/2*p.w +
  (1-p.y)*(21/4*(p.x*p.y+2*p.l-p.k) +
    4*(3503/1250-p.J3-(4-p.y-p.J3)*p.x-2*p.l-p.k-1/6*p.w))
def tang (u t : ℝ) := p.A * (u*(1+t*u^2)/(2-u)*p.A*p.z +
  (1-u)^2*(1+2*t*u)/(u*(2-u))*(p.D-p.l-p.k)-p.v) - t*p.w
def edge := 2*p.E₀ - (p.E+p.E₀) - p.S - p.Q
def shared := p.Q - p.v + p.y*p.z + p.F
def overlap := p.core - p.v + p.y*p.z + p.F - p.V + p.x*p.Z + p.f + p.Q
def boundary := p.b+p.B-p.l-p.L+p.E₀-p.Q+2*(p.f+p.F+p.S)

variable (j : ℕ) (J r t ρ : ℝ)
def slope (j : ℕ) (r : ℝ) := (r^2-1)/((j:ℝ)-1)
def charge (j : ℕ) (r : ℝ) := (slope j r + ((j:ℝ)-1))/3
def price := slope j r*(1-p.y)-J*((r-1)/((j:ℝ)-1))^2
def N := (j:ℝ)+1-p.y-J
def M := ((j:ℝ)+1)*C-J-p.N j J*p.x
def a := ((j:ℝ)-1)*(1-p.y)+p.price j J r
def b' := p.N j J-p.price j J r
def base := p.M j J+slope j r*p.l-min 1 (charge j r)*p.k
def side₀ := 1-p.y-p.price j J r
def J₀ := 2*p.a j J r*(1-p.x)+p.b' j J r*(2-p.x)-p.M j J-slope j r*p.D
def H₀ := p.b' j J r*(1-p.x)+p.a j J r*(1-2*p.x)
def T₀ := p.J₀ j J r-2*p.a j J r*p.x*(1-(1-ρ)^2)
def side₁ := p.J₀ j J r-4*ρ*p.a j J r*p.x-p.H₀ j J r
def side₂ := t^2*p.T₀ j J r ρ-(2*t+t^2-1)*p.H₀ j J r
def swapRow := p.y*(p.base j J r+((j:ℝ)-1)*p.v-p.a j J r*p.z) +
  p.b' j J r*(p.K-p.F)-charge j r*(1-2*p.y)*p.b
def mix :=
  let u := 2*t+t^2
  let gain := u*(p.a j J r+p.b' j J r)*p.V - (u*p.a j J r*p.x+t^2*p.T₀ j J r ρ)*p.Z -
    u*p.a j J r*p.f - t^2*p.y*(slope j r*(p.D-p.l)+min 1 (charge j r)*p.k) +
    (2*t-t^2)*((j:ℝ)-1)*p.y*p.core
  (1-p.y)*p.base j J r+((j:ℝ)-1)*p.w+
    p.a j J r*(2*p.x*p.Z+p.y*p.z+p.E-(3-3*C-p.π)-3*p.S)+
    p.b' j J r*(509/5000+p.x-p.y-p.L-p.K)-gain

structure Directed (p : Point) : Prop where
  hx : p.x ≤ 1/2
  first : 0 ≤ p.first
  cap : 0 ≤ p.cap
  thin : 0 ≤ p.thin
  shared : 0 ≤ p.shared
  tang : ∀ u t, 0 < u → u < 1/2 → 0 ≤ t →
    t ≤ (1-u)^2*(1+2*t*u)/(u*(2-u)) → 0 ≤ p.tang u t
  swapRow : ∀ (j : ℕ) J r, (j = 2 ∧ J = p.A ∨ j = 3 ∧ J = p.JU) →
    1 ≤ r → (j:ℝ)-1 ≤ 2*slope j r → slope j r ≤ 2*((j:ℝ)-1) →
    0 ≤ p.side₀ j J r → 0 ≤ p.swapRow j J r
  mix : ∀ (j : ℕ) J r t ρ, (j = 2 ∧ J = p.A ∨ j = 3 ∧ J = p.JU) →
    1 ≤ r → (j:ℝ)-1 ≤ 2*slope j r → slope j r ≤ 2*((j:ℝ)-1) →
    0 ≤ p.side₀ j J r → 0 ≤ t → t ≤ 1 → 0 ≤ ρ → ρ ≤ 1 →
    0 ≤ p.side₁ j J r ρ → 0 ≤ p.side₂ j J r t ρ → 0 ≤ p.mix j J r t ρ

structure Facts (p : Point) : Prop where
  left : Directed p
  right : Directed p.flip
  edge : 0 ≤ p.edge
  overlap : 0 ≤ p.overlap
  boundary : 0 ≤ p.boundary

def valid (r : Row) : Prop := (∀ c ∈ r.side, 0 ≤ c.eval (2*p.x) (2*p.y)) →
  0 ≤ ∑ i, (r.col i).eval (2*p.x) (2*p.y) * p.vec i

end Point
end
end Vizing.Round9
