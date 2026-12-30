import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxTest

/-! # Differentiating the angular equation and the recovered charge

All expressions use field components for the five sources other than the
pole, whose label is 2. Write F for the horizontal field and B for the
angular one. The velocity (By,−Bx) is tangent to a level set of B. A
positive value of G represents a falling pole charge along that velocity.
Doubles carry values and directional derivatives. Nesting the construction
differentiates the velocity itself as well as the expression being tested.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiff

open RidgeBoxRange RidgeBoxTest

set_option autoImplicit false

/-- Coefficients and two scalar functions of squared distance.
The functions are R ↦ R⁻¹ and R ↦ R⁻³ᐟ² for positive R. -/
structure Ops (α : Type) where
  zero : α
  one : α
  half3 : α
  inv : α → α
  ker : α → α

noncomputable def reals : Ops ℝ :=
  ⟨0, 1, 3 / 2, Inv.inv, fun R => R⁻¹ * Real.sqrt R⁻¹⟩

def bands : Ops Band :=
  ⟨exactInt 0, exactInt 1, ⟨1610612736, 1610612736⟩, recip, fun R => recip R * root (recip R)⟩

/-- Value and directional derivative. -/
structure D (α : Type) where
  v : α
  d : α

variable {α : Type}

instance [Add α] : Add (D α) := ⟨fun x y => ⟨x.v + y.v, x.d + y.d⟩⟩
instance [Sub α] : Sub (D α) := ⟨fun x y => ⟨x.v - y.v, x.d - y.d⟩⟩
instance [Neg α] : Neg (D α) := ⟨fun x => ⟨-x.v, -x.d⟩⟩
instance [Add α] [Mul α] : Mul (D α) :=
  ⟨fun x y => ⟨x.v * y.v, x.d * y.v + x.v * y.d⟩⟩

def Ops.constant (o : Ops α) (x : α) : D α := ⟨x, o.zero⟩

def Ops.freeze (o : Ops α) (P : Fin 6 → Site α) (i : Fin 6) : Site (D α) :=
  ⟨o.constant (P i).a, o.constant (P i).c, o.constant (P i).q⟩

def Ops.up [Neg α] [Mul α] (o : Ops α) : Ops (D α) where
  zero := o.constant o.zero
  one := o.constant o.one
  half3 := o.constant o.half3
  inv x := let z := o.inv x.v; ⟨z, -x.d * (z * z)⟩
  ker x := let w := o.ker x.v; ⟨w, -o.half3 * w * o.inv x.v * x.d⟩

/-- Angular and horizontal fields with the two partial derivatives of each. -/
structure Jet (α : Type) where
  B : α
  Bx : α
  By : α
  F : α
  Fx : α
  Fy : α

instance [Add α] : Add (Jet α) :=
  ⟨fun p q => ⟨p.B + q.B, p.Bx + q.Bx, p.By + q.By,
    p.F + q.F, p.Fx + q.Fx, p.Fy + q.Fy⟩⟩

variable [Add α] [Sub α] [Neg α] [Mul α]

def triple (a : α) := a + a + a

def summand (o : Ops α) (x y h k : α) (p : Site α) : Jet α :=
  let u := x - p.a
  let v := y - p.c
  let r := radius x y p
  let I := o.inv r
  let w := p.q * o.ker r
  let L := (x - h) * (k - p.c) + (k - y) * (h - p.a)
  let E := triple L * I
  ⟨w * L, w * (k - p.c - u * E), w * (p.a - h - v * E),
    w * u, w * (o.one - triple u * u * I), -(w * (triple u * v * I))⟩

def rows (o : Ops α) (P : Fin 6 → Site α) (x y : α) : Jet α :=
  let f := fun i => summand o x y (P 2).a (P 2).c (P i)
  f 0 + f 1 + f 3 + f 4 + f 5

def X (o : Ops α) (P : Fin 6 → Site α) (x y : α) := (rows o P x y).By
def Y (o : Ops α) (P : Fin 6 → Site α) (x y : α) := -(rows o P x y).Bx

/-- Negative derivative of the recovered charge along (By,−Bx),
times horizontal displacement squared divided by the pole radius. -/
def G (o : Ops α) (P : Fin 6 → Site α) (x y : α) :=
  let j := rows o P x y
  let t := x - (P 2).a
  let s := (P 2).c - y
  let R := t * t + s * s
  t * R * (j.By * j.Fx - j.Bx * j.Fy) +
    j.F * (triple t * (t * j.By + s * j.Bx) - R * j.By)

/-- First derivative of G along the angular level field. -/
def DG (o : Ops α) (P : Fin 6 → Site α) (x y : α) :=
  (G o.up (o.freeze P) ⟨x, X o P x y⟩ ⟨y, Y o P x y⟩).d

/-- Second derivative of G along the angular level field. -/
def DDG (o : Ops α) (P : Fin 6 → Site α) (x y : α) :=
  (DG o.up (o.freeze P) ⟨x, X o P x y⟩ ⟨y, Y o P x y⟩).d

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiff
