import Mathlib.Data.Int.Basic

/-!
# Integer arithmetic for the two-roll certificate

A signed center is stored as a difference of naturals. The checker
only needs addition, subtraction and multiplication. Slopes use a
single enclosure of the inverse time step.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false

def scale : ℕ := 10^12

structure Ball where
  pos : ℕ
  neg : ℕ
  rad : ℕ
deriving Repr

namespace Ball

def point (p : ℕ) : Ball := ⟨p,0,0⟩
def whole (n : ℕ) := point (n * scale)
def mag (x : Ball) := (x.pos - x.neg) + (x.neg - x.pos)

instance : Add Ball := ⟨fun x y =>
  ⟨x.pos + y.pos, x.neg + y.neg, x.rad + y.rad⟩⟩

instance : Sub Ball := ⟨fun x y =>
  ⟨x.pos + y.neg, x.neg + y.pos, x.rad + y.rad⟩⟩

/-- The two center quotients contribute at most one tick together.
The radius quotient costs one more. -/
instance : Mul Ball := ⟨fun x y =>
  ⟨(x.pos*y.pos + x.neg*y.neg)/scale, (x.pos*y.neg + x.neg*y.pos)/scale,
    (x.mag*y.rad + y.mag*x.rad + x.rad*y.rad)/scale + 2⟩⟩

def half := point 500000000000

def span (x y : Ball) : Ball :=
  let c := (x+y)*half
  { c with rad := c.rad + x.rad + y.rad + (x-y).mag / 2 + 1 }

def total (f : ℕ → Ball) : ℕ → Ball
  | 0 => point 0
  | n+1 => total f n + f n

end Ball

open Ball

def cells : ℕ := 1024
def horizon : Ball := ⟨648294972905,0,5⟩
def width : Ball := ⟨633100559,0,1⟩
def rate : Ball := ⟨1579527904422000,0,13000⟩

/-- One power per knot. Monotonicity fills the entire time cell. -/
def decay (i : ℕ) : Ball :=
  ⟨scale * 999367099806^i / scale^i, 0, i+1⟩

def clock (i : ℕ) := width * span (whole i) (whole (i+1))
def heat (i : ℕ) := span (decay i) (decay (i+1))

structure Corner where
  a : Ball
  b : Ball

def vertex (right high : Bool) : Corner :=
  ⟨point (if right then 1950000000000 else 1650000000000),
    ⟨0,if high then 380000000000 else 680000000000,0⟩⟩

/-- Each proposed node packs two arrays of thirteen signed ticks.
All out-of-band coefficients are zero, regardless of the payload. -/
def radix : ℕ := 10^14
def bias : ℕ := 5 * scale

def sample (word : ℕ) (dual : Bool) (j : ℤ) : Ball :=
  if j.natAbs ≤ 6 then
    let index := (j+6).toNat + (if dual then 13 else 0)
    ⟨word / radix^index % radix, bias, 0⟩
  else point 0

def envelope (l r : ℕ) (dual : Bool) (j : ℤ) :=
  span (sample l dual j) (sample r dual j)

def slope (l r : ℕ) (dual : Bool) (j : ℤ) :=
  rate * (sample r dual j - sample l dual j)

def source (e : Ball) (j : ℤ) := if j = 0 then whole 3 * e else point 0

def transport (c : Corner) (e : Ball) (x : ℤ → Ball) (j : ℤ) :=
  c.a * e * (x (j+1) - x (j-1)) + c.b * ((e*e)*(e*e)) * (x (j+2) - x (j-2))

def row (c : Corner) (i l r : ℕ) (j : ℤ) :=
  let x := envelope l r false
  let p := envelope l r true
  let e := heat (cells - (i+1))
  let a := source (heat i) j
  let d := whole (j.natAbs^2)
  let u := slope l r false j + d * x j - transport c e x j
  let v := slope l r true j - d * p j - transport c e p j + a
  let z := u - whole 2 * clock i * v
  whole 2 * (a * x j - p j * u) + (z*z)*half

def cell (c : Corner) (i l r : ℕ) :=
  total (fun k => row c i l r ((k:ℤ)-8)) 17

def terminalRow (word : ℕ) (j : ℤ) :=
  let x := sample word false j
  let p := sample word true j
  let a := source (decay cells) j
  let c : Ball := ⟨178035629937,0,3⟩
  let z := a + whole 2 * c * x - p
  whole 2 * (a*x + c*(x*x) + whole 2 * horizon * (z*z))

def terminal (word : ℕ) := total (fun k => terminalRow word ((k:ℤ)-8)) 17

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay
