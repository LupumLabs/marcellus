import Navier.Analysis.ShearColumnProposal

/-!
# Coefficient enclosures for drift and the second quadrature

Use the real trial X plus i d Q in the translated sine basis. The
residual becomes quadratic in the parameters. Accumulate its squared
norm by monomial so the signs survive summation over space and time.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false

def count : ℕ := 256
def dt : Ball := ⟨2532402238,0,1⟩
def frequency : Ball := ⟨394881976105500,0,3100⟩
def time (i : ℕ) := dt * span (whole i) (whole (i+1))
def cooling (i : ℕ) := span (decay (4*i)) (decay (4*(i+1)))

inductive Term where
  | unit | a | b | aa | bb | ab
  | dd | cd | cc | add | bdd | acd | bcd
  | aadd | bbdd | abdd | dddd | cddd | ccdd
  deriving DecidableEq, Repr

/-- The five real and four imaginary coefficients of r − (t/2)s.
The remaining entries describe the signed part of the price. -/
structure Factors (R : Type) where
  work : R
  p : R
  ax : R
  bx : R
  u : R
  ua : R
  ub : R
  q : R
  qc : R
  v : R
  vc : R
  va : R
  vb : R

/-- One expansion for interval evaluation and the real polynomial. -/
def expand {R : Type} [Mul R] [Add R] [Sub R] (two : R) (z : Factors R) : Term → R
  | .unit => two * (z.work + z.u*z.u)
  | .a => two * (two*z.u*z.ua - z.p*z.ax)
  | .b => two * (two*z.u*z.ub - z.p*z.bx)
  | .aa => two * (z.ua*z.ua)
  | .bb => two * (z.ub*z.ub)
  | .ab => two * (two*z.ua*z.ub)
  | .dd => two * (two*z.u*z.q - z.p*z.q + z.v*z.v)
  | .cd => two * (two*z.u*z.qc - z.p*z.qc + two*z.v*z.vc)
  | .cc => two * (z.vc*z.vc)
  | .add => two * (two*(z.ua*z.q + z.v*z.va))
  | .bdd => two * (two*(z.ub*z.q + z.v*z.vb))
  | .acd => two * (two*(z.ua*z.qc + z.vc*z.va))
  | .bcd => two * (two*(z.ub*z.qc + z.vc*z.vb))
  | .aadd => two * (z.va*z.va)
  | .bbdd => two * (z.vb*z.vb)
  | .abdd => two * (two*z.va*z.vb)
  | .dddd => two * (z.q*z.q)
  | .cddd => two * (two*z.q*z.qc)
  | .ccdd => two * (z.qc*z.qc)

def factors {R : Type} [Mul R] [Add R] [Sub R] (zero a b h e src gap : R)
    (x p q dx dp dq : ℤ → R) (j : ℤ) : Factors R :=
  let g := (e*e)*(e*e)
  let first := fun y : ℤ → R => e*(y (j-1)-y (j+1))
  let second := fun y : ℤ → R => g*(y (j-2)-y (j+2))
  let cross := fun y : ℤ → R => g*(y (j-2)+y (j+2))
  let base := fun y : ℤ → R => a*first y - b*second y
  let w := fun i => x i - h*p i
  let r := dx j + gap*x j + base x
  let s := dp j - gap*p j + base p + src
  ⟨src*x j - p j*r, p j, first x, second x, r - h*s,
    first w, second w, q j, zero - cross q,
    dq j + gap*q j + base q - w j, cross w, first q, second q⟩

def correction (w : ℕ) := w / radix^26

def ticks (i l r : ℕ) (j : ℤ) : Factors Ball :=
  let slopeAt := fun l r d j => frequency * (sample r d j - sample l d j)
  factors (point 0) (point 1720000000000) (point 530000000000) (time i * half)
    (cooling (count-(i+1))) (source (cooling i) j) (whole (j.natAbs^2))
    (envelope l r false) (envelope l r true) (envelope (correction l) (correction r) false)
    (slopeAt l r false) (slopeAt l r true) (slopeAt (correction l) (correction r) false) j

def cellCoeff (i l r : ℕ) (k : Term) :=
  total (fun j => expand (whole 2) (ticks i l r ((j : ℤ)-8)) k) 17

def endCoeff (w : ℕ) : Term → Ball
  | .unit => terminal w
  | .dd =>
    let m : Ball := ⟨178035629937,0,3⟩
    let n := whole 2 * m
    let s := n + whole 4 * horizon * (n*n)
    total (fun j =>
      let q := sample (correction w) false ((j:ℤ)-8)
      s*(q*q)) 17
  | _ => point 0

/-- Subtract the full quadratic launch spend in centered coordinates. -/
def penalty : Term → Ball
  | .unit => point 621945600000
  | .a => point 660480000000
  | .b => ⟨0,203520000000,0⟩
  | .aa | .bb | .cc => point 192000000000
  | .dd => point 96000000000
  | _ => point 0

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
