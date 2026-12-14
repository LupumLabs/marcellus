import Navier.Stokes3Analytic.DefectBounds

/-! Rational enclosures of the exponential and the conversion check of the tube, without Mathlib.

`expUpH j x` is `expUp` at `x/2^j` squared `j` times, an upper of `e^x` for `0 ≤ x ≤ 2^j`.
`expLoNeg j y`, `expUpNeg j y` enclose `e^(-y)` for `0 ≤ y ≤ 2^j` the same way, from the alternating
Taylor sum of degree `expM - 1 = 19` with the remainder of `Real.exp_bound`. The decay enclosures
`expLoA` and `expUpA` refine with at most six exact rational squarings. Above `2^6` the bounds
`0` and `1` avoid exponential growth of rational operand lengths.

`checkConversion Lc F Cq` bounds `lowConst (1/50) fixtureLengths Λ_K Lc` by `Cq √30`: the cutoff
`|n|^2 ≤ F` from `(15 Lc)^2 < (F + 1) piLo^2`, the box `|l_a| ≤ b_a` with `F < c_a^2 (b_a + 1)^2`,
and over the box the sum of `⌈e^(x_l) wD⌉`, `x_l ≥ 2 σ |kappa_l|`, at the points `l ≠ 0` with
`|n(l)|^2 ≤ F` and `7 ∣ adj K l` is at most `30 Cq^2 wD`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open SchurReplay (piLo)

/-- The Taylor degree plus one of the decays. -/
def expM : Nat := 20

/-- `x^expM (expM + 1)/(expM! expM)`, the remainder of `Real.exp_bound`. -/
def expRem (x : Rat) : Rat :=
  x ^ expM * ((expM + 1 : Nat) : Rat) / ((fact expM * expM : Nat) : Rat)

/-- An upper of `e^x` for `0 ≤ x ≤ 2^j`. -/
def expUpH : Nat → Rat → Rat
  | 0, x => expUp x
  | j + 1, x => let e := expUpH j (x / 2); e * e

/-- A lower of `e^(-y)` for `0 ≤ y ≤ 2^j`, nonnegative. -/
def expLoNeg : Nat → Rat → Rat
  | 0, y => max 0 (expSum expM (-y) - expRem y)
  | j + 1, y => let e := expLoNeg j (y / 2); e * e

/-- An upper of `e^(-y)` for `0 ≤ y ≤ 2^j`. -/
def expUpNeg : Nat → Rat → Rat
  | 0, y => expSum expM (-y) + expRem y
  | j + 1, y => let e := expUpNeg j (y / 2); e * e

/-- The least `j ≤ 64` with `x ≤ 2^j`, else `64`. -/
def halv (x : Rat) : Nat := go 64 0
where
  /-- Search from `j`. -/
  go : Nat → Nat → Nat
    | 0, j => j
    | f + 1, j => if x ≤ 2 ^ j then j else go f (j + 1)

/-- At most six squarings of the exact rational Taylor enclosure. -/
def decayHalv (y : Rat) : Nat := min 6 (halv y)

/-- A lower of `e^(-y)` for `0 ≤ y`. -/
def expLoA (y : Rat) : Rat := if y ≤ 2 ^ decayHalv y then expLoNeg (decayHalv y) y else 0

/-- An upper of `e^(-y)` for `0 ≤ y`. -/
def expUpA (y : Rat) : Rat := if y ≤ 2 ^ decayHalv y then expUpNeg (decayHalv y) y else 1

/-! ### The conversion constant -/

/-- `7 ∣ adj K l` componentwise, `adj K = [[-1, 5, 3], [2, -3, 1], [3, -1, -2]]`. -/
def inK (l : Z3) : Bool :=
  (-l.1 + 5 * l.2.1 + 3 * l.2.2) % 7 == 0 && (2 * l.1 - 3 * l.2.1 + l.2.2) % 7 == 0 &&
    (3 * l.1 - l.2.1 - 2 * l.2.2) % 7 == 0

/-- `2 σ qUp l` rounded up at `2^-64`. -/
def xConv (l : Z3) : Rat := (upNat (2 * sigB * qUp l) (2 ^ 64) : Rat) / (2 ^ 64 : Nat)

/-- A counted point: `l ≠ 0`, `|n(l)|^2 ≤ F`, `l ∈ Λ_K`. -/
def counted (F : Nat) (l : Z3) : Bool := l != (0, 0, 0) && decide (nn l ≤ F) && inK l

/-- `⌈e^(x_l) wD⌉` at a counted point, else `0`. -/
def convTerm (F : Nat) (l : Z3) : Nat :=
  if counted F l then upNat (expUpH (halv (xConv l)) (xConv l)) wD else 0

/-- A counted point has `x_l ≤ 2^(halv x_l)`. -/
def convOk (F : Nat) (l : Z3) : Bool :=
  !counted F l || decide (xConv l ≤ 2 ^ halv (xConv l))

/-- `sum_(i < n) f i`. -/
def sumBelow (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldl (fun s i => s + f i) 0

/-- `∀ i < n, p i`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- The box half-width for `c^2 l^2 ≤ F`. -/
def boxB (F c : Nat) : Nat := nsqrt (F / (c * c))

/-- The point of box index `(i, j, k)`. -/
def boxPt (b0 b1 b2 i j k : Nat) : Z3 :=
  ((i : Int) - b0, (j : Int) - b1, (k : Int) - b2)

/-- The sum of `convTerm` over the box. -/
def convSum (F b0 b1 b2 : Nat) : Nat :=
  sumBelow (2 * b0 + 1) fun i => sumBelow (2 * b1 + 1) fun j => sumBelow (2 * b2 + 1) fun k =>
    convTerm F (boxPt b0 b1 b2 i j k)

/-- `convOk` over the box. -/
def convAll (F b0 b1 b2 : Nat) : Bool :=
  allBelow (2 * b0 + 1) fun i => allBelow (2 * b1 + 1) fun j => allBelow (2 * b2 + 1) fun k =>
    convOk F (boxPt b0 b1 b2 i j k)

/-- `lowConst (1/50) fixtureLengths Λ_K Lc ≤ Cq √30` (`conversion_spec`). -/
def checkConversion (Lc F : Nat) (Cq : Rat) : Bool :=
  let b0 := boxB F 15
  let b1 := boxB F 10
  let b2 := boxB F 6
  decide (0 ≤ Cq) && decide (((15 * Lc : Nat) : Rat) ^ 2 < ((F : Rat) + 1) * piLo ^ 2) &&
    decide (F < 15 * 15 * ((b0 + 1) * (b0 + 1))) && decide (F < 10 * 10 * ((b1 + 1) * (b1 + 1))) &&
    decide (F < 6 * 6 * ((b2 + 1) * (b2 + 1))) && convAll F b0 b1 b2 &&
    decide ((convSum F b0 b1 b2 : Rat) ≤ 30 * Cq ^ 2 * (wD : Rat))

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkConversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkConversion

/-! The enclosures at the production rates, `a h = 1/400` and `λ h = 606/500`. -/

#guard Navier.Stokes3Analytic.BernsteinDefect.halv (606 / 500) = 1
#guard Navier.Stokes3Analytic.BernsteinDefect.expLoA (606 / 500) <
  Navier.Stokes3Analytic.BernsteinDefect.expUpA (606 / 500)
#guard Navier.Stokes3Analytic.BernsteinDefect.expUpA (606 / 500) -
  Navier.Stokes3Analytic.BernsteinDefect.expLoA (606 / 500) < 1 / 10 ^ 20
#guard Navier.Stokes3Analytic.BernsteinDefect.expUpA (1 / 400) -
  Navier.Stokes3Analytic.BernsteinDefect.expLoA (1 / 400) < 1 / 10 ^ 60
#guard Navier.Stokes3Analytic.BernsteinDefect.expLoA 65 = 0
#guard Navier.Stokes3Analytic.BernsteinDefect.expUpA 65 = 1
