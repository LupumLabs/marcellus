import Navier.Stokes3Analytic.DefectFast

/-! The analytic bounds of the recorded reference curve, without Mathlib.

At the radius `σ = 1/50` row `r` with frequency `l` gets the weight bound `expUp (σ qUp l)`,
`qUp l = (piHi/15) sqUp (2^64 |n(l)|^2)/2^32 >= |kappa_l|` (`sqUp n` a natural with `n <= sqUp n ^ 2`), and
`expUp x` the Taylor sum of degree `expN - 1` plus the remainder bound of `Real.exp_bound`, valid
for `0 <= x <= 1`. Both weights, `expUp` and `qUp expUp`, are rounded up over the common
denominator `wD = 2^128` (`upNat`), once per row (`rowBounds`). Control `k` of cell `c` gives,
over the rows, `sum_r W_r a_r` and `sum_r V_r a_r` with `a_r = sqUp |m|^2` from the mantissas
(`ctrlSums`, one pass); per cell the maxima over `k <= 6`, times `2 sigma/wD` (the conjugate rows
count twice), are `cellBounds`. `checkBounds F S Hb`: every row has `σ qUp <= 1`, and every cell
has both bounds at most `S` and `Hb`. `DefectBoundsSound.lean` proves that this bounds `normRho`
and `H` of the curve on every closed cell. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open SchurReplay (piHi)

/-- `⌊sqrt n⌋` by Newton's iteration from above; any value is safe for `sqUp`. -/
def nsqrt (n : Nat) : Nat :=
  if n < 2 then n else go (n.log2 + 8) (2 ^ (n.log2 / 2 + 1))
where
  /-- One step while it decreases. -/
  go : Nat → Nat → Nat
    | 0, r => r
    | f + 1, r => let r' := (r + n / r) / 2; if r' < r then go f r' else r

/-- A natural `r` with `n <= r^2`: `⌈sqrt n⌉` when the guess is right, else `n`. -/
def sqUp (n : Nat) : Nat :=
  let r := nsqrt n
  if n ≤ r * r then r else if n ≤ (r + 1) * (r + 1) then r + 1 else n

/-- An upper bound of `|kappa_l|`, `kappa = (pi/15) n(l)`: `sqrt |n|^2` rounded up at `2^-32`. -/
def qUp (l : Z3) : Rat := piHi / 15 * ((sqUp ((nn l).toNat * 2 ^ 64) : Nat) : Rat) / 4294967296

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `sum_(i < n) x^i/i!`. -/
def expSum : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, x => expSum n x + x ^ n / (fact n : Rat)

/-- The Taylor degree plus one. -/
def expN : Nat := 10

/-- An upper bound of `exp x` for `0 <= x <= 1`: `Real.exp_bound` with `n = expN`. -/
def expUp (x : Rat) : Rat := expSum expN x + x ^ expN * ((expN + 1 : Nat) : Rat) / ((fact expN * expN : Nat) : Rat)

/-- The analytic radius of the lane. -/
def sigB : Rat := 1 / 50

/-- `σ qUp l`. -/
def xOf (l : Z3) : Rat := sigB * qUp l

/-- The common denominator of the weights. -/
def wD : Nat := 2 ^ 128

/-- `⌈max q 0 · D⌉`, a natural with `q <= upNat q D / D`. -/
def upNat (q : Rat) (D : Nat) : Nat := (q.num.toNat * D + q.den - 1) / q.den

/-- The per-row weights over `wD`. -/
structure RowBounds where
  ok : Bool
  w : Array Nat
  v : Array Nat

/-- `ok`: `σ qUp <= 1` on every row; `w`, `v`: `expUp` and `qUp expUp`, rounded up over `wD`. -/
def rowBounds (R : BRecord) : RowBounds :=
  ⟨(List.range R.R).all (fun r => decide (xOf (R.row r) ≤ 1)),
    Array.ofFn (n := R.R) fun r => upNat (expUp (xOf (R.row r))) wD,
    Array.ofFn (n := R.R) fun r => upNat (qUp (R.row r) * expUp (xOf (R.row r))) wD⟩

/-- `sqUp |m|^2` of control `6 c + k`, row `r`. -/
def amag (R : BRecord) (c k r : Nat) : Nat :=
  let m0 := mantW R.bytes R c k r 0
  let m1 := mantW R.bytes R c k r 1
  let m2 := mantW R.bytes R c k r 2
  sqUp (m0.natAbs * m0.natAbs + m1.natAbs * m1.natAbs + m2.natAbs * m2.natAbs)

/-- `(sum_r W_r a_r, sum_r V_r a_r)` of control `6 c + k`. -/
def ctrlSums (R : BRecord) (rb : RowBounds) (c k : Nat) : Nat × Nat :=
  (List.range R.R).foldl (fun s r =>
    let a := amag R c k r
    (s.1 + rb.w.getD r 0 * a, s.2 + rb.v.getD r 0 * a)) (0, 0)

/-- The two bounds of cell `c`: `2 sigma/wD` times the maxima over `k <= 6`. -/
def cellBounds (R : BRecord) (rb : RowBounds) (c : Nat) : Rat × Rat :=
  let m := (List.range 7).foldl (fun m k =>
    let s := ctrlSums R rb c k
    (max m.1 s.1, max m.2 s.2)) (0, 0)
  let f := 2 * sigmaQ R.e R.d / (wD : Rat)
  (f * (m.1 : Rat), f * (m.2 : Rat))

/-- Both bounds within `S` and `Hb`. -/
def cellOk (S Hb : Rat) (b : Rat × Rat) : Bool := decide (b.1 ≤ S) && decide (b.2 ≤ Hb)

/-- The analytic bounds of every cell, at `σ = 1/50`. -/
def checkBounds (F : @& Frame) (S Hb : Rat) : Bool :=
  let rb := rowBounds F.record
  rb.ok && (List.range F.record.cells).all fun c => cellOk S Hb (cellBounds F.record rb c)

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkBounds
