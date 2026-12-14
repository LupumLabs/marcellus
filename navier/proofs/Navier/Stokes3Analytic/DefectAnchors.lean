import Navier.Stokes3Analytic.DefectBounds

/-! The distance of the recorded curve to the decay anchors, without Mathlib.

An anchor of `decay.rs` is a boundary `j`, the cells `first..stop` it covers and a transfer bound
`Δ`. Its centre is the record's control `0` of cell `j`, which is the shared end control `6 j`
(also for `j = C`). Row `r` gets the weight `upNat (qFine l) wD`, an upper bound of `|kappa_l|` over
`wD = 2^128` (`qFine` rounds `sqrt |n|^2` up at `2^-64`, finer than `qUp`, so that the bound
meets the outward transfer of `decay.rs`), and control `k` of cell `c` the gap `sqUp (2^64 |m - a|^2)`, `m`, `a` the mantissa
triples of the control and the centre, an upper bound of `2^32 |m - a|` (`gapAt`). Per control the
weighted sum over the rows (`ctrlGap`), per cell the maximum over `k <= 6` (`cellGap`), and
`2 (2^e/d)/(wD 2^32)` times it, the factor `2` the conjugate rows, must be at most `Δ` on every cell
of the anchor (`cellNear`, `anchorOk`). `checkAnchors F as`: the anchors in order tile
`0..C` (`tiles`), every anchor has `first < stop <= C`, `j <= C` and its bound. All arithmetic is
in `Nat` and `Rat`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open SchurReplay (piHi)

/-- A decay anchor: boundary `j`, cells `first..stop`, transfer bound `delta`. -/
structure Anchor where
  boundary : Nat
  first : Nat
  stop : Nat
  delta : Rat
  deriving Inhabited

/-- An upper bound of `|kappa_l|` finer than `qUp`: `sqrt |n|^2` rounded up at `2^-64`. -/
def qFine (l : Z3) : Rat :=
  piHi / 15 * ((sqUp ((nn l).toNat * 2 ^ 128) : Nat) : Rat) / 18446744073709551616

/-- The row weights `upNat (qFine l) wD`. -/
def anchorWeights (R : BRecord) : Array Nat :=
  Array.ofFn (n := R.R) fun r => upNat (qFine (R.row r)) wD

/-- `sqUp (2^64 |m - a|^2)` of row `r`, `m` of control `k` of cell `c`, `a` of control `0` of
cell `b`. -/
def gapAt (R : BRecord) (b c k r : Nat) : Nat :=
  let d0 := (mantW R.bytes R c k r 0 - mantW R.bytes R b 0 r 0).natAbs
  let d1 := (mantW R.bytes R c k r 1 - mantW R.bytes R b 0 r 1).natAbs
  let d2 := (mantW R.bytes R c k r 2 - mantW R.bytes R b 0 r 2).natAbs
  sqUp ((d0 * d0 + d1 * d1 + d2 * d2) * 2 ^ 64)

/-- `sum_r w_r gapAt` of control `k` of cell `c` against the centre of `b`. -/
def ctrlGap (R : BRecord) (w : Array Nat) (b c k : Nat) : Nat :=
  (List.range R.R).foldl (fun s r => s + w.getD r 0 * gapAt R b c k r) 0

/-- The largest `ctrlGap` of cell `c`, `k <= 6`. -/
def cellGap (R : BRecord) (w : Array Nat) (b c : Nat) : Nat :=
  (List.range 7).foldl (fun m k => max m (ctrlGap R w b c k)) 0

/-- `2 (2^e/d)/(wD 2^32)`. -/
def gapScale (R : BRecord) : Rat := 2 * sigmaQ R.e R.d / ((wD : Rat) * 4294967296)

/-- The shape of an anchor: `first < stop <= C`, `j <= C`. -/
def anchorShape (C : Nat) (A : Anchor) : Bool :=
  decide (A.first < A.stop) && decide (A.stop ≤ C) && decide (A.boundary ≤ C)

/-- Cell `c` is within `delta` of the centre of `A`. -/
def cellNear (R : BRecord) (w : Array Nat) (A : Anchor) (c : Nat) : Bool :=
  decide (gapScale R * (cellGap R w A.boundary c : Rat) ≤ A.delta)

/-- The shape of an anchor and the bound on each of its cells. -/
def anchorOk (R : BRecord) (w : Array Nat) (A : Anchor) : Bool :=
  anchorShape R.cells A && (List.range' A.first (A.stop - A.first)).all (cellNear R w A)

/-- The anchors in order tile `n..C`. -/
def tiles (C : Nat) : Nat → List Anchor → Bool
  | n, [] => n == C
  | n, A :: as => A.first == n && tiles C A.stop as

/-- The anchors tile the cells and each is within its bound. -/
def checkAnchors (F : @& Frame) (as : List Anchor) : Bool :=
  let w := anchorWeights F.record
  tiles F.record.cells 0 as && as.all (anchorOk F.record w)

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkAnchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkAnchors
