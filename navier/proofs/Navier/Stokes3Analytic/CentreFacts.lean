import Navier.Stokes3Analytic.DefectBounds
import Navier.Stokes3Analytic.CentreRecord
import Navier.Stokes3Analytic.AnchorRecord800

/-! The checks of the steady centre's support, band, mass and endpoint mismatch, without Mathlib.

The centre is the sine field of the rows `(l, v)` of `centreData` (`CentreRecord.lean`).
`supportOk`: `7 ∣ adj K l` on every row, so the rows lie in `Λ_K`. `bandOk`: `|n(l)|^2 piHi^2 ≤
(15 · 24)^2` on every row, so the field vanishes above `|kappa| = 24`. `massOk rows roots S`: with
the upper roots `u ≥ |v|` of the record, `σ qUp l ≤ 1` on every row and
`sum ⌈expUp (σ qUp l) u wD⌉ ≤ S wD`, `σ = 1/50`; the conjugate rows halve the amplitudes and double
the count. `diffRows n xs ys`: the rows of `F(xs) - F(ys)` for the sine fields `F` of two lists
sorted by `lt3`, merged with fuel `n`; equal keys subtract, a key of `ys` alone is negated.
`mismatchOk xs ys J`: the merged rows are strictly sorted and positive, hence distinct up to sign,
and `sum ⌈|v|^2 wD⌉ ≤ 2 J wD`, so the energy `(1/2) sum |v|^2` is at most `J`.
`CentreFactsSound.lean` decides the four checks on the records in the kernel and proves them
sound. -/

namespace Navier.Stokes3Analytic.CentreFacts

open SchurReplay (Z3 Q3 Module piHi qsq)
open SchurSparse (lt3 strict pos3)
open BernsteinDefect (nn xOf expUp upNat wD)

/-- Every row lies in `Λ_K`: `7 ∣ adj K l`. -/
def supportOk (rs : List (Z3 × Q3)) : Bool := rs.all fun x => decide (Module x.1)

/-- Every row has `|n(l)|^2 piHi^2 ≤ (15 · 24)^2`, that is `|kappa_l| ≤ 24`. -/
def bandOk (rs : List (Z3 × Q3)) : Bool :=
  rs.all fun x => decide ((nn x.1 : Rat) * (piHi * piHi) ≤ 129600)

/-- `⌈expUp (σ qUp l) u wD⌉` summed over the rows and their roots. -/
def massSum (rs : List (Z3 × Q3)) (roots : List (Rat × Rat)) : Nat :=
  ((rs.zip roots).map fun x => upNat (expUp (xOf x.1.1) * x.2.2) wD).sum

/-- `σ qUp l ≤ 1` on every row and the mass sum within `S wD`. -/
def massOk (rs : List (Z3 × Q3)) (roots : List (Rat × Rat)) (S : Rat) : Bool :=
  (rs.zip roots).all (fun x => decide (xOf x.1.1 ≤ 1)) &&
    decide ((massSum rs roots : Rat) ≤ S * (wD : Rat))

/-- `-v`. -/
def negQ (q : Q3) : Q3 := (-q.1, -q.2.1, -q.2.2)

/-- `a - b`. -/
def subQ (a b : Q3) : Q3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- The rows of `F(xs) - F(ys)`, merged by `lt3` with fuel. -/
def diffRows : Nat → List (Z3 × Q3) → List (Z3 × Q3) → List (Z3 × Q3)
  | 0, xs, ys => xs ++ ys.map fun y => (y.1, negQ y.2)
  | _ + 1, [], ys => ys.map fun y => (y.1, negQ y.2)
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if lt3 x.1 y.1 then x :: diffRows n xs (y :: ys)
    else if lt3 y.1 x.1 then (y.1, negQ y.2) :: diffRows n (x :: xs) ys
    else (x.1, subQ x.2 y.2) :: diffRows n xs ys

/-- `⌈|v|^2 wD⌉` summed over rows. -/
def gapSum (D : List (Z3 × Q3)) : Nat := (D.map fun d => upNat (qsq d.2) wD).sum

/-- The merged rows are strictly sorted and positive, and `sum ⌈|v|^2 wD⌉ ≤ 2 J wD`. -/
def mismatchOk (xs ys : List (Z3 × Q3)) (J : Rat) : Bool :=
  let D := diffRows (xs.length + ys.length) xs ys
  strict Prod.fst D && D.all (fun d => pos3 d.1) && decide ((gapSum D : Rat) ≤ 2 * J * (wD : Rat))

end Navier.Stokes3Analytic.CentreFacts

/-- info: 'Navier.Stokes3Analytic.CentreFacts.massOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.massOk

/-- info: 'Navier.Stokes3Analytic.CentreFacts.mismatchOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.mismatchOk
