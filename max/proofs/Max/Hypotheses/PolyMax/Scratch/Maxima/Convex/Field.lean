/-! # The criterion of the uniform field (Lean `Float`, evidence only)

`field UA1 UB1 UA2 UB2` (decimals): for P = -η, prints G(u) = 9 η² (1 - ξ²) - 2 r_a² r_b²,
normalised by r_a² r_b², at u₁, u₂ and their midpoint, for the chord given and a list of built-in
candidate chords.

Claim backed: U-refuted-field (certificate 2): the Float search behind the three rational points
of `CexField.lean` (`field 0.875 0.7583333333 0.7583333333 0.875`).

Written by the convexity prover of round two (fifteenth session, `max.6uwah8D8`). Source:
`Field.lean` of the prover directory, the concatenation of the parts `FieldMain` only (in this
order) that its `build.sh` compiled to the binary `field`. Moved here with a namespace, the name
`run` for the old `main`, a top-level `main` that calls it and wrapped lines; what it computes and
prints is unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/field.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/Field.lean` and
`leanc -O2 $TMPDIR/field.c -o $TMPDIR/field` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Field

-- FieldMain: the lobe of the uniform field pointing straight down (P = -eta), K = {|xi| < 1, 9
-- eta^2 (1 - xi^2) > 2 ra^2 rb^2}.
-- Prints G(u) = 9 eta^2 (1 - xi^2) - 2 ra^2 rb^2 (normalised by ra^2 rb^2) at u1, u2 and the
-- midpoint, for a list of candidate chords u1 = (p, q), u2 = (q, p)-type or general.   usage: field
-- UA1 UB1 UA2 UB2 (decimals)
def parseF (s : String) : Float := Id.run do
  let cs := s.toList
  let neg := cs.head? == some '-'
  let cs := if neg then cs.drop 1 else cs
  let mut mant : Nat := 0
  let mut exp : Nat := 0
  let mut seenDot := false
  for ch in cs do
    if ch == '.' then seenDot := true
    else if ch.isDigit then
      mant := mant * 10 + (ch.toNat - '0'.toNat)
      if seenDot then exp := exp + 1
  let v := Float.ofScientific mant true exp
  return if neg then -v else v

def gField (ua ub : Float) : Float × Float × Float :=
  let sa := 1.0/(ua*ua)
  let sb := 1.0/(ub*ub)
  let xi := (sa - sb)/4.0
  let e := sa - (xi+1.0)*(xi+1.0)
  (xi, e, (9.0*e*(1.0-xi*xi) - 2.0*sa*sb)/(sa*sb))

def run (args : List String) : IO Unit := do
  let a := args.toArray.map parseF
  let (x1, e1, g1) := gField a[0]! a[1]!
  let (x2, e2, g2) := gField a[2]! a[3]!
  let ma := 0.5*(a[0]! + a[2]!)
  let mb := 0.5*(a[1]! + a[3]!)
  let (xm, em, gm) := gField ma mb
  IO.println (s!"u1=({a[0]!},{a[1]!}) xi={x1} eta^2={e1} G={g1} | u2=({a[2]!},{a[3]!}) xi={x2} " ++
      s!"eta^2={e2} G={g2} | mid=({ma},{mb}) xi={xm} eta^2={em} G={gm}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Field

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Field in
/-- Entry point: `Field.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
