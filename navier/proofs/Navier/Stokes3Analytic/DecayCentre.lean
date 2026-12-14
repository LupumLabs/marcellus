import Navier.Stokes3Analytic.DefectRef

/-! The anchor centre of a Bernstein record against the rows of a Schur record, without Mathlib.

`centreRows R b` are the rows `(l, 2 (2^e/d) m)` of the nonzero mantissa triples `m` of control
`0` of cell `b` (the shared control `6 b`), in record order: the rows `(l, 2 c_l)` from which
`ReferenceDecay::centre` builds the anchor centre. `centreOk R b rows`: `rows` has no duplicate,
every row of it is one of `centreRows R b`, and it is at least as long, so it is a permutation of
them (`DecayAnchors.lean`). The Schur record sorts its rows by `l`, the record does not. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

/-- The centre rows of control `0` of cell `b`, in record order. -/
def centreRows (R : BRecord) (b : Nat) : List (Z3 × SchurReplay.Q3) :=
  (List.range R.R).filterMap fun r =>
    if R.mant b 0 r 0 = 0 ∧ R.mant b 0 r 1 = 0 ∧ R.mant b 0 r 2 = 0 then none
    else
      let s := 2 * sigmaQ R.e R.d
      some (R.row r, (s * R.mant b 0 r 0, s * R.mant b 0 r 1, s * R.mant b 0 r 2))

/-- `rows` is a permutation of `centreRows R b`. -/
def centreOk (R : BRecord) (b : Nat) (rows : List (Z3 × SchurReplay.Q3)) : Bool :=
  let L := centreRows R b
  decide rows.Nodup && decide (L.length ≤ rows.length) && rows.all fun x => decide (x ∈ L)

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.centreOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.centreOk
