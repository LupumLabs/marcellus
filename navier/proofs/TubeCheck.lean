import Navier.Stokes3Analytic.TubeReplay
import Navier.Stokes3Analytic.RecordRows
import Navier.Stokes3Analytic.DefectRecordIO

/-! `tubecheck conversion <Lc> <F> <Cq>`, `tubecheck <bernstein> propagate <Cq>` and
`tubecheck <bernstein> rows`: the native executions of `checkConversion` of `TubeVerdict.lean`,
of `checkTube` of `TubeReplay.lean` and of `rowsOk` of `RecordRows.lean` (`Lc`, `F` naturals,
`Cq` a nonnegative rational `a` or `a/b`).

`conversion` limits the box volume `∏ (2 b + 1)` to `2^22` points before running the verdict.
It prints one JSON line with the Lean version, the verdict `checkConversion Lc F Cq`, the box
half-widths and the nanoseconds. For an accepted verdict, the line also reports the counted
points, `convSum` (over `wD`), and the upper `sqrt (convSum/(30 wD))` of the Rust constant rounded
up at `10^-6`.

`propagate` decodes the Bernstein record `R`, builds `propagate R Cq` (the node values `dEnd`,
`wEnd` of every cell from `D 0 = W 0 = 0`, rounded up at `2^-128`) and prints per cell a JSON line
(`cellOk`, `dEnd`, `wEnd` and the guard load rounded up to six digits, the exact slacks of step, jump and
guard, the nanoseconds) and a footer with the verdict `checkTube R (propagate R Cq)`, the shape,
the conjunction of the cells, the least guard slack with its cell, the end nodes `D(b)`, `W(b)`
and the handoff entry `entryOk T C (1/2500) (3/4000)` (`D(b) + j ≤ δ_z`).

`rows` decodes `R` and prints per row a JSON line (the frequency, `inK`, `|n|^2`, `rowOk`) and a
footer with the verdict `rowsOk R`, `R`, the refused rows, the largest `|n|^2` with its row, the
slack `230400 - piHi^2 |n|^2` there rounded up to six digits, and the nanoseconds of the verdict.

Exit `0` when the verdict holds, `1` when not, `2` on bad arguments, an oversized conversion box,
or an undecodable record. -/

open Navier.Stokes3Analytic.BernsteinDefect

/-- `⌊sqrt x⌋` by Newton's iteration from above. -/
def isqrt (x : Nat) : Nat :=
  if x < 2 then x else go (x.log2 + 8) (2 ^ (x.log2 / 2 + 1))
where
  /-- One step while it decreases. -/
  go : Nat → Nat → Nat
    | 0, r => r
    | f + 1, r => let r' := (r + x / r) / 2; if r' < r then go f r' else r

/-- `sqrt (n/d)` rounded up at `10^-6`, as a decimal string; `d > 0`. -/
def sqrtUp6 (n d : Nat) : String :=
  let m := isqrt (n * 10 ^ 12 / d)
  let m := if n * 10 ^ 12 ≤ m * m * d then m else m + 1
  let frac := toString (m % 10 ^ 6)
  s!"{m / 10 ^ 6}.{String.ofList (List.replicate (6 - frac.length) '0')}{frac}"

/-- The least `m` with `n <= m^2 d`, for `d > 0`. -/
def ceilSqrt (n d : Nat) : Nat :=
  let m := isqrt (n / d)
  if n ≤ m * m * d then m else if n ≤ (m + 1) * (m + 1) * d then m + 1 else m + 2

/-- `sqrt (n/d)` rounded up to six significant digits, `d > 0`. -/
def sixUp (n d : Nat) : String :=
  if n = 0 then "0" else
    let s0 : Int := (12 - ((toString n).length : Int) + (toString d).length) / 2
    let m (s : Int) : Nat :=
      if 0 ≤ s then ceilSqrt (n * 100 ^ s.toNat) d else ceilSqrt n (d * 100 ^ (-s).toNat)
    let rec fix : Nat → Int → Nat × Int
      | 0, s => (m s, s)
      | f + 1, s =>
        let v := m s
        if v < 100000 then fix f (s + 1) else if 1000000 ≤ v then fix f (s - 1) else (v, s)
    let (v, s) := fix 8 s0
    let ds := toString v
    s!"{ds.take 1}.{ds.drop 1}e{5 - s}"

/-- `|q|` rounded up to six significant digits, with the sign of `q`. -/
def ratUp (q : Rat) : String :=
  (if q < 0 then "-" else "") ++ sixUp (q.num.natAbs ^ 2) (q.den ^ 2)

/-- The counted points of the box. -/
def countBox (F b0 b1 b2 : Nat) : Nat :=
  sumBelow (2 * b0 + 1) fun i => sumBelow (2 * b1 + 1) fun j => sumBelow (2 * b2 + 1) fun k =>
    if counted F (boxPt b0 b1 b2 i j k) then 1 else 0

/-- Box point limit, matching Rust's `TUBE_CONVERSION_WORK`. -/
def conversionBoxLimit : Nat := 2 ^ 22

/-- At this threshold the `c = 6` axis alone would exceed the whole box budget. -/
private def conversionThresholdLimit : Nat := 6 ^ 2 * ((conversionBoxLimit + 1) / 2) ^ 2

/-- Compute the half-widths only within the admissible input and box work bounds. -/
def boundedConversionBox (F : Nat) : Option (Nat × Nat × Nat) :=
  if conversionThresholdLimit ≤ F then none else
    let (b0, b1, b2) := (boxB F 15, boxB F 10, boxB F 6)
    if (2 * b0 + 1) * (2 * b1 + 1) * (2 * b2 + 1) ≤ conversionBoxLimit then
      some (b0, b1, b2)
    else none

/-- One cell's JSON line. -/
def cellLine (R : BRecord) (T : TubeData) (c : Nat) (ok : Bool) (ns : Nat) : String :=
  let ε := R.epsC c
  "{" ++ s!"\"cell\": {c}, \"ok\": {ok}, \"D_end\": \"{ratUp (T.dEnd ε c)}\", \"W_end\": \"{ratUp (T.wEnd ε c)}\", " ++
    s!"\"load\": \"{ratUp (T.load c)}\", " ++
    s!"\"step_slack_num\": {(T.d (c + 1) - T.dEnd ε c).num}, \"step_slack_den\": {(T.d (c + 1) - T.dEnd ε c).den}, " ++
    s!"\"jump_slack_num\": {(T.w (c + 1) - T.wEnd ε c).num}, \"jump_slack_den\": {(T.w (c + 1) - T.wEnd ε c).den}, " ++
    s!"\"guard_slack_num\": {(7 / 500 - T.load c).num}, \"guard_slack_den\": {(7 / 500 - T.load c).den}, " ++
    s!"\"ns\": {ns}" ++ "}"

/-- Every cell's line and the verdict `checkTube R T`. -/
def runTube (R : BRecord) (T : TubeData) : IO Bool := do
  let shape := tubeShape R T
  let mut all := true
  let mut least : Rat × Nat := (1, 0)
  for c in List.range R.cells do
    let t0 ← IO.monoNanosNow
    let ok ← IO.lazyPure fun _ => T.cellOk (R.epsC c) c
    let t1 ← IO.monoNanosNow
    all := all && ok
    if 7 / 500 - T.load c < least.1 then least := (7 / 500 - T.load c, c)
    IO.println (cellLine R T c ok (t1 - t0))
  let verdict := checkTube R T
  IO.println ("{" ++ s!"\"tube\": {verdict}, \"shape\": {shape}, \"cells_ok\": {all}, " ++
    s!"\"cells\": {R.cells}, \"least_guard_slack_num\": {least.1.num}, " ++
    s!"\"least_guard_slack_den\": {least.1.den}, \"least_guard_cell\": {least.2}, " ++
    s!"\"D_b\": \"{ratUp (T.d R.cells)}\", \"W_b\": \"{ratUp (T.w R.cells)}\", " ++
    s!"\"entry\": {entryOk T R.cells (1 / 2500) (3 / 4000)}" ++ "}")
  return verdict

/-- One row's JSON line. -/
def rowLine (R : BRecord) (r : Nat) : String :=
  let l := R.row r
  "{" ++ s!"\"row\": {r}, \"l\": [{l.1}, {l.2.1}, {l.2.2}], \"inK\": {inK l}, " ++
    s!"\"nn\": {nn l}, \"ok\": {rowOk l}" ++ "}"

/-- Every row's line and the verdict `rowsOk R`. -/
def runRows (R : BRecord) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let verdict ← IO.lazyPure fun _ => rowsOk R
  let t1 ← IO.monoNanosNow
  let mut failed := 0
  let mut top : Int × Nat := (0, 0)
  for r in List.range R.R do
    IO.println (rowLine R r)
    unless rowOk (R.row r) do failed := failed + 1
    if top.1 < nn (R.row r) then top := (nn (R.row r), r)
  let slack : Rat := 230400 - Navier.Stokes3Analytic.SchurReplay.piHi ^ 2 * (top.1 : Rat)
  IO.println ("{" ++ s!"\"rows\": {verdict}, \"R\": {R.R}, \"failed\": {failed}, " ++
    s!"\"max_nn\": {top.1}, \"max_nn_row\": {top.2}, \"slack\": \"{ratUp slack}\", " ++
    s!"\"ns\": {t1 - t0}" ++ "}")
  return verdict

def main (args : List String) : IO UInt32 := do
  let usage := "usage: tubecheck conversion <Lc> <F> <Cq> | " ++
    "tubecheck [--expect-sha256 <hex>] <bernstein> propagate <Cq> | " ++
    "tubecheck [--expect-sha256 <hex>] <bernstein> rows"
  let some (expected, args) := takeExpectedSha256 "--expect-sha256" args | do
    IO.eprintln usage
    return 2
  match args with
  | [path, "rows"] =>
    let some R ← readRecord path expected | do
      IO.eprintln "record: no decode"
      return 2
    return if (← runRows R) then 0 else 1
  | [path, "propagate", c] =>
    let some Cq := parseReplayRat c.toSlice | do
      IO.eprintln usage
      return 2
    let some R ← readRecord path expected | do
      IO.eprintln "record: no decode"
      return 2
    let T := propagate R Cq
    return if (← runTube R T) then 0 else 1
  | ["conversion", l, f, c] =>
    unless expected.isEmpty do
      IO.eprintln usage
      return 2
    -- `ConversionConstants::new` accepts a Rust u32 cutoff.
    let some Lc := parseDecimalAtMost (2 ^ 32 - 1) l.toSlice | do
      IO.eprintln usage
      return 2
    let (some F, some Cq) :=
        (parseDecimalClamped conversionThresholdLimit f.toSlice, parseReplayRat c.toSlice) | do
      IO.eprintln usage
      return 2
    let some (b0, b1, b2) := boundedConversionBox F | do
      IO.eprintln s!"conversion: box exceeds {conversionBoxLimit} points"
      return 2
    let t0 ← IO.monoNanosNow
    let ok ← IO.lazyPure fun _ => checkConversion Lc F Cq
    let t1 ← IO.monoNanosNow
    let result := "{" ++ s!"\"lean\": \"{Lean.versionString}\", \"conversion\": {ok}, " ++
      s!"\"Lc\": {Lc}, \"F\": {F}, \"Cq\": \"{Cq.num}/{Cq.den}\", \"box\": [{b0}, {b1}, {b2}]"
    let diagnostics := if ok then
      let s := convSum F b0 b1 b2
      let n := countBox F b0 b1 b2
      s!", \"counted\": {n}, \"sum_over_wD\": {s}, \"upper\": \"{sqrtUp6 s (30 * wD)}\""
    else ""
    IO.println (result ++ diagnostics ++ s!", \"ns\": {t1 - t0}" ++ "}")
    return if ok then 0 else 1
  | _ =>
    IO.eprintln usage
    return 2
