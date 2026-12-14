import Navier.Stokes3Analytic.CentreResid

/-! `centrecheck residual`: the native execution of `residOk` of `CentreResid.lean` on the rows of
`centreData` (`CentreRecord.lean`) and of the datum `anchor0Data` (`AnchorRecord0.lean`).

It prints one JSON line: the Lean version, the verdict, the sortedness of the signed rows, the
shifted lists, the number of outputs, `sum U` over `wD` and the energy upper `sum U/wD` and the
norm upper `sqrt (30 sum U/wD)` rounded up to six digits, and the nanoseconds of the run. The
verdict is the field `ok` of the report the run computes, which is `residOk` by definition.
`centrecheck residual-at <num> <den>` runs the same with the bound `num/den` in place of
`1/480000000`, a negative control. Exit `0` when the verdict holds, `1` when not, `2` on bad
arguments. The rows are not inlined, so no check is a closed term evaluated at start-up. -/

open Navier.Stokes3Analytic CentreFacts
open BernsteinDefect (wD)

/-- The rows of a name. -/
@[noinline] def rows : String → Option (List (SchurReplay.Z3 × SchurReplay.Q3))
  | "centre" => some SchurSparse.Centre.centreData.rows
  | "datum" => some SchurSparse.Decay.anchor0Data.rows
  | _ => none

/-- `⌊sqrt x⌋` by Newton's iteration from above. -/
def isqrt (x : Nat) : Nat :=
  if x < 2 then x else go (x.log2 + 8) (2 ^ (x.log2 / 2 + 1))
where
  /-- One step while it decreases. -/
  go : Nat → Nat → Nat
    | 0, r => r
    | f + 1, r => let r' := (r + x / r) / 2; if r' < r then go f r' else r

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

/-- Run the check, with the energy bound `num/den` in place of `1/480000000` if given. -/
def run (bound : Option (Nat × Nat)) : IO UInt32 := do
  let (some C, some B) := (rows "centre", rows "datum") | do
    IO.eprintln "rows: missing"
    return 2
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => residReport C B
  let ok := match bound with
    | none => r.ok
    | some (n, d) => r.sorted && r.shifts && decide (r.total * d ≤ n * wD)
  let t1 ← IO.monoNanosNow
  let (num, den) := bound.getD (1, 480000000)
  IO.println ("{" ++ s!"\"lean\": \"{Lean.versionString}\", \"residual\": {ok}, " ++
    s!"\"bound\": \"{num}/{den}\", \"sorted\": {r.sorted}, \"shifts\": {r.shifts}, " ++
    s!"\"outputs\": {r.outs}, \"sum_over_wD\": {r.total}, " ++
    s!"\"energy_upper\": \"{sixUp (r.total * r.total) (wD * wD)}\", " ++
    s!"\"norm_upper\": \"{sixUp (30 * r.total) wD}\", \"ns\": {t1 - t0}" ++ "}")
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  let usage := "usage: centrecheck residual | centrecheck residual-at <num> <den>"
  match args with
  | ["residual"] => run none
  | ["residual-at", a, b] =>
    match a.toNat?, b.toNat? with
    | some n, some d =>
      if d = 0 then
        IO.eprintln usage
        return 2
      run (some (n, d))
    | _, _ =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
