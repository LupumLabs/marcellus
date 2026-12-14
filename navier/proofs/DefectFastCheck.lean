import Navier.Stokes3Analytic.DefectAll
import Navier.Stokes3Analytic.DefectBounds
import Navier.Stokes3Analytic.DefectAnchors
import Navier.Stokes3Analytic.DefectRecordIO

/-! `defectfast <record> <cell|all> [sums] [W]` (in this order, `W >= 1`), `defectfast <record>
perturb <cell> [k]`, `defectfast <record> bounds <S> <Hb>` and `defectfast <record> anchors <file>
[W]`: the native execution of the fast checker of `DefectFast.lean` (and of `DefectBounds.lean`,
`DefectAnchors.lean`) on a Bernstein record read at run time.

All modes verify the wire digest. A leading `--expect-sha256 <hex>` binds the whole record.
A bound anchors replay also takes `--expect-anchors-sha256 <hex>` for the anchors file.

It decodes the record, builds the frame once (`buildFrame`) and prints a JSON header (the Lean
version and commit, the path, the byte length, the last 32 bytes of the buffer in hex, `R`, `C`,
the outputs, the pairs, `W`, the frame time). Per cell it prints a JSON line: the verdict
`cellVerdict F.record c (cellAcc F c)`, which is `checkCellFast F c` for `c < C`; the binding `j`
and the exact `max_j q_j`, `q_j = 2 |T| sigma^2 sum U^2/(C(12, j)^2 2^64)`, as numerator and
denominator; `sqrt` of it and `eps_c`, each rounded up in absolute value to six digits (the sign
kept), and `eps_c` exactly; the nanoseconds and the
worker. With `all`, the effective `W` is the minimum of the requested count, the number of jobs
and 16. These dedicated tasks check the cells `c ≡ w (mod W)` in order and are joined in
task order, and the lines are printed in cell order with a footer: `all` (every cell `c < C`
present exactly once and accepted, which is `checkAll F` by `checkAll_iff`), the sum of the cell times,
the wall time of the cells, the per-worker sums. With `sums` (a single cell), the lines `cell j
S_ZZ ... S_EE` of `cellSumsFast` follow. Exit `0` when every checked cell is accepted, `1`
otherwise, `2` on bad arguments, an undecodable record or a refused frame.

`perturb <cell> [k]` is a negative control: it divides `eps_c` of one cell by `2^k` (default `1`)
in the decoded record, rebuilds the frame and checks that cell. The exponent has the same
maximum shift as record replay. Exit `0` when the cell is refused and `1` when accepted.

`bounds <S> <Hb>` (nonnegative rationals `a` or `a/b`) runs `checkBounds` of `DefectBounds.lean`:
the row weights once (`rowBounds`), then per cell a JSON line with `cellBounds` (the bounds of
`normRho` and `H` at `σ = 1/50`, exact and rounded up to six digits) and `cellOk`, and a footer
with the verdict `rows_ok && all cells ok`, which is `checkBounds F S Hb` by `checkBounds_iff`, and
the maxima over the cells. Exit `0` when it holds, `1` when not, `2` as above.

`anchors <file> [W]` reads up to 1 MiB of anchors, one per line `j first stop delta` (`delta` a
nonnegative rational, `#` lines skipped). Each index is bounded by the decoded cell count and
each rational magnitude by the Rust certificate register before conversion. Bad shapes, gaps or
overlaps reject the run with a footer and zero jobs. Once the anchors tile the record, it computes
`anchorWeights` and checks `cellNear` for each
job (job `i` on task `i mod W`, with the same worker cap as `all`). It prints a JSON line per
cell (`cellGap` scaled by `gapScale`, exact and rounded up), one per anchor (shape, `delta`, the
largest scaled gap and its cell) and a footer with the verdict: `tiles`, every shape, every job
present exactly once and every cell near, which is `checkAnchors F as` by `checkAnchors_iff`.
Exit `0` when it holds, `1` when not, `2` on bad arguments, an unreadable or empty anchors file
or a refused frame. -/

open Navier.Stokes3Analytic.BernsteinDefect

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

/-- `|q|` rounded up to six significant digits, with the sign of `q`. -/
def ratUp (q : Rat) : String :=
  (if q < 0 then "-" else "") ++ sixUp (q.num.natAbs ^ 2) (q.den ^ 2)

/-- `q_j = 2 |T| sigma^2 acc_j/(C(12, j)^2 2^64)`. -/
def boundQ (R : BRecord) (acc : List Nat) (j : Nat) : Rat :=
  let σ := sigmaQ R.e R.d
  2 * problem.vol * (σ * σ) * (acc.getD j 0 : Rat) / ((b12 j : Rat) * (b12 j : Rat) * (2 : Rat) ^ 64)

/-- The first `j` maximising `q_j`, and the maximum. -/
def binding (R : BRecord) (acc : List Nat) : Nat × Rat :=
  (List.range 13).foldl (fun b j => if b.2 < boundQ R acc j then (j, boundQ R acc j) else b)
    (0, boundQ R acc 0)

/-- A JSON string: `"`, `\` and the control characters escaped. -/
def jstr (s : String) : String :=
  let d := "0123456789abcdef".toList
  let esc (c : Char) : String :=
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c.toNat < 32 then
      String.ofList ['\\', 'u', '0', '0', d.getD (c.toNat / 16) '0', d.getD (c.toNat % 16) '0']
    else String.singleton c
  "\"" ++ String.join (s.toList.map esc) ++ "\""

/-- Two hex digits of a byte. -/
def hex2 (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d.getD (b.toNat / 16) '0', d.getD (b.toNat % 16) '0']

/-- The bytes `[a, b)` in hex. -/
def hexRange (B : ByteArray) (a b : Nat) : String :=
  String.join ((List.range (b - a)).map fun i => hex2 (B.get! (a + i)))

/-- One checked cell. -/
structure Res where
  cell : Nat
  ok : Bool
  ns : Nat
  worker : Nat
  line : String

/-- One cell: verdict, time and its JSON line. -/
def runCell (F : Frame) (c w : Nat) (extra : String := "") : IO Res := do
  let t0 ← IO.monoNanosNow
  let acc ← IO.lazyPure fun _ => cellAcc F c
  let ok := cellVerdict F.record c acc
  let t1 ← IO.monoNanosNow
  let (j, q) := binding F.record acc
  let ε := F.record.epsC c
  let line := "{" ++ s!"\"cell\": {c}, \"verdict\": {ok}, \"j\": {j}, \"bound2_num\": {q.num}, " ++
    s!"\"bound2_den\": {q.den}, \"eps_up\": {jstr (sixUp q.num.toNat q.den)}, " ++
    s!"\"eps\": {jstr (ratUp ε)}, \"eps_num\": {ε.num}, \"eps_den\": {ε.den}, " ++
    s!"\"ns\": {t1 - t0}, \"worker\": {w}" ++
    extra ++ "}"
  return ⟨c, ok, t1 - t0, w, line⟩

/-- The results in cell order, each cell `c < n` at most once (the first result for it). -/
def byCell (n : Nat) (rs : List Res) : List Res :=
  (rs.foldl (fun (a : Array (Option Res)) r =>
    if (a.getD r.cell none).isNone then a.set! r.cell (some r) else a) (Array.replicate n none)).toList.filterMap id

/-- The cells `c ≡ w (mod W)` below `n`, in order; a progress line per cell on stderr. -/
def worker (F : Frame) (n W w : Nat) : IO (List Res) := do
  let mut out := []
  for c in List.range n do
    if c % W = w then
      let r ← runCell F c w
      IO.eprintln s!"cell {c} worker {w} {r.ok} {r.ns / 1000000} ms"
      out := r :: out
  return out.reverse

/-- The maximum number of dedicated workers per replay. -/
private def workerLimit : Nat := 16

/-- Use at most one dedicated worker per job and at most `workerLimit` per replay. -/
def workerCount (requested jobs : Nat) : Nat := min requested (min jobs workerLimit)

/-- Positive worker requests retain their original effective count. -/
private def workerRequest (s : String) : Option Nat :=
  (parseDecimalClamped workerLimit s.toSlice).filter (0 < ·)

/-- The optional arguments: `sums` at most once, then a worker count `W >= 1` at most once, in
this order; `none` on anything else. -/
def options : List String → Option (Bool × Nat)
  | [] => some (false, 1)
  | ["sums"] => some (true, 1)
  | ["sums", w] => (workerRequest w).map fun W => (true, W)
  | [w] => (workerRequest w).map fun W => (false, W)
  | _ => none

/-- The run mode. -/
inductive Mode where
  | one (c : Nat) (sums : Bool)
  | all (W : Nat)
  | perturb (c k : Nat)
  | bounds (S Hb : Rat)
  | anchors (file : String) (W : Nat)

/-- A cell request within the wire's global bound. The run checks the actual record too. -/
private def requestedCell (s : String) : Option Nat :=
  parseDecimalAtMost (recordCellLimit - 1) s.toSlice

/-- The mode of the arguments after the record, `none` on bad arguments. -/
def mode : List String → Option Mode
  | ["perturb", c] => (requestedCell c).map fun c => .perturb c 1
  | ["perturb", c, k] => (requestedCell c).bind fun c =>
      (parseDecimalAtMost replayExponentLimit k.toSlice).map fun k => .perturb c k
  | ["bounds", s, h] => (parseReplayRat s.toSlice).bind fun S =>
      (parseReplayRat h.toSlice).map fun Hb => .bounds S Hb
  | ["anchors", f] => some (.anchors f 1)
  | ["anchors", f, w] => (workerRequest w).map fun W => .anchors f W
  | "all" :: rest => (options rest).bind fun (s, W) => if s then none else some (.all W)
  | c :: rest => (requestedCell c).bind fun c => (options rest).bind fun (s, W) =>
      if W = 1 then some (.one c s) else none
  | [] => none

/-- Read space-separated `j first stop delta` rows in order. Skip `#` lines and empty lines.
Each of the three indices reads only values through the record's final boundary. -/
def parseAnchors (cells : Nat) (s : String) : Option (List Anchor) := do
  let mut anchors := []
  for line in s.split '\n' do
    let content := line.dropWhile (· == ' ')
    unless content.isEmpty || content.startsWith '#' do
      let fields := (content.split ' ').filter (fun field => !field.isEmpty)
      let [j, f, e, d] := (fields.take 5).toList | failure
      let boundary ← parseDecimalAtMost cells j
      let first ← parseDecimalAtMost cells f
      let stop ← parseDecimalAtMost cells e
      let delta ← parseReplayRat d
      anchors := ⟨boundary, first, stop, delta⟩ :: anchors
  return anchors.reverse

/-- One anchor job: anchor `i`, cell `c`, the gap, `cellNear`, the time. -/
structure Job where
  idx : Nat
  anchor : Nat
  cell : Nat
  gap : Nat
  ok : Bool
  ns : Nat

/-- The jobs `j ≡ w (mod W)` of `js`. -/
def anchorWorker (R : BRecord) (wt : Array Nat) (as : Array Anchor) (js : Array (Nat × Nat))
    (W w : Nat) : IO (List Job) := do
  let mut out := []
  for j in List.range js.size do
    if j % W = w then
      let (i, c) := js[j]!
      let A := as[i]!
      let t0 ← IO.monoNanosNow
      let g ← IO.lazyPure fun _ => cellGap R wt A.boundary c
      let ok := decide (gapScale R * (g : Rat) ≤ A.delta)
      let t1 ← IO.monoNanosNow
      out := ⟨j, i, c, g, ok, t1 - t0⟩ :: out
  return out.reverse

/-- The JSON header of a run. -/
def header (path : String) (B : ByteArray) (R : BRecord) (F : Frame) (W fns : Nat) : String :=
  let np := F.outs.foldl (fun n o => n + o.pairs.size) 0
  "{" ++ s!"\"lean\": {jstr Lean.versionString}, \"lean_commit\": {jstr Lean.githash}, " ++
    s!"\"record\": {jstr path}, \"bytes\": {B.size}, " ++
    s!"\"trailer\": {jstr (hexRange B (B.size - 32) B.size)}, \"R\": {R.R}, \"cells\": {R.cells}, " ++
    s!"\"outputs\": {F.outs.size}, \"pairs\": {np}, \"W\": {W}, \"frame_ns\": {fns}" ++ "}"

/-- Build the frame of a record and time it. -/
def frame (R : BRecord) : IO (Option Frame × Nat) := do
  let t0 ← IO.monoNanosNow
  let F ← IO.lazyPure fun _ => buildFrame R
  let t1 ← IO.monoNanosNow
  return (F, t1 - t0)

/-- Run the fast checker. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: defectfast [--expect-sha256 <hex>] <record> <cell|all> [sums] [W] | " ++
    "defectfast [--expect-sha256 <hex>] <record> perturb <cell> [k] | " ++
    "defectfast [--expect-sha256 <hex>] <record> bounds <S> <Hb> | " ++
    "defectfast [--expect-sha256 <hex> --expect-anchors-sha256 <hex>] <record> anchors <file> [W]"
  let some (expected, args) := takeExpectedSha256 "--expect-sha256" args | do
    IO.eprintln usage
    return 2
  let some (expectedAnchors, args) := takeExpectedSha256 "--expect-anchors-sha256" args | do
    IO.eprintln usage
    return 2
  match args with
  | path :: rest =>
    let boundMode := (mode rest).filter (fun md =>
      match md with
      | .anchors .. => expected.isEmpty == expectedAnchors.isEmpty
      | _ => expectedAnchors.isEmpty)
    let some md := boundMode | do
      IO.eprintln usage
      return 2
    let some R ← readRecord path expected | do
      IO.eprintln "record: no decode"
      return 2
    let bytes := R.bytes
    match md with
    | .perturb c k =>
      if R.cells ≤ c then
        IO.eprintln usage
        return 2
      let R' := { R with eps := R.eps.modify c (· / (2 : Rat) ^ k) }
      let (some F, fns) ← frame R' | do
        IO.eprintln "frame: refused"
        return 2
      IO.println (header path bytes R' F 1 fns)
      let r ← runCell F c 0 s!", \"perturb\": {jstr s!"eps/2^{k}"}"
      IO.println r.line
      return if r.ok then 1 else 0
    | .bounds S Hb =>
      let (some F, fns) ← frame R | do
        IO.eprintln "frame: refused"
        return 2
      IO.println (header path bytes R F 1 fns)
      let t0 ← IO.monoNanosNow
      let rb ← IO.lazyPure fun _ => rowBounds F.record
      let t1 ← IO.monoNanosNow
      let mut cells := true
      let mut mv : Rat × Nat := (0, 0)
      let mut mh : Rat × Nat := (0, 0)
      for c in List.range F.record.cells do
        let s0 ← IO.monoNanosNow
        let b ← IO.lazyPure fun _ => cellBounds F.record rb c
        let ok := cellOk S Hb b
        let s1 ← IO.monoNanosNow
        cells := cells && ok
        if mv.1 < b.1 then mv := (b.1, c)
        if mh.1 < b.2 then mh := (b.2, c)
        IO.println ("{" ++ s!"\"cell\": {c}, \"ok\": {ok}, \"velocity\": {jstr (ratUp b.1)}, " ++
          s!"\"velocity_num\": {b.1.num}, \"velocity_den\": {b.1.den}, " ++
          s!"\"derivative\": {jstr (ratUp b.2)}, \"derivative_num\": {b.2.num}, " ++
          s!"\"derivative_den\": {b.2.den}, \"ns\": {s1 - s0}" ++ "}")
      let t2 ← IO.monoNanosNow
      let verdict := rb.ok && cells
      IO.println ("{" ++ s!"\"bounds\": {verdict}, \"rows_ok\": {rb.ok}, \"cells_ok\": {cells}, " ++
        s!"\"S\": {jstr s!"{S.num}/{S.den}"}, \"Hb\": {jstr s!"{Hb.num}/{Hb.den}"}, " ++
        s!"\"max_velocity\": {jstr (ratUp mv.1)}, \"max_velocity_cell\": {mv.2}, " ++
        s!"\"max_derivative\": {jstr (ratUp mh.1)}, \"max_derivative_cell\": {mh.2}, " ++
        s!"\"rows_ns\": {t1 - t0}, \"cells_ns\": {t2 - t1}" ++ "}")
      return if verdict then 0 else 1
    | .anchors file W =>
      let input ← readReplayFile file (2 ^ 20) expectedAnchors
      let some as := (input.bind String.fromUTF8?).bind (parseAnchors R.cells) | do
        IO.eprintln "anchors: no parse"
        return 2
      if as.isEmpty then
        IO.eprintln "anchors: none"
        return 2
      let C := R.cells
      let tl := tiles C 0 as
      let shaped := as.all (anchorShape C)
      unless tl && shaped do
        IO.println ("{" ++ s!"\"anchors\": false, \"tiles\": {tl}, \"shapes\": {shaped}, " ++
          s!"\"complete\": false, \"near\": false, \"count\": {as.length}, " ++
          "\"jobs\": 0, \"weights_ns\": 0, \"wall_ns\": 0, \"sum_ns\": 0}")
        return 1
      let (some F, fns) ← frame R | do
        IO.eprintln "frame: refused"
        return 2
      let aa := as.toArray
      let js : Array (Nat × Nat) := (List.range aa.size).foldl (fun js i =>
        let A := aa[i]!
        (List.range' A.first (A.stop - A.first)).foldl (fun js c => js.push (i, c)) js) #[]
      let W := workerCount W js.size
      IO.println (header path bytes R F W fns)
      (← IO.getStdout).flush
      let t0 ← IO.monoNanosNow
      let wt ← IO.lazyPure fun _ => anchorWeights F.record
      let t1 ← IO.monoNanosNow
      let tasks ← (List.range W).mapM fun w =>
        IO.asTask (prio := .dedicated) (anchorWorker F.record wt aa js W w)
      let mut res : List Job := []
      for t in tasks do
        match ← IO.wait t with
        | .ok r => res := res ++ r
        | .error e =>
          IO.eprintln s!"worker: {e}"
          return 2
      let t2 ← IO.monoNanosNow
      let slots := res.foldl (fun (a : Array (Option Job)) r =>
        if (a.getD r.idx none).isNone then a.set! r.idx (some r) else a)
        (Array.replicate js.size none)
      let sorted := slots.toList.filterMap id
      let complete := res.length == js.size && sorted.map (·.idx) == List.range js.size
      let sc := gapScale F.record
      for r in sorted do
        let q := sc * (r.gap : Rat)
        IO.println ("{" ++ s!"\"anchor\": {r.anchor}, \"cell\": {r.cell}, \"near\": {r.ok}, " ++
          s!"\"gap\": {jstr (ratUp q)}, \"gap_num\": {q.num}, \"gap_den\": {q.den}, " ++
          s!"\"ns\": {r.ns}" ++ "}")
      for i in List.range aa.size do
        let A := aa[i]!
        let mine := sorted.filter (·.anchor = i)
        let top := mine.foldl (fun (m : Nat × Nat) r => if m.1 < r.gap then (r.gap, r.cell) else m)
          (0, A.first)
        let q := sc * (top.1 : Rat)
        IO.println ("{" ++ s!"\"anchor\": {i}, \"boundary\": {A.boundary}, " ++
          s!"\"first\": {A.first}, \"stop\": {A.stop}, \"shape\": {anchorShape C A}, " ++
          s!"\"delta\": {jstr (ratUp A.delta)}, \"delta_num\": {A.delta.num}, " ++
          s!"\"delta_den\": {A.delta.den}, \"max_gap\": {jstr (ratUp q)}, " ++
          s!"\"max_gap_num\": {q.num}, \"max_gap_den\": {q.den}, \"max_cell\": {top.2}, " ++
          s!"\"near\": {mine.all (·.ok)}, \"sum_ns\": {mine.foldl (· + ·.ns) 0}" ++ "}")
      let near := sorted.all (·.ok)
      let verdict := tl && shaped && complete && near
      IO.println ("{" ++ s!"\"anchors\": {verdict}, \"tiles\": {tl}, \"shapes\": {shaped}, " ++
        s!"\"complete\": {complete}, \"near\": {near}, \"count\": {aa.size}, " ++
        s!"\"jobs\": {js.size}, \"weights_ns\": {t1 - t0}, \"wall_ns\": {t2 - t1}, " ++
        s!"\"sum_ns\": {res.foldl (· + ·.ns) 0}" ++ "}")
      return if verdict then 0 else 1
    | .one c sums =>
      if R.cells ≤ c then
        IO.eprintln usage
        return 2
      let (some F, fns) ← frame R | do
        IO.eprintln "frame: refused"
        return 2
      IO.println (header path bytes R F 1 fns)
      let r ← runCell F c 0
      IO.println r.line
      if sums then
        let ss := cellSumsFast F c
        for j in List.range 13 do
          if let some (a, b, d, e, f, g) := ss[j]? then
            IO.println s!"{c} {j} {a.num}/{a.den} {b.num}/{b.den} {d.num}/{d.den} {e.num}/{e.den} {f.num}/{f.den} {g.num}/{g.den}"
      return if r.ok then 0 else 1
    | .all W =>
      let W := workerCount W R.cells
      let (some F, fns) ← frame R | do
        IO.eprintln "frame: refused"
        return 2
      IO.println (header path bytes R F W fns)
      (← IO.getStdout).flush
      let t1 ← IO.monoNanosNow
      let tasks ← (List.range W).mapM fun w =>
        IO.asTask (prio := .dedicated) (worker F R.cells W w)
      let mut res : List Res := []
      for t in tasks do
        match ← IO.wait t with
        | .ok r => res := res ++ r
        | .error e =>
          IO.eprintln s!"worker: {e}"
          return 2
      let t2 ← IO.monoNanosNow
      let sorted := byCell R.cells res
      for r in sorted do
        IO.println r.line
      let complete := res.length == R.cells && sorted.map (·.cell) == List.range R.cells
      let all := complete && sorted.all (·.ok)
      let wns := (List.range W).map fun w => (res.filter (·.worker = w)).foldl (· + ·.ns) 0
      IO.println ("{" ++ s!"\"all\": {all}, \"complete\": {complete}, " ++
        s!"\"accepted\": {(sorted.filter (·.ok)).length}, \"sum_ns\": {res.foldl (· + ·.ns) 0}, " ++
        s!"\"wall_ns\": {t2 - t1}, \"worker_ns\": {wns}" ++ "}")
      return if all then 0 else 1
  | _ =>
    IO.eprintln usage
    return 2
