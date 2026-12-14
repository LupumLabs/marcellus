import Navier.Stokes3Analytic.SchurSparseDef
import Navier.Stokes3Analytic.DatumRecord
import Navier.Stokes3Analytic.CentreRecord
import Navier.Stokes3Analytic.DecayCentre
import Navier.Stokes3Analytic.AnchorRecord0
import Navier.Stokes3Analytic.AnchorRecord13
import Navier.Stokes3Analytic.AnchorRecord26
import Navier.Stokes3Analytic.AnchorRecord41
import Navier.Stokes3Analytic.AnchorRecord61
import Navier.Stokes3Analytic.AnchorRecord94
import Navier.Stokes3Analytic.AnchorRecord146
import Navier.Stokes3Analytic.AnchorRecord243
import Navier.Stokes3Analytic.AnchorRecord800
import Navier.Stokes3Analytic.DefectRecordIO

/-! `schurcheck <record> <gates|cosine|sine>`: the native execution of `gatesOkFast` or
`sectorOkFast` of `SchurSparseDef.lean` on a record of `DatumRecord.lean`, `CentreRecord.lean` or
`AnchorRecord<j>.lean` (`datum`, `centre`, `anchor<j>`). `schurcheck anchor<j> centre <bernstein>`
runs `centreOk R j rows` of `DecayCentre.lean` on the decoded Bernstein record `R` and the anchor's
rows.
It prints the record, the check, the verdict and the elapsed milliseconds, and exits `0` on
`true`, `1` on `false`, `2` on bad arguments. The checker and the records are the proved
definitions themselves, compiled; nothing here is trusted beyond the compiler and the runtime.
`record` and `check` are not inlined, so no check is a closed term evaluated at start-up. -/

open Navier.Stokes3Analytic EnergyBasis SchurSparse

/-- The record of a name. -/
@[noinline] def record : String → Option SparseData
  | "datum" => some Datum.datumData
  | "centre" => some Centre.centreData
  | "anchor0" => some Decay.anchor0Data
  | "anchor13" => some Decay.anchor13Data
  | "anchor26" => some Decay.anchor26Data
  | "anchor41" => some Decay.anchor41Data
  | "anchor61" => some Decay.anchor61Data
  | "anchor94" => some Decay.anchor94Data
  | "anchor146" => some Decay.anchor146Data
  | "anchor243" => some Decay.anchor243Data
  | "anchor800" => some Decay.anchor800Data
  | _ => none

/-- The check of a name on a record, delayed. -/
@[noinline] def check (S : SparseData) : String → Option (Unit → Bool)
  | "gates" => some fun _ => S.gatesOkFast
  | "cosine" => some fun _ => S.sectorOkFast .cosine
  | "sine" => some fun _ => S.sectorOkFast .sine
  | _ => none

/-- Run one check. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: schurcheck <datum|centre|anchor<j>> <gates|cosine|sine> | " ++
    "schurcheck [--expect-sha256 <hex>] anchor<j> centre <bernstein>"
  let some (expected, args) := BernsteinDefect.takeExpectedSha256 "--expect-sha256" args | do
    IO.eprintln usage
    return 2
  match args with
  | [r, c] =>
    unless expected.isEmpty do
      IO.eprintln usage
      return 2
    match record r >>= fun S => check S c with
    | none =>
      IO.eprintln usage
      return 2
    | some f =>
      let t0 ← IO.monoNanosNow
      let b ← IO.lazyPure f
      let t1 ← IO.monoNanosNow
      IO.println s!"{r} {c} {b} {(t1 - t0) / 1000000} ms"
      return if b then 0 else 1
  | [r, "centre", path] =>
    match record r with
    | some S =>
      unless r.startsWith "anchor" do
        IO.eprintln usage
        return 2
      -- The finite lookup above bounds the decimal suffix before conversion.
      let some b := (r.drop 6).toNat? | do
        IO.eprintln usage
        return 2
      let some R ← BernsteinDefect.readRecord path expected | do
        IO.eprintln "record: no decode"
        return 2
      if R.cells < b then
        IO.eprintln s!"anchor: boundary {b} exceeds final boundary {R.cells}"
        return 2
      let t0 ← IO.monoNanosNow
      let ok ← IO.lazyPure fun _ => BernsteinDefect.centreOk R b S.rows
      let t1 ← IO.monoNanosNow
      IO.println s!"{r} centre {ok} {(t1 - t0) / 1000000} ms rows {S.rows.length} bytes {R.bytes.size}"
      return if ok then 0 else 1
    | none =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
