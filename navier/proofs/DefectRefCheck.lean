import Navier.Stokes3Analytic.DefectRef
import Navier.Stokes3Analytic.DefectRecordIO

/-! `defectref <record> <cell> [sums]`: the native execution of the reference checker
`checkCellRef` of `DefectRef.lean` on one cell of a Bernstein record read at run time. It prints the
verdict, elapsed milliseconds and the exact rational squared bound
`max_j 2 |T| sigma^2 sum U^2/(C(12, j)^2 2^64)` as `bound2`. The supplied allowance `eps`
is also an exact rational. With `sums`, it prints the lines
`cell j S_ZZ S_ZT S_ZE S_TT S_TE S_EE` of `cellSumsRef`. The native reference path applies
the byte bound for a 64-row record before reading, checks the row count before enumerating
signed pairs, and stops collecting keys at a 513th distinct output.
It shares the resulting slot table across the verdict and diagnostics. Exit `0` on `true`, `1`
on `false`, `2` on bad arguments, an undecodable record or an exceeded work limit. -/

open Navier.Stokes3Analytic.BernsteinDefect

/-- `num/den`. -/
def ratS (q : Rat) : String := s!"{q.num}/{q.den}"

private def rowLimit : Nat := 64

private def byteLimit : Nat := recordByteLimitForRows rowLimit

set_option maxRecDepth 2048 in
example : byteLimit = 22784444 := by decide

private def outputLimit : Nat := 512

/-- Keep the first occurrence of each candidate, stopping before the accumulator can exceed the cap. -/
private def collectOutputs (seen : Nat) (keys : List Z3) : List Z3 → Option (List Z3)
  | [] => some keys.reverse
  | key :: rest =>
    if key ∈ keys then collectOutputs seen keys rest
    else if outputLimit ≤ seen then none
    else collectOutputs (seen + 1) (key :: keys) rest

private theorem collectOutputs_eq {candidates output : List Z3} {seen : Nat} {keys : List Z3}
    (found : collectOutputs seen keys candidates = some output) :
    output = nubAux keys candidates := by
  induction candidates generalizing seen keys with
  | nil => simpa [collectOutputs, nubAux] using found.symm
  | cons key rest ih =>
    by_cases duplicate : key ∈ keys
    · simp only [collectOutputs, nubAux, if_pos duplicate] at found ⊢
      exact ih found
    · by_cases full : outputLimit ≤ seen
      · simp [collectOutputs, duplicate, full] at found
      · simp only [collectOutputs, nubAux, if_neg duplicate, if_neg full] at found ⊢
        exact ih found

private def outputCandidates (B : BRecord) (pairs : List (Nat × Nat)) : List Z3 :=
  B.rows.toList ++ pairs.map fun pq => add3 (B.sig pq.1) (B.sig pq.2)

private theorem outputCandidates_eq (B : BRecord) : outputCandidates B B.pairsL = B.outList := by
  simp [outputCandidates, BRecord.outList, BRecord.pairsL, List.map_flatMap, List.map_map,
    Function.comp_def]

private abbrev SlotTable := List (Z3 × List (List (Int × Int × Int)))

private def referenceVerdict (B : BRecord) (c : Nat) (table : SlotTable) : Bool :=
  let σ := sigmaQ B.e B.d
  let ε := B.epsC c
  decide (c < B.cells) && decide (0 ≤ ε) && B.solOk c &&
    (List.range 13).all fun j =>
      decide (2 * problem.vol * (σ * σ) * (B.jSum σ table j : Rat) ≤
        ε * ε * ((b12 j : Rat) * (b12 j : Rat)) * (2 : Rat) ^ 64)

private def referenceSums (table : SlotTable) : List (Rat × Rat × Rat × Rat × Rat × Rat) :=
  (List.range 13).map fun j =>
    table.foldl (fun acc ls =>
      let n2 : Rat := nn ls.1
      (ls.2.getD j []).foldl (fun acc x =>
        let z : Rat := x.1
        let t : Rat := x.2.1
        let e : Rat := x.2.2
        (acc.1 + z * z / (n2 * n2), acc.2.1 + z * t / n2, acc.2.2.1 + z * e,
          acc.2.2.2.1 + t * t, acc.2.2.2.2.1 + t * e * n2, acc.2.2.2.2.2 + e * e * (n2 * n2))) acc)
      (0, 0, 0, 0, 0, 0)

/-- An admitted table gives the proved reference verdict and the standard diagnostic sums. -/
private theorem sharedTable_eq {B : BRecord} {c : Nat} {keys : List Z3}
    (found : collectOutputs 0 [] (outputCandidates B B.pairsL) = some keys) :
    let table := keys.map fun key => (key, B.slots c B.pairsL key)
    referenceVerdict B c table = B.checkCellRef c ∧ referenceSums table = B.cellSumsRef c := by
  have keysEq : keys = nub B.outList := by
    simpa only [outputCandidates_eq, nub] using collectOutputs_eq found
  subst keys
  exact ⟨rfl, rfl⟩

/-- Run the reference checker on one cell. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: defectref [--expect-sha256 <hex>] <record> <cell> [sums]"
  let some (expected, args) := takeExpectedSha256 "--expect-sha256" args | do
    IO.eprintln usage
    return 2
  match args with
  | path :: cs :: rest =>
    match parseDecimalAtMost (recordCellLimit - 1) cs.toSlice, rest == [] || rest == ["sums"] with
    | some c, true =>
      match ← readRecordAtMost path byteLimit expected with
      | none =>
        IO.eprintln "record: no decode"
        return 2
      | some B =>
        if B.cells ≤ c then
          IO.eprintln usage
          return 2
        if rowLimit < B.R then
          IO.eprintln s!"reference: exceeds {rowLimit} rows"
          return 2
        let t0 ← IO.monoNanosNow
        let pairs ← IO.lazyPure fun _ => B.pairsL
        let some keys ← IO.lazyPure (fun _ => collectOutputs 0 [] (outputCandidates B pairs)) | do
          IO.eprintln s!"reference: exceeds {outputLimit} distinct outputs"
          return 2
        let tb ← IO.lazyPure fun _ => keys.map fun key => (key, B.slots c pairs key)
        let ok ← IO.lazyPure fun _ => referenceVerdict B c tb
        let t1 ← IO.monoNanosNow
        let σ := sigmaQ B.e B.d
        let bound2 : Rat := (List.range 13).foldl (fun acc j => max acc
          (2 * problem.vol * (σ * σ) * (B.jSum σ tb j : Rat) /
            ((b12 j : Rat) * (b12 j : Rat) * (2 : Rat) ^ 64))) 0
        IO.println s!"cell {c} R {B.R} outputs {keys.length} pairs {pairs.length} verdict {ok} bound2 {ratS bound2} eps {ratS (B.epsC c)} {(t1 - t0) / 1000000} ms"
        if rest == ["sums"] then
          let sums := referenceSums tb
          for j in List.range 13 do
            match sums[j]? with
            | some (a, b, d, e, f, g) =>
              IO.println s!"{c} {j} {ratS a} {ratS b} {ratS d} {ratS e} {ratS f} {ratS g}"
            | none => pure ()
        return if ok then 0 else 1
    | _, _ =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
