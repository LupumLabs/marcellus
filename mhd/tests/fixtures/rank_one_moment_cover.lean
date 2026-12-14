import Mhd.Bridges.RankOneKypMomentChecker

/-! Executable regression on the first nondegenerate pilot leaf.
Run from proofs with `lake env lean --run ../tests/fixtures/rank_one_moment_cover.lean`. -/

open Mhd.RankOneKypMomentCover
open Mhd.RankOneKypMomentRigidity.Moments.Dual
open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel

private def pencil : String → Option PencilId
  | "0" => some .lower14
  | "1" => some .lower23
  | "2" => some .upper14
  | "3" => some .upper23
  | _ => none

private def direction (tag : String) (xs : List ℤ) : Option Contraction := do
  match tag, xs with
  | "minus_g1", [] => return .minusG₁
  | "g2", [] => return .g₂
  | _, [a,b,c] =>
    let ["Y", id] := tag.splitOn "_" | none
    return .y (← pencil id) ![a,b,c]
  | _, [a,b,c,d,e,f,g,h,i] =>
    let v : Fin 3 × Fin 3 → ℤ := fun p => ![![a,b,c], ![d,e,f], ![g,h,i]] p.1 p.2
    if tag == "mixed_01" then return .mixed v
    let ["self", id] := tag.splitOn "_" | none
    return .self (← pencil id) v
  | _, _ => none

private def row (line : String) : Option Row := do
  let n :: tag :: xs := line.splitOn " " | none
  return ⟨← n.toNat?, ← direction tag (← xs.mapM String.toInt?)⟩

private def firstLeaf (data : String) : Option (Cell × List Row) := do
  let "Pilot" :: "Speed" :: "Transverse" :: "Transverse" :: "Transverse" :: block :: _ :=
    data.splitOn "\n\n" | none
  let .ok c := root .Pilot | none
  let mut cell := c
  for axis in [Axis.Speed, .Transverse, .Transverse, .Transverse] do
    let .ok (some (left, _)) := bisect cell axis | none
    cell := left
  return (cell, ← (block.splitOn "\n").mapM row)

def main : IO Unit := do
  let data ← IO.FS.readFile "../tests/fixtures/rank_one_moment_cover.txt"
  let some (cell, rows) := firstLeaf data | throw <| IO.userError "invalid pilot fixture"
  let ⟨_, .minusG₁⟩ :: rest := rows | throw <| IO.userError "expected the first sign"
  unless rows.length == 27 && Replay.accept (10^17) cell rows do
    throw <| IO.userError "pilot leaf rejected"
  if Replay.accept (10^17) cell rest then
    throw <| IO.userError "pilot leaf accepted without the first sign"
  IO.println "Pilot leaf passed. Removing the first sign was rejected."
