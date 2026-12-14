import Navier.GroundedPotential.Voxel
import RoutedPotentialFixture
import Lean

/-! Load the shared text fixture as literals. The elaborator's parsing and breadth-first
search supply data; the proofs in `Routed` check rows and ranks in the kernel. -/

namespace Navier.GroundedPotential.Routed

private inductive Table where
  | empty
  | branch (key numerator distance : Nat) (left right : Table)

private noncomputable def Table.lookup (table : Table) (key : Nat) : Option (Nat × Nat) :=
  Table.recOn table none fun pivot numerator distance _ _ left right =>
    if key < pivot then left
    else if pivot < key then right
    else some (numerator, distance)

private noncomputable def certificateOfTable (size : Dimensions) (denominator : Nat)
    (table : Table) : Certificate :=
  ⟨size, denominator, fun p => table.lookup (size.key p)⟩

private def words (line : String) : Except String (List Nat) :=
  (line.splitOn " ").mapM fun word =>
    match word.toNat? with
    | some value => .ok value
    | none => .error s!"Invalid fixture integer: {word}"

private def parse (text : String) : Except String (Dimensions × Nat × Array (Cell × Nat)) := do
  let dimensionLine :: denominatorLine :: potentialLines := text.splitOn "\n"
    | throw "Expected dimension and common-denominator lines"
  let [nx, ny, nz] ← words dimensionLine | throw "Expected three box dimensions"
  let [denominator] ← words denominatorLine | throw "Expected one common denominator"
  unless potentialLines.getLast? == some "" do
    throw "Expected a final newline"
  let size : Dimensions := ⟨nx, ny, nz⟩
  let mut potentials : Array (Cell × Nat) := #[]
  let mut lastKey : Option Nat := none
  for line in potentialLines.dropLast do
    let [x, y, z, numerator] ← words line | throw s!"Expected a coordinate/numerator row: {line}"
    let p : Cell := ⟨x, y, z⟩
    unless size.inBounds p do throw s!"Coordinate outside the box: {repr p}"
    let key := size.key p
    if let some prior := lastKey then
      unless prior < key do throw s!"Coordinate order or uniqueness error: {repr p}"
    potentials := potentials.push (p, numerator)
    lastKey := some key
  unless potentials.size = 2498 do throw s!"Expected 2498 occupied cells, got {potentials.size}"
  pure (size, denominator, potentials)

private def distances (size : Dimensions) (potentials : Array (Cell × Nat)) :
    Except String (Std.HashMap Cell Nat) := do
  let occupied := Std.HashMap.ofArray potentials
  let mut rank : Std.HashMap Cell Nat := {}
  let mut queue : Array Cell := #[]
  for (cell, _) in potentials do
    if size.outlet cell then
      rank := rank.insert cell 0
      queue := queue.push cell
  for head in [:potentials.size] do
    let some cell := queue[head]? | break
    let nextRank := rank[cell]! + 1
    for face in Face.all do
      if let some next := cell.step face then
        if occupied.contains next && !rank.contains next then
          rank := rank.insert next nextRank
          queue := queue.push next
  unless rank.size = potentials.size do throw "The fixture contains outlet-disconnected cells"
  pure rank

open Lean Elab Tactic in
private def tableExpr (entries : Array (Nat × Nat × Nat)) : Expr :=
  let empty := mkConst ``Table.empty
  let build : Nat → Nat → Expr := Nat.rec (motive := fun _ => Nat → Nat → Expr)
    (fun _ _ => empty)
    (fun _ branch lo hi =>
      if lo < hi then
        let middle := (lo + hi) / 2
        let (key, value, distance) := entries[middle]!
        mkAppN (mkConst ``Table.branch) #[mkNatLit key, mkNatLit value, mkNatLit distance,
          branch lo middle, branch (middle + 1) hi]
      else empty)
    (entries.size.log2 + 1)
  build 0 entries.size

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
open Lean Elab Tactic in
noncomputable def certificate : Certificate := by
  run_tac
    let some (.lit (.strVal source)) :=
        ((← getEnv).find? ``RoutedPotentialFixture.contents).bind (fun decl => decl.value?)
      | throwError "Expected the embedded routed potential fixture as a text literal"
    let (dimensions, denominator, potentials) ← ofExcept (parse source)
    let rank ← ofExcept (distances dimensions potentials)
    let entries := potentials.map fun (p, numerator) => (dimensions.key p, numerator, rank[p]!)
    let box := mkAppN (mkConst ``Dimensions.mk)
      #[mkNatLit dimensions.nx, mkNatLit dimensions.ny, mkNatLit dimensions.nz]
    let fixture := mkAppN (mkConst ``certificateOfTable)
      #[box, mkNatLit denominator, tableExpr entries]
    closeMainGoal `routedPotential fixture

end Navier.GroundedPotential.Routed
