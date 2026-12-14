import Lean.Elab.Import

/-! Plan a focused Lake build from the reverse import graph of this checkout.
Run from proofs/ with the pinned Lean. Lake resolves the forward dependencies. -/

open Lean

set_option autoImplicit false

private abbrev Graph := Std.HashMap Name (Array Name)

/-- Visit each importer at most once, even when two changed modules share dependents. -/
private def affected (graph : Graph) (roots : Array Name) : Array Name := Id.run do
  let mut seen := Std.HashSet.ofArray roots
  let mut queue := seen.toArray
  for next in [:graph.size] do
    let some name := queue[next]? | break
    for other in graph.getD name #[] do
      unless seen.contains other do
        seen := seen.insert other
        queue := queue.push other
  return seen.toArray.qsort Name.lt

-- The diamond shares a leaf. Two unrelated roots and a duplicate are deliberate.
#guard affected (.ofList [(`A, #[`B, `C]), (`B, #[`D]), (`C, #[`D]), (`D, #[`E]),
    (`E, #[]), (`F, #[]), (`G, #[])]) #[`F, `A, `A] == #[`A, `B, `C, `D, `E, `F]

private def moduleName (file : System.FilePath) : Name :=
  (file.withExtension "").components.foldl Name.mkStr Name.anonymous

#guard moduleName (System.FilePath.mk "Max" / "Arithmetic" / "Test.lean") == `Max.Arithmetic.Test

private def serial (name : Name) : Bool :=
  name == `Max.Whitney.AffinePieceField ||
    name.toString.startsWith "Max.Whitney.WhitneyFan" ||
    name.toString.startsWith "Max.Remeshing.SimplexBernsteinDiamondThreeQuarters"

private structure Plan where
  visited : Std.HashSet Name := {}
  first : Array Name := #[]

-- Include uncached dependencies as well as changed modules. In postorder, every
-- heavy dependency is cached before Lake can schedule two siblings together.
private partial def visit (imports : Graph) (name : Name) (plan : Plan) : Plan := Id.run do
  if plan.visited.contains name then return plan
  let mut acc := { plan with visited := plan.visited.insert name }
  for dep in imports.getD name #[] do
    acc := visit imports dep acc
  if serial name then return { acc with first := acc.first.push name }
  return acc

private def serialOrder (imports : Graph) (targets : Array Name) : Array Name :=
  (targets.foldl (fun plan name => visit imports name plan) {}).first

#guard serialOrder (.ofList [(`X, #[`Max.Whitney.WhitneyFanGeometry]),
    (`Max.Whitney.WhitneyFanGeometry, #[`Max.Whitney.WhitneyFanGeometryBlocks])])
    #[`X, `Max.Whitney.WhitneyFanGeometryBlocks] ==
    #[`Max.Whitney.WhitneyFanGeometryBlocks, `Max.Whitney.WhitneyFanGeometry]

private def readGraph : IO (Graph × Graph) := do
  let mut graph : Graph := {}
  let mut forward : Graph := {}
  for dir in ["Max", "JordanPick"] do
    for file in ← System.FilePath.walkDir dir do
      if file.extension != some "lean" then continue
      let name := moduleName file
      let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile file) file.toString
      if messages.hasErrors then throw <| IO.userError s!"invalid import header in {file}"
      forward := forward.insert name #[]
      graph := graph.insertIfNew name #[]
      for dep in imports do
        if dep.module.getRoot == `Max || dep.module.getRoot == `JordanPick then
          forward := forward.insert name ((forward.getD name #[]).push dep.module)
          graph := graph.insert dep.module ((graph.getD dep.module #[]).push name)
  for (name, users) in graph do
    unless forward.contains name do
      throw <| IO.userError s!"missing local module {name} imported by {users}"
  return (graph, forward)

private def buildPlan (first targets : Array Name) : IO UInt32 := do
  let run (names : Array Name) : IO UInt32 := do
    let proc ← IO.Process.spawn { cmd := "lake", args := #["build"] ++ names.map toString }
    return ← proc.wait
  for name in first do
    let code ← run #[name]
    if code != 0 then return code
  let rest := targets.filter (fun n => !serial n)
  if rest.isEmpty then pure 0 else run rest

def main (args : List String) : IO UInt32 := do
  let build := args.head? == some "--build"
  let names := if build then args.drop 1 else args
  if names.isEmpty then
    throw <| IO.userError "usage: lean --run ProofImpact.lean [--build] Max.Domain.Module ..."
  let (graph, forward) ← readGraph
  let roots := names.toArray.map String.toName
  for name in roots do
    unless graph.contains name do throw <| IO.userError s!"unknown local module {name}"
  let targets := affected graph roots
  let first := serialOrder forward targets
  IO.eprintln s!"{targets.size} affected modules"
  for name in targets do IO.println name
  if !first.isEmpty then IO.eprintln s!"Serial prerequisites: {first}"
  if !build then return 0
  let start ← IO.monoMsNow
  let status ← buildPlan first targets
  IO.eprintln s!"Lake took {(← IO.monoMsNow) - start} ms (exit {status})"
  return status
