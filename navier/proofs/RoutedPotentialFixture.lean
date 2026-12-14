import Lean

/-! The routed mask text is a separate input to the modules that use it. -/

open Lean Elab Tactic in
def RoutedPotentialFixture.contents : String := by
  run_tac
    let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
    let path := directory / "../crates/navier-tunnel/tests/data/routed-grounded-potential.txt"
    let source ← IO.FS.readFile path
    closeMainGoal `routedPotentialFixture (mkStrLit source.crlfToLf)
