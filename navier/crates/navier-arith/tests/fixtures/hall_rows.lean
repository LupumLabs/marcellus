import Navier.Hall.Replay

/- Export the operands covered by Witness.verified. The kernel proof never reads this stream. -/
open Navier.Analysis.Hall.Witness

def main : IO Unit := do
  for j in [1:301] do
    let p := row j
    unless p.valid do throw (IO.userError s!"invalid Hall row {j}")
    let a := p.outer
    let b := p.inner
    IO.println s!"{j} {a.x} {a.y} {a.r} {b.x} {b.y} {b.r}"
