import Navier.HomPolyCapture.Meaning.ShearChain

/- The bridge checks these operands independently of this export. -/
open Navier.HomPolyCapture.Meaning.ShearChain

def main : IO Unit := do
  for p in [probe, localCell, horizon, shortCut] do
    IO.println s!"{p.num} {p.den} {p.units} {p.scale}"
