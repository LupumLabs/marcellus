import Navier.HomPolyCapture.Meaning.ShearStorage

open Navier.HomPolyCapture.Meaning.ShearStorage

def main : IO Unit := do
  for k in knots do
    IO.println k
  IO.println s!"{ceiling.num} {ceiling.den} {ceiling.units} {ceiling.scale}"
