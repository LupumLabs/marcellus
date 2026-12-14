import Navier.ShearSchurCapture.Replay

open Navier.ShearSchurCapture Navier.Shear.Joint.Assembly

/- Replay the proved decision procedure and export every upper triangle,
including zeros. The Rust comparison uses no digest or tolerance. -/
def main : IO Unit := do
  unless replay 64 do
    throw (IO.userError "signed Fourier replay rejected")
  for i in List.range 64 do
    for k in [i, i+1] do
      let D := endpoint i k
      IO.println s!"{i} {k} {D.w} {D.slope} {D.c} {D.b} {D.z}"
      for a in [-2,-1,0,1,2] do
        let ids := order a
        for (x, r) in ids.zipIdx do
          IO.println (String.intercalate " " ((ids.drop r).map fun y => toString (entry D x y)))
