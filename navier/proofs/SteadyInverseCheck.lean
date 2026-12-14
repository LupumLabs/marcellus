import Navier.Arithmetic.FourierStencilReplay

/-! Executable regression for the cutoff-two witness. The conditional theorem
`physicalInverse_of_scan` is checked independently of this file and its input. -/

open Navier.FiniteFourierInverseReplay Navier.SteadyInverseFixture

private def rejectCorruption (raw : ByteArray) : IO Unit := do
  -- Replace the first signed numerator with INT32_MIN. The header stays valid.
  let damaged := raw.extract 0 16 ++ ByteArray.mk #[0, 0, 0, 128] ++ raw.extract 20 raw.size
  let candidate ← IO.ofExcept (decode damaged)
  if (Navier.FourierStencil.scan candidate).residualPass then
    throw (IO.userError "corrupted inverse passed the residual comparison")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: SteadyInverseCheck INVERSE.bin")
  let raw ← IO.FS.withFile path .read fun file => file.read (archiveBytes + 1).toUSize
  let archive ← IO.ofExcept (decode raw)
  let some checked := Navier.FourierStencil.check archive | throw (IO.userError "finite inverse bounds failed")
  let bounds := checked.bounds
  let expected : Bounds := ⟨103744523520, 65598336000, 3320071696, 4253643465⟩
  unless bounds = expected do
    throw (IO.userError s!"unexpected finite inverse replay: {repr bounds}")
  rejectCorruption raw
  IO.println s!"replay passed: {repr bounds}"
