import Mhd.Kyp.Hall.Locality.SampledFFTReplay

/-! Read at most one byte past the expected end of the raw certificate. -/

open Mhd.Kyp.Hall.Model.Cycle.Sampled.LargeGrid

def main : IO Unit := do
  let input ← IO.getStdin
  let mut raw := ByteArray.emptyWithCapacity byteCount
  while raw.size ≤ byteCount do
    let chunk ← input.read (min 65536 (byteCount + 1 - raw.size)).toUSize
    if chunk.isEmpty then break
    raw := raw ++ chunk
  unless raw.size == byteCount do
    throw <| IO.userError s!"expected exactly {byteCount} coefficient bytes"
  unless check raw do
    throw <| IO.userError "Hall FFT certificate rejected"
  IO.println s!"Hall FFT certificate accepted for {2*halfSize} samples and degree {degree}"
