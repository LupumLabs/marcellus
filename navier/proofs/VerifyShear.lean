/-! Run from proofs/ with the pinned extraction tools. The manifest
builds the exporter imports. Only the differential tests execute them. -/

private def check (cmd : String) (args : Array String) : IO Unit := do
  IO.println (String.intercalate " " (cmd :: args.toList))
  let child ← IO.Process.spawn { cmd, args }
  let code ← child.wait
  unless code == 0 do
    throw (IO.userError s!"{cmd} exited with {code}")

def main : IO Unit := do
  let root := (← IO.FS.realPath "..").toString
  check "merci" #["capture", "check", "unit-sign", "hom-poly-direct", "shear-jet",
    "shear-schur", "fourier-schur", "--repo-root", root, "--verify-profiles"]
  check "merci" #["verify", "run", "shear-proofs", "--repo-root", root]
  check "lake" #["env", "cargo", "test", "--locked", "-p", "navier-arith",
    "--test", "shear_response", "--test", "shear_tangent", "--test", "shear_chain",
    "--test", "shear_residual", "--test", "shear_storage", "--",
    "--include-ignored", "--skip", "time_amplitude_sweep"]
