import Lean

/-! Check the actual transitive imports of an audit module, including external packages. -/

namespace Navier.Evidence

open Lean

/-- Use component prefixes so a ban on `Capture` still permits `CaptureFree`. -/
def checkImports (label : String) (forbidden : List Name) : CoreM Unit := do
  for mod in (← getEnv).header.moduleNames do
    if forbidden.any (·.isPrefixOf mod) then
      throwError "{label} imports {mod}. Keep the bridge outside the audited closure."

-- Init.Prelude is an indirect dependency of Lean.
/-- error: Import control imports Init.Prelude. Keep the bridge outside the audited closure. -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM (checkImports "Import control" [`Init.Prelude])

end Navier.Evidence
