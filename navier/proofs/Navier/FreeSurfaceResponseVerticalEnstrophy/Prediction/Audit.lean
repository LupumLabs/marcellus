import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Qualified
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.TransferAgreement

/-! Audit the named predictions and the emitted Rust functions they use. -/

open Lean Elab Command

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private partial def reached (env : Environment) (pending : List Name) (seen : NameSet := {}) :
    Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    if seen.contains constantName then reached env rest seen
    else match env.find? constantName with
      | none => .error s!"Missing proof dependency {constantName}"
      | some info =>
        let uses := info.type.getUsedConstantsAsSet ++
          ((info.value? (allowOpaque := true)).map (·.getUsedConstantsAsSet)).getD {}
        reached env (uses.toList ++ rest) (seen.insert constantName)

open NavierVerticalEnstrophyPredictionSource.free_surface.response in
run_cmd do
  let env ← getEnv
  let native : List Name := [
    ``detail.validate_detail_transfer,
    ``vertical_enstrophy.transfer.capture_words,
    ``vertical_enstrophy.kernel.endpoint.evaluate,
    ``vertical_enstrophy.kernel.ODD_DENOMINATOR]
  for root in native do
    let some index := env.getModuleIdxFor? root | throwError "Missing emitted source root {root}"
    unless env.header.moduleNames[index.toNat]! ==
        `Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Source.Funs do
      throwError "Wrong source module for {root}"
  let contacts : List (Name × List Name) := [
    (``successful_source_prediction, native),
    (``retained_transverse_agrees, [
      ``detail.validate_detail_transfer, ``vertical_enstrophy.transfer.capture_words,
      ``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.DetailTransfer.capture]),
    (``validation_successful, [
      ``detail.validate_detail_transfer, ``detail.same_endpoint, ``detail.CommitHistory.matches]),
    (``capture_successful, [
      ``vertical_enstrophy.transfer.capture_words, ``detail.words.split_vertical_words]),
    (``evaluation_successful, [
      ``vertical_enstrophy.kernel.endpoint.evaluate,
      ``vertical_enstrophy.kernel.endpoint.modal_change,
      ``vertical_enstrophy.kernel.endpoint.phase_form,
      ``residual.arithmetic.Integer.subtract])]
  let allowed : List Name := [``Classical.choice, ``Quot.sound, ``propext]
  for (theoremName, required) in contacts do
    let closure ← match reached env [theoremName] with
      | .ok closure => pure closure
      | .error message => throwError "{message}"
    for root in required do
      unless closure.contains root do throwError "{theoremName} does not reach {root}"
    let axioms ← collectAxioms theoremName
    unless axioms.toList.all allowed.contains do
      throwError "{theoremName} depends on unapproved axioms {axioms}"
  for root in native do
    let axioms ← collectAxioms root
    unless axioms.toList.all allowed.contains do
      throwError "{root} depends on unapproved axioms {axioms}"
  logInfo "Verified four emitted source roots and five proof dependency closures"

end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
