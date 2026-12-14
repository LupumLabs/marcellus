import Lean.Util.CollectAxioms
import Navier.FreeSurface.PiecewiseCharge.RateHistory
import Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory

/-! Axiom audit of the rate envelope modules. Every declaration owned by them
is checked: no owned axiom, and collected axioms within propext,
Classical.choice and Quot.sound. -/

namespace NavierPiecewiseRateAudit

open Lean Elab Command

set_option autoImplicit false

private def rateModules : List Name := [
  `Navier.FreeSurface.PiecewiseMixedCharge.SplitModal,
  `Navier.FreeSurface.PiecewiseMixedCharge.SplitEnvelope,
  `Navier.FreeSurface.PiecewiseCharge.RateEnvelope,
  `Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope,
  `Navier.FreeSurface.PiecewiseCharge.RateHistory]

private def allowed : List Name := [``propext,``Classical.choice,``Quot.sound]

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  for moduleName in rateModules do
    unless moduleNames.contains moduleName do throwError s!"rate module not imported: {moduleName}"
  let owned := env.constants.fold (fun selected constantName info =>
    match env.getModuleIdxFor? constantName with
    | some index =>
      if rateModules.contains moduleNames[index.toNat]! then (constantName,info)::selected
      else selected
    | none => selected) ([] : List (Name × ConstantInfo))
  if owned.isEmpty then throwError "empty rate inventory"
  let mut reached : NameSet := {}
  for (constantName,info) in owned do
    if info matches .axiomInfo _ then throwError s!"owned axiom: {constantName}"
    if info.isUnsafe || info.isPartial then throwError s!"unsafe or partial: {constantName}"
    for ax in ← collectAxioms constantName do
      unless allowed.contains ax do throwError s!"nonstandard axiom {ax} in {constantName}"
      reached := reached.insert ax
  let axioms := reached.toList.map Name.toString |>.mergeSort (· ≤ ·)
  logInfo m!"RATE_AUDIT PASS owned={owned.length} axioms={axioms}"

/-- The split corollary has exactly the statement of the existing state lemma. -/
example : type_of% @Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory.cell_bound :=
  @Navier.FreeSurface.PiecewiseMixedCharge.Split.state_cell_bound

end NavierPiecewiseRateAudit

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateEnvelope.rate_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateEnvelope.rate_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateEnvelope.rate_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateEnvelope.rate_outward_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateEnvelope.state_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateEnvelope.state_hasDerivAt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateEnvelope.load_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateEnvelope.load_hasDerivAt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateEnvelope.residual_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateEnvelope.residual_hasDerivAt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateEnvelope.discrepancy_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateEnvelope.discrepancy_hasDerivAt

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.Split.split_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.Split.split_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.Split.state_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.Split.state_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope.mixed_rate_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope.mixed_rate_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope.rate_cellJ_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope.rate_cellJ_closed

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateHistory.rate_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateHistory.rate_join

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateHistory.jumpCut_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateHistory.jumpCut_declared

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateHistory.rate_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateHistory.rate_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateHistory.mixed_rate_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateHistory.mixed_rate_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateHistory.rate_history_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateHistory.rate_history_horizon

/-- info: 'Navier.FreeSurface.PiecewiseCharge.RateHistory.mixed_rate_history_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.RateHistory.mixed_rate_history_horizon
