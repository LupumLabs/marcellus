import Lean
import Navier.FreeSurface.PiecewiseCharge.Regressions
import Navier.FreeSurface.PiecewiseCharge.ChartAlgebra

/-! Complete transitive type/value audit of the analytic charge/history lane.
Native evaluator/source-return qualification is a separate owner's boundary.
-/

namespace Navier.FreeSurface.PiecewiseCharge.Audit

open Lean Elab Command

set_option maxHeartbeats 10000000

private def references (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private def closure (env : Environment) (fuel : Nat) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    match fuel with
    | 0 => .error "piecewise charge dependency traversal exhausted its bound"
    | fuel+1 =>
      if seen.contains n then closure env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing piecewise charge dependency: {n}"
        | some c => closure env fuel ((references c).toList++rest) (seen.insert n)

syntax "#audit_piecewise_charge" : command

elab_rules : command
  | `(#audit_piecewise_charge) => do
    let env ← getEnv
    let suffixes := ["T9Coordinates","WholeMesh","TensorMoments","TensorCell",
      "PhysicalModeAdapter","DirectFlux","Charges","Degrees","MomentBridge",
      "ModalCandidate","ModalBounds","ModalMoments","EnergyHistory",
      "TrajectoryEndpoints","EndpointEnergy","History","TestAdapters",
      "Interfaces","Regressions","ChartMoments","ChartAlgebra"]
    let modules := suffixes.map (fun suffix => "Navier.FreeSurface.PiecewiseCharge."++suffix)
    let owned := env.constants.toList.filterMap fun (n,_) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString==moduleName
        | none => false) do throwError "missing analytic charge module: {moduleName}"
    let dependencies ← match closure env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed := [``propext,``Classical.choice,``Quot.sound]
    let mut axioms : List String := []
    for n in dependencies.toList do
      let some c := env.find? n | throwError "analytic charge dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial analytic charge dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved analytic charge axiom: {n}"
        axioms := n.toString::axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable analytic charge dependency body: {n}"
      | _ => pure ()
    let roots := [
      ``legendre_mathlib,``primal_join,``dual_join,
      ``piecewise_parts,``primal_canonical,``dual_canonical,``K_denote,``Kstar_denote,
      ``TensorCell.physical_derivative,``TensorCell.stage_curvature_identity,
      ``TensorMoments.spatial_gram,``TensorMoments.temporal_gram,
      ``TensorMoments.diagonal_square_eq_signed,``MomentBridge.diagonal_real_integral,
      ``MomentBridge.alpha_diagonal_moment,``MomentBridge.beta_diagonal_moment,
      ``MomentBridge.fluxA_diagonal_moment,``MomentBridge.fluxB_diagonal_moment,
      ``PhysicalModeAdapter.mass_pair,``PhysicalModeAdapter.strain_pair,
      ``PhysicalModeAdapter.cartesian_work,
      ``poloidal_all_tests,``transverse_all_tests,``poloidal_dual_bound,``transverse_dual_bound,
      ``BlockData.I_denotes,``BlockData.K_denotes,``CellData.I_nonneg,``CellData.K_nonneg,
      ``ModalCandidate.load_apply_test,``ModalCandidate.candidate_weak,
      ``ModalCandidate.reference_subtraction,``ModalBounds.residual_norm_sq,
      ``ModalMoments.discrepancy_phase,``ModalMoments.residual_full_charge,
      ``ModalMoments.kinematic_full_charge,
      ``EnergyHistory.mode_cell_bound,``EnergyHistory.sharp_aggregation,
      ``EnergyHistory.errorEnergy_physical,``EnergyHistory.cell_bound,
      ``EnergyHistory.outward_cell_bound,``EnergyHistory.radiusStep_mono,
      ``TrajectoryEndpoints.state_at_start,``TrajectoryEndpoints.state_at_end,
      ``EndpointEnergy.actual_endpoint_energy,
      ``History.semanticStart_real_succ,``History.predecessor_join,``History.source_join,
      ``History.finite_physical_history,``History.semantic_cell_cover,
      ``TestAdapters.poloidal_profile_all_tests,``TestAdapters.transverse_H1_all_tests,
      ``TestAdapters.poloidal_profile_integral,``TestAdapters.transverse_H1_integral,
      ``TestAdapters.H1Test.full_derivative_space,``TestAdapters.full_curvature_space,
      ``TestAdapters.primalProfile_value,``TestAdapters.primalProfile_C1_extension,
      ``Interfaces.fluxA_jump,
      ``Regressions.longitudinal_opposite_phase_signs,``Regressions.transverse_wave_cross_sign,
      ``Regressions.original_duration_rate,``Regressions.temporal_packets_are_values,
      ``Regressions.nonconstant_dual_time_square,``Regressions.signed_cross_terms_retained,
      ``Regressions.original_duration_accumulation_is_not_rounded_clock,
      ``Regressions.physical_half_recurrence_control,
      ``ChartMoments.time_square_normalized,``ChartMoments.odd_weight,
      ``ChartMoments.native_square_normalized,``ChartMoments.width_word,
      ``ChartMoments.spatial_total_normalized,``ChartMoments.normalized_spatial_total,
      ``ChartAlgebra.ofNumerators_valid,``ChartAlgebra.monomial_product,
      ``ChartAlgebra.physical_explicit,``ChartAlgebra.restoring_ratio,
      ``ChartAlgebra.factor_ratio,``ChartAlgebra.weight_ratio,``ChartAlgebra.energy_weight_ratio,
      ``ChartAlgebra.kinematic_normalizer,``ChartAlgebra.normalized_scaled_combination,
      ``ChartAlgebra.alpha_block,``ChartAlgebra.beta_block,
      ``ChartAlgebra.transverseA_block,``ChartAlgebra.transverseB_block,
      ``ChartAlgebra.iDenominator_pos,``ChartAlgebra.kDenominator_pos,``ChartAlgebra.eDenominator_pos,
      ``ChartAlgebra.momentum_cell,``ChartAlgebra.kinematic_cell,``ChartAlgebra.energy_cell]
    for n in roots do
      unless dependencies.contains n do throwError "missing analytic charge root: {n}"
    let report := Json.mkObj [
      ("status",toJson "pass"),("modules",toJson modules),
      ("owned_count",toJson owned.length),("closure_count",toJson dependencies.size),
      ("axioms",toJson axioms),("roots",toJson (roots.map Name.toString)),
      ("owned",toJson (owned.map Name.toString)),
      ("dependencies",toJson (dependencies.toList.map Name.toString)),
      ("scope",toJson "Original decoded T9 primal/dual coordinates, exact trajectory and affine Cartesian loads, full AC H2/H1 test residuals, exact tensor moments and literal clearing-chart/normalizer algebra, actual weak-solution physical-half energy and exact-time conditional history. Excludes native/source-return qualification and PDE existence."),
      ("conditional_premises",toJson "Supplied actual solution in the compatible weak momentum/kinematic energy class with a continuous representative; initial physical discrepancy bound; exact decoded predecessor/source joins; outward arithmetic bounds.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_PIECEWISE_CHARGE_AUDIT") then
      unless path.startsWith "/private/tmp/" || path.startsWith "/Volumes/helio/rs-tgt/" do
        throwError "analytic charge audit output must be in permitted scratch scope"
      liftIO <| IO.FS.writeFile path report.pretty
    logInfo m!"PIECEWISE_CHARGE_ANALYTIC_AUDIT_PASS owned={owned.length} closure={dependencies.size} axioms={axioms} roots={roots.length}"

#audit_piecewise_charge

end Navier.FreeSurface.PiecewiseCharge.Audit
