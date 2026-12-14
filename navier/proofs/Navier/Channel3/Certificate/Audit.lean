import Lean
import Navier.Channel3.Certificate.BoundsRegressions
import Navier.Channel3.Certificate.PressureRegressions
import Navier.Channel3.Certificate.WallRegressions
import Navier.Channel3.Certificate.StageRegressions
import Navier.Channel3.Certificate.TrajectoryRegressions
import Navier.Channel3.Certificate.TrajectoryFlowRegressions
import Navier.Channel3.Certificate.TrajectoryWitnessRegressions

/-! Exhaustive owned declaration/type/value inventory and focused source contacts.
The elaboration-time auditor is outside the logical roots. Topology contacts do
not authenticate a native nonlinear solver or rounded arithmetic. -/

namespace Navier.Channel3.Certificate.Audit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ (match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {})

private def kernelDeps (info : ConstantInfo) : NameSet :=
  typeValue info ++ (match info with
    -- Constructor types belong to the logical meaning of an inductive.
    | .inductInfo value => value.ctors.foldl (fun names ctor => names.insert ctor) {}
    | _ => {})

private partial def dependencyGraph (env : Environment) (pending : List Name)
    (seen : NameSet := {}) (graph : Std.HashMap Name (List Name) := {}) :
    Except String (NameSet × Std.HashMap Name (List Name)) :=
  match pending with
  | [] => .ok (seen, graph)
  | n :: rest =>
    if seen.contains n then dependencyGraph env rest seen graph
    else match env.checked.get.find? n with
      | none => .error s!"missing dependency {n}"
      | some info =>
        let direct := (kernelDeps info).toList
        dependencyGraph env (direct ++ rest) (seen.insert n) (graph.insert n direct)

private partial def reachableCached (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then reachableCached graph rest seen
    else match graph[n]? with
      | none => .error s!"missing cached dependency {n}"
      | some direct => reachableCached graph (direct ++ rest) (seen.insert n)

private def progress (phase : String) : CommandElabM Unit := do
  if (← liftIO (IO.getEnv "NAVIER_CHANNEL3_CERTIFICATE_PROGRESS")) == some "1" then
    liftIO (IO.eprintln s!"Channel3 certificate audit: {phase}")

syntax "#audit_channel3_certificate" : command

elab_rules : command
  | `(#audit_channel3_certificate) => do
    let env ← getEnv
    -- This accessor maps the entire import header; cache it before scanning
    -- constants so module ownership does not repeatedly rebuild that array.
    let moduleNames := env.header.moduleNames
    let modules : List String := [
      "Navier.Channel3.Certificate.Bilinear",
      "Navier.Channel3.Certificate.Strain",
      "Navier.Channel3.Certificate.Regressions",
      "Navier.Channel3.Certificate.StrainMatrix",
      "Navier.Channel3.Certificate.Gershgorin",
      "Navier.Channel3.Certificate.Counted",
      "Navier.Channel3.Certificate.BilinearBounds",
      "Navier.Channel3.Certificate.Variation",
      "Navier.Channel3.Certificate.MatrixEvaluation",
      "Navier.Channel3.Certificate.BoundsRegressions",
      "Navier.Channel3.Certificate.PressureCoordinates",
      "Navier.Channel3.Certificate.PathPoincare",
      "Navier.Channel3.Certificate.PressureGraph",
      "Navier.Channel3.Certificate.PressureGap",
      "Navier.Channel3.Certificate.Projection",
      "Navier.Channel3.Certificate.PressureEvaluation",
      "Navier.Channel3.Certificate.PressureFinite",
      "Navier.Channel3.Certificate.PressureRegressions",
      "Navier.Channel3.Certificate.WallOperators",
      "Navier.Channel3.Certificate.WallGap",
      "Navier.Channel3.Certificate.WallCommutator",
      "Navier.Channel3.Certificate.WallProjection",
      "Navier.Channel3.Certificate.WallFinite",
      "Navier.Channel3.Certificate.WallRegressions",
      "Navier.Channel3.Certificate.StageAlgebra",
      "Navier.Channel3.Certificate.StageResidual",
      "Navier.Channel3.Certificate.StageBall",
      "Navier.Channel3.Certificate.StageRoot",
      "Navier.Channel3.Certificate.StagePressure",
      "Navier.Channel3.Certificate.StageRegressions",
      "Navier.Channel3.Certificate.TrajectoryAlgebra",
      "Navier.Channel3.Certificate.TrajectoryRegressions",
      "Navier.Channel3.Certificate.TrajectoryPath",
      "Navier.Channel3.Certificate.TrajectorySlab",
      "Navier.Channel3.Certificate.TrajectoryJump",
      "Navier.Channel3.Certificate.TrajectoryFlowRegressions",
      "Navier.Channel3.Certificate.TrajectoryPolynomial",
      "Navier.Channel3.Certificate.TrajectoryHull",
      "Navier.Channel3.Certificate.TrajectoryWitnessRegressions"]
    progress "starting owned inventory"
    let owned := (env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains moduleNames[index.toNat]!.toString then some n else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty Channel3 inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    progress s!"{owned.length} owned declarations inventoried"
    let (all, graph) ← match dependencyGraph env owned with
      | .ok names => pure names
      | .error error => throwError error
    let mut expressionGraph : Std.HashMap Name (List Name) := {}
    let mut structuralEdges : Array Json := #[]
    for n in all.toList do
      let some info := env.checked.get.find? n | throwError "missing kernel declaration {n}"
      expressionGraph := expressionGraph.insert n (typeValue info).toList
      match info with
      | .inductInfo value => structuralEdges := structuralEdges.push (Json.mkObj [
          ("inductive", toJson n.toString), ("constructors", toJson (value.ctors.map Name.toString))])
      | _ => pure ()
    let expressionAll ← match reachableCached expressionGraph owned with
      | .ok names => pure names
      | .error error => throwError error
    progress s!"{expressionAll.size} expression dependencies; {all.size} kernel dependencies"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : Array String := #[]
    let mut opaqueRows : Array Json := #[]
    for n in all.toList do
      let some info := env.checked.get.find? n | throwError "missing reached declaration {n}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial logical dependency {n}"
      match info with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "nonstandard axiom {n}"
        axioms := axioms.push n.toString
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable {n}"
        opaqueRows := opaqueRows.push (Json.mkObj [("name", toJson n.toString), ("value_available", toJson true)])
      | _ => pure ()
    progress "all reached declarations checked"
    -- An axiom is reachable from a root exactly when the root is reachable
    -- from that axiom in the reversed graph. Three walks replace one per root.
    let mut reverseGraph : Std.HashMap Name (List Name) := {}
    for n in all.toList do reverseGraph := reverseGraph.insert n []
    for (n, direct) in graph.toList do
      for dependency in direct do
        let some incoming := reverseGraph[dependency]? | throwError "unreached dependency {dependency}"
        reverseGraph := reverseGraph.insert dependency (n :: incoming)
    let mut axiomRoots : List (Name × NameSet) := []
    for axiomName in allowed do
      if all.contains axiomName then
        let reached ← match reachableCached reverseGraph [axiomName] with
          | .ok names => pure names
          | .error error => throwError error
        axiomRoots := (axiomName, reached) :: axiomRoots
    progress "per-root axiom frontiers computed"
    let contacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.B, [`Navier.Channel3.Certificate.kernel,
        `Navier.Channel3.Certificate.cut,
        `Navier.Channel3.CenteredFlux.gather,
        `Navier.Channel3.CenteredSelectors.selected,
        `Navier.Channel3.CenteredSelectors.finite_exists,
        `NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary]),
      (`Navier.Channel3.Certificate.self_eq, [`Navier.Channel3.Certificate.B,
        `Navier.Channel3.CenteredTransport.convection,
        `Navier.Channel3.CenteredTransport.cutFlux]),
      (`Navier.Channel3.Certificate.add_left, [`Navier.Channel3.Certificate.B,
        `Navier.Channel3.Certificate.kernel,
        `Navier.Channel3.Certificate.cut]),
      (`Navier.Channel3.Certificate.add_right, [`Navier.Channel3.Certificate.B,
        `Navier.Channel3.Certificate.kernel,
        `Navier.Channel3.Certificate.cut]),
      (`Navier.Channel3.Certificate.polarized, [`Navier.Channel3.Certificate.scatter_polarized,
        `Navier.Channel3.Certificate.interior_polarized,
        `Navier.Channel3.Certificate.cut_polarized,
        `Navier.Channel3.CenteredTransport.scatter_pairing,
        `Navier.Channel3.CenteredFlux.gather_eq_scatter]),
      (`Navier.Channel3.Certificate.weighted_polarized, [`Navier.Channel3.Certificate.work,
        `Navier.Channel3.Certificate.polarized]),
      (`Navier.Channel3.Certificate.quadratic_increment, [`Navier.Channel3.Certificate.self_eq,
        `Navier.Channel3.Certificate.add_left,
        `Navier.Channel3.Certificate.add_right]),
      (`Navier.Channel3.Certificate.H_source, [`Navier.Channel3.Certificate.H,
        `Navier.Channel3.Certificate.edge_form_eq,
        `Navier.Channel3.Certificate.cut_form_eq,
        `Navier.Channel3.CenteredTransport.scatter_pairing,
        `Navier.Channel3.CenteredFlux.gather_eq_scatter]),
      (`Navier.Channel3.Certificate.H_uniform_tangential, [`Navier.Channel3.CenteredMomentum.component_momentum,
        `Navier.Channel3.CenteredMomentum.component_pairing,
        `Navier.Channel3.Certificate.uniformTangential]),
      (`Navier.Channel3.Certificate.strain, [`Navier.Channel3.Certificate.polarized,
        `Navier.Channel3.Certificate.self_work,
        `Navier.Channel3.CenteredDivergence.dual_divergence_zero,
        `Navier.Channel3.CenteredDivergence.dual_divergence,
        `Navier.Channel3.Certificate.H,
        `Navier.Channel3.Certificate.linearPart]),
      (`Navier.Channel3.Certificate.weighted_strain, [`Navier.Channel3.Certificate.strain,
        `Navier.Channel3.Certificate.work]),
      (`Navier.Channel3.Certificate.viscous_strain, [`Navier.Channel3.Certificate.strain,
        `Navier.Channel3.Gather.work,
        `Navier.Channel3.Gather.gather_eq_scatter,
        `Navier.Channel3.Viscosity.model]),
      (`Navier.Channel3.Certificate.Regressions.B_cast, [`Navier.Channel3.Certificate.B,
        `Navier.Channel3.Certificate.Regressions.value_cast,
        `Navier.Channel3.CenteredCoordinates.selected_description]),
      (`Navier.Channel3.Certificate.Regressions.thin_one_horizontal, [`Navier.Channel3.Certificate.Regressions.B_cast,
        `Navier.Channel3.Certificate.Regressions.thin_one_numbers]),
      (`Navier.Channel3.Certificate.Regressions.thin_two_cut_records, [`Navier.Channel3.CenteredSourceRegressions.thin_two_distinct_cuts,
        `Navier.Channel3.Certificate.Regressions.value_cast]),
      (`Navier.Channel3.Certificate.Regressions.direction_solenoidal, [`Navier.Channel3.CenteredRegressionEvaluation.divergence_cast,
        `Navier.Channel3.Certificate.Regressions.shear_numbers]),
      (`Navier.Channel3.Certificate.Regressions.divergence_term_necessary, [`Navier.Channel3.Certificate.Regressions.linear_pair_value,
        `Navier.Channel3.Certificate.Regressions.H_zero,
        `Navier.Channel3.Certificate.Regressions.pair_cast]),
      (`Navier.Channel3.Certificate.Regressions.candidate_not_solenoidal, [`Navier.Channel3.CenteredRegressionEvaluation.divergence_cast,
        `Navier.Channel3.Certificate.Regressions.shear_numbers]),
      (`Navier.Channel3.Certificate.Regressions.large_uniform_candidate, [`Navier.Channel3.Certificate.Regressions.H_cast,
        `Navier.Channel3.Certificate.Regressions.large_uniform_number,
        `Navier.Channel3.CenteredRegressionEvaluation.convection_cast,
        `Navier.Channel3.CenteredCutRegressions.actual_divergence_zero]),
      (`Navier.Channel3.Certificate.Regressions.volume_is_explicit, [`Navier.Channel3.Certificate.Regressions.linear_pair_value,
        `Navier.Channel3.Certificate.Regressions.H_zero,
        `Navier.Channel3.Certificate.work])]
    let extraContacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.strain_matrix_form, [`Navier.Channel3.Certificate.H_source,
        `Navier.Channel3.Certificate.strainMatrix, `Navier.Channel3.Certificate.quadratic_link,
        `Navier.Channel3.Certificate.quadratic_cut,
        `NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary]),
      (`Navier.Channel3.Certificate.strain_lower, [`Navier.Channel3.Certificate.quadratic_row_bound,
        `Navier.Channel3.Certificate.off_quadratic_lower, `Navier.Channel3.Certificate.young_lower,
        `Navier.Channel3.Certificate.strain_matrix_form]),
      (`Navier.Channel3.Certificate.streaming_strain_lower, [`Navier.Channel3.Certificate.penalty_le_streaming,
        `Navier.Channel3.Certificate.off_entry_bound, `Navier.Channel3.Certificate.cut_matrix_off,
        `Navier.Channel3.Certificate.strain_matrix_form]),
      (`Navier.Channel3.Certificate.streaming_penalty_local, [`Navier.Channel3.Certificate.off_mass_local,
        `Navier.Channel3.Certificate.link_outside, `Navier.Channel3.Certificate.linkSupport,
        `Navier.Channel3.Certificate.streamingPenalty]),
      (`Navier.Channel3.Certificate.uniform_gamma_zero, [`Navier.Channel3.Certificate.uniform_strain_matrix,
        `Navier.Channel3.Certificate.uniform_link_matrix, `Navier.Channel3.Certificate.uniform_cut_matrix,
        `Navier.Channel3.CenteredSelectors.selected_components, `Navier.Channel3.CenteredSelectors.selected_cut_meaning]),
      (`Navier.Channel3.Certificate.side_from_selected, [`Navier.Channel3.Certificate.side_source,
        `Navier.Channel3.CenteredSelectors.selected_of_neighbor,
        `Navier.Channel3.CenteredSelectors.selected_interior_meaning]),
      (`Navier.Channel3.Certificate.bilinear_squared, [`Navier.Channel3.Certificate.side_square_point,
        `Navier.Channel3.Certificate.optional_square_sum, `Navier.Channel3.Gather.forward_iff_backward,
        `Navier.Channel3.CenteredSelectors.selected_components, `Navier.Channel3.Certificate.thin_no_normal,
        `NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary]),
      (`Navier.Channel3.Certificate.bilinear_norm, [`Navier.Channel3.Certificate.bilinear_squared,
        `Navier.Channel3.Certificate.countedNorm, `Navier.Channel3.Certificate.squaredNorm,
        `Navier.Channel3.Certificate.activeCoefficient]),
      (`Navier.Channel3.Certificate.linear_variation_bound, [`Navier.Channel3.Certificate.linear_part_variation,
        `Navier.Channel3.Certificate.bilinear_norm]),
      (`Navier.Channel3.Certificate.symmetric_variation_bound, [`Navier.Channel3.Certificate.strain_solenoidal,
        `Navier.Channel3.Certificate.linear_part_variation, `Navier.Channel3.Certificate.strain_absolute_bound]),
      (`Navier.Channel3.Certificate.volume_bilinear_bound, [`Navier.Channel3.Certificate.volumeNorm,
        `Navier.Channel3.Certificate.bilinear_norm]),
      (`Navier.Channel3.Certificate.MatrixEvaluation.matrix_cast, [`Navier.Channel3.Certificate.strainMatrix,
        `Navier.Channel3.CenteredCoordinates.selected_description,
        `Navier.Channel3.Certificate.MatrixEvaluation.qMatrix]),
      (`Navier.Channel3.Certificate.BoundsRegressions.small_constructor, [`Navier.Channel3.layout_new_spec,
        `Navier.Channel3.integer_layout_unique, `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.new]),
      (`Navier.Channel3.Certificate.BoundsRegressions.row_penalty_control, [`Navier.Channel3.Certificate.BoundsRegressions.penalty_cast,
        `Navier.Channel3.Certificate.MatrixEvaluation.matrix_cast, `Navier.Channel3.Certificate.BoundsRegressions.sparse_numbers]),
      (`Navier.Channel3.Certificate.BoundsRegressions.all_nine_active, [`Navier.Channel3.Certificate.Regressions.value_cast,
        `Navier.Channel3.CenteredCoordinates.selected_description,
        `Navier.Channel3.Certificate.BoundsRegressions.nine_positive_numbers]),
      (`Navier.Channel3.Certificate.BoundsRegressions.all_axis_counted_control, [`Navier.Channel3.Certificate.BoundsRegressions.norm_numbers,
        `Navier.Channel3.Certificate.BoundsRegressions.bilinear_squared_cast,
        `Navier.Channel3.CenteredRegressionEvaluation.divergence_cast]),
      (`Navier.Channel3.Certificate.BoundsRegressions.nonzero_strain_control, [`Navier.Channel3.Certificate.MatrixEvaluation.matrix_cast,
        `Navier.Channel3.Certificate.Regressions.H_cast, `Navier.Channel3.Certificate.BoundsRegressions.sparse_numbers]),
      (`Navier.Channel3.Certificate.BoundsRegressions.signed_cut_control, [`Navier.Channel3.Certificate.BoundsRegressions.signed_numbers,
        `Navier.Channel3.Certificate.MatrixEvaluation.cut_cast, `Navier.Channel3.CenteredSourceRegressions.thin_two_distinct_cuts]),
      (`Navier.Channel3.Certificate.BoundsRegressions.uniform_gamma_control, [`Navier.Channel3.Certificate.BoundsRegressions.uniform_numbers,
        `Navier.Channel3.Certificate.MatrixEvaluation.link_cast, `Navier.Channel3.Certificate.MatrixEvaluation.cut_cast,
        `Navier.Channel3.Certificate.Regressions.H_cast,
        `Navier.Channel3.CenteredRegressionEvaluation.convection_cast])]
    let pressureContacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.PressureCoordinates.flatten_source, [`Navier.Channel3.cell_index_spec,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.cell_index]),
      (`Navier.Channel3.Certificate.PressureCoordinates.normal_axis_tail, [`Navier.Channel3.face_y_spec,
        `Navier.Channel3.FaceTable.decoded_eq_of_source,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face]),
      (`Navier.Channel3.Certificate.PressureGraph.connected, [`Navier.Channel3.Certificate.PressureCoordinates.faceX_head,
        `Navier.Channel3.Certificate.PressureCoordinates.normal_head, `Navier.Channel3.Certificate.PressureCoordinates.faceZ_head,
        `Navier.Channel3.CenteredIncidence.finite_head_point,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face]),
      (`Navier.Channel3.Certificate.PressureGraph.gradient_kernel, [`Navier.Channel3.Certificate.PressureGraph.connected,
        `Navier.Channel3.FaceTable.model]),
      (`Navier.Channel3.Certificate.PressureGraph.laplacian_kernel, [`Navier.Channel3.Certificate.PressureGraph.gradient_kernel,
        `Navier.Semantics.CartesianProjection.Model.laplacian_energy]),
      (`Navier.Channel3.Certificate.PressureGraph.poissonEquiv, [`Navier.Channel3.Certificate.PressureGraph.meanZeroL_injective,
        `Navier.Channel3.Certificate.PressureGraph.laplacian_kernel]),
      (`Navier.Channel3.Certificate.PressureGraph.L_Lplus, [`Navier.Channel3.Certificate.PressureGraph.poissonEquiv,
        `Navier.Channel3.Certificate.PressureGraph.Lplus, `Navier.Channel3.Certificate.PressureGraph.center]),
      (`Navier.Channel3.Certificate.PressureGraph.range_divergence, [`Navier.Channel3.Certificate.PressureGraph.L_Lplus,
        `Navier.Channel3.FaceTable.divergence_total]),
      (`Navier.Channel3.Certificate.PressureGraph.solenoidal_finrank, [`Navier.Channel3.Certificate.PressureGraph.range_divergence,
        `Navier.Channel3.Certificate.PressureGraph.divergence_rank, `Navier.Channel3.Certificate.PressureGraph.S]),
      (`Navier.Channel3.Certificate.PathPoincare.poincare, [`Navier.Semantics.CyclicPoincare.poincare,
        `Navier.Channel3.Certificate.PathPoincare.reflected_variance, `Navier.Channel3.Certificate.PathPoincare.reflected_energy]),
      (`Navier.Channel3.Certificate.PressureGap.gradient_energy_product, [`Navier.Channel3.Certificate.PressureCoordinates.face_sum,
        `Navier.Channel3.Certificate.PressureGap.gradientX, `Navier.Channel3.Certificate.PressureGap.gradientY,
        `Navier.Channel3.Certificate.PressureGap.gradientZ, `Navier.Channel3.Certificate.PressureGap.path_sum]),
      (`Navier.Channel3.Certificate.PressureGap.mean_zero_coercivity, [`Navier.Semantics.ProductPoincare.weighted_three_factor,
        `Navier.Semantics.CyclicPoincare.poincare, `Navier.Channel3.Certificate.PathPoincare.poincare,
        `Navier.Channel3.Certificate.PressureGap.gradient_energy_product, `Navier.Channel3.Certificate.PressureGap.ell]),
      (`Navier.Channel3.Certificate.Projection.P_source_solenoidal, [`Navier.Channel3.Certificate.Projection.divergence_Q,
        `Navier.Channel3.Certificate.PressureGraph.L_Lplus, `Navier.Channel3.Certificate.PressureGraph.SourceSolenoidal]),
      (`Navier.Channel3.Certificate.Projection.projected_strain, [`Navier.Channel3.Certificate.strain,
        `Navier.Channel3.Certificate.Projection.P_source_solenoidal]),
      (`Navier.Channel3.Certificate.Projection.Q_self_adjoint, [`Navier.Channel3.Certificate.Projection.orthogonal,
        `Navier.Channel3.FaceTable.adjoint]),
      (`Navier.Channel3.Certificate.Projection.pythagoras, [`Navier.Channel3.Certificate.Projection.orthogonal,
        `Navier.Channel3.Certificate.squared_add]),
      (`Navier.Channel3.Certificate.Projection.continuity_lift_squared, [`Navier.Channel3.Certificate.PressureGap.mean_zero_coercivity,
        `Navier.Channel3.Certificate.Projection.lifting_energy, `Navier.Channel3.Certificate.PressureGraph.Lplus_meanZero]),
      (`Navier.Channel3.Certificate.Projection.lifting_radius, [`Navier.Channel3.Certificate.Projection.continuity_lift_squared,
        `Navier.Channel3.Certificate.countedNorm]),
      (`Navier.Channel3.Certificate.Projection.minimum_norm, [`Navier.Channel3.Certificate.Projection.minimum_norm_squared,
        `Navier.Channel3.Certificate.Projection.solenoidal_gradient_orthogonal,
        `Navier.Channel3.FaceTable.adjoint]),
      (`Navier.Channel3.Certificate.PressureEvaluation.gradient_cast, [`Navier.Channel3.CenteredRegressionEvaluation.head_description,
        `Navier.Channel3.FaceTable.block_description,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face]),
      (`Navier.Channel3.Certificate.PressureRegressions.manufactured_source_split, [`Navier.Channel3.Certificate.PressureFinite.source_rows,
        `Navier.Channel3.Certificate.PressureFinite.candidate_rows, `Navier.Channel3.CenteredRegressionEvaluation.divergence_cast,
        `Navier.Channel3.Certificate.PressureEvaluation.laplacian_cast]),
      (`Navier.Channel3.Certificate.PressureRegressions.projection_signs, [`Navier.Channel3.Certificate.PressureRegressions.inverse_manufactured,
        `Navier.Channel3.Certificate.PressureFinite.centered_numbers, `Navier.Channel3.Certificate.PressureRegressions.manufactured_source_split]),
      (`Navier.Channel3.Certificate.PressureRegressions.raw_noncubic_axes_and_seams, [`Navier.Channel3.Certificate.PressureFinite.noncubic_samples,
        `Navier.Channel3.Certificate.PressureEvaluation.gradient_cast, `Navier.Channel3.Certificate.PressureEvaluation.laplacian_cast]),
      (`Navier.Channel3.Certificate.PressureRegressions.zero_X_null_mode, [`Navier.Channel3.Certificate.PressureFinite.zero_coefficient_rows,
        `Navier.Channel3.Certificate.PressureEvaluation.gradient_cast]),
      (`Navier.Channel3.Certificate.PressureRegressions.zero_Y_null_mode, [`Navier.Channel3.Certificate.PressureFinite.zero_coefficient_rows,
        `Navier.Channel3.Certificate.PressureEvaluation.gradient_cast])]
    let pressureControls : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.PressureFinite.constructor, [`Navier.Channel3.layout_new_spec,
        `Navier.Channel3.integer_layout_unique, `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.new]),
      (`Navier.Channel3.Certificate.PressureRegressions.lifting_energy_control, [`Navier.Channel3.Certificate.PressureRegressions.inverse_manufactured,
        `Navier.Channel3.Certificate.PressureFinite.gradient_numbers, `Navier.Channel3.Certificate.PressureFinite.centered_numbers,
        `Navier.Channel3.Certificate.PressureFinite.energy_numbers])]
    let wallContacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.WallOperators.viscous_row, [`Navier.Channel3.Gather.gather_eq_scatter,
        `Navier.Channel3.Viscosity.model]),
      (`Navier.Channel3.Certificate.WallOperators.wall_contact, [`Navier.Channel3.Certificate.WallOperators.wall_factor_source,
        `Navier.Channel3.Viscosity.wall_source,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall]),
      (`Navier.Channel3.Certificate.WallOperators.component_row, [`Navier.Channel3.Certificate.WallOperators.raw_component,
        `Navier.Channel3.Certificate.WallOperators.raw_source, `Navier.Channel3.Certificate.WallOperators.componentFace,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor]),
      (`Navier.Channel3.Certificate.WallOperators.pressureRateMap, [`Navier.Channel3.Certificate.WallOperators.faceRateMap,
        `Navier.Channel3.FaceTable.model]),
      (`Navier.Channel3.Certificate.WallGap.tangential_gap, [`Navier.Channel3.Certificate.WallGap.odd_edge_energy,
        `Navier.Channel3.Certificate.WallGap.odd_squared, `Navier.Semantics.CyclicPoincare.poincare_of_sum_eq_zero]),
      (`Navier.Channel3.Certificate.WallGap.normal_gap, [`Navier.Channel3.Certificate.PathPoincare.poincare,
        `Navier.Channel3.Certificate.WallGap.line_adjoint, `Navier.Channel3.Certificate.WallGap.normal_energy]),
      (`Navier.Channel3.Certificate.WallGap.coercivity, [`Navier.Channel3.Certificate.WallGap.vertical_lower,
        `Navier.Channel3.Certificate.WallOperators.viscous_energy]),
      (`Navier.Channel3.Certificate.WallGap.vertical_centered_norm, [`Navier.Channel3.Certificate.WallGap.centered_norm_squared,
        `Navier.Channel3.Certificate.WallGap.vertical_lower, `Navier.Channel3.Certificate.WallGap.vertical_upper,
        `Navier.Channel3.Certificate.WallOperators.viscous_symmetric]),
      (`Navier.Channel3.Certificate.WallGap.viscous_norm, [`Navier.Channel3.Certificate.WallGap.positive_norm_squared,
        `Navier.Channel3.Certificate.WallGap.viscous_upper, `Navier.Channel3.Certificate.WallOperators.component_row]),
      (`Navier.Channel3.Certificate.WallCommutator.pressure_row, [`Navier.Channel3.Certificate.WallCommutator.divergence_row,
        `Navier.Channel3.Certificate.WallCommutator.gradient_valueX,
        `Navier.Channel3.Certificate.WallCommutator.gradient_valueY,
        `Navier.Channel3.Certificate.WallCommutator.gradient_valueZ]),
      (`Navier.Channel3.Certificate.WallCommutator.commutator, [`Navier.Channel3.Certificate.WallCommutator.fields_viscous,
        `Navier.Channel3.Certificate.WallCommutator.raw_commutator,
        `Navier.Channel3.Certificate.WallCommutator.divergence_fields,
        `Navier.Channel3.Certificate.WallCommutator.pressure_row,
        `Navier.Channel3.Certificate.WallCommutator.horizontal_fields,
        `Navier.Channel3.Certificate.WallCommutator.wall_selector_row]),
      (`Navier.Channel3.Certificate.WallCommutator.thin_selector, [`Navier.Channel3.Certificate.WallCommutator.wall_selector_row,
        `Navier.Channel3.Certificate.WallOperators.wallRow]),
      (`Navier.Channel3.Certificate.WallProjection.Q_viscous_P_bound, [`Navier.Channel3.Certificate.WallProjection.Q_horizontal_P,
        `Navier.Channel3.Certificate.WallGap.vertical_centered_norm,
        `Navier.Channel3.Certificate.Projection.Q_P_zero,
        `Navier.Channel3.Certificate.WallCommutator.horizontal_closed]),
      (`Navier.Channel3.Certificate.WallProjection.P_viscous_Q_bound, [`Navier.Channel3.Certificate.WallProjection.reverse_cross_zero,
        `Navier.Channel3.Certificate.WallGap.vertical_centered_norm,
        `Navier.Channel3.Certificate.Projection.P_Q_zero,
        `Navier.Channel3.Certificate.WallOperators.viscous_symmetric]),
      (`Navier.Channel3.Certificate.WallRegressions.source_noncommutation, [`Navier.Channel3.Certificate.WallFinite.counter_rows,
        `Navier.Channel3.Certificate.WallFinite.counter_numbers,
        `Navier.Channel3.Certificate.WallRegressions.positive_cast,
        `Navier.Channel3.CenteredRegressionEvaluation.divergence_cast]),
      (`Navier.Channel3.Certificate.WallRegressions.all_nine_source, [`Navier.Channel3.Certificate.WallFinite.all_nine_numbers,
        `Navier.Channel3.CenteredRegressionEvaluation.forward_jump_cast,
        `Navier.Channel3.CenteredRegressionEvaluation.backward_jump_cast]),
      (`Navier.Channel3.Certificate.WallRegressions.raw_pressure_weight_control,
        [`Navier.Channel3.Certificate.WallRegressions.pressure_cast,
        `Navier.Channel3.Certificate.WallFinite.thin_two_rows]),
      (`Navier.Channel3.Certificate.WallRegressions.raw_complete_noncubic,
        [`Navier.Channel3.Certificate.WallFinite.complete_rows,
        `Navier.Channel3.Certificate.WallRegressions.positive_cast]),
      (`Navier.Channel3.Certificate.WallRegressions.raw_complete_thin,
        [`Navier.Channel3.Certificate.WallFinite.complete_rows,
        `Navier.Channel3.Certificate.WallRegressions.positive_cast])]
    let stageContacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.StageAlgebra.decode_closed,
        [`Navier.Channel3.Certificate.StageAlgebra.solenoidal_iff,
        `Navier.Channel3.Certificate.PressureGraph.SourceSolenoidal,
        `Navier.Channel3.Certificate.PressureGraph.divergenceMap]),
      (`Navier.Channel3.Certificate.StageAlgebra.time_coercivity,
        [`Navier.Channel3.Certificate.StageAlgebra.radau_time_density,
        `Navier.Channel3.Certificate.StageAlgebra.radau_time_first,
        `Navier.Channel3.Certificate.StageAlgebra.radau_time_second]),
      (`Navier.Channel3.Certificate.StageResidual.be_residual_contact,
        [`Navier.Channel3.CenteredStokes.residual, `Navier.Channel3.Certificate.StageAlgebra.be_derivative,
        `Navier.Channel3.Certificate.WallOperators.viscous_row]),
      (`Navier.Channel3.Certificate.StageResidual.radau_residual_contact,
        [`Navier.Channel3.CenteredStokes.radauResidual, `Navier.Channel3.Certificate.StageAlgebra.radau_derivative,
        `Navier.Channel3.RadauWork.derivative]),
      (`Navier.Channel3.Certificate.StageResidual.scaled_eq,
        [`Navier.Channel3.Certificate.StageResidual.numerator_derivative,
        `Navier.Channel3.Certificate.StageResidual.residual,
        `Navier.Channel3.Certificate.StageResidual.scaledResidual]),
      (`Navier.Channel3.Certificate.StageResidual.projected_residual_bound,
        [`Navier.Channel3.Certificate.StageResidual.projected_repair_identity,
        `Navier.Channel3.Certificate.StageResidual.convection_repair,
        `Navier.Channel3.Certificate.Projection.continuity_lift_squared,
        `Navier.Channel3.Certificate.WallProjection.P_viscous_Q_bound]),
      (`Navier.Channel3.Certificate.StageResidual.center_coercivity,
        [`Navier.Channel3.Certificate.StageResidual.point_strain_lower,
        `Navier.Channel3.Certificate.streaming_strain_lower,
        `Navier.Channel3.Certificate.strain_solenoidal,
        `Navier.Channel3.Certificate.WallGap.coercivity,
        `Navier.Channel3.Certificate.StageAlgebra.time_coercivity]),
      (`Navier.Channel3.Certificate.StageResidual.radial_identity,
        [`Navier.Channel3.Certificate.StageResidual.bare_increment,
        `Navier.Channel3.Certificate.StageResidual.stage_self_zero,
        `Navier.Channel3.Certificate.exact_increment,
        `Navier.Channel3.Certificate.self_solenoidal]),
      (`Navier.Channel3.Certificate.StageRoot.midpoint_strong,
        [`Navier.Channel3.Certificate.StageRoot.bare_midpoint,
        `Navier.Channel3.Certificate.StageRoot.nonlinear_work_lower,
        `Navier.Channel3.Certificate.StageResidual.center_coercivity,
        `Navier.Channel3.Certificate.strain_absolute_bound]),
      (`Navier.Channel3.Certificate.StageRoot.local_lipschitz,
        [`Navier.Channel3.Certificate.bilinear_norm,
        `Navier.Channel3.Certificate.WallGap.viscous_norm,
        `Navier.Channel3.Certificate.StageAlgebra.time_norm]),
      (`Navier.Channel3.Certificate.StageBall.exists_zero_strict_ball,
        [`Navier.Channel3.Certificate.StageBall.projection_nonexpansive,
        `Navier.Channel3.Certificate.StageBall.projection_optimal,
        `ContractingWith.exists_fixedPoint,
        `exists_norm_eq_iInf_of_complete_convex]),
      (`Navier.Channel3.Certificate.StageRoot.exists_unique_strict,
        [`Navier.Channel3.Certificate.StageBall.exists_zero_strict_ball,
        `Navier.Channel3.Certificate.StageResidual.radial_bound,
        `Navier.Channel3.Certificate.StageRoot.midpoint_strong,
        `Navier.Channel3.Certificate.StageRoot.local_lipschitz,
        `Navier.Channel3.Certificate.StageRoot.all_root_trap]),
      (`Navier.Channel3.Certificate.StagePressure.reconstructed_gradient,
        [`Navier.Channel3.Certificate.PressureGraph.Lplus,
        `Navier.Channel3.Certificate.Projection.Q,
        `Navier.Channel3.Certificate.StagePressure.anchor_gradient]),
      (`Navier.Channel3.Certificate.StagePressure.pressure_equation,
        [`Navier.Channel3.Certificate.StagePressure.reconstructed_poisson,
        `Navier.Channel3.Certificate.StagePressure.derivative_divergence,
        `Navier.Channel3.Certificate.StageAlgebra.sourceTerm]),
      (`Navier.Channel3.Certificate.StagePressure.radau_source_divergence,
        [`Navier.Channel3.Certificate.StagePressure.derivative_divergence,
        `Navier.Channel3.Certificate.StageAlgebra.sourceTerm,
        `Navier.Channel3.Certificate.PressureGraph.divergenceMap]),
      (`Navier.Channel3.Certificate.StagePressure.full_repair_bound,
        [`Navier.Channel3.Certificate.StagePressure.full_repair_identity,
        `Navier.Channel3.Certificate.StagePressure.temporal_repair_bound,
        `Navier.Channel3.Certificate.WallGap.viscous_norm]),
      (`Navier.Channel3.Certificate.StagePressure.pressure_gradient_radius,
        [`Navier.Channel3.Certificate.StagePressure.full_repair_bound,
        `Navier.Channel3.Certificate.StagePressure.Q_time_closed,
        `Navier.Channel3.Certificate.StagePressure.Q_viscous_closed,
        `Navier.Channel3.Certificate.WallProjection.Q_viscous_P_bound,
        `Navier.Channel3.Certificate.StagePressure.nonlinear_increment_bound]),
      (`Navier.Channel3.Certificate.StagePressure.pressure_radii,
        [`Navier.Channel3.Certificate.StagePressure.pressure_gradient_radius,
        `Navier.Channel3.Certificate.PressureGap.centered_coercivity,
        `Navier.Semantics.PressureBounds.squareSum_reanchor_le,
        `Navier.Semantics.PressureBounds.pointwise_reanchor_sq_le]),
      (`Navier.Channel3.Certificate.StagePressure.strict_certificate,
        [`Navier.Channel3.Certificate.StageRoot.exists_unique_strict,
        `Navier.Channel3.Certificate.StagePressure.reconstructed_solves,
        `Navier.Channel3.Certificate.StagePressure.velocity_radius,
        `Navier.Channel3.Certificate.StagePressure.pressure_radii]),
      (`Navier.Channel3.Certificate.StageRegressions.original_radau_equations,
        [`Navier.Channel3.Certificate.StageResidual.residual,
        `Navier.Channel3.Certificate.StageRegressions.source_convection_zero,
        `Navier.Channel3.CenteredRegressionEvaluation.convection_cast,
        `Navier.Channel3.Certificate.PressureGraph.gradientMap]),
      (`Navier.Channel3.Certificate.StageRegressions.original_source_nonzero,
        [`Navier.Channel3.Certificate.PressureRegressions.raw_noncubic_axes_and_seams,
        `Navier.Channel3.Certificate.PressureEvaluation.laplacian_cast]),
      (`Navier.Channel3.Certificate.StageRegressions.unsolved_distinct_original_forces,
        [`Navier.Channel3.Certificate.StageResidual.scaledResidual,
        `Navier.Channel3.Certificate.StageResidual.residual,
        `Navier.Channel3.RadauWork.numerator,
        `Navier.Channel3.Certificate.StageRegressions.originalForces])]
    let trajectoryContacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.field_source,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.field,
        `Navier.Channel3.Viscosity.model, `Navier.Channel3.Gather.gather,
        `Navier.Channel3.Certificate.WallOperators.viscous_row,
        `Navier.Channel3.CenteredTransport.convection]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.relative_work,
        [`Navier.Channel3.Certificate.exact_increment, `Navier.Channel3.Certificate.self_solenoidal,
        `Navier.Channel3.Certificate.strain_solenoidal,
        `Navier.Channel3.Certificate.Projection.P_self_adjoint,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.field]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.relative_rate,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.relative_work,
        `Navier.Channel3.Certificate.streaming_strain_lower,
        `Navier.Channel3.Certificate.WallGap.coercivity]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.relative_rate_volume,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.relative_rate,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.volume_squared,
        `Navier.Channel3.Certificate.volumeNorm]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.repair_identity,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.rawResidual,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.repairedResidual,
        `Navier.Channel3.Certificate.WallOperators.viscousMap]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.repair_bound,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.repair_identity,
        `Navier.Channel3.Certificate.WallProjection.P_viscous_Q_bound,
        `Navier.Channel3.Certificate.StageResidual.convection_repair]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.repair_from_divergence,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.lift_from_divergence,
        `Navier.Channel3.Certificate.Projection.continuity_lift_squared,
        `Navier.Channel3.Certificate.PressureGraph.divergenceMap]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.repaired_strain,
        [`Navier.Channel3.Certificate.StageResidual.point_strain_lower,
        `Navier.Channel3.Certificate.streaming_strain_lower,
        `Navier.Channel3.Certificate.H]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.repaired_rate,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.relative_work,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.repaired_strain,
        `Navier.Channel3.Certificate.WallGap.coercivity]),
      (`Navier.Channel3.Certificate.TrajectoryAlgebra.retained_divergence,
        [`Navier.Channel3.Certificate.Projection.divergence_P,
        `Navier.Channel3.Certificate.Projection.divergence_Q,
        `Navier.Channel3.Certificate.PressureGraph.divergenceMap]),
      (`Navier.Channel3.Certificate.TrajectoryRegressions.cubic_cancellation,
        [`Navier.Channel3.Certificate.TrajectoryRegressions.cubic_numbers,
        `Navier.Channel3.CenteredRegressionEvaluation.work_cast,
        `Navier.Channel3.CenteredCutRegressions.actual_divergence_zero]),
      (`Navier.Channel3.Certificate.TrajectoryRegressions.zero_strain_positive_wall_work,
        [`Navier.Channel3.Certificate.TrajectoryRegressions.cubic_numbers,
        `Navier.Channel3.Certificate.Regressions.H_cast,
        `Navier.Channel3.Certificate.WallRegressions.positive_cast]),
      (`Navier.Channel3.Certificate.TrajectoryRegressions.divergent_center_misuse,
        [`Navier.Channel3.Certificate.TrajectoryRegressions.divergent_numbers,
        `Navier.Channel3.CenteredRegressionEvaluation.convection_cast,
        `Navier.Channel3.CenteredRegressionEvaluation.divergence_cast]),
      (`Navier.Channel3.Certificate.TrajectoryRegressions.viscous_repair_sign,
        [`Navier.Channel3.Certificate.TrajectoryRegressions.repair_numbers,
        `Navier.Channel3.Certificate.WallRegressions.positive_cast,
        `Navier.Channel3.Certificate.PressureEvaluation.gradient_cast]),
      (`Navier.Channel3.Certificate.TrajectoryRegressions.adverse_source_strain,
        [`Navier.Channel3.Certificate.TrajectoryRegressions.adverse_numbers,
        `Navier.Channel3.Certificate.Regressions.pair_cast,
        `Navier.Channel3.Certificate.WallRegressions.positive_cast,
        `Navier.Channel3.CenteredRegressionEvaluation.divergence_cast]),
      (`Navier.Channel3.Certificate.TrajectoryRegressions.uniform_all_directions,
        [`Navier.Channel3.Certificate.TrajectoryRegressions.uniform_links_zero,
        `Navier.Channel3.Certificate.TrajectoryRegressions.uniform_cuts_zero,
        `Navier.Channel3.CenteredSelectors.selected_components,
        `Navier.Channel3.CenteredSelectors.selected_cut_meaning,
        `Navier.Channel3.Certificate.strain_matrix_form])]
    let flowContacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.TrajectoryPath.pack_norm,
        [`Navier.Channel3.Certificate.TrajectoryPath.pack_squared,
        `Navier.Channel3.Certificate.counted_squared]),
      (`Navier.Channel3.Certificate.TrajectoryPath.projected_derivative,
        [`Navier.Channel3.Certificate.TrajectoryPath.projection,
        `Navier.Channel3.Certificate.Projection.P]),
      (`Navier.Channel3.Certificate.TrajectoryPath.norm_derivative_of_nonzero,
        [`Navier.Channel3.Certificate.TrajectoryPath.squared_derivative,
        `Navier.Channel3.Certificate.countedNorm]),
      (`Navier.Channel3.Certificate.TrajectorySlab.residual_bound,
        [`Navier.Channel3.Certificate.TrajectoryAlgebra.repair_from_divergence,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.rawResidual]),
      (`Navier.Channel3.Certificate.TrajectorySlab.error_equation,
        [`Navier.Channel3.Certificate.TrajectorySlab.force_difference,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.repairedResidual]),
      (`Navier.Channel3.Certificate.TrajectorySlab.error_work,
        [`Navier.Channel3.Certificate.TrajectorySlab.error_equation,
        `Navier.Channel3.Certificate.TrajectorySlab.residual_bound,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.repaired_rate]),
      (`Navier.Channel3.Certificate.TrajectorySlab.zero_error_dot,
        [`Navier.Channel3.Certificate.TrajectorySlab.error_equation,
        `Navier.Channel3.Certificate.TrajectorySlab.residual_bound]),
      (`Navier.Channel3.Certificate.TrajectorySlab.error_norm_liminf,
        [`Navier.Channel3.Certificate.TrajectorySlab.zero_error_dot,
        `Navier.Channel3.Certificate.TrajectorySlab.error_work,
        `Navier.Channel3.Certificate.TrajectoryPath.norm_derivative_of_nonzero,
        `Navier.Channel3.Certificate.TrajectoryPath.packed_derivative]),
      (`Navier.Channel3.Certificate.TrajectorySlab.slab_radius,
        [`Navier.Channel3.Certificate.TrajectorySlab.error_norm_liminf,
        `le_gronwallBound_of_liminf_deriv_right_le,
        `Navier.Channel3.Certificate.TrajectorySlab.Reference.derivative,
        `Navier.Channel3.Certificate.TrajectorySlab.Bounds.raw]),
      (`Navier.Channel3.Certificate.TrajectorySlab.raw_radius,
        [`Navier.Channel3.Certificate.TrajectorySlab.slab_radius,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.lift_from_divergence]),
      (`Navier.Channel3.Certificate.TrajectorySlab.initial_projection_bound,
        [`Navier.Channel3.Certificate.Projection.P_solenoidal,
        `Navier.Channel3.Certificate.Projection.P_nonincreasing]),
      (`Navier.Channel3.Certificate.TrajectorySlab.initial_mismatch_split,
        [`Navier.Channel3.Certificate.Projection.pythagoras,
        `Navier.Channel3.Certificate.Projection.Q_solenoidal]),
      (`Navier.Channel3.Certificate.TrajectoryJump.two_slab_radius,
        [`Navier.Channel3.Certificate.TrajectorySlab.slab_radius,
        `Navier.Channel3.Certificate.TrajectoryJump.retained_jump,
        `Navier.Channel3.Certificate.TrajectoryJump.restrict_reference]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.decaying_reference,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.decaying_derivative,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.mode_convection,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.mode_viscous,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.thin_numbers]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.decaying_slab_consumer,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.decaying_reference,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.zeroBounds,
        `Navier.Channel3.Certificate.TrajectorySlab.slab_radius]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.retained_two_slab_consumer,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.steady_reference,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.constantBounds,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.retained_displacement,
        `Navier.Channel3.Certificate.TrajectoryJump.two_slab_radius]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.zero_error_forced_separation,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.mode_field,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.mode_nonzero]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.forced_reference,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.forced_derivative,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.mode_closed]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.raw_initial_projection_is_not_equality,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.initial_numbers,
        `Navier.Channel3.Certificate.PressureEvaluation.gradient_cast,
        `Navier.Channel3.Certificate.PressureEvaluation.face_squared_cast]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.quadratic_between_node_peak,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.node_numbers,
        `Navier.Channel3.Certificate.TrajectoryPath.quadratic,
        `Navier.Channel3.CenteredRegressionEvaluation.convection_cast]),
      (`Navier.Channel3.Certificate.TrajectoryFlowRegressions.hidden_source_force,
        [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.hiddenForce,
        `Navier.Channel3.Certificate.Projection.P_solenoidal,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.mode_nonzero])]
    let witnessContacts : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.TrajectoryPolynomial.quadratic_controls,
        [`Navier.Channel3.Certificate.TrajectoryPath.quadratic,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.controls]),
      (`Navier.Channel3.Certificate.TrajectoryPolynomial.quadratic_derivative_controls,
        [`Navier.Channel3.Certificate.TrajectoryPath.quadraticDot,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.denominator]),
      (`Navier.Channel3.Certificate.TrajectoryPolynomial.convectionControls_value,
        [`Navier.Channel3.Certificate.B, `Navier.Channel3.Certificate.self_eq,
        `Navier.Channel3.Certificate.add_left, `Navier.Channel3.Certificate.add_right,
        `Navier.Channel3.Certificate.smul_left, `Navier.Channel3.Certificate.smul_right]),
      (`Navier.Channel3.Certificate.TrajectoryPolynomial.quadratic_raw_numerator,
        [`Navier.Channel3.Certificate.TrajectoryPolynomial.quadratic_derivative_controls,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.pressure_controls,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.residualControls_value,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.scaled_raw,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.rawResidual]),
      (`Navier.Channel3.Certificate.TrajectoryPolynomial.affine_raw_numerator,
        [`Navier.Channel3.Certificate.TrajectoryPath.affineDot,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.rawResidual,
        `Navier.Channel3.Certificate.B]),
      (`Navier.Channel3.Certificate.TrajectoryPolynomial.gradient_force_zero,
        [`Navier.Channel3.Certificate.StageResidual.P_gradient]),
      (`Navier.Channel3.Certificate.TrajectoryHull.penalty_add,
        [`Navier.Channel3.Certificate.TrajectoryHull.link_add,
        `Navier.Channel3.Certificate.TrajectoryHull.matrix_add,
        `Navier.Channel3.Certificate.TrajectoryHull.offMass_add,
        `Navier.Channel3.Certificate.streamingPenalty]),
      (`Navier.Channel3.Certificate.TrajectoryHull.penalty_eval2,
        [`Navier.Channel3.Certificate.TrajectoryHull.penalty_add,
        `Navier.Channel3.Certificate.TrajectoryHull.penalty_scale,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.weights2_sum]),
      (`Navier.Channel3.Certificate.TrajectoryHull.quadraticBounds,
        [`Navier.Channel3.Certificate.TrajectoryPolynomial.quadratic_raw_numerator,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.quadratic_controls,
        `Navier.Channel3.Certificate.TrajectoryHull.eval4_squared,
        `Navier.Channel3.Certificate.TrajectoryHull.penalty_eval2,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.gradient_force_zero]),
      (`Navier.Channel3.Certificate.TrajectoryHull.quadratic_slab_radius,
        [`Navier.Channel3.Certificate.TrajectoryHull.quadraticBounds,
        `Navier.Channel3.Certificate.TrajectorySlab.slab_radius,
        `Navier.Channel3.Certificate.TrajectorySlab.quadratic_curve]),
      (`Navier.Channel3.Certificate.TrajectoryHull.affineBounds,
        [`Navier.Channel3.Certificate.TrajectoryPolynomial.affine_raw_numerator,
        `Navier.Channel3.Certificate.TrajectoryHull.lerp_squared,
        `Navier.Channel3.Certificate.TrajectoryHull.penalty_lerp]),
      (`Navier.Channel3.Certificate.TrajectoryHull.divergence_lower_gap,
        [`Navier.Channel3.Certificate.TrajectoryHull.gap_admission,
        `Navier.Channel3.Certificate.PressureGap.ell,
        `Navier.Channel3.Certificate.PressureGraph.divergenceMap]),
      (`Navier.Channel3.Certificate.TrajectoryHull.split4_squared,
        [`Navier.Channel3.Certificate.TrajectoryPolynomial.split_coordinate,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.left4_value,
        `Navier.Channel3.Certificate.TrajectoryPolynomial.right4_value,
        `Navier.Channel3.Certificate.TrajectoryHull.eval4_squared]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.residual_cast,
        [`Navier.Channel3.Certificate.Regressions.B_cast,
        `Navier.Channel3.Certificate.WallRegressions.positive_cast,
        `Navier.Channel3.Certificate.PressureEvaluation.gradient_cast]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.actual_divergence_controls,
        [`Navier.Channel3.Certificate.TrajectoryHull.divergence_lower_gap,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.consumer_numbers,
        `Navier.Channel3.CenteredRegressionEvaluation.divergence_cast]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.full_consumer,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.bounds,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.consumer_numbers,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.decaying_reference,
        `Navier.Channel3.Certificate.TrajectorySlab.slab_radius]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.full_affine_consumer,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.affine_bounds,
        `Navier.Channel3.Certificate.TrajectoryHull.affineBounds,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.affine_residual_control_values,
        `Navier.Channel3.Certificate.TrajectorySlab.slab_radius]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.source_peak_between_nodes,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.bump_numbers,
        `Navier.Channel3.CenteredRegressionEvaluation.convection_cast]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.split_tightening,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.split_control_numbers,
        `Navier.Channel3.Certificate.TrajectoryHull.split4_squared]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.source_split_tightening,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.source_peak_polynomial,
        `Navier.Channel3.Certificate.TrajectoryHull.split4_squared,
        `Navier.Channel3.Certificate.TrajectoryRegressions.cubic_cancellation]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.pressure_cancellation,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.pressure_g_squared,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.rawResidual,
        `Navier.Channel3.Certificate.TrajectoryRegressions.viscous_repair_sign]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.uncompensated_witness_stagnates,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.pressure_cancellation,
        `Navier.Channel3.Certificate.TrajectoryAlgebra.rawResidual]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.unequal_secants,
        [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.curvature_numbers,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.samples]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.nine_cross_terms,
        [`Navier.Channel3.Certificate.Regressions.value,
        `Navier.Channel3.CenteredCoordinates.description]),
      (`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.both_normal_cuts,
        [`Navier.Channel3.Certificate.Regressions.value,
        `Navier.Channel3.CenteredCoordinates.description])]
    let contacts := contacts ++ extraContacts ++ pressureContacts ++ pressureControls ++ wallContacts ++ stageContacts ++ trajectoryContacts ++ flowContacts ++ witnessContacts
    for (root, required) in contacts do
      unless owned.contains root && !required.isEmpty do throwError "invalid causal root {root}"
      let reached ← match reachableCached expressionGraph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for dependency in required do
        unless reached.contains dependency do throwError "causal root {root} misses {dependency}"
    for root in [`Navier.Channel3.Certificate.Regressions.divergence_term_necessary,
        `Navier.Channel3.Certificate.Regressions.large_uniform_candidate,
        `Navier.Channel3.Certificate.Regressions.volume_is_explicit] do
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.strain,
          `Navier.Channel3.Certificate.polarized,
          `Navier.Channel3.Certificate.self_work,
          `Navier.Channel3.Certificate.H_uniform_tangential] do
        if reached.contains forbidden then throwError "finite fixture uses target identity {root} / {forbidden}"
    for root in [`Navier.Channel3.Certificate.BoundsRegressions.all_axis_counted_control,
        `Navier.Channel3.Certificate.BoundsRegressions.repeated_and_cross_coefficients,
        `Navier.Channel3.Certificate.BoundsRegressions.nonzero_strain_control,
        `Navier.Channel3.Certificate.BoundsRegressions.row_penalty_control,
        `Navier.Channel3.Certificate.BoundsRegressions.signed_cut_control,
        `Navier.Channel3.Certificate.BoundsRegressions.separate_normal_diagonals,
        `Navier.Channel3.Certificate.BoundsRegressions.uniform_gamma_control] do
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.strain_matrix_form,
          `Navier.Channel3.Certificate.strain_lower, `Navier.Channel3.Certificate.streaming_strain_lower,
          `Navier.Channel3.Certificate.bilinear_squared, `Navier.Channel3.Certificate.bilinear_norm,
          `Navier.Channel3.Certificate.strain_absolute_bound, `Navier.Channel3.Certificate.symmetric_variation_bound,
          `Navier.Channel3.Certificate.uniform_gamma_zero, `Navier.Channel3.Certificate.uniform_strain_matrix,
          `Navier.Channel3.Certificate.uniform_link_matrix, `Navier.Channel3.Certificate.H_uniform_tangential] do
        if reached.contains forbidden then throwError "finite bounds fixture uses target identity {root} / {forbidden}"
    for root in [`Navier.Channel3.Certificate.PressureFinite.noncubic_samples,
        `Navier.Channel3.Certificate.PressureFinite.source_rows,
        `Navier.Channel3.Certificate.PressureFinite.candidate_rows,
        `Navier.Channel3.Certificate.PressureFinite.gradient_numbers,
        `Navier.Channel3.Certificate.PressureFinite.energy_numbers,
        `Navier.Channel3.Certificate.PressureFinite.centered_numbers,
        `Navier.Channel3.Certificate.PressureFinite.anchor_numbers,
        `Navier.Channel3.Certificate.PressureFinite.thin_rows,
        `Navier.Channel3.Certificate.PressureFinite.zero_coefficient_rows,
        `Navier.Channel3.Certificate.PressureRegressions.manufactured_source_split,
        `Navier.Channel3.Certificate.PressureRegressions.manufactured_norms_and_orthogonality,
        `Navier.Channel3.Certificate.PressureRegressions.raw_noncubic_axes_and_seams,
        `Navier.Channel3.Certificate.PressureRegressions.thin_normal_graph,
        `Navier.Channel3.Certificate.PressureRegressions.zero_X_null_mode,
        `Navier.Channel3.Certificate.PressureRegressions.zero_Y_null_mode] do
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.PressureGraph.gradient_kernel,
          `Navier.Channel3.Certificate.PressureGraph.laplacian_kernel,
          `Navier.Channel3.Certificate.PressureGraph.poissonEquiv,
          `Navier.Channel3.Certificate.PressureGap.centered_coercivity,
          `Navier.Channel3.Certificate.Projection.Q_self_adjoint,
          `Navier.Channel3.Certificate.Projection.pythagoras,
          `Navier.Channel3.Certificate.Projection.continuity_lift_squared,
          `Navier.Channel3.Certificate.Projection.minimum_norm] do
        if reached.contains forbidden then throwError "finite pressure fixture uses target identity {root} / {forbidden}"
    for root in [`Navier.Channel3.Certificate.PressureRegressions.projection_signs,
        `Navier.Channel3.Certificate.PressureRegressions.lifting_energy_control] do
      let inverseFixture ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.Projection.P_solenoidal,
          `Navier.Channel3.Certificate.Projection.Q_gradient, `Navier.Channel3.Certificate.Projection.range_P,
          `Navier.Channel3.Certificate.Projection.range_Q, `Navier.Channel3.Certificate.Projection.pythagoras,
          `Navier.Channel3.Certificate.Projection.lifting_energy,
          `Navier.Channel3.Certificate.Projection.continuity_lift_squared] do
        if inverseFixture.contains forbidden then throwError "inverse fixture uses target projection property {root} / {forbidden}"
    for root in [`Navier.Channel3.Certificate.WallFinite.counter_rows,
        `Navier.Channel3.Certificate.WallFinite.counter_numbers,
        `Navier.Channel3.Certificate.WallFinite.thin_two_rows,
        `Navier.Channel3.Certificate.WallFinite.thin_two_blocks,
        `Navier.Channel3.Certificate.WallFinite.thin_one_rows,
        `Navier.Channel3.Certificate.WallFinite.zero_rate_rows,
        `Navier.Channel3.Certificate.WallFinite.complete_rows,
        `Navier.Channel3.Certificate.WallFinite.centered_numbers,
        `Navier.Channel3.Certificate.WallRegressions.raw_complete_noncubic,
        `Navier.Channel3.Certificate.WallRegressions.raw_complete_thin,
        `Navier.Channel3.Certificate.WallFinite.all_nine_numbers,
        `Navier.Channel3.Certificate.WallFinite.noncubic_numbers,
        `Navier.Channel3.Certificate.WallRegressions.counter_source_solenoidal,
        `Navier.Channel3.Certificate.WallRegressions.source_noncommutation,
        `Navier.Channel3.Certificate.WallRegressions.independent_work,
        `Navier.Channel3.Certificate.WallRegressions.all_nine_source,
        `Navier.Channel3.Certificate.WallRegressions.raw_pressure_weight_control] do
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.WallGap.tangential_gap,
          `Navier.Channel3.Certificate.WallGap.normal_gap,
          `Navier.Channel3.Certificate.WallGap.coercivity,
          `Navier.Channel3.Certificate.WallGap.vertical_centered_norm,
          `Navier.Channel3.Certificate.WallGap.viscous_norm,
          `Navier.Channel3.Certificate.WallCommutator.raw_commutator,
          `Navier.Channel3.Certificate.WallCommutator.commutator,
          `Navier.Channel3.Certificate.WallProjection.Q_viscous_P_bound,
          `Navier.Channel3.Certificate.WallProjection.P_viscous_Q_bound] do
        if reached.contains forbidden then throwError "finite wall fixture uses target identity {root} / {forbidden}"
    progress "all causal source contacts checked"
    for root in [`Navier.Channel3.Certificate.StageRegressions.time_rows,
        `Navier.Channel3.Certificate.StageRegressions.noncubic_time_work,
        `Navier.Channel3.Certificate.StageRegressions.original_radau_equations,
        `Navier.Channel3.Certificate.StageRegressions.original_be_equations,
        `Navier.Channel3.Certificate.StageRegressions.original_source_nonzero,
        `Navier.Channel3.Certificate.StageRegressions.physical_pressure_words,
        `Navier.Channel3.Certificate.StageRegressions.coupled_repair_words,
        `Navier.Channel3.Certificate.StageRegressions.full_temporal_repair_coefficients,
        `Navier.Channel3.Certificate.StageRegressions.unsolved_distinct_original_forces,
        `Navier.Channel3.Certificate.StageRegressions.thin_mean_rows,
        `Navier.Channel3.Certificate.StageRegressions.strict_boundary_and_zero_radius] do
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.StageAlgebra.time_coercivity,
          `Navier.Channel3.Certificate.StageResidual.center_coercivity,
          `Navier.Channel3.Certificate.StageResidual.projected_residual_bound,
          `Navier.Channel3.Certificate.StageResidual.radial_bound,
          `Navier.Channel3.Certificate.StageRoot.exists_unique_strict,
          `Navier.Channel3.Certificate.StageRoot.all_root_trap,
          `Navier.Channel3.Certificate.StageRoot.all_root_unique_strict,
          `Navier.Channel3.Certificate.StagePressure.pressure_gradient_radius,
          `Navier.Channel3.Certificate.StagePressure.pressure_radii,
          `Navier.Channel3.Certificate.StagePressure.strict_certificate] do
        if reached.contains forbidden then throwError "finite stage fixture uses target identity {root} / {forbidden}"
    for root in [`Navier.Channel3.Certificate.TrajectoryRegressions.cubic_numbers,
        `Navier.Channel3.Certificate.TrajectoryRegressions.cubic_cancellation,
        `Navier.Channel3.Certificate.TrajectoryRegressions.zero_strain_positive_wall_work,
        `Navier.Channel3.Certificate.TrajectoryRegressions.uniform_matrix_zero,
        `Navier.Channel3.Certificate.TrajectoryRegressions.uniform_penalty_zero,
        `Navier.Channel3.Certificate.TrajectoryRegressions.uniform_all_directions,
        `Navier.Channel3.Certificate.TrajectoryRegressions.divergent_numbers,
        `Navier.Channel3.Certificate.TrajectoryRegressions.divergent_center_misuse,
        `Navier.Channel3.Certificate.TrajectoryRegressions.repair_numbers,
        `Navier.Channel3.Certificate.TrajectoryRegressions.viscous_repair_sign,
        `Navier.Channel3.Certificate.TrajectoryRegressions.adverse_numbers,
        `Navier.Channel3.Certificate.TrajectoryRegressions.adverse_source_strain] do
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.TrajectoryAlgebra.relative_work,
          `Navier.Channel3.Certificate.TrajectoryAlgebra.relative_rate,
          `Navier.Channel3.Certificate.TrajectoryAlgebra.repair_identity,
          `Navier.Channel3.Certificate.TrajectoryAlgebra.repair_bound,
          `Navier.Channel3.Certificate.TrajectoryAlgebra.repaired_strain,
          `Navier.Channel3.Certificate.TrajectoryAlgebra.repaired_rate,
          `Navier.Channel3.Certificate.self_solenoidal,
          `Navier.Channel3.Certificate.strain_solenoidal,
          `Navier.Channel3.Certificate.uniform_gamma_zero,
          `Navier.Channel3.Certificate.uniform_strain_matrix,
          `Navier.Channel3.Certificate.uniform_link_matrix,
          `Navier.Channel3.Certificate.uniform_cut_matrix,
          `Navier.Channel3.Certificate.H_uniform_tangential] do
        if reached.contains forbidden then throwError "finite trajectory fixture uses target identity {root} / {forbidden}"
    for root in [`Navier.Channel3.Certificate.TrajectoryFlowRegressions.thin_numbers,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.decaying_reference,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.nonvacuous_reference,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.forced_reference,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.zero_error_forced_separation,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.steady_reference,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.constantBounds,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.conserved_energy_nonzero_jump,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.raw_initial_projection_is_not_equality,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.quadratic_between_node_peak,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.force_samples_do_not_bound_interval,
        `Navier.Channel3.Certificate.TrajectoryFlowRegressions.hidden_source_force] do
      unless owned.contains root do throwError "missing independent interval fixture {root}"
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.TrajectorySlab.error_work,
          `Navier.Channel3.Certificate.TrajectorySlab.zero_error_dot,
          `Navier.Channel3.Certificate.TrajectorySlab.error_norm_liminf,
          `Navier.Channel3.Certificate.TrajectorySlab.slab_radius,
          `Navier.Channel3.Certificate.TrajectorySlab.raw_radius,
          `Navier.Channel3.Certificate.TrajectorySlab.initial_projection_bound,
          `Navier.Channel3.Certificate.TrajectorySlab.initial_mismatch_split,
          `Navier.Channel3.Certificate.TrajectoryJump.retained_jump,
          `Navier.Channel3.Certificate.TrajectoryJump.two_slab_radius] do
        if reached.contains forbidden then throwError "independent interval fixture uses comparison {root} / {forbidden}"
    for root in [`Navier.Channel3.Certificate.TrajectoryWitnessRegressions.consumer_numbers,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.curvature_numbers,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.unequal_secants,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.knot_numbers,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.nominal_fraction_is_wrong,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.bump_numbers,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.split_control_numbers,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.source_peak_between_nodes,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.nine_cross_terms,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.both_normal_cuts,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.pressure_numbers,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.pressure_cancellation,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.pressure_lift_is_retained,
        `Navier.Channel3.Certificate.TrajectoryWitnessRegressions.affine_residual_control_values] do
      unless owned.contains root do throwError "missing independent whole-slab fixture {root}"
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.Certificate.TrajectoryPolynomial.quadratic_raw_numerator,
          `Navier.Channel3.Certificate.TrajectoryPolynomial.affine_raw_numerator,
          `Navier.Channel3.Certificate.TrajectoryPolynomial.convectionControls_value,
          `Navier.Channel3.Certificate.TrajectoryHull.penalty_eval2,
          `Navier.Channel3.Certificate.TrajectoryHull.quadraticBounds,
          `Navier.Channel3.Certificate.TrajectoryHull.affineBounds,
          `Navier.Channel3.Certificate.TrajectoryHull.quadratic_slab_radius,
          `Navier.Channel3.Certificate.TrajectorySlab.slab_radius] do
        if reached.contains forbidden then throwError "independent whole-slab fixture uses target {root} / {forbidden}"
    let mut inventory : Array Json := #[]
    for n in owned do
      let some info := env.checked.get.find? n | throwError "missing owned declaration {n}"
      let value := info.value? (allowOpaque := true)
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial owned declaration {n}"
      match info with
      | .axiomInfo _ => throwError "owned axiom {n}"
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless value.isSome do throwError "owned body unavailable {n}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned declaration kind {n}"
      let rootAxioms := axiomRoots.filterMap (fun (axiomName, roots) =>
        if roots.contains n then some axiomName else none)
      for axiomName in rootAxioms do
        unless allowed.contains axiomName do throwError "nonstandard axiom {axiomName} in {n}"
      let principal ← liftTermElabM <| withOptions (fun options =>
        (options.setBool `pp.fullNames true).setBool `pp.universes true) (Meta.ppExpr info.type)
      let some index := env.getModuleIdxFor? n | throwError "missing owned module {n}"
      inventory := inventory.push (Json.mkObj [
        ("name", toJson n.toString), ("module", toJson moduleNames[index.toNat]!.toString),
        ("principal_type", toJson principal.pretty), ("axioms", toJson (rootAxioms.map Name.toString)),
        ("is_unsafe", toJson info.isUnsafe), ("is_partial", toJson info.isPartial),
        ("value_available", toJson value.isSome),
        ("direct_type_value_constants", toJson ((expressionGraph[n]!).map Name.toString)),
        ("direct_kernel_constants", toJson ((graph[n]!).map Name.toString))])
      if inventory.size % 16 == 0 then progress s!"{inventory.size} principal types recorded"
    unless env.mainModule.toString == "Navier.Channel3.Certificate.Audit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter (fun (n, _) => !env.isImportedConst n)
    for (n, _) in auditor do
      if all.contains n then throwError "logical root reaches elaboration-time auditor {n}"
    let report := Json.mkObj [
      ("status", toJson "source-connected-channel3-certificate-trajectory-witness-type-value-audit"),
      ("owned_modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned_declarations", Json.arr inventory), ("type_value_dependency_count", toJson expressionAll.size),
      ("type_value_dependencies", toJson (expressionAll.toList.map Name.toString)),
      ("kernel_dependency_count", toJson all.size),
      ("kernel_dependencies", toJson (all.toList.map Name.toString)),
      ("inductive_constructor_edges", Json.arr structuralEdges),
      ("causal_graph", toJson "checked type/value expression constants"),
      ("axiom_graph", toJson "checked type/value expressions plus inductive constructors"),
      ("fixture_independence_graph", toJson "kernel closure including inductive constructors"),
      ("axiom_frontier", toJson axioms), ("opaque_dependencies", Json.arr opaqueRows),
      ("causal_roots", toJson (contacts.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))])),
      ("auditor_outside_logical_roots", toJson (auditor.map (fun (n, _) => n.toString))),
      ("actual_import_modules", toJson (moduleNames.toList.map Name.toString)),
      ("actual_local_import_modules", toJson (moduleNames.toList.filter (fun n =>
        n.toString.startsWith "Navier." || n.toString.startsWith "Minerva." ||
        n.toString.startsWith "MinervaOrder.") |>.map Name.toString |>.mergeSort (· ≤ ·)))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_CHANNEL3_CERTIFICATE_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)
    logInfo m!"Channel3 certificate audit: {owned.length} owned, {expressionAll.size} expression dependencies, {all.size} kernel dependencies, {contacts.length} causal roots"

#audit_channel3_certificate

/- Complete stage contracts use counted weighted norms and visible strictness. -/
noncomputable section
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open Navier.Channel3 Navier.Channel3.FaceTable Navier.Channel3.Certificate
open StageAlgebra StageResidual
open scoped NNReal

example : ∀ (method : Method) (grid : ChannelLayout3) (dt : ℝ) (_positive : 0 < dt) (u : Stages method grid),
    (1 / dt) * stageSquared method grid u ≤ stagePair method grid u (timeLinear method grid dt u) := @time_coercivity

example : ∀ (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (_nonzero : dt ≠ 0) (old : Faces grid → ℝ)
    (forces u : Stages method grid) (pressures : Pressures method grid),
    scaledResidual method grid admitted c rate dt old forces u pressures =
      (sigma method * dt) • StageResidual.residual method grid admitted c rate dt old forces u pressures := @scaled_eq

example : ∀ {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission),
    ‖solutionMap admitted problem (StageResidual.center admitted problem submission)‖ ≤ epsilon estimates := @projected_residual_bound

example : ∀ {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha : ℝ) (_positive : 0 < alpha)
    (_lower : alpha ≤ margin estimates) (u : RootSpace method grid admitted problem.c)
    (_solved : solutionMap admitted problem u = 0),
    ‖u - StageResidual.center admitted problem submission‖ ≤ epsilon estimates / alpha := @StageRoot.all_root_trap

example : ∀ {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha rho : ℝ) (_positive : 0 < alpha)
    (_lower : alpha ≤ margin estimates) (_large : epsilon estimates / alpha ≤ rho)
    (_strict : variationConstant estimates * rho < alpha),
    ∃ u : RootSpace method grid admitted problem.c, solutionMap admitted problem u = 0 ∧
      ‖u - StageResidual.center admitted problem submission‖ ≤ epsilon estimates / alpha ∧
      ∀ v : RootSpace method grid admitted problem.c, solutionMap admitted problem v = 0 → v = u := @StageRoot.exists_unique_strict

example : ∀ {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (_zero : epsilon estimates = 0),
    solutionMap admitted problem (StageResidual.center admitted problem submission) = 0 := @StageRoot.zero_epsilon

example : ∀ {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : RootSpace method grid admitted problem.c)
    (_solved : solutionMap admitted problem u = 0) (p : Pressures method grid)
    (_gauge : ∀ stage, p stage (PressureGraph.cell0 grid admitted) = 0)
    (_equations : StageResidual.residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c u) p = 0),
    p = StagePressure.reconstructed admitted problem (decode method grid admitted problem.c u) := @StagePressure.pressure_unique

example : ∀ {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (rho : ℝ) (_nonnegative : 0 ≤ rho)
    (e : RootSpace method grid admitted problem.c) (_inside : ‖e‖ ≤ rho) (stage : Fin (count method)),
    countedNorm grid (PressureGraph.gradientMap grid admitted problem.c
      (StagePressure.reconstructed admitted problem (decode method grid admitted problem.c (StageResidual.center admitted problem submission + e)) stage -
        submission.pressure stage)) ≤ StagePressure.theta estimates rho stage := @StagePressure.pressure_gradient_radius

example : ∀ {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha rho : ℝ) (_positive : 0 < alpha)
    (_lower : alpha ≤ margin estimates) (_large : epsilon estimates / alpha ≤ rho)
    (_strict : variationConstant estimates * rho < alpha),
    ∃ u : RootSpace method grid admitted problem.c,
      StageResidual.residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
        (decode method grid admitted problem.c u) (StagePressure.reconstructed admitted problem (decode method grid admitted problem.c u)) = 0 ∧
      ‖u - StageResidual.center admitted problem submission‖ ≤ epsilon estimates / alpha ∧
      (∀ v : RootSpace method grid admitted problem.c, solutionMap admitted problem v = 0 → v = u) ∧
      ∀ stage, countedNorm grid (decode method grid admitted problem.c u stage - submission.velocity stage) ≤
          liftRadius estimates stage + StagePressure.stageRadius method rho stage ∧
        let q := StagePressure.reconstructed admitted problem (decode method grid admitted problem.c u) stage - submission.pressure stage
        q (PressureGraph.cell0 grid admitted) = 0 ∧
        beta grid problem.c ^ 2 * (∑ cell, q cell ^ 2) ≤ grid.cells.val * StagePressure.theta estimates rho stage ^ 2 ∧
        ∀ cell, beta grid problem.c ^ 2 * q cell ^ 2 ≤ 2 * StagePressure.theta estimates rho stage ^ 2 := @StagePressure.strict_certificate

end

end Navier.Channel3.Certificate.Audit

/- Complete principal contracts. Base H and pair are counted. -/
set_option autoImplicit false
noncomputable section
open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open Navier.Channel3 Navier.Channel3.FaceTable Navier.Channel3.CenteredTransport
open Navier.Channel3.CenteredSelectors
open Navier.Channel3.Certificate
open scoped NNReal

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    B grid admitted c u u = convection grid admitted c u := @Navier.Channel3.Certificate.self_eq

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w z : Faces grid → ℝ),
    pair grid w (B grid admitted c v z) + pair grid z (B grid admitted c v w) =
      ∑ face, w face * z face * dualDivergence grid admitted c v face := @Navier.Channel3.Certificate.polarized

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (v w z : Faces grid → ℝ),
    work grid volume w (B grid admitted c v z) + work grid volume z (B grid admitted c v w) =
      volume * ∑ face, w face * z face * dualDivergence grid admitted c v face := @Navier.Channel3.Certificate.weighted_polarized

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ),
    convection grid admitted c (x + e) = convection grid admitted c x +
      B grid admitted c x e + B grid admitted c e x + convection grid admitted c e := @Navier.Channel3.Certificate.quadratic_increment

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ),
    H grid admitted c x e =
      (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        edgeForm grid x e (selected grid admitted origin (SourceBridge.axisOf direction) true)) +
      (c .Y : ℝ) * (∑ origin, cutForm grid x e (selected grid admitted origin .Y false)) -
      (c .Y : ℝ) * (∑ origin, cutForm grid x e (selected grid admitted origin .Y true)) := @Navier.Channel3.Certificate.H_source

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ)
    (_closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0),
    pair grid e (linearPart grid admitted c x e) = H grid admitted c x e +
      1 / 2 * ∑ face, e face ^ 2 * dualDivergence grid admitted c x face := @Navier.Channel3.Certificate.strain

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (x e : Faces grid → ℝ)
    (_closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0),
    work grid volume e (linearPart grid admitted c x e) = volume * H grid admitted c x e +
      volume / 2 * ∑ face, e face ^ 2 * dualDivergence grid admitted c x face := @Navier.Channel3.Certificate.weighted_strain

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (x e : Faces grid → ℝ)
    (_closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0),
    pair grid e (-Gather.gather grid admitted rate e + linearPart grid admitted c x e) =
      (Viscosity.model grid admitted rate).dissipation e + H grid admitted c x e +
        1 / 2 * ∑ face, e face ^ 2 * dualDivergence grid admitted c x face := @Navier.Channel3.Certificate.viscous_strain

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (first last : ℝ) (e : Faces grid → ℝ),
    H grid admitted c (uniformTangential grid admitted first last) e = 0 := @Navier.Channel3.Certificate.H_uniform_tangential

end

/- Complete new matrix, counted-norm and variation contracts. -/
noncomputable section
open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open Navier.Channel3 Navier.Channel3.FaceTable Navier.Channel3.Certificate
open scoped NNReal

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ),
    quadratic grid (strainMatrix grid admitted c x) e = H grid admitted c x e := @Navier.Channel3.Certificate.strain_matrix_form

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ),
    -(rowGamma grid (strainMatrix grid admitted c x) : ℝ) * (∑ face, e face ^ 2) ≤ H grid admitted c x e := @Navier.Channel3.Certificate.strain_lower

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ),
    -(streamingGamma grid admitted c x : ℝ) * (∑ face, e face ^ 2) ≤ H grid admitted c x e := @Navier.Channel3.Certificate.streaming_strain_lower

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ),
    countedNorm grid (B grid admitted c v w) ≤ kappa grid c * countedNorm grid v * countedNorm grid w := @Navier.Channel3.Certificate.bilinear_norm

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v z e : Faces grid → ℝ),
    countedNorm grid (linearPart grid admitted c (v + z) e - linearPart grid admitted c v e) ≤
      2 * kappa grid c * countedNorm grid z * countedNorm grid e := @Navier.Channel3.Certificate.linear_variation_bound

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v z e : Faces grid → ℝ)
    (_change_closed : ∀ cell, (FaceTable.model grid admitted c).divergence z cell = 0)
    (_direction_closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0),
    |pair grid e (linearPart grid admitted c (v + z) e - linearPart grid admitted c v e)| ≤
      kappa grid c * countedNorm grid z * countedNorm grid e ^ 2 := @Navier.Channel3.Certificate.symmetric_variation_bound

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (_positive : 0 < volume) (v w : Faces grid → ℝ),
    volumeNorm grid volume (B grid admitted c v w) ≤
      (kappa grid c / Real.sqrt volume) * volumeNorm grid volume v * volumeNorm grid volume w := @Navier.Channel3.Certificate.volume_bilinear_bound

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (first last : ℝ),
    rowGamma grid (strainMatrix grid admitted c (uniformTangential grid admitted first last)) = 0 ∧
      streamingGamma grid admitted c (uniformTangential grid admitted first last) = 0 := @Navier.Channel3.Certificate.uniform_gamma_zero

end

/- Complete pressure graph, gap and counted lifting contracts. -/
noncomputable section
open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open Navier.Channel3 Navier.Channel3.FaceTable Navier.Channel3.Certificate
open scoped NNReal

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (_positive : PressureGraph.Positive c) (q : Cells grid → ℝ),
    (FaceTable.model grid admitted c).gradient q = 0 ↔
      ∀ cell, q cell = q (PressureGraph.cell0 grid admitted) := @PressureGraph.gradient_kernel

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (_positive : PressureGraph.Positive c) (q : Cells grid → ℝ),
    (FaceTable.model grid admitted c).laplacian q = 0 ↔
      ∀ cell, q cell = q (PressureGraph.cell0 grid admitted) := @PressureGraph.laplacian_kernel

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (q : Cells grid → ℝ),
    PressureGraph.laplacianMap grid admitted c (PressureGraph.Lplus grid admitted c positive q) =
      PressureGraph.center grid admitted q := @PressureGraph.L_Lplus

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (q : Cells grid → ℝ),
    PressureGraph.Lplus grid admitted c positive (PressureGraph.laplacianMap grid admitted c q) =
      PressureGraph.center grid admitted q := @PressureGraph.Lplus_L

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (_positive : PressureGraph.Positive c),
    (PressureGraph.divergenceMap grid admitted c).range = PressureGraph.MeanZero grid := @PressureGraph.range_divergence

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (_positive : PressureGraph.Positive c),
    Module.finrank ℝ (PressureGraph.S grid admitted c) = grid.faces.val - grid.cells.val + 1 := @PressureGraph.solenoidal_finrank

example (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) :
    PressureGap.ell grid c = if ny grid = 1 then
      min (16 * (c .X : ℝ) ^ 2 / (nx grid : ℝ) ^ 2) (16 * (c .Z : ℝ) ^ 2 / (nz grid : ℝ) ^ 2)
    else min (16 * (c .X : ℝ) ^ 2 / (nx grid : ℝ) ^ 2)
      (min (4 * (c .Y : ℝ) ^ 2 / (ny grid : ℝ) ^ 2) (16 * (c .Z : ℝ) ^ 2 / (nz grid : ℝ) ^ 2)) := rfl

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (_positive : PressureGraph.Positive c),
    Navier.Semantics.PressureBounds.MeanZeroCoercivity (FaceTable.model grid admitted c) (PressureGap.ell grid c) := @PressureGap.mean_zero_coercivity

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (x y : Faces grid → ℝ),
    pair grid x (Projection.Q grid admitted c positive y) =
      pair grid (Projection.Q grid admitted c positive x) y := @Projection.Q_self_adjoint

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (x : Faces grid → ℝ),
    squaredNorm grid x = squaredNorm grid (Projection.P grid admitted c positive x) +
      squaredNorm grid (Projection.Q grid admitted c positive x) := @Projection.pythagoras

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (x : Faces grid → ℝ),
    PressureGap.ell grid c * squaredNorm grid (Projection.Q grid admitted c positive x) ≤
      Navier.Semantics.PressureBounds.squareSum (PressureGraph.divergenceMap grid admitted c x) := @Projection.continuity_lift_squared

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (x : Faces grid → ℝ)
    (a : ℝ) (_nonnegative : 0 ≤ a)
    (_check : Navier.Semantics.PressureBounds.squareSum (PressureGraph.divergenceMap grid admitted c x) ≤ PressureGap.ell grid c * a ^ 2),
    countedNorm grid (x - Projection.P grid admitted c positive x) ≤ a := @Projection.lifting_radius

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (x correction : Faces grid → ℝ)
    (_same : PressureGraph.divergenceMap grid admitted c correction = PressureGraph.divergenceMap grid admitted c x),
    countedNorm grid (Projection.Q grid admitted c positive x) ≤ countedNorm grid correction := @Projection.minimum_norm

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (x e : Faces grid → ℝ),
    pair grid (Projection.P grid admitted c positive e)
        (linearPart grid admitted c x (Projection.P grid admitted c positive e)) =
      H grid admitted c x (Projection.P grid admitted c positive e) + 1 / 2 *
        ∑ face, Projection.P grid admitted c positive e face ^ 2 *
          CenteredTransport.dualDivergence grid admitted c x face := @Projection.projected_strain

end

/- Complete wall-operator contracts, with counted metrics and independent rates. -/
noncomputable section
open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open Navier.Channel3 Navier.Channel3.FaceTable Navier.Channel3.Certificate
open scoped NNReal

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (r : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid),
    WallOperators.viscousMap grid admitted r u face = -Gather.gather grid admitted r u face := @WallOperators.viscous_row

example (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (r : Axis3 → ℝ≥0) :
    WallOperators.pressureRateMap grid admitted r =
      -(PressureGraph.divergenceMap grid admitted WallOperators.unit).comp
        ((WallOperators.faceRateMap grid admitted r).comp
          (PressureGraph.gradientMap grid admitted WallOperators.unit)) := rfl

example (grid : ChannelLayout3) (r : Axis3 → ℝ≥0) :
    WallGap.lambdaL grid r = 4 * (r .Y : ℝ) / (ny grid : ℝ) ^ 2 ∧
    WallGap.delta grid r = (4 * (r .Y : ℝ) - WallGap.lambdaL grid r) / 2 := ⟨rfl, rfl⟩

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (r : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    WallGap.lambdaL grid r * squaredNorm grid u ≤ pair grid u (WallOperators.viscousMap grid admitted r u) := @WallGap.coercivity

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (r : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    countedNorm grid (WallOperators.viscousMap grid admitted r u) ≤
      WallGap.Lambda r * countedNorm grid u := @WallGap.viscous_norm

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (r : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    countedNorm grid (WallOperators.viscousMap grid admitted (WallOperators.verticalRate r) u -
      WallGap.midpoint grid r • u) ≤ WallGap.delta grid r * countedNorm grid u := @WallGap.vertical_centered_norm

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c r : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    PressureGraph.divergenceMap grid admitted c (WallOperators.viscousMap grid admitted r u) =
      WallOperators.pressureRateMap grid admitted r (PressureGraph.divergenceMap grid admitted c u) +
      (2 * (r .Y : ℝ)) • WallOperators.wallSelector grid (WallOperators.horizontalD grid admitted c u) := @WallCommutator.commutator

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c r : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (_closed : PressureGraph.SourceSolenoidal grid admitted c u),
    PressureGraph.divergenceMap grid admitted c (WallOperators.viscousMap grid admitted r u) =
      (2 * (r .Y : ℝ)) • WallOperators.wallSelector grid (WallOperators.horizontalD grid admitted c u) := @WallCommutator.solenoidal_defect

example : ∀ (grid : ChannelLayout3) (_admitted : AdmittedIntegerLayout grid)
    (_thin : ny grid = 1) (q : Cells grid → ℝ),
    WallOperators.wallSelector grid q = 2 • q := @WallCommutator.thin_selector

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (r : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    countedNorm grid (Projection.Q grid admitted c positive
      (WallOperators.viscousMap grid admitted r (Projection.P grid admitted c positive u))) ≤
        WallGap.delta grid r * countedNorm grid (Projection.P grid admitted c positive u) := @WallProjection.Q_viscous_P_bound

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (r : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    countedNorm grid (Projection.P grid admitted c positive
      (WallOperators.viscousMap grid admitted r (Projection.Q grid admitted c positive u))) ≤
        WallGap.delta grid r * countedNorm grid (Projection.Q grid admitted c positive u) := @WallProjection.P_viscous_Q_bound

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (r : Axis3 → ℝ≥0) (_thin : ny grid = 1) (u : Faces grid → ℝ),
    Projection.Q grid admitted c positive (WallOperators.viscousMap grid admitted r (Projection.P grid admitted c positive u)) = 0 ∧
    Projection.P grid admitted c positive (WallOperators.viscousMap grid admitted r (Projection.Q grid admitted c positive u)) = 0 := @WallProjection.thin_cross_zero

end

/- Complete instantaneous contracts on the source-backed compact carrier. -/
noncomputable section
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open Navier.Channel3 Navier.Channel3.FaceTable Navier.Channel3.Certificate
open scoped NNReal

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (force x e : Faces grid → ℝ) (_center_closed : PressureGraph.SourceSolenoidal grid admitted c x)
    (_direction_closed : PressureGraph.SourceSolenoidal grid admitted c e),
    pair grid e (TrajectoryAlgebra.field grid admitted c positive rate force (x + e) -
      TrajectoryAlgebra.field grid admitted c positive rate force x) =
      -pair grid e (WallOperators.viscousMap grid admitted rate e) - H grid admitted c x e := @TrajectoryAlgebra.relative_work

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (force x e : Faces grid → ℝ) (_center_closed : PressureGraph.SourceSolenoidal grid admitted c x)
    (_direction_closed : PressureGraph.SourceSolenoidal grid admitted c e) (gamma : ℝ≥0)
    (_upper : streamingGamma grid admitted c x ≤ gamma),
    pair grid e (TrajectoryAlgebra.field grid admitted c positive rate force (x + e) -
      TrajectoryAlgebra.field grid admitted c positive rate force x) ≤
      ((gamma : ℝ) - WallGap.lambdaL grid rate) * squaredNorm grid e := @TrajectoryAlgebra.relative_rate

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (volume : ℝ) (_volume_positive : 0 < volume) (force x e : Faces grid → ℝ)
    (_center_closed : PressureGraph.SourceSolenoidal grid admitted c x) (_direction_closed : PressureGraph.SourceSolenoidal grid admitted c e)
    (gamma : ℝ≥0) (_upper : streamingGamma grid admitted c x ≤ gamma),
    work grid volume e (TrajectoryAlgebra.field grid admitted c positive rate force (x + e) -
      TrajectoryAlgebra.field grid admitted c positive rate force x) ≤
      ((gamma : ℝ) - WallGap.lambdaL grid rate) * volumeNorm grid volume e ^ 2 := @TrajectoryAlgebra.relative_rate_volume

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0) (w wdot force : Faces grid → ℝ),
    TrajectoryAlgebra.repairedResidual grid admitted c positive rate w wdot force =
      Projection.P grid admitted c positive (TrajectoryAlgebra.rawResidual grid admitted c rate w wdot force) -
      Projection.P grid admitted c positive (WallOperators.viscousMap grid admitted rate (Projection.Q grid admitted c positive w)) +
      Projection.P grid admitted c positive (CenteredTransport.convection grid admitted c (Projection.P grid admitted c positive w) -
        CenteredTransport.convection grid admitted c w) := @TrajectoryAlgebra.repair_identity

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (w wdot force : Faces grid → ℝ) (residual W a k : ℝ)
    (_W_nonnegative : 0 ≤ W) (_a_nonnegative : 0 ≤ a) (_k_upper : kappa grid c ≤ k)
    (_raw_bound : countedNorm grid (TrajectoryAlgebra.rawResidual grid admitted c rate w wdot force) ≤ residual)
    (_velocity_bound : countedNorm grid w ≤ W)
    (_divergence_bound : Navier.Semantics.PressureBounds.squareSum (PressureGraph.divergenceMap grid admitted c w) ≤ PressureGap.ell grid c * a ^ 2),
    countedNorm grid (TrajectoryAlgebra.repairedResidual grid admitted c positive rate w wdot force) ≤
      residual + (WallGap.delta grid rate + 2 * k * W) * a := @TrajectoryAlgebra.repair_from_divergence

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (w e : Faces grid → ℝ)
    (_direction_closed : PressureGraph.SourceSolenoidal grid admitted c e) (a gamma k : ℝ)
    (_k_upper : kappa grid c ≤ k) (_gamma_upper : (streamingGamma grid admitted c w : ℝ) ≤ gamma)
    (_lift_bound : countedNorm grid (Projection.Q grid admitted c positive w) ≤ a),
    -(gamma + k * a) * squaredNorm grid e ≤ H grid admitted c (Projection.P grid admitted c positive w) e := @TrajectoryAlgebra.repaired_strain

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (force w e : Faces grid → ℝ) (_direction_closed : PressureGraph.SourceSolenoidal grid admitted c e) (a gamma k : ℝ)
    (_k_upper : kappa grid c ≤ k) (_gamma_upper : (streamingGamma grid admitted c w : ℝ) ≤ gamma)
    (_lift_bound : countedNorm grid (Projection.Q grid admitted c positive w) ≤ a),
    pair grid e (TrajectoryAlgebra.field grid admitted c positive rate force (Projection.P grid admitted c positive w + e) -
      TrajectoryAlgebra.field grid admitted c positive rate force (Projection.P grid admitted c positive w)) ≤
      (gamma + k * a - WallGap.lambdaL grid rate) * squaredNorm grid e := @TrajectoryAlgebra.repaired_rate

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (w : Faces grid → ℝ),
    PressureGraph.divergenceMap grid admitted c (Projection.P grid admitted c positive w) = 0 ∧
      PressureGraph.divergenceMap grid admitted c (Projection.Q grid admitted c positive w) =
        PressureGraph.divergenceMap grid admitted c w := @TrajectoryAlgebra.retained_divergence

/- Interval contracts retain the supplied reference and original absolute knots. -/
example : ∀ (grid : ChannelLayout3) (u : Faces grid → ℝ),
    ‖TrajectoryPath.pack grid u‖ = countedNorm grid u := @TrajectoryPath.pack_norm

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c)
    (w : ℝ → (Faces grid → ℝ)) (wdot : Faces grid → ℝ) (t : ℝ)
    (_derivative : HasDerivWithinAt w wdot (Set.Ici t) t),
    HasDerivWithinAt (fun q => Projection.P grid admitted c positive (w q))
      (Projection.P grid admitted c positive wdot) (Set.Ici t) t := @TrajectoryPath.projected_derivative

example : ∀ (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Faces grid → ℝ)
    (_first : t0 < t1) (_second : t1 < t2),
    TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2 t1 = u1 := @TrajectoryPath.quadratic_middle

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (left right : ℝ) (w wdot force approximateForce u : ℝ → (Faces grid → ℝ))
    (b : TrajectorySlab.Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (q : ℝ) (_inside : q ∈ Set.Icc left right)
    (_zero : TrajectorySlab.error grid admitted c positive u w q = 0),
    countedNorm grid (TrajectorySlab.errorDot grid admitted c positive rate force u wdot q) ≤ b.eta :=
  @TrajectorySlab.zero_error_dot

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (left right : ℝ) (w wdot force approximateForce u : ℝ → (Faces grid → ℝ))
    (_reference : TrajectorySlab.Reference grid admitted c positive rate left right force u)
    (_curve : TrajectorySlab.Curve grid left right w wdot)
    (b : TrajectorySlab.Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (radius : ℝ)
    (_initial : countedNorm grid (TrajectorySlab.error grid admitted c positive u w left) ≤ radius),
    ∀ q ∈ Set.Icc left right, countedNorm grid (TrajectorySlab.error grid admitted c positive u w q) ≤
      TrajectorySlab.propagate radius b.growth b.eta (q - left) := @TrajectorySlab.slab_radius

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (reference_value raw : Faces grid → ℝ)
    (_closed : PressureGraph.SourceSolenoidal grid admitted c reference_value),
    squaredNorm grid (reference_value - raw) =
      squaredNorm grid (reference_value - Projection.P grid admitted c positive raw) +
        squaredNorm grid (Projection.Q grid admitted c positive raw) := @TrajectorySlab.initial_mismatch_split

example : ∀ (radius growth eta duration : ℝ),
    TrajectorySlab.propagate radius growth eta duration = Real.exp (growth * duration) * radius +
      TrajectorySlab.beta growth duration * eta := @TrajectorySlab.propagate_formula

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (left right : ℝ) (force u : ℝ → (Faces grid → ℝ))
    (_reference : TrajectorySlab.Reference grid admitted c positive rate left right force u)
    (middle : ℝ) (_first : left ≤ middle) (_second : middle ≤ right)
    (before beforeDot after afterDot approximateBefore approximateAfter : ℝ → (Faces grid → ℝ))
    (_curveBefore : TrajectorySlab.Curve grid left middle before beforeDot)
    (_curveAfter : TrajectorySlab.Curve grid middle right after afterDot)
    (boundsBefore : TrajectorySlab.Bounds grid admitted c positive rate left middle before beforeDot force approximateBefore)
    (boundsAfter : TrajectorySlab.Bounds grid admitted c positive rate middle right after afterDot force approximateAfter)
    (radius jump : ℝ)
    (_initial : countedNorm grid (TrajectorySlab.error grid admitted c positive u before left) ≤ radius)
    (_displacement : countedNorm grid (Projection.P grid admitted c positive (after middle) -
      Projection.P grid admitted c positive (before middle)) ≤ jump),
    ∀ q ∈ Set.Icc middle right, countedNorm grid (TrajectorySlab.error grid admitted c positive u after q) ≤
      TrajectorySlab.propagate
        (TrajectorySlab.propagate radius boundsBefore.growth boundsBefore.eta (middle - left) + jump)
        boundsAfter.growth boundsAfter.eta (q - middle) := @TrajectoryJump.two_slab_radius

/- Whole-slab contracts use actual absolute knots and the original zero force. -/
open TrajectoryPath TrajectoryPolynomial TrajectoryHull

example : ∀ (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : TrajectoryPath.Field grid)
    (_first : t0<t1) (_second : t1<t2) (t : ℝ),
    denominator t0 t1 t2 • TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2 t =
      eval2 (controls t0 t1 t2 u0 u1 u2) ((t-t0)/(t2-t0)) := @quadratic_controls

example : ∀ (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : TrajectoryPath.Field grid)
    (_first : t0<t1) (_second : t1<t2) (t : ℝ),
    ((t2-t0)*denominator t0 t1 t2) • quadraticDot grid t0 t1 t2 u0 u1 u2 t =
      2 • lerp (controls t0 t1 t2 u0 u1 u2 1-controls t0 t1 t2 u0 u1 u2 0)
        (controls t0 t1 t2 u0 u1 u2 2-controls t0 t1 t2 u0 u1 u2 1) ((t-t0)/(t2-t0)) := @quadratic_derivative_controls

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (t0 t1 t2 : ℝ) (u0 u1 u2 : TrajectoryPath.Field grid) (p0 p1 p2 : FaceTable.Cells grid → ℝ)
    (_first : t0<t1) (_second : t1<t2) (t : ℝ),
    residualDenominator t0 t1 t2 • TrajectoryAlgebra.rawResidual grid admitted c rate
      (TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2 t) (quadraticDot grid t0 t1 t2 u0 u1 u2 t)
      (-PressureGraph.gradientMap grid admitted c (pressureCurve grid t0 t1 t2 p0 p1 p2 t)) =
      eval4 (residualControls grid admitted c rate (t2-t0) (denominator t0 t1 t2)
        (controls t0 t1 t2 u0 u1 u2) (controls t0 t1 t2 p0 p1 p2)) ((t-t0)/(t2-t0)) := @quadratic_raw_numerator

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (t0 t1 : ℝ) (u0 u1 : TrajectoryPath.Field grid) (p0 p1 : FaceTable.Cells grid → ℝ)
    (_order : t0<t1) (t : ℝ),
    (2*(t1-t0)) • TrajectoryAlgebra.rawResidual grid admitted c rate (affine grid t0 t1 u0 u1 t)
      (affineDot grid t0 t1 u0 u1) (-PressureGraph.gradientMap grid admitted c (lerp p0 p1 ((t-t0)/(t1-t0)))) =
      eval2 (affineResidualControls grid admitted c rate (t1-t0) u0 u1 p0 p1) ((t-t0)/(t1-t0)) := @affine_raw_numerator

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (v : Fin 3 → TrajectoryPath.Field grid) (s bound : ℝ) (_inside : s ∈ Set.Icc (0 : ℝ) 1)
    (_rows : ∀ i row, streamingPenalty grid admitted c (v i) row ≤ bound) (row : FaceTable.Faces grid),
    streamingPenalty grid admitted c (eval2 v s) row ≤ bound := @penalty_eval2

example : ∀ (grid : ChannelLayout3) (_admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (ell0 : ℝ) (_positive : 0<ell0)
    (_x : ell0*(Navier.Channel3.nx grid : ℝ)^2 ≤ 16*(c .X : ℝ)^2)
    (_z : ell0*(Navier.Channel3.nz grid : ℝ)^2 ≤ 16*(c .Z : ℝ)^2)
    (_y : 2≤Navier.Channel3.ny grid → ell0*(Navier.Channel3.ny grid : ℝ)^2 ≤ 4*(c .Y : ℝ)^2),
    0<ell0 ∧ ell0≤PressureGap.ell grid c := @gap_admission

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (rate : Axis3 → ℝ≥0)
    (t0 t1 t2 : ℝ) (u0 u1 u2 : TrajectoryPath.Field grid) (p0 p1 p2 : FaceTable.Cells grid → ℝ)
    (_first : t0<t1) (_second : t1<t2) (R W L gamma k : ℝ)
    (_R0 : 0≤R) (_W0 : 0≤W) (_L0 : 0≤L) (_gamma0 : 0≤gamma) (_k0 : 0≤k)
    (_k_squared : 4*activeSquared grid c ≤ k^2)
    (_raw : ∀ i, squaredNorm grid (residualControls grid admitted c rate (t2-t0) (denominator t0 t1 t2)
      (controls t0 t1 t2 u0 u1 u2) (controls t0 t1 t2 p0 p1 p2) i) ≤ residualDenominator t0 t1 t2^2*R^2)
    (_velocity : ∀ i, squaredNorm grid (controls t0 t1 t2 u0 u1 u2 i) ≤ denominator t0 t1 t2^2*W^2)
    (_divergence : ∀ i, Navier.Semantics.PressureBounds.squareSum
      (PressureGraph.divergenceMap grid admitted c (controls t0 t1 t2 u0 u1 u2 i)) ≤ denominator t0 t1 t2^2*PressureGap.ell grid c*L^2)
    (_strain : ∀ i row, streamingPenalty grid admitted c (controls t0 t1 t2 u0 u1 u2 i) row ≤ denominator t0 t1 t2*gamma),
    TrajectorySlab.Bounds grid admitted c positive rate t0 t2
      (TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2) (quadraticDot grid t0 t1 t2 u0 u1 u2)
      (fun _ => 0) (fun t => -PressureGraph.gradientMap grid admitted c (pressureCurve grid t0 t1 t2 p0 p1 p2 t)) := @quadraticBounds

example : ∀ (v : Fin 5 → Unit → ℝ) (s bound : ℝ) (_inside : s ∈ Set.Icc (0 : ℝ) 1)
    (_left : ∀ i, ∑ j, left4 v i j^2 ≤ bound) (_right : ∀ i, ∑ j, right4 v i j^2 ≤ bound),
    (∑ j, eval4 v s j^2) ≤ bound := @split4_squared Unit _

end
