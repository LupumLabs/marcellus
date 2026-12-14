import Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer

/-! Combined source, modal, returned-component and evolution contract audit. -/

#print axioms Navier.Semantics.FreeSurfaceModalPathEnergy.pathEnergy
#print axioms Navier.Semantics.FreeSurfaceModalPathEnergy.mixed_path_energy_bound
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.secondL2_rate
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.formCoefficients
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.rateFormCoefficients
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.original_rate_coefficients
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateRate
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_derivative
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_continuous
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateRate_continuous
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState_continuous
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState_derivative
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_memLp
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateRate_memLp
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState_memLp
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidate_weak_time_derivative
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_start
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPath.original_rate_coordinates
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.physicalResidual_split
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeLoad
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeMomentumDefect
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeKinematicDefect
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeLoad_continuous
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeMomentumDefect_continuous
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeKinematicDefect_continuous
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeLoad_memLp
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeMomentumDefect_memLp
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeKinematicDefect_memLp
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.reconstruction_balance
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.reference_subtraction
#print axioms Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.error_trace_and_original_initial
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.errorForm
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.errorState
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.initialEnergy
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.cataloguePathEnergy
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.modeMomentumIntegral
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.modeKinematicIntegral
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.momentumIntegral_eq_sum
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.kinematicIntegral_eq_sum
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.cataloguePathEnergy_le_sum
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.catalogue_path_energy_bound
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.finish_conditional_evolution_bound
#print axioms Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.endpoint_error_le_cataloguePathEnergy
#print axioms Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.checked_endpoint_join
#print axioms Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.charged_endpoint_join
#print axioms Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.checked_root_uncertainty
#print axioms Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.charged_root_uncertainty
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.mk
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.form
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.state
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.memLp
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.weak
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.continuous
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.represents
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.zeroHeight
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.zeroHeight_apply
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.zeroHeight_norm
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentumInsert_norm
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.physicalMomentum
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.physicalMomentum_apply
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentum_path_apply
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentum_path_representation
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentum_path_integral_bound
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidal
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverse
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematic
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.densityIntegral
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.densityIntegral_eq_sum
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidalIntegral
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverseIntegral
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematicIntegral
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidal_coefficients
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverse_coefficients
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematic_coefficients
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.component_quotient_eq_phases
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidal_quotient
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverse_quotient
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematic_quotient
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.momentumIntegral
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.momentumIntegral_le_densities
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.kinematicIntegral_phases
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.finish_components
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.readouts
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.finish_readouts
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.mk
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.receipt
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.denominator
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.positive
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.poloidal
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.transverse
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.kinematic
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.momentum_bound

run_cmd do
  let roots : Array Lean.Name := #[
    ``Navier.Semantics.FreeSurfaceModalPathEnergy.pathEnergy,
    ``Navier.Semantics.FreeSurfaceModalPathEnergy.mixed_path_energy_bound,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.secondL2_rate,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.formCoefficients,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.rateFormCoefficients,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.original_rate_coefficients,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateRate,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_derivative,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_continuous,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateRate_continuous,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState_continuous,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState_derivative,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_memLp,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateRate_memLp,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateState_memLp,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidate_weak_time_derivative,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.candidateForm_start,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPath.original_rate_coordinates,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.physicalResidual_split,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeLoad,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeMomentumDefect,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeKinematicDefect,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeLoad_continuous,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeMomentumDefect_continuous,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeKinematicDefect_continuous,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeLoad_memLp,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeMomentumDefect_memLp,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.nativeKinematicDefect_memLp,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.reconstruction_balance,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.reference_subtraction,
    ``Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison.error_trace_and_original_initial,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.errorForm,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.errorState,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.initialEnergy,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.cataloguePathEnergy,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.modeMomentumIntegral,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.modeKinematicIntegral,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.momentumIntegral_eq_sum,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.kinematicIntegral_eq_sum,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.cataloguePathEnergy_le_sum,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.catalogue_path_energy_bound,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.finish_conditional_evolution_bound,
    ``Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.endpoint_error_le_cataloguePathEnergy,
    ``Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.checked_endpoint_join,
    ``Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.charged_endpoint_join,
    ``Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.checked_root_uncertainty,
    ``Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer.charged_root_uncertainty,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.mk,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.form,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.state,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.memLp,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.weak,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.continuous,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolution.SameDataWeakReference.represents,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.zeroHeight,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.zeroHeight_apply,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.zeroHeight_norm,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentumInsert_norm,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.physicalMomentum,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.physicalMomentum_apply,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentum_path_apply,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentum_path_representation,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum.momentum_path_integral_bound,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidal,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverse,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematic,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.densityIntegral,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.densityIntegral_eq_sum,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidalIntegral,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverseIntegral,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematicIntegral,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidal_coefficients,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverse_coefficients,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematic_coefficients,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.component_quotient_eq_phases,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.poloidal_quotient,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.transverse_quotient,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields.kinematic_quotient,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.momentumIntegral,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.momentumIntegral_le_densities,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.kinematicIntegral_phases,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.finish_components,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.readouts,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.finish_readouts,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.mk,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.receipt,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.denominator,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.positive,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.poloidal,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.transverse,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.kinematic,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedComponent.Meaning.momentum_bound
  ]
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    for dependency in axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {root}"
  Lean.logInfo m!"CHECKED_ROOT_COUNT {roots.size}"
  let env ← Lean.getEnv
  let modules := env.header.moduleNames.map fun module => Lean.Json.str module.toString
  Lean.logInfo m!"ACTUAL_IMPORTS_JSON {Lean.Json.compress (.arr modules)}"
