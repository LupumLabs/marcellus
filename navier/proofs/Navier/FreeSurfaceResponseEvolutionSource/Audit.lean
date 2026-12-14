import Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution

/-! Final source/one-cell/local-two-cell standard-axiom audit. -/

#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyRefusal
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.DURATION_LIMBS
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EVOLUTION_WORK_BOUND
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound.initial_squared_multiplier
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound.residual_allowance
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound.impl.charge
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.shifted_duration_word
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.duration_ratio
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.allowance
#print axioms NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.SquaredResidualCharge.evolution_energy_bound
#print axioms NavierFreeSurfaceResponseResidualSource.reference.NonZeroRegister.register
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.one_limb_value
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.low_digit_exact
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.joined_digits_exact
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.last_digit_exact
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationPacking.shifted_duration_word_spec
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationPacking.shifted_duration_word_successful
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationRatio.duration_ratio_spec
#print axioms Navier.FreeSurfaceResponseEvolutionSource.DurationRatio.duration_ratio_successful
#print axioms Navier.FreeSurfaceResponseEvolutionSource.AllowanceAlgebra.quotient
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Allowance.successful
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Constructor.initial_multiplier_call
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Constructor.allowance_readout_call
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Constructor.charge_readout_call
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Constructor.successful
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Constructor.refused
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Constructor.returned_charge_call
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Constructor.returned_budget_frame
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Meaning.allowanceQ
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Meaning.Contract
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Meaning.successful
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Meaning.successful_readouts
#print axioms Navier.FreeSurfaceResponseEvolutionSource.Meaning.allowance_real
#print axioms Navier.FreeSurfaceResponseEvolutionSource.CompletedSource.finish_constructor_successful
#print axioms Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution.finish_evolution_energy_bound
#print axioms Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution.finish_two_cell_checked_bound
#print axioms Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution.finish_two_cell_charged_bound

run_cmd do
  let roots : Array Lean.Name := #[
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyRefusal,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.DURATION_LIMBS,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EVOLUTION_WORK_BOUND,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound.initial_squared_multiplier,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound.residual_allowance,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.EvolutionEnergyBound.impl.charge,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.shifted_duration_word,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.duration_ratio,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.allowance,
    ``NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.evolution.SquaredResidualCharge.evolution_energy_bound,
    ``NavierFreeSurfaceResponseResidualSource.reference.NonZeroRegister.register,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.one_limb_value,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.low_digit_exact,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.joined_digits_exact,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationDigits.last_digit_exact,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationPacking.shifted_duration_word_spec,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationPacking.shifted_duration_word_successful,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationRatio.duration_ratio_spec,
    ``Navier.FreeSurfaceResponseEvolutionSource.DurationRatio.duration_ratio_successful,
    ``Navier.FreeSurfaceResponseEvolutionSource.AllowanceAlgebra.quotient,
    ``Navier.FreeSurfaceResponseEvolutionSource.Allowance.successful,
    ``Navier.FreeSurfaceResponseEvolutionSource.Constructor.initial_multiplier_call,
    ``Navier.FreeSurfaceResponseEvolutionSource.Constructor.allowance_readout_call,
    ``Navier.FreeSurfaceResponseEvolutionSource.Constructor.charge_readout_call,
    ``Navier.FreeSurfaceResponseEvolutionSource.Constructor.successful,
    ``Navier.FreeSurfaceResponseEvolutionSource.Constructor.refused,
    ``Navier.FreeSurfaceResponseEvolutionSource.Constructor.returned_charge_call,
    ``Navier.FreeSurfaceResponseEvolutionSource.Constructor.returned_budget_frame,
    ``Navier.FreeSurfaceResponseEvolutionSource.Meaning.allowanceQ,
    ``Navier.FreeSurfaceResponseEvolutionSource.Meaning.Contract,
    ``Navier.FreeSurfaceResponseEvolutionSource.Meaning.successful,
    ``Navier.FreeSurfaceResponseEvolutionSource.Meaning.successful_readouts,
    ``Navier.FreeSurfaceResponseEvolutionSource.Meaning.allowance_real,
    ``Navier.FreeSurfaceResponseEvolutionSource.CompletedSource.finish_constructor_successful,
    ``Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution.finish_evolution_energy_bound,
    ``Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution.finish_two_cell_checked_bound,
    ``Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution.finish_two_cell_charged_bound
  ]
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    for dependency in axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {root}"
  Lean.logInfo m!"CHECKED_EVOLUTION_SOURCE_ROOT_COUNT {roots.size}"
