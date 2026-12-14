import Mhd.Kyp.Hall.Locality.NoSymmetry
import Mhd.Kyp.Hall.Locality.SharpRate
import Mhd.Kyp.Hall.Locality.WaveStorage
import Mhd.Kyp.Hall.Locality.StencilRate
import Mhd.Kyp.Hall.Locality.RateCorrection
import Mhd.Kyp.Hall.Locality.RadiusCost
import Mhd.Kyp.Hall.Locality.RateClassification
import Mhd.Kyp.Hall.Locality.TwelveRate
import Mhd.Kyp.Hall.Locality.QuarticRate
import Mhd.Kyp.Hall.Locality.ModalContact
import Mhd.Kyp.Hall.Locality.DualExample
import Mhd.Kyp.Hall.Locality.PhysicalExpansion
import Mhd.Kyp.Hall.Locality.ContactFullExtrema
import Mhd.Kyp.Hall.Locality.AutomaticWindow

/-! Quadratic rate bounds and sharpness on homogeneous cycles. -/

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Strict.weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Strict.weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.weighted_mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.weighted_mode_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.linear_mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.linear_mode_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.poincare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.poincare

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.green_of_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.green_of_solve

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.green_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.green_exists

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Green.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Green.exchange

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Green.penalty_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Green.penalty_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Green.storage_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Green.storage_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Green.preserves_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Green.preserves_live

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Green.liveSymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Green.liveSymm

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.trialRate_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.trialRate_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.homogeneous_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.homogeneous_trial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.rate_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.rate_floor

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.strict_subset_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.strict_subset_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.sharp_rate_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.sharp_rate_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.endpoint_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.endpoint_limits

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.strict_without_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.strict_without_symmetry

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.below_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.below_floor

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.waves_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.waves_nonempty

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.live_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.live_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.mode_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.mode_G

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.performance_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.performance_sum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.compress

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.lift

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.strict_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.homogeneous_of_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.homogeneous_of_modes

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.of_action

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Stencil.symbol_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Stencil.symbol_spec

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Stencil.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Stencil.support

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Stencil.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Stencil.radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Stencil.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Stencil.action

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Stencil.gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Stencil.gain

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Stencil.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Stencil.trial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.stencil_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.stencil_trial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.stencil_79' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.stencil_79

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.stencil_rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.stencil_rounded

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.harmonic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.harmonic_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Harmonic.rate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Harmonic.rate_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Modal.blocks_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Modal.blocks_pos

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Modal.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Modal.bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Modal.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Modal.trial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.jet_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.jet_trial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.modal_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.modal_mem

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.weak_rate_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.weak_rate_lower

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.modal_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.modal_upper

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.finite_rate_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.finite_rate_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.inverse_gap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.inverse_gap_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.cubic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.cubic_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.rate_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.rate_correction

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.correction_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.correction_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_subset

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.stencil_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.stencil_mem

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.locality_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.locality_cost

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.second_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.second_gap

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DarkCompression.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DarkCompression.compress

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.weak_mode_of_dark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.weak_mode_of_dark

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Recovery.strict_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Recovery.strict_of_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.bounded_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.bounded_mode

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.recover_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.recover_mode

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.mode_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.mode_open

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.mode_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.mode_closure

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.lift_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.lift_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.inf_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.inf_budget

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.strict_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.strict_of_first

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.first_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.first_floor

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.homogeneous_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.homogeneous_of_first

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.weak_iff_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.weak_iff_first

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.inf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.inf_pos

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.weak_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.weak_attained

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.weak_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.weak_interval

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Strict.above_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Strict.above_floor

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.strict_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.strict_interval

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.strict_iff_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.strict_iff_first

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.same_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.same_infimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Recovery.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Recovery.project

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.FirstMode.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.FirstMode.feasible_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.weak_iff_scalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.weak_iff_scalars

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.TwelveRate.bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.TwelveRate.bracket

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.complete

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.quartic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.quartic_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.cost_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.cost_strict

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.harmonic

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.necessary

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.budget_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.budget_guard

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.critical

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.minimum_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.minimum_gap

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.domain

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.above

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.unique

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_below

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.balanced

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.valid_of_diagonals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.valid_of_diagonals

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.unscale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.unscale

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.interior

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.lift

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_lift

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.feasible

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.at_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.at_floor

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.threshold_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.weak_iff_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.weak_iff_quartic

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.strict_iff_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.strict_iff_quartic

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.cost_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.cost_split

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.cost_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.cost_nonneg

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.line

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.interval

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.endpoints

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_interval

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.modal_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.modal_necessary

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.modal_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.modal_contact

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.modal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.modal_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.strict_modal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.strict_modal_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.optimal_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.optimal_segment

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.spectrum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.separate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.stationary

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.strict

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.strict_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.weak_iff_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.weak_iff_approx

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.weak_or_recession' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.weak_or_recession

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.weak_iff_of_no_recession' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.weak_iff_of_no_recession

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.Example.onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.Example.onto

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.Example.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.Example.harmonic

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.Example.no_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.Example.no_storage

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Dual.Example.regular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Dual.Example.regular_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.upper_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.upper_test

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Jet.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Jet.lower

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Jet.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Jet.upper

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.IsContact.jet_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle.polynomial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle.polynomial_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle.sinc_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle.sinc_error

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle.ratio_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle.ratio_error

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.angle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.angle_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.intermediate_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.intermediate_infimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.physical_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.physical_expansion

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.form

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.kernel

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.storage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.storage_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.identify

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_full

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.circle

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.Circle.residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.Circle.residual_eq

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.Circle.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.Circle.zero

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.Circle.extremal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact.Circle.extremal

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_extrema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Envelope.contact_extrema

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Window.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Window.bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.square_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Window.mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Window.mode

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Window.generator_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Window.generator_live

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Window.compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Window.compressed

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Window.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Window.physical

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.admissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.admissible_iff
