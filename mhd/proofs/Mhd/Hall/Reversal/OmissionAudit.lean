import Mhd.Bridges.HallOmission.Counterexample
import Mhd.Bridges.HallOmission.Threshold
import Mhd.Hall.Reversal.Abrupt
import Mhd.Hall.Reversal.Blind
import Mhd.Hall.Reversal.CollisionOrder

/-! Loss prediction from partial records and sharp obstructions to omission. -/

/-- info: 'Mhd.HallReversal.exists_blind_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.exists_blind_pair

/-- info: 'Mhd.HallReversal.zero_window_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.zero_window_minimax

/-- info: 'Mhd.HallReversal.accumulating_times_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.accumulating_times_minimax

/-- info: 'Mhd.HallReversal.full_window_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.full_window_minimax

/-- info: 'Mhd.HallReversal.continuous_full_window_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.continuous_full_window_minimax

/-- info: 'Mhd.HallReversal.Delayed.exists_kernel_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Delayed.exists_kernel_block

/-- info: 'Mhd.HallReversal.Delayed.survival_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Delayed.survival_interval

/-- info: 'Mhd.HallReversal.Delayed.optimal_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Delayed.optimal_budget

/-- info: 'Mhd.HallReversal.Delayed.exponential_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Delayed.exponential_budget

/-- info: 'Mhd.HallReversal.Delayed.tied_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Delayed.tied_rates

/-- info: 'Mhd.HallReversal.Delayed.risk_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Delayed.risk_transfer

/-- info: 'Mhd.HallReversal.Delayed.risk_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Delayed.risk_tendsto

/-- info: 'Mhd.HallReversal.Collision.trace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.trace_iff

/-- info: 'Mhd.HallReversal.Collision.trace_deriv_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.trace_deriv_ne

/-- info: 'Mhd.HallReversal.Collision.firstEven_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.firstEven_least

/-- info: 'Mhd.HallReversal.Collision.firstOdd_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.firstOdd_least

/-- info: 'Mhd.HallReversal.Collision.mass_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.mass_gap

/-- info: 'Mhd.HallReversal.Collision.limiting_loss_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.limiting_loss_risk

/-- info: 'Mhd.HallReversal.Collision.eventually_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.eventually_collision

/-- info: 'Mhd.HallReversal.Collision.slowModes_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.slowModes_ncard

/-- info: 'Mhd.HallReversal.Collision.OrderedSpectrum.tendsto_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.OrderedSpectrum.tendsto_rates

/-- info: 'Mhd.HallReversal.Collision.OrderedSpectrum.threshold_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.OrderedSpectrum.threshold_margin

/-- info: 'Mhd.HallReversal.Collision.OrderedSpectrum.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.OrderedSpectrum.budget_iff

/-- info: 'Mhd.HallReversal.Collision.OrderedSpectrum.budget_iff_of_uniform_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.OrderedSpectrum.budget_iff_of_uniform_error

/-- info: 'Mhd.HallReversal.Omission.contractive_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.contractive_cross

/-- info: 'Mhd.HallReversal.Omission.average_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.average_projection

/-- info: 'Mhd.HallReversal.Omission.phase_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.phase_collision

/-- info: 'Mhd.HallReversal.Omission.quarter_square_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.quarter_square_spec

/-- info: 'Mhd.HallReversal.Omission.certify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.certify_spec

/-- info: 'Mhd.HallReversal.Omission.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.accepts_iff

/-- info: 'Mhd.HallReversal.Omission.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.decoded

/-- info: 'Mhd.HallReversal.Omission.ramp_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.ramp_accepts

/-- info: 'Mhd.HallReversal.Omission.loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.loss_bound

/-- info: 'Mhd.HallReversal.Omission.diagonal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.diagonal_bound

/-- info: 'Mhd.HallReversal.Omission.ramp_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.ramp_loss

/-- info: 'Mhd.HallReversal.Omission.coupling_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.coupling_required

/-- info: 'Mhd.HallReversal.Collision.orderedSpectrum_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.orderedSpectrum_exists

/-- info: 'Mhd.HallReversal.Collision.sharp_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.sharp_budget_iff

/-- info: 'Mhd.HallReversal.eventually_abrupt_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.eventually_abrupt_on_compact

/-- info: 'Mhd.HallReversal.eventually_abrupt_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.eventually_abrupt_pair

/-- info: 'Mhd.HallReversal.eventually_abrupt_loss_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.eventually_abrupt_loss_error

/-- info: 'Mhd.HallReversal.Collision.slowMass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.slowMass_bounds

/-- info: 'Mhd.HallReversal.Collision.OrderedSpectrum.one_quadratic_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Collision.OrderedSpectrum.one_quadratic_reading

/-- info: 'Mhd.HallReversal.Omission.quadratic_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Omission.quadratic_loss
