import Navier.Grid3.VortexStretching.EdgeDetermination
import Navier.Grid3.VortexStretching.ParityRecovery
import Navier.Grid3.VortexStretching.ShearedCounterexample

/-! Axiom checks for the observation limits and signed recovery theorems. -/

/-- info: 'Navier.Grid3.VortexStretching.Counterexamples.centeredCurl_any_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Counterexamples.centeredCurl_any_mean

/-- info: 'Navier.Grid3.VortexStretching.Counterexamples.observations_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Counterexamples.observations_eq

/-- info: 'Navier.Grid3.VortexStretching.Counterexamples.estimator_error_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Counterexamples.estimator_error_ge

/-- info: 'Navier.Grid3.VortexStretching.Counterexamples.zero_estimator_attains_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Counterexamples.zero_estimator_attains_bound

/-- info: 'Navier.Grid3.VortexStretching.Counterexamples.halfPeriodFilter_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Counterexamples.halfPeriodFilter_velocity

/-- info: 'Navier.Grid3.VortexStretching.Counterexamples.zero_retained_curl_rule_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Counterexamples.zero_retained_curl_rule_fails

/-- info: 'Navier.Grid3.VortexStretching.mean_add_sub_mem_omissionInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.mean_add_sub_mem_omissionInterval

/-- info: 'Navier.Grid3.VortexStretching.abs_mean_add_sub_le_of_omissionInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.abs_mean_add_sub_le_of_omissionInterval

/-- info: 'Navier.Grid3.VortexStretching.abs_mean_add_sub_sub_blockAlignment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.abs_mean_add_sub_sub_blockAlignment_le

/-- info: 'Navier.Grid3.VortexStretching.ParityRecovery.parityCurlMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.ParityRecovery.parityCurlMoment_eq

/-- info: 'Navier.Grid3.VortexStretching.ParityRecovery.mean_difference_eq_parityBlockAlignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.ParityRecovery.mean_difference_eq_parityBlockAlignment

/-- info: 'Navier.Grid3.VortexStretching.Counterexamples.estimator_with_retained_error_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Counterexamples.estimator_with_retained_error_ge

/-- info: 'Navier.Grid3.VortexStretching.ShearedCounterexample.centeredCurl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.ShearedCounterexample.centeredCurl_eq

/-- info: 'Navier.Grid3.VortexStretching.ShearedCounterexample.mean_velocityWithShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.ShearedCounterexample.mean_velocityWithShear

/-- info: 'Navier.Grid3.VortexStretching.ShearedCounterexample.varies_on_every_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.ShearedCounterexample.varies_on_every_axis

/-- info: 'Navier.Grid3.VortexStretching.centeredGradient_eq_of_edgeCurl_divergence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.centeredGradient_eq_of_edgeCurl_divergence_eq

/-- info: 'Navier.Grid3.VortexStretching.mean_eq_of_edgeCurl_divergence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.mean_eq_of_edgeCurl_divergence_eq
