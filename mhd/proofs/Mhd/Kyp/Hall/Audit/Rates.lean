import Mhd.Frontiers.HallProfileRates
import Mhd.Frontiers.HallRateComparison
import Mhd.Frontiers.HallSplitInversion
import Mhd.Frontiers.HallSplitProfile

/-! Six-layer physical reductions, locality, thresholds and finite rates. -/

/-- info: 'Mhd.HallContrast.finite_strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.finite_strict_iff

/-- info: 'Mhd.HallContrast.finite_weak_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.finite_weak_iff

/-- info: 'Mhd.HallContrast.common_rate_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.common_rate_gap

/-- info: 'Mhd.HallContrast.common_at_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.common_at_rate

/-- info: 'Mhd.HallContrast.finite_rate_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.finite_rate_bracket

/-- info: 'Mhd.HallContrast.integer_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.integer_rates

/-- info: 'Mhd.HallContrast.separation_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.separation_at_one

/-- info: 'Mhd.HallSixLayer.noncommuting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.noncommuting

/-- info: 'Mhd.HallSixLayer.pointwise_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.pointwise_impossible

/-- info: 'Mhd.HallSixLayer.kernel_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.kernel_impossible

/-- info: 'Mhd.HallSixLayer.physical_common_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.physical_common_iff

/-- info: 'Mhd.HallSixLayer.physical_separate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.physical_separate_iff

/-- info: 'Mhd.HallSixLayer.repair_range_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.repair_range_two

/-- info: 'Mhd.HallSixLayer.repair_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.repair_feasible

/-- info: 'Mhd.HallSixLayer.repair_at_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.repair_at_one

/-- info: 'Mhd.HallSixLayer.nearest_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.nearest_range

/-- info: 'Mhd.HallContrast.rate_threshold_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.rate_threshold_all

/-- info: 'Mhd.HallContrast.rate_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.rate_threshold

/-- info: 'Mhd.HallContrast.frozen_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.frozen_excluded

/-- info: 'Mhd.HallContrast.Contact.rate_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.Contact.rate_limit

/-- info: 'Mhd.HallContrast.Contact.coefficientSq_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.Contact.coefficientSq_bounds

/-- info: 'Mhd.HallContrast.sharp_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.sharp_rate

/-- info: 'Mhd.HallSixLayer.Locality.ambient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.ambient_iff

/-- info: 'Mhd.HallSixLayer.Locality.finite_ambient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.finite_ambient_iff

/-- info: 'Mhd.HallSixLayer.Locality.live_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.live_iff

/-- info: 'Mhd.HallSixLayer.Locality.linear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.linear_iff

/-- info: 'Mhd.HallSixLayer.Locality.symmetry_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.symmetry_gap

/-- info: 'Mhd.HallSixLayer.Locality.linear_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.linear_bracket

/-- info: 'Mhd.HallSixLayer.Locality.sharp_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.sharp_radius

/-- info: 'Mhd.HallContrast.rate225_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.rate225_excluded

/-- info: 'Mhd.HallContrast.real_design_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.real_design_rates

/-- info: 'Mhd.HallContrast.lattice_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.lattice_excluded

/-- info: 'Mhd.HallContrast.small_denominator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.small_denominator_iff

/-- info: 'Mhd.HallContrast.SplitContact.rate_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.rate_limit

/-- info: 'Mhd.HallContrast.SplitContact.coefficient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.coefficient_bounds

/-- info: 'Mhd.HallContrast.sharp_live_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.sharp_live_rate

/-- info: 'Mhd.HallContrast.critical_lt_splitCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.critical_lt_splitCritical

/-- info: 'Mhd.HallContrast.live_rate_le_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.live_rate_le_common

/-- info: 'Mhd.HallContrast.common_coefficient_lt_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.common_coefficient_lt_live

/-- info: 'Mhd.HallSixLayer.Locality.nearest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.nearest_iff

/-- info: 'Mhd.HallSixLayer.Locality.finite_nearest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.finite_nearest_iff

/-- info: 'Mhd.HallSixLayer.Locality.Nearest.rate_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.Nearest.rate_gap

/-- info: 'Mhd.HallSixLayer.Locality.nearest_at_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.nearest_at_rate

/-- info: 'Mhd.HallSixLayer.Locality.minimumRate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.minimumRate_spec

/-- info: 'Mhd.HallContrast.SplitSupport.Contact.rate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitSupport.Contact.rate_eq

/-- info: 'Mhd.HallContrast.SplitSupport.Contact.finite_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitSupport.Contact.finite_error

/-- info: 'Mhd.HallSixLayer.Locality.split_profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.split_profile_bound

/-- info: 'Mhd.HallSixLayer.Locality.split_profile_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.split_profile_rate

/-- info: 'Mhd.HallSixLayer.Locality.split_profile_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSixLayer.Locality.split_profile_correction
