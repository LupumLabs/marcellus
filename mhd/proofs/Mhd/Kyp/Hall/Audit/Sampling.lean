import Mhd.Kyp.Hall.Locality.SampledBoostScalar
import Mhd.Kyp.Hall.Locality.SampledCertificateExample
import Mhd.Kyp.Hall.Locality.SampledFFTExample
import Mhd.Kyp.Hall.Locality.SampledFFTReplay
import Mhd.Kyp.Hall.Locality.SampledInverse
import Mhd.Kyp.Hall.Locality.SampledComplement
import Mhd.Kyp.Hall.Locality.SampledOddMass
import Mhd.Kyp.Hall.Locality.SampledResonanceEndpoint
import Mhd.Kyp.Hall.Locality.SampledResonanceSparse
import Mhd.Kyp.Hall.Locality.SampledDenseFinite
import Mhd.Kyp.Hall.Locality.SampledDenseBounds
import Mhd.Kyp.Hall.Locality.SampledExchange
import Mhd.Kyp.Hall.Locality.SampledMultiplier
import Mhd.Kyp.Hall.Locality.SampledMultiplierBarrier
import Mhd.Kyp.Hall.Locality.SampledMultiplierQuartic
import Mhd.Kyp.Hall.Locality.SampledFirstWeight

/-! Half-grid degree certificates and scalar improvements by extra degrees. -/

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.chebyshev_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.chebyshev_growth

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.boost_chebyshev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.boost_chebyshev

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.boost_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.boost_at

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.alternating_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.alternating_sum_eq_zero

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.reflected_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.reflected_mass

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.alternating_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.alternating_identity

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_lower_of_cosine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_lower_of_cosine

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_upper_of_cosine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_upper_of_cosine

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_of_cosine_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_of_cosine_pair

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_of_cosine_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_of_cosine_pair

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_fraction_of_integer_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_fraction_of_integer_pair

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.EnclosesCosine.of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.EnclosesCosine.of_error

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_four_of_integer_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_four_of_integer_pair

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.encloses_fft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.encloses_fft

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_fraction_of_fft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_fraction_of_fft

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_eight_of_fft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_eight_of_fft

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.LargeGrid.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.LargeGrid.sound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_fejer_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_fejer_of_le

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_sixth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_sixth

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_lower

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_upper

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.trim_of_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.trim_of_room

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_strict

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_boost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_boost

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_modulus

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_continuous

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_bijective

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_spec

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_iff_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_iff_error

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_bracket

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_cross

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.critical_mass_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.critical_mass_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.as_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.as_polynomial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.of_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.of_polynomial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.moments_iff_topWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.moments_iff_topWeight

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.complementMass_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.complementMass_odd

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.topWeight_odd_masses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.topWeight_odd_masses

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.moments_iff_alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.moments_iff_alternating

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.complement_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.complement_optimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_iff_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_iff_complement

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.cosine_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.cosine_pair_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.first_weight_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.first_weight_stability

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.optimal_first_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.optimal_first_weight

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.first_weight_chebyshev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.first_weight_chebyshev

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_attained

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_iff_error_or_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_iff_error_or_empty

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Resonance.kernel_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Resonance.kernel_identity

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Resonance.trial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Resonance.trial_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_of_alternation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_of_alternation

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_resonance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_resonance

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_resonance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_resonance

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_resonance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_resonance

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_resonance_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_resonance_lt

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degreeAt_resonance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degreeAt_resonance

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_endpoint_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_endpoint_quadratic

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_endpoint_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_endpoint_sqrt

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_sparse_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_sparse_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_chebyshev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_chebyshev

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_amplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_amplify

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_deficit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_sparse_limit_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_sparse_limit_of_pos

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_fixed_degree_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_fixed_degree_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.resample_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.resample_abs

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.meanMass_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.meanMass_min

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseScale_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseScale_compare

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_bracket

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseScale_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseScale_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_mem

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_endpoint_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_endpoint_linear

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_finite

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_dense_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_dense_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_bracket

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_error_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_error_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_slope

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.gapCost_tendsto

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_isGLB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_isGLB

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseDual

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseTrial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseTrial

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_lower

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.denseSlope_upper

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_last

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.last_degree_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.last_degree_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.pass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.pass_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.bracket

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.no_unshifted_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.no_unshifted_upper

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.Upper.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.Upper.finite

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.Lower.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.Lower.finite

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.upper_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.lower_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_multiplier

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degreeAt_multiplier_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degreeAt_multiplier_slack

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.scalarDegree_successor_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.scalarDegree_successor_slack

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplier_argument_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplier_argument_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_multiplier

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_multiplier_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_multiplier_slack

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_submultiplicative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_submultiplicative

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplier_zero_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplier_zero_slope

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplier_product_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplier_product_barrier

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_supermultiplicative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.minimumMass_supermultiplicative

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.critical_multiplier_mass_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.critical_multiplier_mass_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.bernstein_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.bernstein_second

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.stationary_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.stationary_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.deriv_zero

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.grid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.grid_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_multiplier_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_multiplier_deficit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_multiplier_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bestError_multiplier_quartic

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_multiplier_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_multiplier_deficit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_multiplier_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.bandwidth_multiplier_quartic

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.first_weight_of_mass_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.first_weight_of_mass_le_seven

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.optimal_first_weight_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.optimal_first_weight_window
