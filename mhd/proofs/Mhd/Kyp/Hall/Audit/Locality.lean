import Mhd.Kyp.Hall.Locality.CommonStorage
import Mhd.Kyp.Hall.Locality.CosineExchange
import Mhd.Kyp.Hall.Locality.CycleMode
import Mhd.Kyp.Hall.Locality.DefectResonance
import Mhd.Kyp.Hall.Locality.EightSite
import Mhd.Kyp.Hall.Locality.ModeRate
import Mhd.Kyp.Hall.Locality.ResonanceBand
import Mhd.Kyp.Hall.Locality.SixteenSite
import Mhd.Kyp.Hall.Locality.RadiusBounds
import Mhd.Kyp.Hall.Locality.SampledRadius
import Mhd.Kyp.Hall.Locality.SampledThreshold
import Mhd.Kyp.Hall.Locality.SampledRecovery
import Mhd.Kyp.Hall.Locality.SampledOpen
import Mhd.Kyp.Hall.Locality.SampledBoost
import Mhd.Kyp.Hall.Locality.SampledLog
import Mhd.Kyp.Hall.Locality.PhysicalRecovery
import Mhd.Kyp.Hall.Locality.PhysicalExamples
import Mhd.Kyp.Hall.Locality.PhysicalOddEleven
import Mhd.Kyp.Hall.Locality.SampledPriceLimit
import Mhd.Kyp.Hall.Locality.PhysicalBudgetMinimum
import Mhd.Kyp.Hall.Locality.PhysicalBudgetSaturation
import Mhd.Kyp.Hall.Locality.DefectFrontierContinuity
import Mhd.Kyp.Hall.Locality.DefectFrontierLipschitz
import Mhd.Kyp.Hall.Locality.SampledExchangePrice
import Mhd.Kyp.Hall.Locality.SampledMultiplierRate

/-! Cycle symmetry, modal bounds, signed moments and physical radius obstructions. -/

/-- info: 'Mhd.HallCycle.LiveSymm.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.LiveSymm.rectangle

/-- info: 'Mhd.HallCycle.ambient_of_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.ambient_of_live

/-- info: 'Mhd.HallCycle.unique_of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.unique_of_agrees

/-- info: 'Mhd.HallCycle.extension_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.extension_gap

/-- info: 'Mhd.HallCycle.automatic_symmetry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.automatic_symmetry_iff

/-- info: 'Mhd.HallCycle.Eight.scalar_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.Eight.scalar_exact

/-- info: 'Mhd.HallCycle.Eight.radius_two_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.Eight.radius_two_excluded

/-- info: 'Mhd.HallCycle.Eight.finite_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycle.Eight.finite_excluded

/-- info: 'Mhd.HallCycleMode.traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycleMode.traces

/-- info: 'Mhd.HallCycleMode.strict_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycleMode.strict_interval

/-- info: 'Mhd.HallCycleMode.rate_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycleMode.rate_lower

/-- info: 'Mhd.HallCycleMode.trial_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycleMode.trial_hermitian

/-- info: 'Mhd.HallCycleMode.trial_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycleMode.trial_diagonal

/-- info: 'Mhd.HallCycleMode.endpoint_no_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCycleMode.endpoint_no_lift

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.G_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.G_zero

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.affine

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.nodes_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.nodes_cos

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.quadratic_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.quadratic_optimum

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.cubic_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.cubic_optimum

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.least_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.least_degree

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.scalar_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.scalar_witness

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.radius_four_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.radius_four_excluded

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.finite_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.finite_excluded

/-- info: 'Mhd.Kyp.Hall.Locality.Sixteen.radius_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.Sixteen.radius_lower

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.root_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.root_unique

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.separator

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.dense_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.dense_obstruction

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.generator_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.generator_orthogonal

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.test_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.test_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.rotation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.rotation_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.dark_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.dark_wave

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.mode_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.quadratic_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.quadratic_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.C_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.C_skew

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.amplitude_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.amplitude_separator

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.ramp_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.ramp_identity

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.certificate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.certificate_nonneg

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.rotation_rate_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.rotation_rate_gap

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.resonance_rate_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.resonance_rate_gap

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.rate_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.rate_lower_bound

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.contrast_one_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.contrast_one_rate

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.forbidden_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.forbidden_band

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.signed_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.signed_response

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.common_storage_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.common_storage_sign

/-- info: 'Mhd.Kyp.Hall.Locality.DefectResonance.no_common_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.DefectResonance.no_common_storage

/-- info: 'Mhd.Kyp.Hall.Locality.CosineExchange.strict_sixth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.CosineExchange.strict_sixth_iff

/-- info: 'Mhd.Kyp.Hall.Locality.CosineExchange.cosine_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.CosineExchange.cosine_optimum

/-- info: 'Mhd.Kyp.Hall.Locality.CosineExchange.cosine_derivative_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Locality.CosineExchange.cosine_derivative_envelope

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.affine_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.affine_transfer

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.weak_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.weak_transfer

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.equal_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.equal_transfer

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.transfer_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.transfer_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.box_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.box_affine

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.box_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.box_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.box_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.box_strict

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.affine_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.affine_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.weak_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.weak_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.low_rate_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.low_rate_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.mode_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.mode_rigidity

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.mode_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.mode_transfer

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.transfer_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.transfer_split

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.projected_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.projected_transfer

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.odd_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.odd_projection

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.overlap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.overlap_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.spectral_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.spectral_box

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.near_optimal_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.near_optimal_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.radius_premium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.radius_premium

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.rounded_premium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.rounded_premium

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.dense_trial_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.dense_trial_upper

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.RadiusBound.rounded_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.RadiusBound.rounded_gap

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.grid

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_of_primal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_of_primal

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_of_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_of_samples

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.trace_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.trace_degree

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.sampled_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.sampled_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.sampled_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.sampled_rigidity

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.gain_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.gain_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.annihilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.annihilate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dual

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dual_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dual_rigidity

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dual_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dual_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.mass_gt_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.mass_gt_six

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.degree_le_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.necessary

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.sufficient

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_at_two_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_at_two_more

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_bracket

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.of_coeff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.to_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.to_coeff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.folded

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_wave

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dirichlet_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dirichlet_degree

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dirichlet_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dirichlet_kill

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dirichlet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dirichlet_le

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_degree

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_nonneg

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_fejer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_fejer

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dilate_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dilate_at

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_at

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.dilate_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.dilate_passes

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fold_passes

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.compare_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.compare_degrees

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.uniform_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.uniform_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.endpoint_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.endpoint_limits

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.transplant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.transplant

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.above

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.below

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_le

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_decay

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.positive_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.positive_mass

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fejer_positive

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.low_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.low_mass

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.inverse_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.inverse_cost

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.first_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.first_three

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.rate_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.rate_mass

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.mass_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.mass_gap

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_recovery

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.diverges

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.coeff_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.coeff_good

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_of_good

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Harmonics.mono

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.average

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.full

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.norm_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.bounded

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature.shifted

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.quadrature

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.shifts

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.trim

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.slack_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.slack_pos

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.passes_budget

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.fraction_upper

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_budget

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.separation

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.critical_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.critical_divergence

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.quadratic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.quadratic_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.finite_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.finite_separation

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.log_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.log_obstruction

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.near_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.near_minimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_boost_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_boost_of_budget

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_boost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_boost

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_boost_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_boost_small

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_at_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_at_fraction

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.live_of_channels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.live_of_channels

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Recovery.Weights.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Recovery.Weights.penalty

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.weak_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.weak_average

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.isClosed_weak_of_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.isClosed_weak_of_preserving

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_weak_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_weak_attained

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_strict_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_strict_of_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_weak_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_weak_mono

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Strict.open_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Strict.open_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_weak_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_weak_interval

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_strict_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_strict_above

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_strict_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_strict_interval

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_same_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_same_infimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_at_any_larger_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.strict_at_any_larger_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.compression

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.kernel_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.kernel_of_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.projected

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Matched.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Matched.action

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.signs

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.perturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.perturb

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.doubled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.doubled

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_strict_same_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_strict_same_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_strict_iff_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_strict_iff_nonempty

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_intervals_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_intervals_of_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.radius_eq

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.gap_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.gap_eigen

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.test_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.check_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.check_of_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.even_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.even_value

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.odd_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.odd_value

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_of_check

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.action

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.realize

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.weak_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.weak_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.strict_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.check_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Fits.velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Fits.velocity

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_of_residual

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_of_seventh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_of_seventh

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Test.odd_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Test.odd_bound

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.odd_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.odd_envelope

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.odd_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.odd_mass

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_of_odd_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_of_odd_mass

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_six

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_eight

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_eleven

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.scaled_sine_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.scaled_sine_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.cost_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.cost_necessary

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.cost_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.cost_sufficient

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.scaledCost_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.scaledCost_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.price_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.price_bounds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Waves.of_action_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Waves.of_action_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.design_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.design_of_kernel

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.covers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.covers_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.beats_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.beats_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.mix

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.fundable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.fundable_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.covers_iff_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.covers_iff_peak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.beats_iff_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.beats_iff_peak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.realize_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.realize_weak

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.realize_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.realize_strict

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.weak_rate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.weak_rate_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.strict_rate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.strict_rate_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.peak_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.peak_minimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.peak_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.peak_infimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_weak_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_weak_saturation

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.local_strict_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.local_strict_saturation

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.strict_same_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.strict_same_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Weak.admissible_same_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Weak.admissible_same_radius

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.closed_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.closed_joint

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.open_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.open_joint

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.intervals

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.open_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.open_domain

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.continuous_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.continuous_minimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.escape

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.diverges

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.strict_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.strict_margin

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.contrast_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.contrast_loss

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.shift

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.separation

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.transfer

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.compare

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.two_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.Margin.two_point

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.lipschitz_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.lipschitz_certificate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.locally_lipschitz_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.DefectFrontier.locally_lipschitz_minimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.necessary_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.necessary_linear

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.sufficient_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange.sufficient_linear

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplierRate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplierRate_mem

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplierRate_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplierRate_one

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.scalarDegree_successor_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.scalarDegree_successor_rate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplierRate_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.multiplierRate_limit

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.cost_necessary_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.cost_necessary_high

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Sampled.price_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Sampled.price_exclusion
