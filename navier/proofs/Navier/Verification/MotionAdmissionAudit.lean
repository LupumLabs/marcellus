import Navier.Verification.MotionAdmissionRegressions

/-! Exact axiom guards for the extracted constructor and admission proofs.
The raw foreign expect_failed template is inventoried separately and never imported. -/

/-- info: 'NavierMotionAdmissionSource.core.option.Option.expect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierMotionAdmissionSource.core.option.Option.expect

/-- info: 'NavierMotionAdmissionSource.core.option.Option.ok_or' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierMotionAdmissionSource.core.option.Option.ok_or

/-- info: 'NavierMotionAdmissionSource.reference.history.CircleMotion.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierMotionAdmissionSource.reference.history.CircleMotion.new

/-- info: 'Navier.Verification.MotionAdmission.WordsAdmitted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.WordsAdmitted

/-- info: 'Navier.Verification.MotionAdmission.refusal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.refusal

/-- info: 'Navier.Verification.MotionAdmission.refusal_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.refusal_none_iff

/-- info: 'Navier.Verification.MotionAdmission.refusal_nonfinite_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.refusal_nonfinite_length

/-- info: 'Navier.Verification.MotionAdmission.refusal_negative_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.refusal_negative_length

/-- info: 'Navier.Verification.MotionAdmission.refusal_zero_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.refusal_zero_length

/-- info: 'Navier.Verification.MotionAdmission.refusal_nonfinite_velocity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.refusal_nonfinite_velocity

/-- info: 'Navier.Verification.MotionAdmission.Encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.Encoding

/-- info: 'Navier.Verification.MotionAdmission.ResultSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.ResultSpec

/-- info: 'Navier.Verification.MotionAdmission.encoding_motion_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.encoding_motion_inputs

/-- info: 'Navier.Verification.MotionAdmission.encoding_half_period_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.encoding_half_period_positive

/-- info: 'Navier.Verification.MotionAdmission.encoding_modulus_twice_half_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.encoding_modulus_twice_half_period

/-- info: 'Navier.Verification.MotionAdmission.decoded33_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.decoded33_capacity

/-- info: 'Navier.Verification.MotionAdmission.decoded33_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.decoded33_success

/-- info: 'Navier.Verification.MotionAdmission.shifted66_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.shifted66_capacity

/-- info: 'Navier.Verification.MotionAdmission.modulus_placement_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.modulus_placement_success

/-- info: 'Navier.Verification.MotionAdmission.half_period_placement_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.half_period_placement_success

/-- info: 'Navier.Verification.MotionAdmission.placements_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.placements_nonzero

/-- info: 'Navier.Verification.MotionAdmission.circumference_decoder_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.circumference_decoder_spec

/-- info: 'Navier.Verification.MotionAdmission.circumference_decoder_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.circumference_decoder_admitted

/-- info: 'Navier.Verification.MotionAdmission.circumference_decoding_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.circumference_decoding_success

/-- info: 'Navier.Verification.MotionAdmission.velocity_decoder_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.velocity_decoder_admitted

/-- info: 'Navier.Verification.MotionAdmission.actual_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new

/-- info: 'Navier.Verification.MotionAdmission.actual_expect_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_expect_some

/-- info: 'Navier.Verification.MotionAdmission.actual_expect_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_expect_none

/-- info: 'Navier.Verification.MotionAdmission.actual_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_spec

/-- info: 'Navier.Verification.MotionAdmission.actual_new_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_total

/-- info: 'Navier.Verification.MotionAdmission.actual_new_ne_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_ne_fail

/-- info: 'Navier.Verification.MotionAdmission.actual_new_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_no_capacity

/-- info: 'Navier.Verification.MotionAdmission.actual_expect_after_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_expect_after_placement

/-- info: 'Navier.Verification.MotionAdmission.actual_new_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_error_iff

/-- info: 'Navier.Verification.MotionAdmission.actual_new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_success_iff

/-- info: 'Navier.Verification.MotionAdmission.actual_new_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_encoding

/-- info: 'Navier.Verification.MotionAdmission.actual_new_exact_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_exact_fields

/-- info: 'Navier.Verification.MotionAdmission.actual_new_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_admitted

/-- info: 'Navier.Verification.MotionAdmission.actual_new_motion_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_motion_inputs

/-- info: 'Navier.Verification.MotionAdmission.actual_new_defect_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_defect_total

/-- info: 'Navier.Verification.MotionAdmission.actual_new_after_delay_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmission.actual_new_after_delay_total

/-- info: 'Navier.Verification.MotionAdmissionRegressions.positive_zero_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.positive_zero_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.negative_zero_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.negative_zero_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.zero_before_invalid_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.zero_before_invalid_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.negative_finite_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.negative_finite_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.negative_infinity_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.negative_infinity_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.nan_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.nan_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.positive_length_invalid_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.positive_length_invalid_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.positive_zero_velocity_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.positive_zero_velocity_decoder

/-- info: 'Navier.Verification.MotionAdmissionRegressions.negative_zero_velocity_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.negative_zero_velocity_decoder

/-- info: 'Navier.Verification.MotionAdmissionRegressions.negative_velocity_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.negative_velocity_decoder

/-- info: 'Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_words_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_words_admitted

/-- info: 'Navier.Verification.MotionAdmissionRegressions.maximum_finite_words_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.maximum_finite_words_admitted

/-- info: 'Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_decoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_decoding

/-- info: 'Navier.Verification.MotionAdmissionRegressions.maximum_finite_decoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.maximum_finite_decoding

/-- info: 'Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_scaling

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_positive_zero_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_positive_zero_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_zero_before_invalid_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_zero_before_invalid_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_before_invalid_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_before_invalid_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_negative_finite_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_negative_finite_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_negative_before_invalid_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_negative_before_invalid_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_negative_infinity_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_negative_infinity_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_nan_length_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_nan_length_priority

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_positive_length_invalid_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_positive_length_invalid_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_positive_length_nan_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_positive_length_nan_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_positive_zero_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_positive_zero_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_negative_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_negative_velocity

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_minimum_subnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_minimum_subnormal

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_maximum_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_maximum_finite

/-- info: 'Navier.Verification.MotionAdmissionRegressions.actual_all_raw_capacity_branches_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.MotionAdmissionRegressions.actual_all_raw_capacity_branches_unreachable
