import Navier.UnitSignCapture.Capacity.Wide
import Navier.UnitSignCapture.Capacity.Hypotheses
import Navier.UnitSignCapture.Capacity.Quadratic
import Navier.UnitSignCapture.Capacity.Sharp
import Navier.UnitSignCapture.Capacity.Model.Scaling
import Navier.UnitSignCapture.Capacity.Model.Complete
import Navier.UnitSignCapture.Capacity.Model.Accepted

/-! Capacity of the extracted sign kernel at its 35-limb word: no entry point refuses with
`WidthCap` (`Model/Unreachable.lean`), the kernel accepts every polynomial of the declared
region (`Model/Complete.lean`), and inputs the 128-bit kernel refused are accepted
(`Model/Accepted.lean`, decided through `Model/Cover.lean`). The statements are in the Capacity
section of `Source.adoc`.

Independent of the extracted code and parametric in the word range: `Capacity/Recurrence.lean`,
`Capacity/Bridge.lean`, `Capacity/Stages.lean`, `Capacity/Wide.lean`,
`Capacity/Hypotheses.lean`. Independent of the extracted code and stated for the `i128` range
(`Fits`, `2^127 - 1`) of the former word, kept as facts about that range:
`Capacity/Quadratic.lean`, `Capacity/Sharp.lean`, `Capacity/Dip.lean`. Word-dependent link to
the extracted code, at the word range `WordRange`: `Capacity/Model/`. -/

/-- info: 'Navier.UnitSignCapture.Capacity.step_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.step_result

/-- info: 'Navier.UnitSignCapture.Capacity.pow2_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.pow2_result

/-- info: 'Navier.UnitSignCapture.Capacity.first_difference_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.first_difference_result

/-- info: 'Navier.UnitSignCapture.Capacity.first_bad_control_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.first_bad_control_result

/-- info: 'Navier.UnitSignCapture.Capacity.leaf_controls_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.leaf_controls_result

/-- info: 'Navier.UnitSignCapture.Capacity.check_leaves_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.check_leaves_result

/-- info: 'Navier.UnitSignCapture.Capacity.convolve_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.convolve_result

/-- info: 'Navier.UnitSignCapture.Capacity.power_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.power_result

/-- info: 'Navier.UnitSignCapture.Capacity.product_result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.product_result

/-- info: 'Navier.UnitSignCapture.Capacity.verify_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_unit

/-- info: 'Navier.UnitSignCapture.Capacity.verify_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_accepted

/-- info: 'Navier.UnitSignCapture.Capacity.leafFits_of_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.leafFits_of_majorant

/-- info: 'Navier.UnitSignCapture.Capacity.leafFits_depth_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.leafFits_depth_cap

/-- info: 'Navier.UnitSignCapture.Capacity.leafFits_constant_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.leafFits_constant_refused

/-- info: 'Navier.UnitSignCapture.Capacity.leafFits_controls' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.leafFits_controls

/-- info: 'Navier.UnitSignCapture.Capacity.controlsPass_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.controlsPass_iff

/-- info: 'Navier.UnitSignCapture.Capacity.accCoef_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.accCoef_eq

/-- info: 'Navier.UnitSignCapture.Capacity.leaf_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.leaf_caps

/-- info: 'Navier.UnitSignCapture.Capacity.product_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.product_caps

/-- info: 'Navier.UnitSignCapture.Capacity.scaled_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.scaled_caps

/-- info: 'Navier.UnitSignCapture.Capacity.horner_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.horner_caps

/-- info: 'Navier.UnitSignCapture.Capacity.cursor_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.cursor_caps

/-- info: 'Navier.UnitSignCapture.Capacity.wide_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.wide_caps

/-- info: 'Navier.UnitSignCapture.Capacity.leafFits_of_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.leafFits_of_smul

/-- info: 'Navier.UnitSignCapture.Capacity.controlsPass_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.controlsPass_smul

/-- info: 'Navier.UnitSignCapture.Capacity.depth_witness_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.depth_witness_refused

/-- info: 'Navier.UnitSignCapture.Capacity.greedy_depth_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.greedy_depth_witness

/-- info: 'Navier.UnitSignCapture.Capacity.verify_scale_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_scale_transfer

/-- info: 'Navier.UnitSignCapture.Capacity.verify_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_const

/-- info: 'Navier.UnitSignCapture.Capacity.verify_contentTwo_scale_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_contentTwo_scale_two

/-- info: 'Navier.UnitSignCapture.Capacity.verify_contentTwo_scale_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_contentTwo_scale_one

/-- info: 'Navier.UnitSignCapture.Capacity.tiling_choice_matters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.tiling_choice_matters

/-- info: 'Navier.UnitSignCapture.Capacity.scale_cofactor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.scale_cofactor

/-- info: 'Navier.UnitSignCapture.Capacity.verify_scale_transfer_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_scale_transfer_exists

/-- info: 'Navier.UnitSignCapture.Capacity.quadratic_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.quadratic_rejected

/-- info: 'Navier.UnitSignCapture.Capacity.quadratic_leafFits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.quadratic_leafFits

/-- info: 'Navier.UnitSignCapture.Capacity.quadratic_greedy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.quadratic_greedy

/-- info: 'Navier.UnitSignCapture.Capacity.hstar_cell_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.hstar_cell_rejected

/-- info: 'Navier.UnitSignCapture.Capacity.hstar_deep_leaf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.hstar_deep_leaf

/-- info: 'Navier.UnitSignCapture.Capacity.hstar_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.hstar_refused

/-- info: 'Navier.UnitSignCapture.Capacity.hstar_tiling_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.hstar_tiling_refused

/-- info: 'Navier.UnitSignCapture.Capacity.hstar_controls_fit_words_do_not' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.hstar_controls_fit_words_do_not

/-- info: 'Navier.UnitSignCapture.Capacity.degree_cap_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.degree_cap_refused

/-- info: 'Navier.UnitSignCapture.Capacity.dip_tiling_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.dip_tiling_refused

/-- info: 'Navier.UnitSignCapture.Capacity.degree_cap_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.degree_cap_cover

/-- info: 'Navier.UnitSignCapture.Capacity.verify_unit_sign_no_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_unit_sign_no_width

/-- info: 'Navier.UnitSignCapture.Capacity.refute_unit_sign_no_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.refute_unit_sign_no_width

/-- info: 'Navier.UnitSignCapture.Capacity.refute_unit_sign_bracket_no_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.refute_unit_sign_bracket_no_width

/-- info: 'Navier.UnitSignCapture.Capacity.verify_weighted_unit_sign_no_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_weighted_unit_sign_no_width

/-- info: 'Navier.UnitSignCapture.Capacity.refusals_name_limits_or_checks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.refusals_name_limits_or_checks

/-- info: 'Navier.UnitSignCapture.Capacity.homogeneous_value_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.homogeneous_value_some

/-- info: 'Navier.UnitSignCapture.Capacity.weighted_core_ok' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.weighted_core_ok

/-- info: 'Navier.UnitSignCapture.Capacity.verify_region' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_region

/-- info: 'Navier.UnitSignCapture.Capacity.verify_region_of_tiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_region_of_tiling

/-- info: 'Navier.UnitSignCapture.Capacity.roundsL_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.roundsL_spec

/-- info: 'Navier.UnitSignCapture.Capacity.passL_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.passL_spec

/-- info: 'Navier.UnitSignCapture.Capacity.verify_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_of_cover

/-- info: 'Navier.UnitSignCapture.Capacity.verify_dip_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_dip_accepted

/-- info: 'Navier.UnitSignCapture.Capacity.verify_deep_dip_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_deep_dip_accepted

/-- info: 'Navier.UnitSignCapture.Capacity.verify_quadratic_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_quadratic_complete

/-- info: 'Navier.UnitSignCapture.Capacity.verify_hstar_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Capacity.verify_hstar_accepted
