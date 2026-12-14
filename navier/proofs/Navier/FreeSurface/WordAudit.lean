import Navier.FreeSurface.WordRegressions

/-! Trusted assumptions of the emitted-word contracts and edge regressions. -/

/-- info: 'Navier.FreeSurface.Word.decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.decode_exact
/-- info: 'Navier.FreeSurface.Word.negate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.negate_exact
/-- info: 'Navier.FreeSurface.Word.encode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.encode_exact
/-- info: 'Navier.FreeSurface.Word.encode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.encode_total
/-- info: 'Navier.FreeSurface.Word.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.decode_encode
/-- info: 'Navier.FreeSurface.Word.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.add_exact
/-- info: 'Navier.FreeSurface.Word.add_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.add_total
/-- info: 'Navier.FreeSurface.Word.add_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.add_refuses
/-- info: 'Navier.FreeSurface.Word.multiply_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.multiply_exact
/-- info: 'Navier.FreeSurface.Word.multiply_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.multiply_total
/-- info: 'Navier.FreeSurface.Word.multiply_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.multiply_refuses
/-- info: 'Navier.FreeSurface.Word.q_numerator_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.q_numerator_of_success
/-- info: 'Navier.FreeSurface.Word.q_numerator_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.q_numerator_total
/-- info: 'Navier.FreeSurface.Word.q_numerator_admitted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.q_numerator_admitted_total
/-- info: 'Navier.FreeSurface.Word.q_numerator_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.q_numerator_returns
/-- info: 'Navier.FreeSurface.Word.norm_squared_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.norm_squared_exact
/-- info: 'Navier.FreeSurface.Word.norm_squared_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.norm_squared_total
/-- info: 'Navier.FreeSurface.Word.norm_squared_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.norm_squared_refuses
/-- info: 'Navier.FreeSurface.Word.normSquared_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.normSquared_integer
/-- info: 'Navier.FreeSurface.Word.wide_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.wide_exact
/-- info: 'Navier.FreeSurface.Word.square_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.square_exact
/-- info: 'Navier.FreeSurface.Word.within_q_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.within_q_exact
/-- info: 'Navier.FreeSurface.Word.within_q_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.within_q_of_success
/-- info: 'Navier.FreeSurface.Word.within_q_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.within_q_total
/-- info: 'Navier.FreeSurface.Word.within_q_admitted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.within_q_admitted_bounds
/-- info: 'Navier.FreeSurface.Word.within_q_component_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.within_q_component_bound
/-- info: 'Navier.FreeSurface.Word.increment_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.increment_exact
/-- info: 'Navier.FreeSurface.Word.increment_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.increment_of_success
/-- info: 'Navier.FreeSurface.Word.increment_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.increment_total
/-- info: 'Navier.FreeSurface.Word.increment_admitted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.increment_admitted_bounds
/-- info: 'Navier.FreeSurface.Word.increment_half_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.increment_half_unit
/-- info: 'Navier.FreeSurface.Word.increment_zero_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.increment_zero_denominator
/-- info: 'Navier.FreeSurface.Word.advance_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.advance_returns
/-- info: 'Navier.FreeSurface.Word.advance_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.advance_of_success
/-- info: 'Navier.FreeSurface.Word.advance_admitted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.advance_admitted_total
/-- info: 'Navier.FreeSurface.Word.advance_half_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Word.advance_half_unit
/-- info: 'Navier.FreeSurface.WordRegressions.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.cancellation
/-- info: 'Navier.FreeSurface.WordRegressions.norm_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.norm_excess
/-- info: 'Navier.FreeSurface.WordRegressions.q_intermediate_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.q_intermediate_excess
/-- info: 'Navier.FreeSurface.WordRegressions.negative_half_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.negative_half_to_zero
/-- info: 'Navier.FreeSurface.WordRegressions.positive_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.positive_three_halves
/-- info: 'Navier.FreeSurface.WordRegressions.negative_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.negative_three_halves
/-- info: 'Navier.FreeSurface.WordRegressions.advance_negative_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.advance_negative_midpoint
/-- info: 'Navier.FreeSurface.WordRegressions.advance_encoding_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.WordRegressions.advance_encoding_excess
