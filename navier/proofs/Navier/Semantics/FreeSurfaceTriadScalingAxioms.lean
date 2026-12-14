import Navier.Semantics.FreeSurfaceTriadScalingRegressions

/-! Exact axiom dependencies for every public declaration in the pure integer
scaling boundary and its regressions. Expected messages come from the retained
kernel axiom probe; no generated source is imported. -/

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.Coeff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.Coeff

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.Affine' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.Affine

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.Polynomial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.Polynomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rateDen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rateDen

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.affineDen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.affineDen

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.tensorDen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.tensorDen

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rateNum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rateNum

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.initial

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.derivative

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.duration

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.affineNum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.affineNum

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.amplitude' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.amplitude

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.linearProduct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.linearProduct

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.convection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.convection

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.nonlinearNum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.nonlinearNum

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.horizontalWave' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.horizontalWave

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.cosineNum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.cosineNum

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.sineNum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.sineNum

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rateDen_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rateDen_pos

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.affineDen_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.affineDen_pos

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.tensorDen_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.tensorDen_pos

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rateNum_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rateNum_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.affineNum_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.affineNum_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.amplitude_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.amplitude_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.affineAmplitude_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.affineAmplitude_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rateAmplitude_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rateAmplitude_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.horizontalWave_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.horizontalWave_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.convection_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.convection_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.nonlinearCoefficient_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.nonlinearCoefficient_increment

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.nonlinearNum_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.nonlinearNum_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.cosineNum_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.cosineNum_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.sineNum_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.sineNum_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.momentDenominator' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.momentDenominator

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.denominator_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.denominator_pos

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.denominator_dvd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.denominator_dvd

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.momentWeight_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.momentWeight_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.squareMomentNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.squareMomentNum

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.squareMomentNum_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.squareMomentNum_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.completeMomentNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.completeMomentNum

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.completeMomentNum_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.completeMomentNum_div

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rationalBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rationalBudget

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_eq

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_cast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_cast_eq

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_rate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_rate_eq

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_rate_cast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.cellBudget_rate_cast_eq

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rationalSquareMoment_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rationalSquareMoment_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.squareMomentNum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.squareMomentNum_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.completeMomentNum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.completeMomentNum_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.budgetDenominator_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.budgetDenominator_pos

/-- info: 'Navier.Semantics.FreeSurfaceTriadScaling.rationalBudget_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScaling.rationalBudget_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.cyclic_rate_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.cyclic_rate_order

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.highest_square_denominator' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.highest_square_denominator

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.highestOnly' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.highestOnly

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.highest_square_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.highest_square_present

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.signedCross' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.signedCross

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.negative_ordered_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.negative_ordered_pair

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.signed_complete_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.signed_complete_square

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.nonlinear_cross_time_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.nonlinear_cross_time_two

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.nonlinear_cross_component_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.nonlinear_cross_component_zero

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.nonlinear_vertical_time_two_depth_four' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.nonlinear_vertical_time_two_depth_four

/-- info: 'Navier.Semantics.FreeSurfaceTriadScalingRegressions.zero_duration_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadScalingRegressions.zero_duration_budget
