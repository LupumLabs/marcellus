import Navier.Semantics.FreeSurfaceTriadMoments
import Navier.Semantics.FreeSurfaceTriadPolynomial
import Navier.Semantics.FreeSurfaceTriadRational
import Navier.Semantics.FreeSurfaceTriadFixtureRational
import Navier.Semantics.FreeSurfaceTriadFixtureMoment00
import Navier.Semantics.FreeSurfaceTriadFixtureMoment01
import Navier.Semantics.FreeSurfaceTriadFixtureMoment02
import Navier.Semantics.FreeSurfaceTriadFixtureMoment11
import Navier.Semantics.FreeSurfaceTriadFixtureMoment12
import Navier.Semantics.FreeSurfaceTriadFixtureMoment22
import Navier.Semantics.FreeSurfaceTriadFixture
import Navier.Semantics.FreeSurfaceTriadCellWork

/-! Exact standard-axiom guards for the98 public declarations in the
mathematical delta. The named C1 derivative/trace closure and temporal
realization remain explicit; no conventional-H1/source authority is added. -/

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.timeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.timeMeasure

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.squaredWorkMajorant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.squaredWorkMajorant_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.squaredWorkMajorant_affine_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.squaredWorkMajorant_affine_continuous

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.continuous_time_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.continuous_time_memLp

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.timeL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.timeL2

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.timeL2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.timeL2_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.timeL2_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.timeL2_inner

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.absolute_time_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.absolute_time_identity

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.physical_time_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.physical_time_integral

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.integrated_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.integrated_work_bound

/-- info: 'Navier.Semantics.FreeSurfaceTriadCellWork.nonlinear_euler_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadCellWork.nonlinear_euler_work_bound

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixture.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixture.initial

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixture.nonlinear_euler_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixture.nonlinear_euler_rate

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixture.third_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixture.third_endpoint

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixture.exact_cell_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixture.exact_cell_budget

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixture.below_work_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixture.below_work_tolerance

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixture.leading_vertical_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixture.leading_vertical_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixture.leading_cross_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixture.leading_cross_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureMoment00.component_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureMoment00.component_moment

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureMoment01.component_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureMoment01.component_moment

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureMoment02.component_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureMoment02.component_moment

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureMoment11.component_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureMoment11.component_moment

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureMoment12.component_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureMoment12.component_moment

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureMoment22.component_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureMoment22.component_moment

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureRational.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureRational.initial

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureRational.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureRational.derivative

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureRational.rate_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureRational.rate_initial

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureRational.cosine_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureRational.cosine_symmetric

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureRational.sine_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureRational.sine_symmetric

/-- info: 'Navier.Semantics.FreeSurfaceTriadFixtureRational.component_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadFixtureRational.component_symmetric

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.HorizontalRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.HorizontalRealization

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.horizontalIntegral_eq_patchMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.horizontalIntegral_eq_patchMean

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.catalog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.catalog

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.quadratureCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.quadratureCoefficients

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.quadratureCoefficients_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.quadratureCoefficients_height

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.quadratureCoefficients_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.quadratureCoefficients_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.horizontal_series_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.horizontal_series_square

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.tensorCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.tensorCos

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.tensorSin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.tensorSin

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.tensor_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.tensor_synthesis

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.tensor_horizontal_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.tensor_horizontal_square

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.slabIntegral_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.slabIntegral_fiber

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.completeTensorL2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.completeTensorL2_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.squaredWorkMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.squaredWorkMajorant

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.squaredWorkMajorant_eq_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.squaredWorkMajorant_eq_fibers

/-- info: 'Navier.Semantics.FreeSurfaceTriadMoments.squaredWorkMajorant_eq_horizontal_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadMoments.squaredWorkMajorant_eq_horizontal_modes

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.Polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.Polynomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.evaluate

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.affine

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.affineCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.affineCoefficient

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.nonlinearCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.nonlinearCoefficient

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.affine_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.affine_amplitude

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.affine_nonlinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.affine_nonlinear

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.cosinePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.cosinePolynomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.sinePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.sinePolynomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.cosinePolynomial_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.cosinePolynomial_evaluate

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.sinePolynomial_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.sinePolynomial_evaluate

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.squareMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.squareMoment

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unit_power_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unit_power_integral

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.inner_integral_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.inner_integral_continuous

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_sum

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_const_mul

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_monomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_pair

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_evaluate_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_evaluate_square

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.evaluate_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.evaluate_continuous

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.unitIntegral_add

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.polynomialSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.polynomialSquares

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.polynomialSquares_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.polynomialSquares_continuous

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.polynomialSquares_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.polynomialSquares_integral

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.cellBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.cellBudget

/-- info: 'Navier.Semantics.FreeSurfaceTriadPolynomial.cellBudget_eq_integrated_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadPolynomial.cellBudget_eq_integrated_majorant

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.Coeff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.Coeff

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.Polynomial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.Polynomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.sumFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.sumFin

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.sumFin_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.sumFin_eq_sum

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.castCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.castCoeff

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.rate

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.amplitude

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.nonlinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.nonlinear

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.horizontalWave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.horizontalWave

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.affineCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.affineCoefficient

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.nonlinearCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.nonlinearCoefficient

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.cosinePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.cosinePolynomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.sinePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.sinePolynomial

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.squareMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.squareMoment

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.cellBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.cellBudget

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.rate_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.rate_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.amplitude_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.amplitude_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.nonlinear_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.nonlinear_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.horizontalWave_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.horizontalWave_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.affineCoefficient_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.affineCoefficient_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.nonlinearCoefficient_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.nonlinearCoefficient_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.cosinePolynomial_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.cosinePolynomial_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.sinePolynomial_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.sinePolynomial_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.squareMoment_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.squareMoment_cast

/-- info: 'Navier.Semantics.FreeSurfaceTriadRational.cellBudget_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTriadRational.cellBudget_cast
