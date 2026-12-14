import Mhd.Kyp.Hall.Locality.PhysicalAdjoint
import Mhd.Kyp.Hall.Locality.PhysicalShortcutRadius
import Mhd.Kyp.Hall.Locality.PhysicalMarginExample
import Mhd.Kyp.Hall.Locality.PhysicalGaugeRadius
import Mhd.Kyp.Hall.Locality.PhysicalGaugeLocalExample

/-! Coupled polynomial obstructions at a prescribed physical radius. -/

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.gram_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.gram_psd

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.PSD.pair_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.PSD.pair_nonneg

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.PD.pair_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.PD.pair_pos

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.test_iff_pd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.test_iff_pd

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.trace_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.trace_identity

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.envelope_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.envelope_strict

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Closed.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Closed.envelope

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Closed.coupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Closed.coupled

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Closed.le_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Closed.le_cost

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Multiplier.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Multiplier.expansion

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Moments.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Moments.cancel

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.exact_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.exact_obstruction

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.exact_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.exact_closed

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.moments

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.tuple_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.tuple_constant

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.tuple_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.tuple_trace

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.obstruction

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.obstruction_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.obstruction_of_trace

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.residual_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.residual_obstruction

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.residual_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.residual_closed

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.error_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.error_uniform

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.radius_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.radius_lower

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.averageFits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.averageFits_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.average_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.average_mass

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.shortcut_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.shortcut_six

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Shortcut.sample_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Shortcut.sample_holds

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.fits_nineteen

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.shortcut_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.shortcut_nineteen

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Shortcut.no_closed_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Shortcut.no_closed_twelve

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.not_fits_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.not_fits_nineteen

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.radii_nineteen

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.swap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design.swap_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.no_swap_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.no_swap_nineteen

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.pd_iff_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.pd_iff_quad

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.psd_iff_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Block.psd_iff_quad

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Separation.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Separation.separate

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Separation.separate_designs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Separation.separate_designs

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.paired_nonpos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.paired_nonpos_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_fits_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.fits_iff_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.fits_iff_positive

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.no_weak_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.no_weak_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.no_strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.no_strict_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Moments.complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Moments.complement

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.atNode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.atNode_injective

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.moments_iff_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.moments_iff_complement

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.displayed_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.displayed_inverse

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.scaled_psd_of_displayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.scaled_psd_of_displayed

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.moments_columns_iff_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.moments_columns_iff_tuple

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.tuple_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.tuple_inj

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.admits_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.admits_zero

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.primal_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.primal_attained

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.weak_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.weak_duality

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.support

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.dual_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.dual_attained

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.attained

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.closed_iff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.closed_iff_nonneg

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.fits_iff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.fits_iff_pos

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.zero_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.strictify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.strictify

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_closed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_closed_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_fits_iff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_fits_iff_zero

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.reduced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.reduced_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.score_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.score_optimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.zero_without_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.zero_without_closed

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_le

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_attained

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_asymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_asymmetric

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.gauge_full_rank

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.normalized_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.normalized_of_budget

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.totalGauge_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.totalGauge_minimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.normalized_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Complement.normalized_iff

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.gauge_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin.gauge_optimum

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.radius_iff_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.radius_iff_gauge

/-- info: 'Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_closed_iff_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.not_closed_iff_gauge
