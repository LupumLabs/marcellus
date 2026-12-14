import Mhd.Frontiers.HallContactBounds
import Mhd.Frontiers.HallContactSupport
import Mhd.Frontiers.HallSplitOptimality
import Mhd.Frontiers.HallSplitThreshold
import Mhd.Frontiers.HallSplitVariation

/-! Common and split contact, support and optimality. -/

/-- info: 'Mhd.HallContrast.weak_iff_le_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.weak_iff_le_critical

/-- info: 'Mhd.HallContrast.strict_iff_lt_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.strict_iff_lt_critical

/-- info: 'Mhd.HallContrast.critical_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.critical_bracket

/-- info: 'Mhd.HallContrast.critical_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.critical_unique

/-- info: 'Mhd.HallContrast.critical_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.critical_rank_one

/-- info: 'Mhd.HallContrast.weak_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.weak_iff

/-- info: 'Mhd.HallContrast.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.strict_iff

/-- info: 'Mhd.HallContrast.oddProjection_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.oddProjection_residual

/-- info: 'Mhd.HallContrast.projection_bounds_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.projection_bounds_counterexample

/-- info: 'Mhd.HallContrast.oddProjection_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.oddProjection_bounds

/-- info: 'Mhd.HallContrast.support_alternative_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.support_alternative_finite

/-- info: 'Mhd.HallContrast.contact_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.contact_exists

/-- info: 'Mhd.HallContrast.critical_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.critical_bounds

/-- info: 'Mhd.HallContrast.contact_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.contact_bounds

/-- info: 'Mhd.HallContrast.Contact.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.Contact.budget

/-- info: 'Mhd.HallContrast.Contact.corrector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.Contact.corrector

/-- info: 'Mhd.HallContrast.SplitDesign.region_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitDesign.region_compact

/-- info: 'Mhd.HallContrast.SplitDesign.common_region_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitDesign.common_region_compact

/-- info: 'Mhd.HallContrast.splitCritical_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.splitCritical_bounds

/-- info: 'Mhd.HallContrast.split_affine_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.split_affine_iff

/-- info: 'Mhd.HallContrast.split_strict_affine_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.split_strict_affine_iff

/-- info: 'Mhd.HallContrast.splitCritical_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.splitCritical_unique

/-- info: 'Mhd.HallContrast.splitCritical_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.splitCritical_ranks

/-- info: 'Mhd.HallContrast.SplitContact.two_directions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.two_directions

/-- info: 'Mhd.HallContrast.SplitContact.one_direction_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.one_direction_misses

/-- info: 'Mhd.HallContrast.SplitContact.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.gap

/-- info: 'Mhd.HallContrast.SplitContact.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.budget

/-- info: 'Mhd.HallContrast.SplitContact.corrector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.corrector

/-- info: 'Mhd.HallContrast.SplitSupport.Contact.score_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitSupport.Contact.score_eq

/-- info: 'Mhd.HallContrast.SplitSupport.Contact.greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitSupport.Contact.greatest

/-- info: 'Mhd.HallContrast.SplitSupport.Contact.greatest_contrast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitSupport.Contact.greatest_contrast

/-- info: 'Mhd.HallContrast.SplitSupport.Contact.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitSupport.Contact.unique

/-- info: 'Mhd.HallContrast.SplitSupport.cost_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitSupport.cost_eq_zero_iff

/-- info: 'Mhd.HallContrast.SplitContact.endpoint_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallContrast.SplitContact.endpoint_contact
