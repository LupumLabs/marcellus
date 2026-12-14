import Max.BackwardEuler.BackwardEulerAnchorMixingChecks
import Max.BackwardEuler.BackwardEulerAnchorInverseChecks
import Max.BackwardEuler.BackwardEulerAnchorDisplacementChecks
import Max.BackwardEuler.BackwardEulerAnchorFacetChecks
import Max.BackwardEuler.BackwardEulerAnchorExactFitChecks

/-! # Reflected checks for the native anchor certificate -/

namespace Max.BackwardEulerAnchorChecks

/-- info: 'Max.BackwardEulerAnchorChecks.check_mixing_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_mixing_spec

/-- info: 'Max.BackwardEulerAnchorChecks.check_inverse_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_inverse_spec

/-- info: 'Max.BackwardEulerAnchorChecks.check_facets_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_facets_spec

/-- info: 'Max.BackwardEulerAnchorChecks.check_displacements_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_displacements_spec

/-- info: 'Max.BackwardEulerAnchorChecks.check_zero_error_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_zero_error_spec

/-- info: 'Max.BackwardEulerAnchorChecks.check_fitted_masses_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_fitted_masses_spec

/-- info: 'Max.BackwardEulerAnchorChecks.check_linear_facets_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_linear_facets_spec

/-- info: 'Max.BackwardEulerAnchorChecks.check_linear_displacements_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_linear_displacements_spec

end Max.BackwardEulerAnchorChecks
