import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidual

/-! Directed sign and omitted-output controls on the original archive words. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic
open ArchivedCorrection (firstRows secondRows)

set_option autoImplicit false
-- Bound the depth of the three explicit closed archive reductions.
set_option maxRecDepth 2048


/-- A mode outside the stored first slab survives the complete degree-two convolution. -/
theorem first_omitted_degree_two :
    let p := evaluate firstRows 2 ![3, 1, 0]
    p.rate 0 = 0 ∧
      p.convection 0 = -149129931687937 / 42221246506598400 ∧ p.diagonal 0 = 0 := by
  with_unfolding_all decide

/-- The independent second slab keeps the correctly reflected signed omitted output. -/
theorem second_negative_omitted_degree_two :
    let p := evaluate secondRows 2 ![-3, -1, 0]
    p.rate 0 = 0 ∧
      p.convection 0 = 9581374088861447949307152475276199 / 3577817054084154662784295126853222400 ∧
      p.diagonal 0 = 0 := by
  with_unfolding_all decide

/-- The second-slab anchor retains the stationary original force in its diagonal difference. -/
theorem second_degree_zero_signed_terms :
    let p := evaluate secondRows 0 ![1, 0, 0]
    p.rate 0 = 34481713691 / 211106232532992 ∧
      p.convection 0 = -142269346021218510147498391245830039 / 2699163598940744794415293211781774704640 ∧
      p.diagonal 0 = 1109320754364149 / 4863887597560135680000 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_omitted_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_omitted_degree_two

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_negative_omitted_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_negative_omitted_degree_two

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_degree_zero_signed_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_degree_zero_signed_terms
