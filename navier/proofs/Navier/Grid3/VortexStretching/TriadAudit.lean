import Navier.CenteredVorticitySource.Meaning
import Navier.Grid3.VortexStretching.TriadFamily

namespace Navier.Grid3.VortexStretching

open Aeneas Aeneas.Std Result
open NavierCenteredVorticitySource.cartesian.stokes3.centered
open MomentumVorticitySource (coefficients faceValues)

set_option autoImplicit false
set_option warningAsError true

/-- The production read supplies the committed field and its spacing to the
same exact advection functional used in the finite examples. -/
theorem captured_advection_work (outcome : CenteredTransport3Outcome)
    (operands : CenteredVorticityOperands3) (admitted : CenteredVorticitySource.AdmittedOperands operands)
    (called : phase_operands outcome = ok (some operands)) :
    (∃ previous, outcome.state.previous = some previous ∧
      operands = CenteredVorticitySource.selectedOperands outcome previous) ∧
    (CenteredVorticitySource.recordedLedger operands admitted).advection =
      centeredAdvectionWork operands.grid.layout admitted.layout (coefficients admitted.inverseSpacing)
        (faceValues admitted.committed) :=
  ⟨CenteredVorticitySource.successful_operands outcome operands called, rfl⟩

end Navier.Grid3.VortexStretching

/-- info: 'Navier.Grid3.VortexStretching.captured_advection_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.captured_advection_work

/-- info: 'Navier.Grid3.VortexStretching.Triad.layout_constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Triad.layout_constructed

/-- info: 'Navier.Grid3.VortexStretching.Triad.fixture_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Triad.fixture_three

/-- info: 'Navier.Grid3.VortexStretching.Triad.fixture_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Triad.fixture_seven

/-- info: 'Navier.Grid3.VortexStretching.Triad.reconstruction_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Triad.reconstruction_three

/-- info: 'Navier.Grid3.VortexStretching.Triad.reconstruction_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.Triad.reconstruction_seven

/-- info: 'Navier.Grid3.VortexStretching.TriadFamily.divergence_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFamily.divergence_zero

/-- info: 'Navier.Grid3.VortexStretching.TriadFamily.stretching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFamily.stretching

/-- info: 'Navier.Grid3.VortexStretching.TriadFamily.advection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFamily.advection

/-- info: 'Navier.Grid3.VortexStretching.TriadFamily.reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFamily.reconstruction
