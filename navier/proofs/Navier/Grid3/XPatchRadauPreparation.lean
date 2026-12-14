import Navier.XPatchCallerCapture.Traversal
import Navier.Grid3.XPatchRadauPressure

/-! The emitted X scan of the retained candidate supplies the original
endpoint pressure list in native cell order and the actual sample count. -/

namespace Navier.Grid3.XPatchRadauPreparation

open Aeneas Aeneas.Std Result
open Navier.XPatchCallerCapture (Columns ownerLayout pressureWord prepare_cells_successful)
open NavierXPatchCallerCapture (StressRead)
open NavierXPatchCallerCapture.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchCallerCapture.cartesian.stokes3.stress (StaggeredStress3)
open NavierXPatchCallerCapture.cartesian.stokes3.stress.patch (prepare_cells)
open NavierXPatchCallerCapture.cartesian.stokes3.stress.patch.arithmetic (Integer)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout)
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false

noncomputable section

private theorem owner_layout (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate) :
    ownerLayout stress = sourceLayout p := by
  change stress.frame.velocity.operator.grid.layout = sourceLayout p
  rw [owner, inputs.endpointOperator]
  rfl

/-- The two scans read the same original pressure bit at every native cell. -/
theorem endpoint_pressure_words (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate)
    (length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val) :
    List.ofFn (pressureWord stress length) = List.ofFn (XPatchRadauPressure.endpointWords p inputs) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    exact congrArg (fun grid => grid.cells.val) (owner_layout p inputs stress owner)
  · intro i inStress inEndpoint
    simp only [List.getElem_ofFn]
    obtain ⟨frame⟩ := stress
    change frame = p.candidate at owner
    subst frame
    rfl

/-- A successful actual scan of the candidate yields one sample column per
source cell and the exact accumulation required by the returned X gauge. -/
theorem prepare_cells_endpoint_pressure (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate)
    (normalCall shearCall : StressRead) (initial grown : Columns) (budget after : Stokes3Budget)
    (pressure : Integer) (empty : initial.val = [])
    (actual : prepare_cells normalCall shearCall stress 0#usize (ownerLayout stress).cells initial budget =
      ok (.Ok pressure, grown, after)) :
    grown.val.length = (sourceLayout p).cells.val ∧
    PressureSum.accumulate (List.ofFn (XPatchRadauPressure.endpointWords p inputs)) PressureSum.initial =
      ok (.Ok pressure) := by
  have same := owner_layout p inputs stress owner
  have length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val := by
    rw [owner, same]
    exact inputs.pressureLength 1
  obtain ⟨_, count, summed⟩ := prepare_cells_successful normalCall shearCall stress length initial grown
    budget after pressure empty actual
  rw [endpoint_pressure_words p inputs stress owner length] at summed
  exact ⟨count.trans (congrArg (fun grid => grid.cells.val) same), summed⟩

end
end Navier.Grid3.XPatchRadauPreparation

/-- info: 'Navier.Grid3.XPatchRadauPreparation.endpoint_pressure_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPreparation.endpoint_pressure_words

/-- info: 'Navier.Grid3.XPatchRadauPreparation.prepare_cells_endpoint_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPreparation.prepare_cells_endpoint_pressure
