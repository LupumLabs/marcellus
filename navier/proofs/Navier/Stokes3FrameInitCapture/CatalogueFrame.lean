import Navier.Stokes3FrameInitCapture.CatalogueSource
import Navier.Stokes3FrameInitCapture.CatalogueRows
import Navier.Stokes3FrameInitCapture.Frame

/-! The stored frame vectors retain the original catalogue indices and paired calls. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate

namespace Navier.Stokes3FrameInitCapture.CatalogueFrame

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open FrameTrace (Problem Surface Curve Support Axis Plan Output)
open CatalogueSource (Phase TerminalArc inputPhases normalFlag)

def Provenance (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (out : Output) : Prop :=
  (observation.row.frequency_scale p.lengths = ok (.Ok (out.scale, out.period)) ∧
    observation.row.viscosity_fixed p.viscosity out.period = ok (.Ok out.viscous)) ∧
    ∃ (phase : Phase) (last : TerminalArc),
      observation.row.FramePhase3.new surfaceInput p = ok phase ∧
      phase.patch = surfaceInput.patch ∧ phase.input_phases = inputPhases p ∧
      support.SupportLattice.impl.matrix supportInput = ok supportInput.matrix ∧
      reference.ReferenceCurve.terminal_node curve = ok last ∧
      curve.nodes.val.getLast? = some last ∧
      observation.row.frame_catalogue curve supportInput.matrix phase component =
        ok (.Ok (out.support, out.values)) ∧
      observation.row.frame_catalogue_rows (alloc.vec.Vec.deref curve.modes) last.value
        supportInput.matrix phase (normalFlag component phase) = ok (.Ok (out.support, out.values)) ∧
      CatalogueRows.PairedPrefix (alloc.vec.Vec.deref curve.modes) last.value supportInput.matrix phase
        (normalFlag component phase) (CatalogueRows.count (alloc.vec.Vec.deref curve.modes) last.value)
        out.support.val out.values.val

theorem successful (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize) (out : Output)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out)) :
    Provenance p surfaceInput curve supportInput component out := by
  obtain ⟨physicalCalls, phase, matrix, phaseCall, matrixCall, catalogueCall⟩ :=
    FrameTrace.calls_successful p surfaceInput curve supportInput component plan pi out called
  have matrixOrigin := CatalogueSource.matrix_successful supportInput matrix matrixCall
  rw [matrixOrigin] at matrixCall catalogueCall
  obtain ⟨patchOrigin, phasesOrigin, _⟩ := CatalogueSource.phase_successful surfaceInput p phase phaseCall
  obtain ⟨last, stored, terminalCall, rowsCall⟩ := CatalogueSource.successful curve supportInput.matrix
    phase component out.support out.values catalogueCall
  have paired := CatalogueRows.successful (alloc.vec.Vec.deref curve.modes) last.value supportInput.matrix
    phase (normalFlag component phase) out.support out.values rowsCall
  exact ⟨physicalCalls, phase, last, phaseCall, patchOrigin, phasesOrigin, matrixCall,
    terminalCall, stored, catalogueCall, rowsCall, paired⟩

theorem stored_pairs (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize) (out : Output)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out)) :
    ∃ (phase : Phase) (last : TerminalArc)
        (entries : List (CatalogueRows.Pair (alloc.vec.Vec.deref curve.modes) last.value supportInput.matrix phase)),
      observation.row.FramePhase3.new surfaceInput p = ok phase ∧
      phase.patch = surfaceInput.patch ∧ phase.input_phases = inputPhases p ∧
      curve.nodes.val.getLast? = some last ∧
      out.support.val = CatalogueRows.supportList entries ∧
      out.values.val = CatalogueRows.valueList entries ∧
      List.Pairwise (fun a b => a.index.val < b.index.val) entries ∧
      (∀ entry ∈ entries, entry.index.val < CatalogueRows.count (alloc.vec.Vec.deref curve.modes) last.value) ∧
      observation.row.frequency_scale p.lengths = ok (.Ok (out.scale, out.period)) ∧
      observation.row.viscosity_fixed p.viscosity out.period = ok (.Ok out.viscous) := by
  obtain ⟨physicalCalls, phase, last, phaseCall, patchOrigin, phasesOrigin, _matrixCall,
    _terminalCall, stored, _catalogueCall, _rowsCall, paired⟩ :=
    successful p surfaceInput curve supportInput component plan pi out called
  obtain ⟨entries, supportValues, rowValues, ordered, bounded⟩ := paired.pairs
  exact ⟨phase, last, entries, phaseCall, patchOrigin, phasesOrigin, stored,
    supportValues, rowValues, ordered, bounded, physicalCalls⟩

theorem paired_index (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize) (out : Output)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out))
    (j : Nat) (inside : j < out.support.val.length / 2) :
    ∃ (phase : Phase) (last : TerminalArc)
        (pair : CatalogueRows.Pair (alloc.vec.Vec.deref curve.modes) last.value supportInput.matrix phase),
      phase.patch = surfaceInput.patch ∧ phase.input_phases = inputPhases p ∧
      curve.nodes.val.getLast? = some last ∧
      out.support.val[2*j]? = some pair.lattice ∧
      out.support.val[2*j+1]? = some pair.negative ∧
      out.values.val[2*j]? = some pair.value ∧
      out.values.val[2*j+1]? = some pair.conjugate := by
  obtain ⟨_physicalCalls, phase, last, _phaseCall, patchOrigin, phasesOrigin, _matrixCall,
    _terminalCall, stored, _catalogueCall, _rowsCall, paired⟩ :=
    successful p surfaceInput curve supportInput component plan pi out called
  obtain ⟨pair, indices⟩ := paired.indexed j inside
  exact ⟨phase, last, pair, patchOrigin, phasesOrigin, stored, indices⟩

theorem physical_successful (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize) (out : Output)
    (positive : Frequency.PositiveStored p.lengths) (denominatorPositive : 0 < p.viscosity.d.val)
    (viscosityNonnegative : 0 ≤ p.viscosity.n.val)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out)) :
    Provenance p surfaceInput curve supportInput component out ∧
      Frequency.CommonScale p.lengths out.scale out.period ∧
      (out.viscous.val[0]!.val : ℝ) ≤
        (2 ^ 48 : ℝ) * ((p.viscosity.n.val : ℝ) / p.viscosity.d.val) * (2 * Real.pi / out.period.val) ∧
      (2 ^ 48 : ℝ) * ((p.viscosity.n.val : ℝ) / p.viscosity.d.val) * (2 * Real.pi / out.period.val) ≤
        (out.viscous.val[1]!.val : ℝ) := by
  exact ⟨successful p surfaceInput curve supportInput component plan pi out called,
    Frame.successful p surfaceInput curve supportInput component plan pi out positive
      denominatorPositive viscosityNonnegative called⟩

end Navier.Stokes3FrameInitCapture.CatalogueFrame

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueFrame.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueFrame.successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueFrame.stored_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueFrame.stored_pairs

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueFrame.paired_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueFrame.paired_index

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueFrame.physical_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueFrame.physical_successful
