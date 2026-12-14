import Navier.Stokes3FrameInitCapture.CatalogueSource

/-! Raw stored-node controls do not assert reference admission or semantic membership. -/

open Aeneas Aeneas.Std Result Error WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3FrameInitCapture.CatalogueSource

namespace Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open FrameTrace (Problem Surface Curve Support Axis Plan Output)

def twoNodes (first last : TerminalArc) : alloc.vec.Vec TerminalArc :=
  ⟨[first, last], (by decide : 2 ≤ 4294967295).trans Usize.cMax_bound_concrete.1⟩

def storedPair (curve : Curve) (first last : TerminalArc) : Curve :=
  { curve with nodes := twoNodes first last }

def emptyArc : TerminalArc := ⟨Slice.new _⟩

def zeroEntry : Array dyadic.Enclosure 3#usize :=
  let zero : dyadic.Dyadic := ⟨0#i128, 0#i32⟩
  Array.make 3#usize [⟨zero, zero⟩, ⟨zero, zero⟩, ⟨zero, zero⟩]

def lastArc : TerminalArc :=
  ⟨⟨[zeroEntry], (by decide : 1 ≤ 4294967295).trans Usize.cMax_bound_concrete.1⟩⟩

theorem selected_last (curve : Curve) (first last : TerminalArc) :
    reference.ReferenceCurve.terminal_node (storedPair curve first last) = ok last := by
  apply terminal_node_returns
  rfl

theorem last_is_not_first (curve : Curve) :
    reference.ReferenceCurve.terminal_node (storedPair curve emptyArc lastArc) = ok lastArc ∧
      reference.ReferenceCurve.terminal_node (storedPair curve emptyArc lastArc) ≠ ok emptyArc := by
  refine ⟨selected_last curve _ _, ?_⟩
  intro wrong
  have same := Result.ok.inj ((selected_last curve emptyArc lastArc).symm.trans wrong)
  have lengths := congrArg (fun arc : TerminalArc => arc.value.val.length) same
  norm_num [emptyArc, lastArc, Slice.new] at lengths

theorem empty_node_panics (curve : Curve) :
    reference.ReferenceCurve.terminal_node {curve with nodes := alloc.vec.Vec.new _} = fail panic :=
  terminal_node_empty _ rfl

def xPhase (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
    (phases : Array cartesian.stokes3.stress.patch.RationalTurn3 3#usize) : Phase :=
  ⟨{patch with axis := .X}, phases⟩

theorem tangent_still_looks_up (curve : Curve) (matrix : Matrix)
    (patch : cartesian.stokes3.stress.patch.PeriodicPatch3)
    (phases : Array cartesian.stokes3.stress.patch.RationalTurn3 3#usize) :
    normalFlag .Y (xPhase patch phases) = false ∧
      observation.row.frame_catalogue {curve with nodes := alloc.vec.Vec.new _}
        matrix (xPhase patch phases) .Y = fail panic := by
  exact ⟨rfl, empty_catalogue_panics _ _ _ _ rfl⟩

theorem phase_origin (surfaceInput : Surface) (p : Problem) :
    observation.row.FramePhase3.new surfaceInput p = ok ⟨surfaceInput.patch, inputPhases p⟩ :=
  phase_returns surfaceInput p

theorem matrix_origin (supportInput : Support) :
    support.SupportLattice.impl.matrix supportInput = ok supportInput.matrix := rfl

private theorem rows_without_modes (terminal : Terminal) (matrix : Matrix) (phase : Phase) (normal : Bool) :
    observation.row.frame_catalogue_rows (Slice.new _) terminal matrix phase normal =
      ok (.Ok (alloc.vec.Vec.new _, alloc.vec.Vec.new _)) := by
  obtain ⟨count, countCall, countValue⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec 0#usize (Slice.len terminal))
  have countZero : count = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [countValue, core.cmp.impls.OrdUsize.min_val]
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_min]
  unfold observation.row.frame_catalogue_rows
  change (do
    let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize 0#usize (Slice.len terminal)
    observation.row.frame_catalogue_rows_loop (Slice.new _) terminal matrix phase normal
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) count 0#usize) = _
  rw [countCall, bind_tc_ok, countZero]
  unfold observation.row.frame_catalogue_rows_loop
  rw [loop.eq_def]
  simp only [observation.row.frame_catalogue_rows_loop.body,
    show ¬(0#usize : Usize) < 0#usize from by decide, reduceIte]

def withoutModes (curve : Curve) (first last : TerminalArc) : Curve :=
  {curve with nodes := twoNodes first last, modes := alloc.vec.Vec.new _}

theorem stored_empty_catalogue (curve : Curve) (first last : TerminalArc)
    (matrix : Matrix) (phase : Phase) (component : Axis) :
    observation.row.frame_catalogue (withoutModes curve first last) matrix phase component =
      ok (.Ok (alloc.vec.Vec.new _, alloc.vec.Vec.new _)) := by
  have terminalCall : reference.ReferenceCurve.terminal_node (withoutModes curve first last) = ok last := by
    apply terminal_node_returns
    rfl
  unfold observation.row.frame_catalogue
  simp only [axis_index_returns, cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
    reference.ReferenceCurve.impl.modes, bind_tc_ok, terminalCall,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  change observation.row.frame_catalogue_rows (Slice.new _) last.value matrix phase
    (normalFlag component phase) = _
  exact rows_without_modes _ _ _ _

theorem constructor_stored_vectors (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize) (out : Output)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out)) :
    ∃ phase : Phase, phase.patch = surfaceInput.patch ∧ phase.input_phases = inputPhases p ∧
      observation.row.frame_catalogue curve supportInput.matrix phase component =
        ok (.Ok (out.support, out.values)) ∧
      observation.row.frequency_scale p.lengths = ok (.Ok (out.scale, out.period)) ∧
      observation.row.viscosity_fixed p.viscosity out.period = ok (.Ok out.viscous) := by
  obtain ⟨⟨frequencyCall, viscosityCall⟩, phase, matrix, phaseCall, matrixCall, catalogueCall⟩ :=
    FrameTrace.calls_successful p surfaceInput curve supportInput component plan pi out called
  obtain ⟨patchOrigin, phasesOrigin, _⟩ := phase_successful surfaceInput p phase phaseCall
  rw [matrix_successful supportInput matrix matrixCall] at catalogueCall
  exact ⟨phase, patchOrigin, phasesOrigin, catalogueCall, frequencyCall, viscosityCall⟩

end Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.selected_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.selected_last

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.last_is_not_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.last_is_not_first

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.empty_node_panics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.empty_node_panics

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.tangent_still_looks_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.tangent_still_looks_up

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.phase_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.phase_origin

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.matrix_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.matrix_origin

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.stored_empty_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.stored_empty_catalogue

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.constructor_stored_vectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSourceRegressions.constructor_stored_vectors
