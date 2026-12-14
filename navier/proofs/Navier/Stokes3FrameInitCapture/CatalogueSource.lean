import Navier.Stokes3FrameInitCapture.FrameTrace

/-! The catalogue reads the stored modes and the last stored node. -/

open Aeneas Aeneas.Std Result Error WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3FrameInitCapture.CatalogueSource

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open FrameTrace (Problem Surface Curve Support Axis)

abbrev Phase := observation.row.FramePhase3
abbrev Matrix := Array (Array I64 3#usize) 3#usize
abbrev Modes := Slice (Array I32 3#usize)
abbrev Terminal := Slice (Array dyadic.Enclosure 3#usize)
abbrev TerminalArc := alloc.sync.Arc Terminal
abbrev Supports := alloc.vec.Vec (Array I64 3#usize)
abbrev Values := alloc.vec.Vec (Array (Array I64 4#usize) 3#usize)

def axisIndex : Axis → Usize
  | .X => 0#usize
  | .Y => 1#usize
  | .Z => 2#usize

def normalFlag (component : Axis) (phase : Phase) : Bool :=
  decide (axisIndex component = axisIndex phase.patch.axis)

theorem axis_index_returns (axis : Axis) : cartesian.grid3.Axis3.index axis = ok (axisIndex axis) := by
  cases axis <;> rfl

def mode (p : Problem) (i : Fin 3) : problem.TerminalMode3 :=
  p.modes.val[i.val]'(by rw [p.modes.length_eq]; exact i.isLt)

def inputPhases (p : Problem) : Array cartesian.stokes3.stress.patch.RationalTurn3 3#usize :=
  Array.make 3#usize [(mode p 0).sine.phase, (mode p 1).sine.phase, (mode p 2).sine.phase]

private theorem mode_read (p : Problem) (i : Usize) (j : Fin 3) (same : i.val = j.val) :
    Array.index_usize p.modes i = ok (mode p j) := by
  obtain ⟨out, called, value⟩ := spec_imp_exists
    (Array.index_usize_spec p.modes i (by rw [same]; simp only [Array.length, p.modes.length_eq]; exact j.isLt))
  have outSame : out = mode p j := by simpa only [mode, same] using value
  exact outSame ▸ called

theorem problem_phases_returns (p : Problem) : observation.row.problem_phases p = ok (inputPhases p) := by
  unfold observation.row.problem_phases problem.TerminalProblem3.impl.modes
  simp only [bind_tc_ok, mode_read p 0#usize 0 rfl, mode_read p 1#usize 1 rfl,
    mode_read p 2#usize 2 rfl, problem.TerminalMode3.impl.sine,
    cartesian.stokes3.stress.patch.initial_pressure.InitialSineMode3.impl.phase]
  rfl

theorem phase_returns (surfaceInput : Surface) (p : Problem) :
    observation.row.FramePhase3.new surfaceInput p = ok ⟨surfaceInput.patch, inputPhases p⟩ := by
  unfold observation.row.FramePhase3.new surface.SharpSurface3.impl.patch
  simp only [bind_tc_ok, problem_phases_returns]

theorem phase_successful (surfaceInput : Surface) (p : Problem) (phase : Phase)
    (called : observation.row.FramePhase3.new surfaceInput p = ok phase) :
    phase.patch = surfaceInput.patch ∧ phase.input_phases = inputPhases p ∧
      observation.row.problem_phases p = ok phase.input_phases := by
  have same := Result.ok.inj ((phase_returns surfaceInput p).symm.trans called)
  cases same
  exact ⟨rfl, rfl, problem_phases_returns p⟩

theorem matrix_successful (supportInput : Support) (matrix : Matrix)
    (called : support.SupportLattice.impl.matrix supportInput = ok matrix) :
    matrix = supportInput.matrix := (Result.ok.inj called).symm

theorem terminal_node_returns (curve : Curve) (last : TerminalArc)
    (stored : curve.nodes.val.getLast? = some last) :
    reference.ReferenceCurve.terminal_node curve = ok last := by
  unfold reference.ReferenceCurve.terminal_node core.slice.Slice.last
  change (do
    let selected ← ok curve.nodes.val.getLast?
    core.option.Option.unwrap_or_else
      reference.ReferenceCurve.terminal_node.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArcSliceArrayEnclosure3
      selected ()) = ok last
  simp only [stored, bind_tc_ok, core.option.Option.unwrap_or_else]

theorem terminal_node_successful (curve : Curve) (last : TerminalArc)
    (called : reference.ReferenceCurve.terminal_node curve = ok last) :
    curve.nodes.val.getLast? = some last := by
  unfold reference.ReferenceCurve.terminal_node core.slice.Slice.last at called
  change (do
    let selected ← ok curve.nodes.val.getLast?
    core.option.Option.unwrap_or_else
      reference.ReferenceCurve.terminal_node.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArcSliceArrayEnclosure3
      selected ()) = ok last at called
  cases stored : curve.nodes.val.getLast? with
  | none =>
      simp only [stored, bind_tc_ok, core.option.Option.unwrap_or_else,
        reference.ReferenceCurve.terminal_node.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArcSliceArrayEnclosure3.call_once] at called
      cases called
  | some actual =>
      simp only [stored, bind_tc_ok, core.option.Option.unwrap_or_else] at called
      exact congrArg some (Result.ok.inj called)

theorem terminal_node_empty (curve : Curve) (empty : curve.nodes.val = []) :
    reference.ReferenceCurve.terminal_node curve = fail panic := by
  unfold reference.ReferenceCurve.terminal_node core.slice.Slice.last
  change (do
    let selected ← ok curve.nodes.val.getLast?
    core.option.Option.unwrap_or_else
      reference.ReferenceCurve.terminal_node.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArcSliceArrayEnclosure3
      selected ()) = fail panic
  simp only [empty, List.getLast?_nil, bind_tc_ok, core.option.Option.unwrap_or_else,
    reference.ReferenceCurve.terminal_node.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArcSliceArrayEnclosure3.call_once]

theorem successful (curve : Curve) (matrix : Matrix) (phase : Phase) (component : Axis)
    (frequencies : Supports) (values : Values)
    (called : observation.row.frame_catalogue curve matrix phase component = ok (.Ok (frequencies, values))) :
    ∃ last : TerminalArc, curve.nodes.val.getLast? = some last ∧
      reference.ReferenceCurve.terminal_node curve = ok last ∧
      observation.row.frame_catalogue_rows (alloc.vec.Vec.deref curve.modes) last.value
        matrix phase (normalFlag component phase) = ok (.Ok (frequencies, values)) := by
  unfold observation.row.frame_catalogue at called
  simp only [axis_index_returns, cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
    reference.ReferenceCurve.impl.modes, bind_tc_ok] at called
  obtain ⟨last, terminalCall, continued⟩ := bind_successful _ _ _ called
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok] at continued
  exact ⟨last, terminal_node_successful curve last terminalCall, terminalCall, continued⟩

theorem empty_catalogue_panics (curve : Curve) (matrix : Matrix) (phase : Phase) (component : Axis)
    (empty : curve.nodes.val = []) :
    observation.row.frame_catalogue curve matrix phase component = fail panic := by
  unfold observation.row.frame_catalogue
  simp only [axis_index_returns, cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
    reference.ReferenceCurve.impl.modes, terminal_node_empty curve empty, bind_tc_ok, bind_tc_fail]

end Navier.Stokes3FrameInitCapture.CatalogueSource

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.axis_index_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.axis_index_returns

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.problem_phases_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.problem_phases_returns

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.phase_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.phase_returns

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.phase_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.phase_successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.matrix_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.matrix_successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.terminal_node_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.terminal_node_returns

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.terminal_node_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.terminal_node_successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.terminal_node_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.terminal_node_empty

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueSource.empty_catalogue_panics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueSource.empty_catalogue_panics
