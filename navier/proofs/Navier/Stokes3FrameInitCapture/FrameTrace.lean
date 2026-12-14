import Navier.Stokes3FrameInitCapture.Funs
import Navier.Stokes3ViscosityProducerCapture.TrySuccess

/-! A successful native initializer retains its actual catalogue, period and viscosity calls. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture (bind_successful try_successful)

namespace Navier.Stokes3FrameInitCapture.FrameTrace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Problem := problem.TerminalProblem3
abbrev Surface := surface.SharpSurface3
abbrev Curve := reference.ReferenceCurve
abbrev Support := support.SupportLattice
abbrev Axis := cartesian.grid3.Axis3
abbrev Plan := observation.row.RowPlan
abbrev Output := observation.row.kernel.Frame

private def tryCall {A B E : Type} (convert : core.convert.From CertificateRefusal E)
    (input : Result (core.result.Result A E))
    (next : A → Result (core.result.Result B CertificateRefusal)) :
    Result (core.result.Result B CertificateRefusal) := do
  let reply ← input
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | .Continue value => next value
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B convert residual

private theorem try_call_successful {A B E : Type} (convert : core.convert.From CertificateRefusal E)
    (input : Result (core.result.Result A E))
    (next : A → Result (core.result.Result B CertificateRefusal)) (out : B)
    (called : tryCall convert input next = ok (.Ok out)) :
    ∃ value, input = ok (.Ok value) ∧ next value = ok (.Ok out) := by
  unfold tryCall at called
  obtain ⟨reply, inputCall, continuation⟩ := bind_successful _ _ _ called
  obtain ⟨value, same, continued⟩ := try_successful convert reply next out
    (by cases reply <;>
      simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
  exact ⟨value, same ▸ inputCall, continued⟩

private def sourceBody (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize) :
    Result (core.result.Result Output CertificateRefusal) := do
  let lengths ← problem.TerminalProblem3.impl.lengths p
  tryCall (core.convert.FromSame CertificateRefusal) (observation.row.frequency_scale lengths) (fun pair => do
    let (scale, period) := pair
    let half ← core.array.Array.map (BuiltinFnMut U32 I64) plan.half_widths I64.Insts.CoreConvertFromU32.from
    let adjugateInput ← support.SupportLattice.impl.adjugate supportInput
    tryCall (core.convert.FromSame CertificateRefusal) (observation.row.frame_adjugate adjugateInput) (fun adjugate => do
      let determinantInput ← support.SupportLattice.impl.determinant supportInput
      let absolute ← core.num.I128.abs determinantInput
      tryCall (core.convert.FromSame CertificateRefusal)
        (observation.row.frame.closure.Insts.CoreOpsFunctionFnTupleI128ResultI64CertificateRefusal.call () absolute)
        (fun determinant => do
          let phase ← observation.row.FramePhase3.new surfaceInput p
          let axis ← cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis phase.patch
          let axisIndex ← cartesian.grid3.Axis3.index axis
          let spans ← cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.spans phase.patch
          let matrix ← support.SupportLattice.impl.matrix supportInput
          tryCall (core.convert.FromSame CertificateRefusal)
            (observation.row.frame_catalogue curve matrix phase component) (fun pair => do
              let (frequencies, values) := pair
              let componentIndex ← cartesian.grid3.Axis3.index component
              tryCall (core.convert.FromSame CertificateRefusal)
                (observation.row.kernel.shape axisIndex componentIndex half scale (alloc.vec.Vec.deref frequencies))
                (fun extent => do
                  let span0 ← Array.index_usize spans 0#usize
                  let extent0 ← Array.index_usize extent 0#usize
                  tryCall (core.convert.FromSame CertificateRefusal) (observation.row.sinc_table span0 extent0 pi)
                    (fun table0 => do
                      let span1 ← Array.index_usize spans 1#usize
                      let extent1 ← Array.index_usize extent 1#usize
                      tryCall (core.convert.FromSame CertificateRefusal) (observation.row.sinc_table span1 extent1 pi)
                        (fun table1 => do
                          let viscosity ← problem.TerminalProblem3.impl.viscosity p
                          tryCall (core.convert.FromSame CertificateRefusal)
                            (observation.row.viscosity_fixed viscosity period) (fun viscous => do
                              let radius ← reference.ReferenceCurve.impl.analytic_radius curve
                              let piLower ← pressure.pinned_pi_lower
                              tryCall CertificateRefusal.Insts.CoreConvertFromCapacity
                                (arithmetic.CertificateRational.multiply radius piLower) (fun decayRational =>
                                  tryCall (core.convert.FromSame CertificateRefusal)
                                    (observation.row.fixed decayRational) (fun decayArray => do
                                      let decayWord ← Array.index_usize decayArray 0#usize
                                      tryCall (core.convert.FromSame CertificateRefusal)
                                        (observation.row.frame.closure.Insts.CoreOpsFunctionFnTupleI128ResultI64CertificateRefusal.call
                                          () decayWord) (fun decay =>
                                          ok (.Ok {
                                            scale := scale
                                            period := period
                                            half := half
                                            adjugate := adjugate
                                            determinant := determinant
                                            axis := axisIndex
                                            component := componentIndex
                                            support := frequencies
                                            values := values
                                            sinc := Array.make 2#usize [table0, table1]
                                            extent := extent
                                            viscous := viscous
                                            decay := decay }))))))))))))

theorem calls_successful (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize)
    (out : Output)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out)) :
    (observation.row.frequency_scale p.lengths = ok (.Ok (out.scale, out.period)) ∧
      observation.row.viscosity_fixed p.viscosity out.period = ok (.Ok out.viscous)) ∧
      ∃ (phase : observation.row.FramePhase3) (matrix : Array (Array I64 3#usize) 3#usize),
        observation.row.FramePhase3.new surfaceInput p = ok phase ∧
        support.SupportLattice.impl.matrix supportInput = ok matrix ∧
        observation.row.frame_catalogue curve matrix phase component = ok (.Ok (out.support, out.values)) := by
  have bodyEq : sourceBody p surfaceInput curve supportInput component plan pi =
      observation.row.frame p surfaceInput curve supportInput component plan pi := by
    unfold sourceBody observation.row.frame tryCall
    congr! 128 <;> funext <;> split <;> rfl
  rw [← bodyEq] at called
  unfold sourceBody at called
  simp only [problem.TerminalProblem3.impl.lengths, bind_tc_ok] at called
  obtain ⟨⟨scale, period⟩, frequencyCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal)
      (observation.row.frequency_scale p.lengths) _ out called
  obtain ⟨half, _halfCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨adjugateInput, _adjugateInputCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨adjugate, _adjugateCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  obtain ⟨determinantInput, _determinantInputCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨absolute, _absoluteCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨determinant, _determinantCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  obtain ⟨phase, phaseCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨axis, _axisCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨axisIndex, _axisIndexCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨spans, _spansCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨matrix, matrixCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨⟨frequencies, values⟩, catalogueCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  obtain ⟨componentIndex, _componentIndexCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨extent, _shapeCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  obtain ⟨span0, _span0Call, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨extent0, _extent0Call, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨table0, _table0Call, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  obtain ⟨span1, _span1Call, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨extent1, _extent1Call, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨table1, _table1Call, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  simp only [problem.TerminalProblem3.impl.viscosity, bind_tc_ok] at continuation
  obtain ⟨viscous, viscosityCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  obtain ⟨radius, _radiusCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨piLower, _piLowerCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨decayRational, _decayRationalCall, continuation⟩ :=
    try_call_successful CertificateRefusal.Insts.CoreConvertFromCapacity _ _ out continuation
  obtain ⟨decayArray, _decayArrayCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  obtain ⟨decayWord, _decayWordCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨decay, _decayCall, continuation⟩ :=
    try_call_successful (core.convert.FromSame CertificateRefusal) _ _ out continuation
  have same := core.result.Result.Ok.inj (Result.ok.inj continuation)
  cases same
  exact ⟨⟨frequencyCall, viscosityCall⟩, phase, matrix, phaseCall, matrixCall, catalogueCall⟩

theorem successful (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize)
    (out : Output)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out)) :
    observation.row.frequency_scale p.lengths = ok (.Ok (out.scale, out.period)) ∧
      observation.row.viscosity_fixed p.viscosity out.period = ok (.Ok out.viscous) :=
  (calls_successful p surfaceInput curve supportInput component plan pi out called).1

end Navier.Stokes3FrameInitCapture.FrameTrace

/-- info: 'Navier.Stokes3FrameInitCapture.FrameTrace.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameTrace.successful

/-- info: 'Navier.Stokes3FrameInitCapture.FrameTrace.calls_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameTrace.calls_successful
