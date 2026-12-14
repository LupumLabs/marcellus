import Navier.FreeSurface.ObservationStateRadius
import Navier.FreeSurface.ObservationShutter

/-! Exact cap and owner projections of the emitted primary slope envelope. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.PrimarySlopeEnvelope

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

abbrev Envelope := free_surface.observation.PrimarySlopeEnvelope
abbrev StatePremises := free_surface.observation.StatePremises

local macro "unpack_checked " input:ident called:ident rest:ident " from " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $rest⟩ := ObservationStateRadius.bind_success _ _ saved
     clear saved
     have has_value : ∃ value, reply = core.result.Result.Ok value := by
       cases reply with
       | Ok value => exact ⟨value, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $rest:ident
     obtain ⟨$input, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $rest:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $rest:ident))

private theorem two_value : (2#u128).val = 2 := rfl

theorem source_success (history : Observation.History) (premises : StatePremises) (envelope : Envelope)
    (actual : free_surface.observation.History.slope_envelope history premises = ok (.Ok envelope)) :
    history.completed = history.shutter.length ∧ envelope.history = history ∧ envelope.premises = premises ∧
      ∃ (initial : Std.U32) (jumps state : Std.U128),
        ObservationStateRadius.Selected history (some premises.initial) initial jumps ∧
        ObservationStateRadius.NumericState history initial premises.load_mismatch_q32
          premises.residual_root_q32 jumps state ∧
        envelope.error.value.val = 2 * state.val ∧
        envelope.reference.value.val = 2 * (history.accumulation.height_q32.val + state.val) := by
  simp only [free_surface.observation.History.slope_envelope, lift, bind_tc_ok] at actual
  split at actual
  · cases actual
  · have completed : history.completed = history.shutter.length := by scalar_tac
    unpack_checked selected selectedCall rest from actual
    rcases selected with ⟨initial, jumps⟩
    unpack_checked state stateCall rest from rest
    unpack_checked errorWide errorCall rest from rest
    unpack_checked error errorNarrow rest from rest
    unpack_checked referenceBase referenceBaseCall rest from rest
    unpack_checked referenceWide referenceCall rest from rest
    unpack_checked reference referenceNarrow rest from rest
    have selection := ObservationStateRadius.selected_initial_success _ _ _ _ selectedCall
    have numeric := ObservationStateRadius.state_radius_success _ _ _ _ _ _ stateCall
    have ev := ObservationArithmetic.multiply_success _ _ _ errorCall
    have en := ObservationArithmetic.narrow_success _ _ errorNarrow
    have rb := ObservationArithmetic.add_success _ _ _ referenceBaseCall
    have rv := ObservationArithmetic.multiply_success _ _ _ referenceCall
    have rn := ObservationArithmetic.narrow_success _ _ referenceNarrow
    cases rest
    refine ⟨completed, rfl, rfl, initial, jumps, state, selection, numeric, ?_, ?_⟩
    · simpa only [ev, two_value, Nat.mul_comm] using en
    · simpa only [rv, rb, ObservationArithmetic.cast64_128, two_value, Nat.mul_comm] using rn

structure Projections (envelope : Envelope) : Prop where
  history : free_surface.observation.PrimarySlopeEnvelope.impl.history envelope = ok envelope.history
  premises : free_surface.observation.PrimarySlopeEnvelope.impl.premises envelope = ok envelope.premises
  error : free_surface.observation.PrimarySlopeEnvelope.uniform_error_q32 envelope = ok envelope.error
  reference : free_surface.observation.PrimarySlopeEnvelope.uniform_reference_q32 envelope = ok envelope.reference
  error_raw : free_surface.observation.UniformVectorSlopeErrorQ32.raw envelope.error = ok envelope.error.value
  reference_raw : free_surface.observation.UniformVectorSlopeReferenceQ32.raw envelope.reference = ok envelope.reference.value
  original : free_surface.observation.PrimarySlopeEnvelope.original_mass envelope = ok envelope.history.shutter.original
  covered : free_surface.observation.PrimarySlopeEnvelope.covered_mass envelope = ok envelope.history.shutter.covered
  missing : free_surface.observation.PrimarySlopeEnvelope.missing_mass envelope =
    envelope.history.shutter.original - envelope.history.shutter.covered

theorem projections (envelope : Envelope) : Projections envelope :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem missing_mass_success (envelope : Envelope)
    (coverage : envelope.history.shutter.covered.val ≤ envelope.history.shutter.original.val) :
    ∃ missing, free_surface.observation.PrimarySlopeEnvelope.missing_mass envelope = ok missing ∧
      missing.val = envelope.history.shutter.original.val - envelope.history.shutter.covered.val := by
  obtain ⟨missing, called, value⟩ := spec_imp_exists
    (Std.U64.sub_spec (x := envelope.history.shutter.original) (y := envelope.history.shutter.covered)
      (by scalar_tac))
  exact ⟨missing, called, value.1⟩

end Navier.FreeSurface.PrimarySlopeEnvelope
