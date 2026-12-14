import Navier.Stokes3FrameInitCapture.PhaseTurn
import Navier.Stokes3ViscosityProducerCapture.TrySuccess

/-! The complete successful captured mode call, retaining its single phase pair. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3FrameInitCapture.ModeTrace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Amplitudes := Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize
abbrev Values := Array (Array I64 4#usize) 3#usize

theorem successful (m : PhaseFrequency.Modes) (b : Amplitudes) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (l : PhaseFrequency.Frequencies) (values conjugate : Values)
    (called : row.frame_mode m b matrix phase = ok (.Ok (l, values, conjugate))) :
    row.frame_frequency matrix m = ok (.Ok l) ∧
      ∃ word phaseOutput, row.frame_turn m l phase = ok word ∧ row.phase_of word = ok phaseOutput ∧
        row.frame_values b (PhaseTurn.coordinateTwo phaseOutput 0) (PhaseTurn.coordinateTwo phaseOutput 1) =
          ok (.Ok (values, conjugate)) := by
  unfold row.frame_mode at called
  obtain ⟨reply, frequencyCall, rest⟩ := bind_successful _ _ _ called
  cases reply with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at rest
    cases rest
  | Ok actual =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    rw [PhaseFrequency.Internal.index_zero, bind_tc_ok] at rest
    obtain ⟨neg0, neg0Call, rest⟩ := bind_successful _ _ _ rest
    split at rest
    · cases rest
    · rw [PhaseFrequency.Internal.index_one, bind_tc_ok] at rest
      obtain ⟨neg1, neg1Call, rest⟩ := bind_successful _ _ _ rest
      split at rest
      · cases rest
      · rw [PhaseFrequency.Internal.index_two, bind_tc_ok] at rest
        obtain ⟨neg2, neg2Call, rest⟩ := bind_successful _ _ _ rest
        split at rest
        · cases rest
        · obtain ⟨word, turnCall, rest⟩ := bind_successful _ _ _ rest
          obtain ⟨phaseOutput, phaseCall, rest⟩ := bind_successful _ _ _ rest
          rw [PhaseTurn.Internal.index_two_zero, bind_tc_ok, PhaseTurn.Internal.index_two_one, bind_tc_ok] at rest
          obtain ⟨reply, valuesCall, rest⟩ := bind_successful _ _ _ rest
          cases reply with
          | Err error =>
            simp only [bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at rest
            cases rest
          | Ok pair =>
            rcases pair with ⟨v, c⟩
            simp only [bind_tc_ok] at rest
            have same : (actual, v, c) = (l, values, conjugate) := core.result.Result.Ok.inj (Result.ok.inj rest)
            cases same
            exact ⟨frequencyCall, word, phaseOutput, turnCall, phaseCall, valuesCall⟩

end Navier.Stokes3FrameInitCapture.ModeTrace

/-- info: 'Navier.Stokes3FrameInitCapture.ModeTrace.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModeTrace.successful
