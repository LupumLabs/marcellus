import Navier.FreeSurface.ObservationRegressions
import Navier.Semantics.FreeSurfaceObservationAccuracy

/-! Inhabited public source/physical boundaries, with no native evaluation oracle. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceObservationSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceObservationAccuracyRegressions

open MeasureTheory Set FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate
  FreeSurfaceSourceSpatialObservation FreeSurfaceObservationShutter FreeSurfaceObservationAccuracy
  FreeSurfaceFiniteFootprint FreeSurfaceStateSpace FreeSurfaceSourceHeightExposure
  FreeSurfaceCellCertificate ObservationRegressions

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The complete public nonnull theorem is inhabited by emitted constructors,
a spent malformed attempt, a successful source cell and a full-shutter refusal.
The physical initial/load interpretations below are proved for matching data. -/
theorem actual_partial_accuracy :
    ∃ receipt final debit,
      ∃ execution : Observation.Executed initialHistory ⟨513#u32⟩ [zeroPacket] [receipt] final debit,
        ∃ view : ExecutionView (Observation.executed_source execution),
        ∃ nonempty : 0 < [receipt].length,
          AccuracyEnclosure view nonempty 0 request accuracyData final singleShutter
            (admittedRectangle lower upper rectangle rectangle_actual) .height
            (announcedLoad view nonempty 0) (prefixOldBoundary view nonempty ⟨0, nonempty⟩) ∧
          ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
            |referenceSpatialExposure view nonempty
                (admittedRectangle lower upper rectangle rectangle_actual) .height
                (density 0 (weights [receipt].length singleShutter ObservationShutter.originalWord))
                (density 0 (weights [receipt].length singleShutter ObservationShutter.originalWord)) U -
              observation (admittedRectangle lower upper rectangle rectangle_actual) .height (phaseReadout final)| <
                (request.tolerance_q32.val : ℝ) / 2 ^ 32 := by
  obtain ⟨receipt, final, transcript, passed, _, _, _, _⟩ := mixed_attempts_pass
  obtain ⟨_, _, _, debit, execution, view, nonempty, _, _, _, certified⟩ :=
    transcript_reading_accuracy zeroOwner singleMass singleShutter initialHistory final ⟨2#u32⟩ ⟨0#u32⟩
      [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket] [zeroPacket] [receipt]
      request ⟨final, request, accuracyData⟩ lower upper rectangle single_shutter_actual initial_history_actual
      rectangle_actual rfl (by intro impossible; cases impossible) transcript (Or.inl passed)
      zero_owner_invariant zero_packet_legal
  have initialMeaning : InitialInterpretation view nonempty 0 request
      (prefixOldBoundary view nonempty ⟨0, nonempty⟩) := by
    constructor
    · intro radius declared
      change some (free_surface.observation.InitialBound.BeforeFirstEvent 1#u32) =
        some (free_surface.observation.InitialBound.BeforeFirstEvent radius) at declared
      cases declared
      rw [sub_self, norm_zero]
      positivity
    · intro radius declared
      cases declared
  have loadMeaning : LoadInterpretation view nonempty 0 request (announcedLoad view nonempty 0) := by
    intro radius declared
    change some 2#u32 = some radius at declared
    cases declared
    have zeroIntegral : (∫ t in (0 : ℝ)..cellStart 0 [receipt].length,
        ‖announcedLoad view nonempty 0 t - announcedLoad view nonempty 0 t‖ ^ 2) = 0 := by
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        intervalIntegral.integral_zero]
    rw [zeroIntegral]
    norm_num
  have enclosure := certified 0 (announcedLoad view nonempty 0)
    (announcedLoad_memLp view nonempty 0) (prefixOldBoundary view nonempty ⟨0, nonempty⟩) initialMeaning loadMeaning
  refine ⟨receipt, final, debit, execution, view, nonempty, enclosure, ?_⟩
  obtain ⟨u, U, state, _, _, _, _, _, _, _, scalar⟩ := enclosure
  refine ⟨U, ?_⟩
  apply pass_strict_accuracy final request ⟨final, request, accuracyData⟩ passed
  apply scalar _ 5#u32 rfl
  simp only [request, semanticObservable, sub_self, abs_zero]
  positivity

theorem actual_null_has_no_state_premise :
    ∃ receipt final,
      ObservationExecution.Transcript initialHistory ⟨2#u32⟩
        [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket]
        [zeroPacket] [receipt] final ⟨0#u32⟩ ∧
      free_surface.observation.History.accuracy final nullRequest = ok (.Pass ⟨final, nullRequest, nullData⟩) ∧
      free_surface.observation.Reading.state_error_q32 ⟨final, nullRequest, nullData⟩ = ok none ∧
      ∀ (physical : ℝ) (r : Rectangle), |physical| ≤ (5 : ℝ) / 2 ^ 32 →
        |physical - modelObservation nullRequest r (phaseReadout final)| ≤ (5 : ℝ) / 2 ^ 32 := by
  obtain ⟨receipt, final, transcript, _, _, completed, _, shutter⟩ := mixed_attempts_pass
  have passed := null_accuracy_actual final shutter completed
  obtain ⟨_, _, _, _, _, noState, _, _, radius, declared, total, scalar⟩ :=
    transcript_null_accuracy zeroOwner singleMass singleShutter initialHistory final ⟨2#u32⟩ ⟨0#u32⟩
      [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket] [zeroPacket] [receipt]
      nullRequest ⟨final, nullRequest, nullData⟩ single_shutter_actual initial_history_actual transcript (Or.inl passed)
      (Or.inl rfl)
  have radiusEq : radius = 5#u32 := Option.some.inj declared.symm
  subst radius
  refine ⟨receipt, final, transcript, passed, noState, ?_⟩
  norm_num only [nullData, show (5#u32).val = 5 from rfl, show (5#u64).val = 5 from rfl, Nat.cast_ofNat] at scalar
  norm_num only at ⊢
  exact scalar

theorem zero_coverage_has_positive_original_mass :
    originalMass (density 0 (weights 1 zeroCoverageShutter ObservationShutter.originalWord)) = (7 : ℝ) / 32 := by
  norm_num only [step, zeroCoverageShutter, show (7#u64).val = 7 from rfl] at ⊢
  have mass := (admitted_mass zeroCoverageMass zeroCoverageShutter zero_coverage_shutter_actual 1 (by rfl) 0).1
  norm_num only [step, zeroCoverageShutter, show (7#u64).val = 7 from rfl] at mass
  exact mass

end
end Navier.Semantics.FreeSurfaceObservationAccuracyRegressions
