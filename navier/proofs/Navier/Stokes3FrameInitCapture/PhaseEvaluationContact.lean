import Navier.Stokes3FrameInitCapture.Funs
import Navier.Semantics.FreeSurfacePhaseEnclosure

/-! The current phase call retains the tracked real trigonometric enclosure. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open NavierFreeSurfacePhaseSource.free_surface.phase renaming
  TurnCoordinate → QualifiedCoordinate, Q48Interval → QualifiedInterval,
  PhaseEnclosure → QualifiedEnclosure, modular_product → qualifiedProduct,
  reduced_phase → qualifiedReduced, octant_series → qualifiedSeries,
  normalize → qualifiedNormalize, interval → qualifiedInterval, evaluate → qualifiedEvaluate

namespace Navier.Stokes3FrameInitCapture.PhaseEvaluationContact

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def wordAngle (word : U64) : ℝ := 2 * Real.pi * ((word.val : ℝ) / 2 ^ 64)

def Contains (interval : free_surface.phase.Q48Interval) (value : ℝ) : Prop :=
  (interval.lower.val : ℝ) / 2 ^ 48 ≤ value ∧ value ≤ (interval.upper.val : ℝ) / 2 ^ 48

private def inputMode : Array I32 2#usize := Array.make 2#usize [1#i32, 0#i32]

private def currentCoordinates (word : U64) : Array free_surface.phase.TurnCoordinate 2#usize :=
  Array.make 2#usize [⟨word⟩, ⟨0#u64⟩]

private def qualifiedCoordinates (word : U64) : Array QualifiedCoordinate 2#usize :=
  Array.make 2#usize [⟨word⟩, ⟨0#u64⟩]

private def intervalFromQualified (interval : QualifiedInterval) : free_surface.phase.Q48Interval :=
  ⟨interval.lower, interval.upper⟩

private def enclosureFromQualified (pair : QualifiedEnclosure) : free_surface.phase.PhaseEnclosure :=
  ⟨intervalFromQualified pair.cosine, intervalFromQualified pair.sine⟩

private theorem read_zero {T : Type} (first second : T) :
    Array.index_usize (Array.make 2#usize [first, second]) 0#usize = ok first := by
  rw [Navier.FreeSurface.PhaseSource.array_read _ _ (by decide)]
  rfl

private theorem read_one {T : Type} (first second : T) :
    Array.index_usize (Array.make 2#usize [first, second]) 1#usize = ok second := by
  rw [Navier.FreeSurface.PhaseSource.array_read _ _ (by decide)]
  rfl

private theorem product_eq (mode : I32) (coordinate : U64) :
    free_surface.phase.modular_product mode coordinate = qualifiedProduct mode coordinate := by
  simp only [free_surface.phase.modular_product, qualifiedProduct,
    free_surface.phase.PERIOD, NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD]

private theorem next_term_eq (term square denominator : U128) :
    free_surface.phase.next_term term square denominator =
      NavierFreeSurfacePhaseSource.free_surface.phase.next_term term square denominator := rfl

private theorem series_eq (angle square : U128) :
    free_surface.phase.octant_series angle square = qualifiedSeries angle square := by
  simp only [free_surface.phase.octant_series, qualifiedSeries, next_term_eq,
    free_surface.phase.SCALE, NavierFreeSurfacePhaseSource.free_surface.phase.SCALE]

private theorem normalize_eq (value : I64) :
    free_surface.phase.normalize value = qualifiedNormalize value := by
  simp only [free_surface.phase.normalize, qualifiedNormalize,
    free_surface.phase.SQRT_TWO_Q48, NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48,
    free_surface.phase.SCALE, NavierFreeSurfacePhaseSource.free_surface.phase.SCALE]

private theorem reduced_eq (word : U64) :
    free_surface.phase.reduced_phase inputMode (currentCoordinates word) =
      qualifiedReduced inputMode (qualifiedCoordinates word) := by
  simp only [free_surface.phase.reduced_phase, qualifiedReduced, inputMode, currentCoordinates,
    qualifiedCoordinates, read_zero, read_one, bind_tc_ok, product_eq,
    free_surface.phase.PERIOD, NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD]

private theorem interval_eq (center : I64) :
    free_surface.phase.interval center = (do
      let interval ← qualifiedInterval center
      ok (intervalFromQualified interval)) := by
  simp only [free_surface.phase.interval, qualifiedInterval, intervalFromQualified,
    free_surface.phase.RADIUS, NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS,
    bind_assoc_eq, bind_tc_ok]

private theorem evaluate_transport (word : U64) :
    free_surface.phase.evaluate inputMode (currentCoordinates word) = (do
      let pair ← qualifiedEvaluate inputMode (qualifiedCoordinates word)
      ok (enclosureFromQualified pair)) := by
  simp only [free_surface.phase.evaluate, qualifiedEvaluate, reduced_eq, series_eq, normalize_eq,
    interval_eq, free_surface.phase.QUARTER, NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER,
    free_surface.phase.EIGHTH, NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH,
    free_surface.phase.PI_Q48, NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48,
    free_surface.phase.HALF, NavierFreeSurfacePhaseSource.free_surface.phase.HALF,
    free_surface.phase.SCALE, NavierFreeSurfacePhaseSource.free_surface.phase.SCALE,
    bind_assoc_eq, bind_tc_ok, enclosureFromQualified]
  congr 1
  funext phase
  congr 1
  funext quadrant
  congr 1
  funext within
  congr 1
  funext pair
  rcases pair with ⟨swapped, folded⟩
  simp only [uncurry_apply_pair, bind_assoc_eq, bind_tc_ok]

private theorem qualified_angle (word : U64) :
    Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle inputMode (qualifiedCoordinates word) =
      wordAngle word := by
  norm_num [Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle, inputMode, qualifiedCoordinates,
    Navier.FreeSurface.PhaseSource.arrayWord, Array.make,
    Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle, Navier.FreeSurface.PhaseModel.period,
    wordAngle]
  ring

theorem evaluate_word_encloses (word : U64) :
    ∃ pair : free_surface.phase.PhaseEnclosure,
      free_surface.phase.evaluate (Array.make 2#usize [1#i32, 0#i32])
        (Array.make 2#usize [⟨word⟩, ⟨0#u64⟩]) = ok pair ∧
      Contains pair.cosine (Real.sqrt 2 * Real.cos (wordAngle word)) ∧
      Contains pair.sine (Real.sqrt 2 * Real.sin (wordAngle word)) := by
  obtain ⟨pair, called, bounds⟩ :=
    Navier.Semantics.FreeSurfacePhaseEnclosure.evaluate_encloses inputMode (qualifiedCoordinates word)
  have cosine := bounds.cosine
  have sine := bounds.sine
  rw [qualified_angle] at cosine sine
  have scale : (Navier.FreeSurface.PhaseModel.scale : ℝ) = 2 ^ 48 := by
    norm_num [Navier.FreeSurface.PhaseModel.scale]
  refine ⟨enclosureFromQualified pair, ?_, ?_, ?_⟩
  · change free_surface.phase.evaluate inputMode (currentCoordinates word) = _
    rw [evaluate_transport, called, bind_tc_ok]
  · simpa only [enclosureFromQualified, intervalFromQualified, Contains,
      Navier.Semantics.FreeSurfacePhaseEnclosure.Contains, scale] using cosine
  · simpa only [enclosureFromQualified, intervalFromQualified, Contains,
      Navier.Semantics.FreeSurfacePhaseEnclosure.Contains, scale] using sine

theorem phase_of_inputs (word : U64) :
    ∃ pair : free_surface.phase.PhaseEnclosure,
      free_surface.phase.evaluate (Array.make 2#usize [1#i32, 0#i32])
        (Array.make 2#usize [⟨word⟩, ⟨0#u64⟩]) = ok pair ∧
      row.phase_of word = (do
        let cosine ← row.normalized pair.cosine
        let sine ← row.normalized pair.sine
        ok (Array.make 2#usize [cosine, sine])) ∧
      Contains pair.cosine (Real.sqrt 2 * Real.cos (wordAngle word)) ∧
      Contains pair.sine (Real.sqrt 2 * Real.sin (wordAngle word)) := by
  obtain ⟨pair, called, cosine, sine⟩ := evaluate_word_encloses word
  refine ⟨pair, called, ?_, cosine, sine⟩
  simp only [row.phase_of, free_surface.phase.TurnCoordinate.from_word, bind_tc_ok, called,
    free_surface.phase.PhaseEnclosure.impl.cosine, free_surface.phase.PhaseEnclosure.impl.sine]

end

end Navier.Stokes3FrameInitCapture.PhaseEvaluationContact

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseEvaluationContact.evaluate_word_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseEvaluationContact.evaluate_word_encloses

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseEvaluationContact.phase_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseEvaluationContact.phase_of_inputs
