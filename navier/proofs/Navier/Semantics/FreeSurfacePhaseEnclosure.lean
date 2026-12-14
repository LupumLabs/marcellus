import Navier.FreeSurface.PhaseEvaluation
import Navier.Semantics.FreeSurfacePhaseGeometry

/-! The actual Rust return encloses the correlated real Fourier quadratures. -/

open Aeneas Aeneas.Std Result NavierFreeSurfacePhaseSource

namespace Navier.Semantics.FreeSurfacePhaseEnclosure

open Navier.FreeSurface PhaseModel PhaseSource FreeSurfacePhaseGeometry

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def radius : ℝ := 64 / (scale : ℝ)

def midpoint (interval : Interval) : ℝ :=
  ((interval.lower.val : ℝ) + (interval.upper.val : ℝ)) / (2 * (scale : ℝ))

def Contains (interval : Interval) (value : ℝ) : Prop :=
  (interval.lower.val : ℝ) / scale ≤ value ∧ value ≤ (interval.upper.val : ℝ) / scale

def inputAngle (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize) : ℝ :=
  dotAngle (arrayWord mode 0).val (arrayWord mode 1).val
    (arrayWord coordinates 0).word.val (arrayWord coordinates 1).word.val

def PublicAccess (coordinates : Array Coordinate 2#usize) (returned : Enclosure) : Prop :=
  (∀ j, free_surface.phase.TurnCoordinate.from_word (arrayWord coordinates j).word = ok (arrayWord coordinates j) ∧
    free_surface.phase.TurnCoordinate.impl.word (arrayWord coordinates j) = ok (arrayWord coordinates j).word) ∧
  free_surface.phase.PhaseEnclosure.impl.cosine returned = ok returned.cosine ∧
  free_surface.phase.PhaseEnclosure.impl.sine returned = ok returned.sine ∧
  free_surface.phase.Q48Interval.lower_q48 returned.cosine = ok returned.cosine.lower ∧
  free_surface.phase.Q48Interval.upper_q48 returned.cosine = ok returned.cosine.upper ∧
  free_surface.phase.Q48Interval.lower_q48 returned.sine = ok returned.sine.lower ∧
  free_surface.phase.Q48Interval.upper_q48 returned.sine = ok returned.sine.upper

theorem public_access_exact (coordinates : Array Coordinate 2#usize) (returned : Enclosure) :
    PublicAccess coordinates returned := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro j
  exact ⟨rfl, rfl⟩

structure Bounds (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (returned : Enclosure) : Prop where
  cosine : Contains returned.cosine (Real.sqrt 2 * Real.cos (inputAngle mode coordinates))
  sine : Contains returned.sine (Real.sqrt 2 * Real.sin (inputAngle mode coordinates))
  cosine_error : |midpoint returned.cosine - Real.sqrt 2 * Real.cos (inputAngle mode coordinates)| < radius
  sine_error : |midpoint returned.sine - Real.sqrt 2 * Real.sin (inputAngle mode coordinates)| < radius
  cosine_width : returned.cosine.upper.val - returned.cosine.lower.val = 128
  sine_width : returned.sine.upper.val - returned.sine.lower.val = 128
  public_access : PublicAccess coordinates returned

theorem radius_positive : 0 < radius := by norm_num [radius, scale]

theorem radius_eq : radius = (2 : ℝ) ^ (-42 : ℤ) := by norm_num [radius, scale]

theorem width_lt : 2 * radius < (2 : ℝ) ^ (-40 : ℤ) := by norm_num [radius, scale]

theorem represented_phase_bound (mode : Array Std.I32 2#usize)
    (coordinates : Array Coordinate 2#usize) : representedPhase mode coordinates < period := by
  obtain ⟨phase, _, meaning, bound⟩ := reduced_phase_total mode coordinates
  rw [meaning] at bound
  exact bound

theorem interval_midpoint (interval : Interval) (center : ℤ)
    (lower : interval.lower.val = center - 64) (upper : interval.upper.val = center + 64) :
    midpoint interval = (center : ℝ) / scale := by
  simp only [midpoint, lower, upper, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
  ring

theorem interval_contains (interval : Interval) (center : ℤ) (value : ℝ)
    (lower : interval.lower.val = center - 64) (upper : interval.upper.val = center + 64)
    (error : |(center : ℝ) / scale - value| < radius) : Contains interval value := by
  have difference := abs_lt.mp error
  unfold Contains
  rw [lower, upper]
  push_cast
  norm_num [radius, scale] at difference ⊢
  constructor <;> linarith [difference.1, difference.2]

theorem endpoints_bounds (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (returned : Enclosure) (endpoints : Endpoints returned (representedPhase mode coordinates)) :
    Bounds mode coordinates returned := by
  obtain ⟨cosineLower, cosineUpper, sineLower, sineUpper⟩ := endpoints
  have errors := centers_error (representedPhase mode coordinates) (represented_phase_bound mode coordinates)
  have trigonometry := reducedPhase_trig (arrayWord mode 0).val (arrayWord mode 1).val
    (arrayWord coordinates 0).word.val (arrayWord coordinates 1).word.val
  change Real.cos (phaseAngle (representedPhase mode coordinates)) = Real.cos (inputAngle mode coordinates) ∧
    Real.sin (phaseAngle (representedPhase mode coordinates)) = Real.sin (inputAngle mode coordinates) at trigonometry
  rw [trigonometry.1, trigonometry.2] at errors
  change |((centers (representedPhase mode coordinates)).1 : ℝ) / scale -
      Real.sqrt 2 * Real.cos (inputAngle mode coordinates)| < radius ∧
    |((centers (representedPhase mode coordinates)).2 : ℝ) / scale -
      Real.sqrt 2 * Real.sin (inputAngle mode coordinates)| < radius at errors
  refine ⟨interval_contains _ _ _ cosineLower cosineUpper errors.1,
    interval_contains _ _ _ sineLower sineUpper errors.2, ?_, ?_, ?_, ?_, public_access_exact _ _⟩
  · rw [interval_midpoint _ _ cosineLower cosineUpper]
    exact errors.1
  · rw [interval_midpoint _ _ sineLower sineUpper]
    exact errors.2
  · rw [cosineLower, cosineUpper]
    ring
  · rw [sineLower, sineUpper]
    ring

/-- There is no unproved success or overflow premise: every represented input
has an actual successful translated return with both real enclosures. -/
theorem evaluate_encloses (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize) :
    ∃ returned, free_surface.phase.evaluate mode coordinates = ok returned ∧ Bounds mode coordinates returned := by
  obtain ⟨returned, called, endpoints⟩ := evaluate_total mode coordinates
  exact ⟨returned, called, endpoints_bounds mode coordinates returned endpoints⟩

theorem successful_encloses (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (returned : Enclosure) (actual : free_surface.phase.evaluate mode coordinates = ok returned) :
    Bounds mode coordinates returned := by
  obtain ⟨expected, called, bounds⟩ := evaluate_encloses mode coordinates
  have same : expected = returned := Result.ok.inj (called.symm.trans actual)
  simpa only [same] using bounds

end

end Navier.Semantics.FreeSurfacePhaseEnclosure
