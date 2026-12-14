import Navier.Semantics.FreeSurfacePhaseEnclosure
import Navier.Semantics.FreeSurfaceModalPresentationCore

/-! Numerical phase errors in physical height and Euclidean gradient fields.
Coefficients are exact real inputs; their rounding is a separate obligation. -/

open Aeneas Aeneas.Std Result NavierFreeSurfacePhaseSource

namespace Navier.Semantics.FreeSurfacePhaseFields

open Navier.FreeSurface.PhaseSource FreeSurfacePhaseEnclosure FreeSurfacePhaseGeometry
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

def wavevector (mode : Array Std.I32 2#usize) : Wavevector := fun j => (arrayWord mode j).val

def position (coordinates : Array Coordinate 2#usize) : Horizontal := fun j =>
  2 * Real.pi * ((arrayWord coordinates j).word.val : ℝ) / (Navier.FreeSurface.PhaseModel.period : ℝ)

def modeVector (mode : Array Std.I32 2#usize) : SlopeVector :=
  WithLp.toLp 2 (fun j => ((arrayWord mode j).val : ℝ))

def numericalHeight (amplitude : PhaseVector) (returned : Enclosure) : ℝ :=
  amplitude 0 * midpoint returned.cosine + amplitude 1 * midpoint returned.sine

def numericalSlope (amplitude : PhaseVector) (returned : Enclosure) : ℝ :=
  -amplitude 0 * midpoint returned.sine + amplitude 1 * midpoint returned.cosine

def numericalGradient (mode : Array Std.I32 2#usize) (amplitude : PhaseVector) (returned : Enclosure) : SlopeVector :=
  numericalSlope amplitude returned • modeVector mode

def coefficientMass (amplitude : PhaseVector) : ℝ := |amplitude 0| + |amplitude 1|

theorem phase_angle (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize) :
    angle (wavevector mode) (position coordinates) = inputAngle mode coordinates := by
  simp only [angle, wavevector, position, inputAngle, dotAngle]
  ring_nf

theorem height_formula (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (amplitude : PhaseVector) :
    height (wavevector mode) amplitude (position coordinates) =
      amplitude 0 * (Real.sqrt 2 * Real.cos (inputAngle mode coordinates)) +
        amplitude 1 * (Real.sqrt 2 * Real.sin (inputAngle mode coordinates)) := by
  rw [height_apply, phase_angle]
  ring_nf

/-- The gradient uses physical radian coordinates; no turn-conversion factor
is introduced into the physical derivative. -/
theorem gradient_formula (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (amplitude : PhaseVector) :
    gradient (wavevector mode) amplitude (position coordinates) =
      (-amplitude 0 * (Real.sqrt 2 * Real.sin (inputAngle mode coordinates)) +
        amplitude 1 * (Real.sqrt 2 * Real.cos (inputAngle mode coordinates))) • modeVector mode := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [gradient, FreeSurfaceHorizontalRealization.slope, directionFactor, angle,
      wavevector, position, inputAngle, dotAngle, modeVector] <;>
    ring_nf

theorem linear_error (a b c s actualCosine actualSine error : ℝ)
    (cosineBound : |c - actualCosine| ≤ error) (sineBound : |s - actualSine| ≤ error) :
    |a * c + b * s - (a * actualCosine + b * actualSine)| ≤ error * (|a| + |b|) := by
  calc
    _ = |a * (c - actualCosine) + b * (s - actualSine)| := by congr 1; ring_nf
    _ ≤ |a * (c - actualCosine)| + |b * (s - actualSine)| := abs_add_le _ _
    _ = |a| * |c - actualCosine| + |b| * |s - actualSine| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * error + |b| * error := add_le_add
      (mul_le_mul_of_nonneg_left cosineBound (abs_nonneg _))
      (mul_le_mul_of_nonneg_left sineBound (abs_nonneg _))
    _ = error * (|a| + |b|) := by ring_nf

theorem evaluation_error (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (amplitude : PhaseVector) (returned : Enclosure)
    (actual : free_surface.phase.evaluate mode coordinates = ok returned) :
    |height (wavevector mode) amplitude (position coordinates) - numericalHeight amplitude returned| ≤
      radius * coefficientMass amplitude ∧
    ‖gradient (wavevector mode) amplitude (position coordinates) - numericalGradient mode amplitude returned‖ ≤
      ‖modeVector mode‖ * radius * coefficientMass amplitude := by
  have bounds := successful_encloses mode coordinates returned actual
  have heightError := linear_error (amplitude 0) (amplitude 1)
    (midpoint returned.cosine) (midpoint returned.sine)
    (Real.sqrt 2 * Real.cos (inputAngle mode coordinates))
    (Real.sqrt 2 * Real.sin (inputAngle mode coordinates)) radius
    bounds.cosine_error.le bounds.sine_error.le
  have slopeError := linear_error (-amplitude 0) (amplitude 1)
    (midpoint returned.sine) (midpoint returned.cosine)
    (Real.sqrt 2 * Real.sin (inputAngle mode coordinates))
    (Real.sqrt 2 * Real.cos (inputAngle mode coordinates)) radius
    bounds.sine_error.le bounds.cosine_error.le
  constructor
  · rw [height_formula, abs_sub_comm]
    exact heightError
  · rw [gradient_formula, numericalGradient, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have bound : |numericalSlope amplitude returned -
        (-amplitude 0 * (Real.sqrt 2 * Real.sin (inputAngle mode coordinates)) +
          amplitude 1 * (Real.sqrt 2 * Real.cos (inputAngle mode coordinates)))| ≤
        radius * coefficientMass amplitude := by
      simpa only [numericalSlope, coefficientMass, abs_neg] using slopeError
    exact (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans_eq (by ring_nf)

theorem evaluate_field (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (amplitude : PhaseVector) :
    ∃ returned, free_surface.phase.evaluate mode coordinates = ok returned ∧
      |height (wavevector mode) amplitude (position coordinates) - numericalHeight amplitude returned| ≤
        radius * coefficientMass amplitude ∧
      ‖gradient (wavevector mode) amplitude (position coordinates) - numericalGradient mode amplitude returned‖ ≤
        ‖modeVector mode‖ * radius * coefficientMass amplitude := by
  obtain ⟨returned, called, _⟩ := evaluate_encloses mode coordinates
  exact ⟨returned, called, evaluation_error mode coordinates amplitude returned called⟩

theorem finite_error {ι : Type} [Fintype ι]
    (modes : ι → Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (amplitudes : ι → PhaseVector) (returned : ι → Enclosure)
    (actual : ∀ i, free_surface.phase.evaluate (modes i) coordinates = ok (returned i)) :
    |(∑ i, height (wavevector (modes i)) (amplitudes i) (position coordinates)) -
        ∑ i, numericalHeight (amplitudes i) (returned i)| ≤ ∑ i, radius * coefficientMass (amplitudes i) ∧
    ‖(∑ i, gradient (wavevector (modes i)) (amplitudes i) (position coordinates)) -
        ∑ i, numericalGradient (modes i) (amplitudes i) (returned i)‖ ≤
      ∑ i, ‖modeVector (modes i)‖ * radius * coefficientMass (amplitudes i) := by
  constructor
  · rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => (evaluation_error _ _ _ _ (actual i)).1))
  · rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun i _ => (evaluation_error _ _ _ _ (actual i)).2))

theorem finite_evaluations {ι : Type} [Fintype ι]
    (modes : ι → Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (amplitudes : ι → PhaseVector) :
    ∃ returned : ι → Enclosure,
      (∀ i, free_surface.phase.evaluate (modes i) coordinates = ok (returned i)) ∧
      |(∑ i, height (wavevector (modes i)) (amplitudes i) (position coordinates)) -
          ∑ i, numericalHeight (amplitudes i) (returned i)| ≤ ∑ i, radius * coefficientMass (amplitudes i) ∧
      ‖(∑ i, gradient (wavevector (modes i)) (amplitudes i) (position coordinates)) -
          ∑ i, numericalGradient (modes i) (amplitudes i) (returned i)‖ ≤
        ∑ i, ‖modeVector (modes i)‖ * radius * coefficientMass (amplitudes i) := by
  classical
  let returned := fun i => Classical.choose (evaluate_encloses (modes i) coordinates)
  have actual : ∀ i, free_surface.phase.evaluate (modes i) coordinates = ok (returned i) :=
    fun i => (Classical.choose_spec (evaluate_encloses (modes i) coordinates)).1
  exact ⟨returned, actual, finite_error modes coordinates amplitudes returned actual⟩

/-- The established physical comparison and a separately bounded omitted tail
compose with the numerical errors derived from the actual phase returns. -/
theorem presentation_error
    {point : FreeSurfaceModeFamily.Point} {band : Finset FreeSurfaceModeIndex.Index} {a b : ℝ}
    (family : FreeSurfaceModalPresentation.Family point band a b)
    (modes : band → Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize)
    (represented : ∀ i, wavevector (modes i) = i.1.1)
    (returned : band → Enclosure)
    (actual : ∀ i, free_surface.phase.evaluate (modes i) coordinates = ok (returned i))
    (time : ℝ) (within : time ∈ Set.Icc a b)
    (fullHeight : ℝ) (fullGradient : SlopeVector) (heightTail slopeTail : ℝ)
    (tailHeight : |fullHeight - family.referenceHeight time (position coordinates)| ≤ heightTail)
    (tailSlope : ‖fullGradient - family.referenceGradient time (position coordinates)‖ ≤ slopeTail) :
    |fullHeight - ∑ i, numericalHeight ((family.tracks i).candidateAmplitude time) (returned i)| ≤
      heightTail + family.heightRadius + ∑ i, radius * coefficientMass ((family.tracks i).candidateAmplitude time) ∧
    ‖fullGradient - ∑ i, numericalGradient (modes i) ((family.tracks i).candidateAmplitude time) (returned i)‖ ≤
      slopeTail + family.slopeRadius +
        ∑ i, ‖modeVector (modes i)‖ * radius * coefficientMass ((family.tracks i).candidateAmplitude time) := by
  have numeric := finite_error modes coordinates (fun i => (family.tracks i).candidateAmplitude time) returned actual
  have heightEq : (∑ i, height (wavevector (modes i)) ((family.tracks i).candidateAmplitude time) (position coordinates)) =
      family.candidateHeight time (position coordinates) := by
    simp only [FreeSurfaceModalPresentation.Family.candidateHeight, FreeSurfaceModalPresentation.fieldHeight_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [represented i]
  have slopeEq : (∑ i, gradient (wavevector (modes i)) ((family.tracks i).candidateAmplitude time) (position coordinates)) =
      family.candidateGradient time (position coordinates) := by
    simp only [FreeSurfaceModalPresentation.Family.candidateGradient, FreeSurfaceModalPresentation.fieldGradient]
    apply Finset.sum_congr rfl
    intro i _
    rw [represented i]
  rw [heightEq, slopeEq] at numeric
  exact family.additive_errors within (position coordinates) _ _ _ _ _ _ _ _
    tailHeight tailSlope numeric.1 numeric.2

end

end Navier.Semantics.FreeSurfacePhaseFields
