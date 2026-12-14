import Navier.FreeSurfaceResponseCurl.Qualified
import Navier.FreeSurfaceResponseSource.Meaning

/-! A matched-point comparison subtracts the exact modal coefficients before
applying the common Q48 phase enclosures. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters capturedRows originalParameters)
open Navier.Semantics FreeSurfaceHorizontalRealization FreeSurfacePhaseEnclosure
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open Source
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace MatchedPoint

def coefficientQ (coefficient : VorticityCoefficient) : ℚ :=
  (Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.denote coefficient.signed_numerator : ℚ) *
    (2 : ℚ) ^ coefficient.binary_exponent.val / (coefficientDenominator coefficient : ℚ)

theorem coefficientQ_cast (coefficient : VorticityCoefficient) :
    (coefficientQ coefficient : ℝ) = coefficientValue coefficient := by
  simp [coefficientQ, coefficientValue]

def coefficientDifference (candidate control : Array VorticityMode 3#usize)
    (mode axis : Fin 3) (phase : Fin 2) : ℚ :=
  coefficientQ (coefficientAt (entry candidate mode) axis phase) -
    coefficientQ (coefficientAt (entry control mode) axis phase)

def phaseInterval (enclosure : free_surface.phase.PhaseEnclosure) (phase : Fin 2) :
    free_surface.phase.Q48Interval :=
  if phase = 0 then enclosure.cosine else enclosure.sine

def signedPhaseEndpoints (difference : ℚ) (interval : free_surface.phase.Q48Interval) : ℚ × ℚ :=
  let lower := (interval.lower.val : ℚ) / (Navier.FreeSurface.PhaseModel.scale : ℚ)
  let upper := (interval.upper.val : ℚ) / (Navier.FreeSurface.PhaseModel.scale : ℚ)
  if 0 ≤ difference then (difference * lower, difference * upper)
  else (difference * upper, difference * lower)

/-- The exact lower and upper endpoints for one Cartesian component. -/
def differenceInterval (candidate control : Array VorticityMode 3#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure) (axis : Fin 3) : ℚ × ℚ :=
  let endpoints := fun (m : Fin 3) (p : Fin 2) =>
    signedPhaseEndpoints (coefficientDifference candidate control m axis p) (phaseInterval (phases m) p)
  (∑ m : Fin 3, ∑ p : Fin 2, (endpoints m p).1,
    ∑ m : Fin 3, ∑ p : Fin 2, (endpoints m p).2)

def contains (interval : ℚ × ℚ) (value : ℝ) : Prop :=
  (interval.1 : ℝ) ≤ value ∧ value ≤ (interval.2 : ℝ)

/-- Equality of the six rational values suffices even with different word encodings. -/
theorem differenceInterval_eq_zero (candidate control : Array VorticityMode 3#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure) (axis : Fin 3)
    (same : ∀ (mode : Fin 3) (phase : Fin 2), coefficientDifference candidate control mode axis phase = 0) :
    differenceInterval candidate control phases axis = (0, 0) := by
  simp [differenceInterval, same, signedPhaseEndpoints]

@[simp] theorem differenceInterval_self (modes : Array VorticityMode 3#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure) (axis : Fin 3) :
    differenceInterval modes modes phases axis = (0, 0) :=
  differenceInterval_eq_zero modes modes phases axis (fun _ _ => sub_self _)

/-- Physical seconds on the affine cell clock from the original receipt words. -/
def sampleSeconds (receipt : Receipt) (time : CellLocalTime) : ℝ :=
  wordValue receipt.start.bits.val + wordValue receipt.duration.bits.val * wordValue time.bits.val

/-- Admission of a sampled instant on the receipt's original affine clock. -/
structure SampleClock (receipt : Receipt) (time : CellLocalTime) (seconds : ℝ) : Prop where
  finite_start : Navier.FreeSurfaceResponseSource.Meaning.FiniteWord receipt.start
  positive_duration : PositiveWord receipt.duration.bits.val
  local_time : CatalogueObservation.TimeWord.Admitted time.bits.val
  sample_eq : sampleSeconds receipt time = seconds

def velocityAt (receipt : Receipt) (admitted : AdmittedParameters receipt) (seconds : ℝ) :
    ℝ → Horizontal → Fin 3 → ℝ :=
  let theta := (seconds - wordValue receipt.start.bits.val) / wordValue receipt.duration.bits.val
  physicalVelocity (originalParameters receipt admitted)
    (rowPolynomials .poloidal (capturedRows receipt) theta)
    (rowPolynomials .transverse (capturedRows receipt) theta)

private theorem velocityAt_sample (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (time : CellLocalTime) (seconds : ℝ) (clock : SampleClock receipt time seconds) :
    velocityAt receipt admitted seconds = receiptVelocity receipt admitted time.bits := by
  rw [← clock.sample_eq]
  simp [velocityAt, sampleSeconds, receiptVelocity, (wordValue_positive _ clock.positive_duration).ne']

private theorem same_parameters (candidate control : Receipt)
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (words : candidate.operator.«parameters».bits = control.operator.«parameters».bits) :
    originalParameters candidate candidateAdmitted = originalParameters control controlAdmitted := by
  unfold originalParameters
  change Navier.FreeSurfaceResponseSource.Admission.AdmittedPrefix
    candidate.operator.«parameters».bits 6 at candidateAdmitted
  generalize candidate.operator.«parameters».bits = candidateBits at candidateAdmitted words ⊢
  subst candidateBits
  rfl

private theorem catalogue_wave (mode : Fin 3) :
    FreeSurfacePhaseFields.wavevector (entry free_surface.response.WAVES mode) =
      (responseBand.frequency mode).wavevector := by
  rw [catalogue_words]
  funext coordinate
  fin_cases mode <;> fin_cases coordinate <;> with_unfolding_all rfl

private def phaseValue (wave : Array I32 2#usize) (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (phase : Fin 2) : ℝ :=
  if phase = 0 then Real.sqrt 2 * Real.cos (inputAngle wave point)
  else Real.sqrt 2 * Real.sin (inputAngle wave point)

private theorem turnHeight_sum (modes : Array VorticityMode 3#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) (axis : Fin 3) :
    turnHeight (fun m => modeCoefficient (entry modes m) axis) (turnCoordinates point) =
      ∑ m : Fin 3, ∑ p : Fin 2, coefficientValue (coefficientAt (entry modes m) axis p) *
        phaseValue (entry free_surface.response.WAVES m) point p := by
  have position : FreeSurfacePhaseFields.position point = (2 * Real.pi) • turnCoordinates point := by
    funext j
    change 2 * Real.pi * ((entry point j).word.val : ℝ) / _ =
      (2 * Real.pi) * (((entry point j).word.val : ℝ) / _)
    ring
  unfold turnHeight bandHeight
  rw [← position]
  apply Finset.sum_congr rfl
  intro m _
  rw [← catalogue_wave m, FreeSurfacePhaseFields.height_formula, Fin.sum_univ_two]
  simp [modeCoefficient, phaseValue]

private theorem turnHeight_difference (candidate control : Array VorticityMode 3#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) (axis : Fin 3) :
    turnHeight (fun m => modeCoefficient (entry candidate m) axis) (turnCoordinates point) -
      turnHeight (fun m => modeCoefficient (entry control m) axis) (turnCoordinates point) =
      ∑ m : Fin 3, ∑ p : Fin 2, (coefficientDifference candidate control m axis p : ℝ) *
        phaseValue (entry free_surface.response.WAVES m) point p := by
  rw [turnHeight_sum, turnHeight_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← sub_mul, coefficientDifference, Rat.cast_sub, coefficientQ_cast, coefficientQ_cast]

private theorem signedPhaseEndpoints_enclose (difference : ℚ) (interval : free_surface.phase.Q48Interval)
    (value : ℝ) (bounds : Contains interval value) :
    contains (signedPhaseEndpoints difference interval) ((difference : ℝ) * value) := by
  by_cases nonnegative : 0 ≤ difference
  · have sign : 0 ≤ (difference : ℝ) := by exact_mod_cast nonnegative
    simpa only [contains, signedPhaseEndpoints, if_pos nonnegative, Rat.cast_mul, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast] using
      And.intro (mul_le_mul_of_nonneg_left bounds.1 sign) (mul_le_mul_of_nonneg_left bounds.2 sign)
  · have sign : (difference : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge nonnegative)
    simpa only [contains, signedPhaseEndpoints, if_neg nonnegative, Rat.cast_mul, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast] using
      And.intro (mul_le_mul_of_nonpos_left bounds.2 sign) (mul_le_mul_of_nonpos_left bounds.1 sign)

private theorem sum_phase_bounds (endpoints : Fin 3 → Fin 2 → ℚ × ℚ) (value : Fin 3 → Fin 2 → ℝ)
    (bounds : ∀ m p, contains (endpoints m p) (value m p)) :
    contains (∑ m, ∑ p, (endpoints m p).1, ∑ m, ∑ p, (endpoints m p).2)
      (∑ m, ∑ p, value m p) := by
  simp only [contains, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p _ => (bounds m p).1,
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p _ => (bounds m p).2⟩

private theorem turnHeight_difference_enclosure (candidate control : Array VorticityMode 3#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure)
    (phaseCalls : ∀ m : Fin 3, NavierFreeSurfacePhaseSource.free_surface.phase.evaluate
      (entry free_surface.response.WAVES m) point = ok (phases m)) (axis : Fin 3) :
    let difference := turnHeight (fun m => modeCoefficient (entry candidate m) axis) (turnCoordinates point) -
      turnHeight (fun m => modeCoefficient (entry control m) axis) (turnCoordinates point)
    contains (differenceInterval candidate control phases axis) difference := by
  dsimp only
  rw [turnHeight_difference]
  have termBounds (m : Fin 3) (p : Fin 2) := by
    apply signedPhaseEndpoints_enclose (coefficientDifference candidate control m axis p)
      (phaseInterval (phases m) p) (phaseValue (entry free_surface.response.WAVES m) point p)
    have bounds := successful_encloses _ _ _ (phaseCalls m)
    by_cases cosine : p = 0
    · simpa only [phaseInterval, phaseValue, if_pos cosine] using bounds.cosine
    · simpa only [phaseInterval, phaseValue, if_neg cosine] using bounds.sine
  exact sum_phase_bounds
    (fun m p => signedPhaseEndpoints (coefficientDifference candidate control m axis p)
      (phaseInterval (phases m) p))
    (fun m p => (coefficientDifference candidate control m axis p : ℝ) *
      phaseValue (entry free_surface.response.WAVES m) point p) termBounds

end MatchedPoint

open MatchedPoint

/-- At the same physical point and affine cell-clock instant, the two qualified
modal returns give a signed enclosure of candidate curl minus control curl. Both
receipts keep their own vertical orders and local interpolation words. -/
theorem ReceiptCurlMeaning.matched_point_enclosure {candidate control : Receipt}
    {candidateAdmitted : AdmittedParameters candidate} {controlAdmitted : AdmittedParameters control}
    {depth : VorticityDepth} {candidateTime controlTime : CellLocalTime}
    {candidateModes controlModes : Array VorticityMode 3#usize}
    (candidateMeaning : ReceiptCurlMeaning candidate candidateAdmitted depth candidateTime candidateModes)
    (controlMeaning : ReceiptCurlMeaning control controlAdmitted depth controlTime controlModes)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (seconds : ℝ) (candidateClock : SampleClock candidate candidateTime seconds)
    (controlClock : SampleClock control controlTime seconds)
    (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure)
    (phaseCalls : ∀ m : Fin 3, NavierFreeSurfacePhaseSource.free_surface.phase.evaluate
      (entry free_surface.response.WAVES m) point = ok (phases m)) (axis : Fin 3) :
    let p := originalParameters control controlAdmitted
    let z := p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth
    let x := p.period • turnCoordinates point
    let difference := cartesianCurl (velocityAt candidate candidateAdmitted seconds) z x axis -
      cartesianCurl (velocityAt control controlAdmitted seconds) z x axis
    contains (differenceInterval candidateModes controlModes phases axis) difference := by
  have candidateCurl := candidateMeaning.turn_curl_eq (turnCoordinates point) axis
  have controlCurl := controlMeaning.turn_curl_eq (turnCoordinates point) axis
  dsimp only at candidateCurl controlCurl ⊢
  rw [same_parameters candidate control candidateAdmitted controlAdmitted sameParameters] at candidateCurl
  rw [velocityAt_sample candidate candidateAdmitted candidateTime seconds candidateClock,
    velocityAt_sample control controlAdmitted controlTime seconds controlClock,
    candidateCurl, controlCurl]
  exact turnHeight_difference_enclosure candidateModes controlModes point phases phaseCalls axis

end
end Navier.FreeSurfaceResponseCurl
