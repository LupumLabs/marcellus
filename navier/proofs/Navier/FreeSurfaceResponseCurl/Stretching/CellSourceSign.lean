import Navier.FreeSurfaceResponseCurl.Stretching.CellSource
import Navier.FreeSurfaceResponseCurl.Stretching.CellOppositeDuration

/-! Sound opposite-sign duration bounds for the physical midpoint and column
observations, using one capture per arm on a matched successor cell. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching.CellSource

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open CellPolynomial CellOppositeDuration MeasureTheory Set

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def durationBounds (p q : Polynomial ℚ) : ℚ × ℚ :=
  oppositeBounds (fun k => p.coeff k.val) (fun k => q.coeff k.val)

/-- Lebesgue measure in seconds of the strict opposite-sign event on the receipt cell. -/
def physicalOppositeSeconds (receipt : Receipt) (f g : ℝ → ℝ) : ℝ :=
  let start := wordValue receipt.start.bits.val
  let dt := wordValue receipt.duration.bits.val
  volume.real (Icc start (start + dt) ∩ oppositeSet f g)

private theorem physical_duration_bounds (receipt : Receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (f g : ℝ → ℝ) (p q : Polynomial ℚ) (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 6)
    (agreement : ∀ theta : ℝ,
      f (TimeQuadratic.cellSeconds receipt theta) * g (TimeQuadratic.cellSeconds receipt theta) < 0 ↔
        timeValue p theta * timeValue q theta < 0) :
    let bounds := durationBounds p q
    let dt := wordValue receipt.duration.bits.val
    let seconds := physicalOppositeSeconds receipt f g
    dt⁻¹ * seconds ∈ Icc (bounds.1 : ℝ) (bounds.2 : ℝ) ∧
      seconds ∈ Icc (dt * (bounds.1 : ℝ)) (dt * (bounds.2 : ℝ)) := by
  let start := wordValue receipt.start.bits.val
  let dt := wordValue receipt.duration.bits.val
  have positive : 0 < dt := wordValue_positive _ durationPositive
  let localTime (seconds : ℝ) := (seconds - start) / dt
  have inverse (seconds : ℝ) : TimeQuadratic.cellSeconds receipt (localTime seconds) = seconds := by
    change start + dt * ((seconds - start) / dt) = seconds
    field_simp [positive.ne']
    ring
  have event : oppositeSet f g = localTime ⁻¹' oppositeSet (timeValue p) (timeValue q) := by
    ext seconds
    simpa only [oppositeSet, mem_preimage, mem_setOf_eq, inverse] using agreement (localTime seconds)
  have measurable : MeasurableSet (oppositeSet f g) := by
    rw [event]
    have chart : Continuous localTime := (continuous_id.sub continuous_const).div_const _
    have signed := ((timeValue_continuous p).mul (timeValue_continuous q)).measurable
    exact (measurableSet_lt signed measurable_const).preimage chart.measurable
  have normalizedAgreement : oppositeFraction (fun theta => f (TimeQuadratic.cellSeconds receipt theta))
      (fun theta => g (TimeQuadratic.cellSeconds receipt theta)) = oppositeFraction (timeValue p) (timeValue q) :=
    oppositeFraction_congr (fun theta _ => agreement theta)
  have chart := oppositeFraction_eq_physical measurable start positive
  change oppositeFraction (fun theta => f (TimeQuadratic.cellSeconds receipt theta))
    (fun theta => g (TimeQuadratic.cellSeconds receipt theta)) = dt⁻¹ * physicalOppositeSeconds receipt f g at chart
  have fraction := oppositeBounds_sound p q hp hq
  rw [← normalizedAgreement, chart] at fraction
  refine ⟨fraction, ?_⟩
  let scaled := fun x : ℝ => dt * x
  have cancel : scaled (dt⁻¹ * physicalOppositeSeconds receipt f g) = physicalOppositeSeconds receipt f g := by
    simp only [scaled, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul]
  exact ⟨cancel ▸ mul_le_mul_of_nonneg_left fraction.1 positive.le,
    cancel ▸ mul_le_mul_of_nonneg_left fraction.2 positive.le⟩

/-- The certified interval covers the physical fraction and number of seconds
of opposite midpoint stretching, with the shared area, depth and clock. -/
theorem matched_midplane_opposite_duration {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSample : Sample candidate) (controlSample : Sample control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) :
    let bounds := durationBounds (midplanePolynomial candidateSample.input) (midplanePolynomial controlSample.input)
    let z := -(originalParameters control controlAdmitted).physical.1.depth / 2
    let dt := wordValue candidate.duration.bits.val
    let seconds := physicalOppositeSeconds candidate (fun s => areaStretching candidate candidateAdmitted s z)
      (fun s => areaStretching control controlAdmitted s z)
    dt⁻¹ * seconds ∈ Icc (bounds.1 : ℝ) (bounds.2 : ℝ) ∧
      seconds ∈ Icc (dt * (bounds.1 : ℝ)) (dt * (bounds.2 : ℝ)) :=
  physical_duration_bounds candidate clock.candidate_duration_positive _ _ _ _
    (midplanePolynomial_degree candidateSample.input) (midplanePolynomial_degree controlSample.input)
    (matched_midplane_opposite_iff candidateAdmitted controlAdmitted candidateSample controlSample sameParameters clock)

/-- The certified interval covers the physical fraction and number of seconds
of opposite stretching after averaging each arm over the common column. -/
theorem matched_column_opposite_duration {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSample : Sample candidate) (controlSample : Sample control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) :
    let bounds := durationBounds (columnPolynomial candidateSample.input) (columnPolynomial controlSample.input)
    let h := (originalParameters control controlAdmitted).physical.1.depth
    let dt := wordValue candidate.duration.bits.val
    let seconds := physicalOppositeSeconds candidate (fun s => depthMeanStretching candidate candidateAdmitted s h)
      (fun s => depthMeanStretching control controlAdmitted s h)
    dt⁻¹ * seconds ∈ Icc (bounds.1 : ℝ) (bounds.2 : ℝ) ∧
      seconds ∈ Icc (dt * (bounds.1 : ℝ)) (dt * (bounds.2 : ℝ)) :=
  physical_duration_bounds candidate clock.candidate_duration_positive _ _ _ _
    (columnPolynomial_degree candidateSample.input) (columnPolynomial_degree controlSample.input)
    (matched_column_opposite_iff candidateAdmitted controlAdmitted candidateSample controlSample sameParameters clock)

end
end Navier.FreeSurfaceResponseCurl.Stretching.CellSource
