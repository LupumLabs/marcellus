import Navier.Stokes3Analytic.FiniteAmplitude.EnergyComparison
import Navier.Stokes3Analytic.FiniteAmplitude.EndpointDecision
import Navier.Stokes3Analytic.FiniteAmplitude.ExponentialBounds

/-! Scalar enclosures and the strict gain at the benchmark endpoint. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

noncomputable section

def endpointTime : ℝ := 46 / 5
def endpointViscosity : ℝ := 1 / 20
def endpointStrain : ℝ := 4919 / 2000
def endpointWeight : ℝ := 200
def endpointSlope : ℝ := 31 / 4
def endpointRadius : ℝ := 1 / 10 ^ 39
def endpointExistenceRadius : ℝ := 1 / 10 ^ 37
def endpointLinearLower : ℝ := 183093678395442602611 / 10 ^ 20

theorem endpointRadius_pos : 0 < endpointRadius := by norm_num [endpointRadius]

theorem endpointRadius_lt_existenceRadius : endpointRadius < endpointExistenceRadius := by
  norm_num [endpointRadius, endpointExistenceRadius]

def endpointErrorUpper : ℝ := endpointCertificate.errorUpper

private theorem endpoint_timeIntegral_le :
    timeIntegral endpointSlope endpointTime ≤
      ((endpointSlopeExpUpper : ℝ) ^ 2 - 1) / (2 * endpointSlope) := by
  have hpow : Real.exp (2 * endpointSlope * endpointTime) =
      Real.exp (endpointSlope * endpointTime) ^ 2 := by
    rw [mul_assoc, pow_two, ← Real.exp_add, two_mul]
  unfold timeIntegral
  rw [hpow]
  apply div_le_div_of_nonneg_right _ (by norm_num [endpointSlope])
  exact sub_le_sub_right (pow_le_pow_left₀ (Real.exp_nonneg _) exp_endpoint_slope_lt.le 2) 1

private theorem endpoint_error_at_radius_lt :
    oddError endpointViscosity endpointStrain endpointWeight endpointSlope endpointRadius
      endpointTime < endpointErrorUpper := by
  have hroot : (141421356237 / 10 ^ 11 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hI := timeIntegral_nonneg (by norm_num [endpointSlope] : 0 < endpointSlope)
    (by norm_num [endpointTime] : 0 ≤ endpointTime)
  calc
    _ ≤ endpointWeight ^ 2 * endpointRadius ^ 2 / (3 * (141421356237 / 10 ^ 11) *
        endpointViscosity) * (endpointStrainExpUpper : ℝ) *
        (((endpointSlopeExpUpper : ℝ) ^ 2 - 1) / (2 * endpointSlope)) := by
      unfold oddError
      gcongr <;> first
        | exact hroot
        | exact exp_endpoint_strain_lt.le
        | exact endpoint_timeIntegral_le
        | norm_num [endpointViscosity, endpointWeight, endpointRadius, endpointStrainExpUpper]
    _ < endpointErrorUpper := by
      norm_num [endpointWeight, endpointRadius, endpointViscosity, endpointSlope,
        endpointStrainExpUpper, endpointSlopeExpUpper, endpointErrorUpper,
        EndpointUnits.errorUpper, EndpointUnits.scale, endpointCertificate]

/-- The outward RMS error is uniform over the signed amplitude interval. -/
theorem endpoint_oddError_lt {a : ℝ} (ha : |a| ≤ endpointRadius) :
    oddError endpointViscosity endpointStrain endpointWeight endpointSlope a endpointTime <
      endpointErrorUpper := by
  have hrad : |a| ≤ |endpointRadius| := by rwa [abs_of_pos endpointRadius_pos]
  exact (oddError_le_of_abs_le (by norm_num [endpointViscosity]) (by norm_num [endpointSlope])
    (by norm_num [endpointTime]) hrad).trans_lt endpoint_error_at_radius_lt

theorem endpoint_sqrt_margin :
    Real.sqrt (181215 / 100000 : ℝ) < Real.sqrt endpointLinearLower - endpointErrorUpper := by
  have hlinear : endpointCertificate.normLower ≤ Real.sqrt endpointLinearLower := by
    apply Real.le_sqrt_of_sq_le
    norm_num [EndpointUnits.normLower, EndpointUnits.scale, endpointCertificate, endpointLinearLower]
  have hmargin : 0 < Real.sqrt endpointLinearLower - endpointErrorUpper := by
    apply lt_of_lt_of_le _ (sub_le_sub_right hlinear _)
    norm_num [EndpointUnits.normLower, EndpointUnits.errorUpper, EndpointUnits.scale,
      endpointCertificate, endpointErrorUpper]
  apply (Real.sqrt_lt' hmargin).2
  rw [← endpointCertificate_threshold]
  exact EndpointUnits.gain_lower endpointCertificate_accepts hlinear
    (le_rfl : endpointErrorUpper ≤ endpointCertificate.errorUpper) le_rfl

/-- Uniform strict finite-amplitude gain at `T = 46/5` from the energy bounds for the
odd/even trajectories and the supplied linear endpoint enclosure. -/
theorem endpoint_gain_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} {p q u : ℝ → H} {oddSup : ℝ → ℝ}
    (h : EnergyBounds endpointViscosity endpointStrain endpointWeight endpointSlope
      endpointTime a p q u oddSup) (ha₀ : 0 < |a|) (ha : |a| ≤ endpointRadius)
    (hlinear : endpointLinearLower ≤ ‖u endpointTime‖ ^ 2) :
    (181215 / 100000 : ℝ) < normalizedGain a (p endpointTime + q endpointTime) := by
  exact gain_gt_of_error_cap h (by norm_num [endpointViscosity]) (by norm_num [endpointSlope])
    (abs_pos.mp ha₀) ⟨by norm_num [endpointTime], le_rfl⟩ hlinear (endpoint_oddError_lt ha).le
    (by norm_num) endpoint_sqrt_margin

end

end Navier.Stokes3Analytic.FiniteAmplitude

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.endpoint_oddError_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.endpoint_oddError_lt

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.endpoint_gain_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.endpoint_gain_lower
