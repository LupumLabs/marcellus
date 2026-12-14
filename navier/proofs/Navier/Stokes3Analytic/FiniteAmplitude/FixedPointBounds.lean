import Navier.Stokes3Analytic.FiniteAmplitude.Endpoint

/-! The finite-amplitude constants satisfy the scalar fixed-point and Wiener norm checks. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

noncomputable section

def endpointBaseWienerUpper : ℝ := 309 / 250

def endpointLinearFactor : ℝ :=
  endpointBaseWienerUpper / (2 * Real.sqrt (endpointViscosity * endpointSlope))

def endpointQuadraticFactor : ℝ :=
  Real.exp (endpointSlope * endpointTime) / (4 * Real.sqrt (2 * endpointViscosity * endpointSlope))

private theorem endpoint_linearFactor_le : endpointLinearFactor ≤ (99278 / 100000 : ℝ) := by
  have hroot : (6224949 / 10 ^ 7 : ℝ) ≤ Real.sqrt (endpointViscosity * endpointSlope) :=
    Real.le_sqrt_of_sq_le (by norm_num [endpointViscosity, endpointSlope])
  calc
    _ ≤ endpointBaseWienerUpper / (2 * (6224949 / 10 ^ 7)) := by
      apply div_le_div_of_nonneg_left (by norm_num [endpointBaseWienerUpper]) (by norm_num)
      exact mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ ≤ _ := by norm_num [endpointBaseWienerUpper]

private theorem endpoint_quadraticFactor_le : endpointQuadraticFactor ≤ (2622 * 10 ^ 27 : ℝ) := by
  have hroot : (88034 / 100000 : ℝ) ≤ Real.sqrt (2 * endpointViscosity * endpointSlope) :=
    Real.le_sqrt_of_sq_le (by norm_num [endpointViscosity, endpointSlope])
  calc
    _ ≤ (endpointSlopeExpUpper : ℝ) / (4 * Real.sqrt (2 * endpointViscosity * endpointSlope)) :=
      div_le_div_of_nonneg_right exp_endpoint_slope_lt.le (by positivity)
    _ ≤ (endpointSlopeExpUpper : ℝ) / (4 * (88034 / 100000)) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      exact mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ ≤ _ := by norm_num [endpointSlopeExpUpper]

theorem endpoint_fixedPoint_invariant :
    Real.sqrt 2 + endpointLinearFactor * endpointWeight +
      endpointExistenceRadius * endpointQuadraticFactor * endpointWeight ^ 2 < endpointWeight := by
  have hroot : Real.sqrt 2 ≤ (1414214 / 10 ^ 6 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlinear := mul_le_mul_of_nonneg_right endpoint_linearFactor_le
    (by norm_num [endpointWeight] : 0 ≤ endpointWeight)
  have hquadratic := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left endpoint_quadraticFactor_le
      (by norm_num [endpointExistenceRadius] : 0 ≤ endpointExistenceRadius))
    (sq_nonneg endpointWeight)
  exact (add_le_add (add_le_add hroot hlinear) hquadratic).trans_lt
    (by norm_num [endpointWeight, endpointExistenceRadius])

theorem endpoint_fixedPoint_contractive :
    endpointLinearFactor + 2 * endpointExistenceRadius * endpointQuadraticFactor * endpointWeight < 1 := by
  have hquadratic := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left endpoint_quadraticFactor_le
      (by norm_num [endpointExistenceRadius] : 0 ≤ 2 * endpointExistenceRadius))
    (by norm_num [endpointWeight] : 0 ≤ endpointWeight)
  exact (add_le_add endpoint_linearFactor_le hquadratic).trans_lt
    (by norm_num [endpointWeight, endpointExistenceRadius])

theorem endpoint_wiener_tubes :
    endpointWeight * endpointExistenceRadius * Real.exp (endpointSlope * endpointTime) < 185 / 10 ^ 6 ∧
    endpointWeight * endpointRadius * Real.exp (endpointSlope * endpointTime) < 1846 / 10 ^ 9 := by
  constructor
  · exact (mul_le_mul_of_nonneg_left exp_endpoint_slope_lt.le
      (by norm_num [endpointWeight, endpointExistenceRadius])).trans_lt
      (by norm_num [endpointWeight, endpointExistenceRadius, endpointSlopeExpUpper])
  · exact (mul_le_mul_of_nonneg_left exp_endpoint_slope_lt.le
      (by norm_num [endpointWeight, endpointRadius])).trans_lt
      (by norm_num [endpointWeight, endpointRadius, endpointSlopeExpUpper])

end

end Navier.Stokes3Analytic.FiniteAmplitude

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.endpoint_fixedPoint_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.endpoint_fixedPoint_invariant

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.endpoint_fixedPoint_contractive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.endpoint_fixedPoint_contractive
