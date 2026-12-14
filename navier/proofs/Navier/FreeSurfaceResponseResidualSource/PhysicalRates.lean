import Navier.FreeSurfaceResponseResidualSource.PhysicalBasis
import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyPolynomial

/-! Rational time coefficients and their exact physical-time interpretation.
The chart duration divides the theta derivative; spatial derivatives commute
with this coefficient operation. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalRates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfacePolynomialDenotation
open ResidualAssemblyPolynomial

def scaleClamped (a : ℚ) (p : ClampedPolynomial) : ClampedPolynomial where
  polynomial := a • p.polynomial
  bottom := by simp [p.bottom]
  bottom_slope := by simp [p.bottom_slope]

def zeroClamped : ClampedPolynomial := ⟨0, by simp, by simp⟩

def rate (duration : ℚ) (c : Fin 3 → ClampedPolynomial) : Fin 3 → ClampedPolynomial :=
  ![scaleClamped duration⁻¹ (c 1), scaleClamped (2/duration) (c 2), zeroClamped]

def ratePolynomial (duration : ℚ) (c : Fin 3 → Polynomial ℚ) : Fin 3 → Polynomial ℚ :=
  ![duration⁻¹ • c 1, (2/duration) • c 2, 0]

def rateScalar (duration : ℚ) (c : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![c 1/duration, 2*c 2/duration, 0]

def thetaPolynomial (c : Fin 3 → Polynomial ℚ) : Fin 3 → Polynomial ℚ := ![c 1, (2 : ℚ) • c 2, 0]

theorem rate_polynomial (duration : ℚ) (c : Fin 3 → ClampedPolynomial) (power : Fin 3) :
    (rate duration c power).polynomial = ratePolynomial duration (fun index => (c index).polynomial) power := by
  fin_cases power <;> rfl

theorem rate_support (duration : ℚ) (c : Fin 3 → ClampedPolynomial) (bound depth : Nat)
    (support : ∀ power, bound ≤ depth → (c power).polynomial.coeff depth = 0)
    (outside : bound ≤ depth) (power : Fin 3) :
    (rate duration c power).polynomial.coeff depth = 0 := by
  rw [rate_polynomial]
  fin_cases power <;> simp [ratePolynomial, Polynomial.coeff_smul, support _ outside]

theorem rate_spatial_derivative (duration : ℚ) (c : Fin 3 → Polynomial ℚ) (power : Fin 3) :
    (ratePolynomial duration c power).derivative =
      ratePolynomial duration (fun index => (c index).derivative) power := by
  fin_cases power <;> simp [ratePolynomial]

theorem theta_scale (scale duration : ℚ) (nonzero : duration ≠ 0)
    (c : Fin 3 → Polynomial ℚ) (power : Fin 3) :
    thetaPolynomial (fun index => scale • c index) power =
      (scale*duration) • ratePolynomial duration c power := by
  fin_cases power
  all_goals norm_num [thetaPolynomial, ratePolynomial, smul_smul]
  all_goals
    congr 1
    field_simp

theorem source_theta {N : Usize} (array : PrimitiveAssembly.Polynomial N) (power : Fin 3) :
    coefficientPolynomial array power.val 0 true =
      thetaPolynomial (fun index => coefficientPolynomial array index.val 0 false) power := by
  fin_cases power <;> ext depth
  all_goals simp [thetaPolynomial, coefficientPolynomial_coeff, PrimitiveAssembly.coefficientValue]
  all_goals split_ifs <;> push_cast <;> ring

theorem rational_rate (duration : ℚ) (c : Fin 3 → Polynomial ℚ) (power : Fin 3) :
    rational (ratePolynomial duration c power) =
      ResidualMoments.rateCoefficients (duration : ℝ) (fun index => rational (c index)) power := by
  fin_cases power <;> simp [ratePolynomial, ResidualMoments.rateCoefficients, rational_smul, rational_zero]

theorem scalar_rate_cast (duration : ℚ) (c : Fin 3 → ℚ) (power : Fin 3) :
    (rateScalar duration c power : ℝ) =
      ResidualMoments.rateCoefficients (duration : ℝ) (fun index => (c index : ℝ)) power := by
  fin_cases power <;> simp [rateScalar, ResidualMoments.rateCoefficients, div_eq_mul_inv]
  all_goals ring

theorem valueL2_rate (duration : ℚ) (c : Fin 3 → ClampedPolynomial) (power : Fin 3) :
    (rate duration c power).profile.valueL2 =
      ResidualMoments.rateCoefficients (duration : ℝ) (fun index => (c index).profile.valueL2) power := by
  simpa only [ClampedPolynomial.valueL2, ← ResidualPolynomial.rational_polynomialL2, rate_polynomial] using
    rational_rate duration (fun index => (c index).polynomial) power

theorem slopeL2_rate (duration : ℚ) (c : Fin 3 → ClampedPolynomial) (power : Fin 3) :
    (rate duration c power).profile.slopeL2 =
      ResidualMoments.rateCoefficients (duration : ℝ) (fun index => (c index).profile.slopeL2) power := by
  simpa only [ClampedPolynomial.slopeL2, ← ResidualPolynomial.rational_polynomialL2,
    rate_polynomial, rate_spatial_derivative] using
      rational_rate duration (fun index => (c index).polynomial.derivative) power

theorem physical_path_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (duration : ℝ) (nonzero : duration ≠ 0) (c : Fin 3 → E) (time : ℝ) :
    HasDerivAt (fun t => ResidualMoments.path c (t/duration))
      (ResidualMoments.path (ResidualMoments.rateCoefficients duration c) (time/duration)) time := by
  have derivative := ResidualMoments.path_derivative duration nonzero c (time/duration)
  have chart := (hasDerivAt_id time).div_const duration
  simpa only [Function.comp_def, id_eq, one_div, smul_smul, inv_mul_cancel₀ nonzero, one_smul] using
    derivative.scomp time chart

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalRates
