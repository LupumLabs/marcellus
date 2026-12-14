import Navier.Semantics.FreeSurfacePolynomial
import Navier.Semantics.FreeSurfaceModeTraction

/-! Finite rational polynomial profiles in the existing clamped modal carrier.
The family size is arbitrary; the first two poloidal shapes are concrete below. -/

namespace Navier.FreeSurfaceResponse

open Polynomial MeasureTheory
open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev moment := FreeSurfacePolynomial.moment

def realPolynomial (p : Polynomial ℚ) : Polynomial ℝ := p.map (algebraMap ℚ ℝ)

def polynomialL2 (p : Polynomial ℚ) : L2 :=
  (continuous_memLp (show Continuous (fun r => (realPolynomial p).eval r) by fun_prop)).toLp
    (fun r => (realPolynomial p).eval r)

theorem polynomialL2_inner (p q : Polynomial ℚ) :
    inner ℝ (polynomialL2 p) (polynomialL2 q) = (moment (p * q) : ℝ) := by
  rw [polynomialL2, polynomialL2, inner_toLp, unitIntegral_eq_interval]
  convert FreeSurfacePolynomial.integral_eval (p * q) using 1
  simp [realPolynomial]

structure ClampedPolynomial where
  polynomial : Polynomial ℚ
  bottom : polynomial.eval 0 = 0
  bottom_slope : polynomial.derivative.eval 0 = 0

private theorem smooth (p : Polynomial ℝ) : ContDiff ℝ 1 (fun r => p.eval r) := by
  simpa using p.contDiff_aeval (𝕜 := ℝ) 1

def ClampedPolynomial.profile (p : ClampedPolynomial) : Profile where
  value := fun r => (realPolynomial p.polynomial).eval r
  slope := fun r => (realPolynomial p.polynomial).derivative.eval r
  second := fun r => (realPolynomial p.polynomial).derivative.derivative.eval r
  value_ac := (smooth _).contDiffOn.absolutelyContinuousOnInterval
  slope_ac := (smooth _).contDiffOn.absolutelyContinuousOnInterval
  value_derivative := Filter.Eventually.of_forall (fun r => (realPolynomial p.polynomial).hasDerivAt r)
  slope_derivative := Filter.Eventually.of_forall (fun r => (realPolynomial p.polynomial).derivative.hasDerivAt r)
  value_memLp := continuous_memLp (smooth _).continuous
  slope_memLp := continuous_memLp (smooth _).continuous
  second_memLp := continuous_memLp (smooth _).continuous
  bottom_value := by
    rw [realPolynomial, Polynomial.eval_zero_map, p.bottom, map_zero]
  bottom_slope := by
    rw [realPolynomial, Polynomial.derivative_map, Polynomial.eval_zero_map,
      p.bottom_slope, map_zero]

theorem ClampedPolynomial.valueL2 (p : ClampedPolynomial) :
    p.profile.valueL2 = polynomialL2 p.polynomial := rfl

theorem ClampedPolynomial.slopeL2 (p : ClampedPolynomial) :
    p.profile.slopeL2 = polynomialL2 p.polynomial.derivative := by
  simp only [Profile.slopeL2, ClampedPolynomial.profile, polynomialL2,
    realPolynomial, Polynomial.derivative_map]

theorem ClampedPolynomial.secondL2 (p : ClampedPolynomial) :
    p.profile.secondL2 = polynomialL2 p.polynomial.derivative.derivative := by
  simp only [Profile.secondL2, ClampedPolynomial.profile, polynomialL2,
    realPolynomial, Polynomial.derivative_map]

def beta0 : ClampedPolynomial := ⟨X ^ 2, by simp, by simp⟩
def beta1 : ClampedPolynomial := ⟨X ^ 3 - X ^ 2, by simp, by simp⟩
def initialBasis : Fin 2 → ClampedPolynomial := ![beta0, beta1]
def initialTransverse : Polynomial ℚ := X

theorem initial_traces :
    (beta0.profile.top, beta1.profile.top,
      beta0.profile.slope 1, beta1.profile.slope 1) = (1, 0, 2, 1) := by
  norm_num [beta0, beta1, Profile.top, ClampedPolynomial.profile, realPolynomial]

def valueMoment (i j : Fin 2) : ℚ :=
  moment ((initialBasis i).polynomial * (initialBasis j).polynomial)
def slopeMoment (i j : Fin 2) : ℚ :=
  moment ((initialBasis i).polynomial.derivative * (initialBasis j).polynomial.derivative)
def curvatureMoment (i j : Fin 2) : ℚ :=
  moment ((initialBasis i).polynomial.derivative.derivative *
    (initialBasis j).polynomial.derivative.derivative)
def mixedMoment (i j : Fin 2) : ℚ :=
  moment ((initialBasis i).polynomial.derivative.derivative * (initialBasis j).polynomial +
    (initialBasis i).polynomial * (initialBasis j).polynomial.derivative.derivative)

theorem initial_moments (i j : Fin 2) :
    valueMoment i j = (!![(1/5 : ℚ), -1/30; -1/30, 1/105]) i j ∧
    slopeMoment i j = (!![(4/3 : ℚ), 1/6; 1/6, 2/15]) i j ∧
    curvatureMoment i j = (!![(4 : ℚ), 2; 2, 4]) i j ∧
    mixedMoment i j = (!![(4/3 : ℚ), 2/3; 2/3, -4/15]) i j := by
  fin_cases i <;> fin_cases j
  all_goals repeat' constructor
  all_goals norm_num [valueMoment, slopeMoment, curvatureMoment, mixedMoment,
    initialBasis, beta0, beta1]
  all_goals unfold moment FreeSurfacePolynomial.moment
  all_goals rw [Polynomial.sum_over_range' _ (by simp) 8 (by compute_degree!)]
  all_goals norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]

theorem transverse_moments : moment (initialTransverse ^ 2) = 1/3 ∧
    moment (initialTransverse.derivative ^ 2) = 1 := by
  constructor
  all_goals norm_num [initialTransverse]
  all_goals unfold moment FreeSurfacePolynomial.moment
  all_goals rw [Polynomial.sum_over_range' _ (by simp) 4 (by compute_degree!)]
  all_goals norm_num [Finset.sum_range_succ, Polynomial.coeff_one]

end
end Navier.FreeSurfaceResponse
