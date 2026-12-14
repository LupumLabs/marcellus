import Navier.Semantics.FreeSurfaceVertical
import Navier.Semantics.FreeSurfacePolynomial
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Explicit-representer identities and checked mobility bounds.

The abstract identity does not supply a concrete continuum representative.
The latter must be proved on the clamped carrier before a stored-chart
functional can be certified by its scalar expression.
-/

namespace Navier.Semantics.FreeSurfaceRiesz

open FreeSurfacePolynomial

noncomputable section

theorem explicit_representer_residual_sq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ell : StrongDual ℝ V) (representer psi : V)
    (represented : ∀ phi, inner ℝ representer phi = ell phi) :
    ‖ell - innerSL ℝ psi‖ ^ 2 =
      ell representer - 2 * ell psi + inner ℝ psi psi := by
  have h : ell = innerSL ℝ representer := by
    ext phi
    exact (represented phi).symm
  rw [h, ← map_sub, innerSL_apply_norm, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rfl

def mobilityAt (x : ℝ) : ℝ :=
  (x ^ 2 - 4 * x - 1) / (2 * (x ^ 2 + 6 * x + 1))

def mobility : ℝ := mobilityAt (Real.exp 2)

theorem mobilityAt_mono {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    mobilityAt x ≤ mobilityAt y := by
  have product : 0 ≤ (y - x) * (5 * x * y + x + y + 1) := by positivity
  unfold mobilityAt
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

/-- Tight rational mobility endpoints needed for the original Q48 static caps. -/
theorem mobility_rational_bounds :
    (mobilityLower : ℝ) ≤ mobility ∧ mobility ≤ (mobilityUpper : ℝ) := by
  have near := abs_sub_le_iff.mp Real.exp_one_near_20
  have lower : (expOneLower : ℝ) ≤ Real.exp 1 := by
    norm_num [expOneLower]
    linarith [near.2]
  have upper : Real.exp 1 ≤ (expOneUpper : ℝ) := by
    norm_num [expOneUpper]
    linarith [near.1]
  have lower_pos : 0 ≤ (expOneLower : ℝ) := by norm_num [expOneLower]
  have upper_pos : 0 ≤ (expOneUpper : ℝ) := by norm_num [expOneUpper]
  have twice : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
  have lowerSq : (expOneLower : ℝ) ^ 2 ≤ Real.exp 2 := by
    rw [twice]
    have product := mul_nonneg (sub_nonneg.mpr lower)
      (add_nonneg (Real.exp_nonneg 1) lower_pos)
    nlinarith
  have upperSq : Real.exp 2 ≤ (expOneUpper : ℝ) ^ 2 := by
    rw [twice]
    have product := mul_nonneg (sub_nonneg.mpr upper)
      (add_nonneg upper_pos (Real.exp_nonneg 1))
    nlinarith
  constructor
  · simpa [mobility, mobilityAt, mobilityLower, rationalMobility] using
      mobilityAt_mono (sq_nonneg (expOneLower : ℝ)) (Real.exp_nonneg 2) lowerSq
  · simpa [mobility, mobilityAt, mobilityUpper, rationalMobility] using
      mobilityAt_mono (Real.exp_nonneg 2) (sq_nonneg (expOneUpper : ℝ)) upperSq

theorem exp_two_bounds :
    (738905609893064 / 100000000000000 : ℝ) ≤ Real.exp 2 ∧
      Real.exp 2 ≤ 738905609893066 / 100000000000000 := by
  have near := Real.exp_one_near_20
  rw [abs_sub_le_iff] at near
  have lower : (2718281828459045 / 1000000000000000 : ℝ) ≤ Real.exp 1 := by
    linarith
  have upper : Real.exp 1 ≤ (2718281828459046 / 1000000000000000 : ℝ) := by
    linarith
  have lowerSq : (2718281828459045 / 1000000000000000 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by
    gcongr
  have upperSq : Real.exp 1 ^ 2 ≤ (2718281828459046 / 1000000000000000 : ℝ) ^ 2 := by
    gcongr
  have twice : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
  rw [twice]
  constructor <;> nlinarith

/-- A kernel-checked enclosure, using Mathlib's proved exponential approximation. -/
theorem mobility_bounds :
    (120290840591 / 1000000000000 : ℝ) ≤ mobility ∧
      mobility ≤ 120290840592 / 1000000000000 := by
  obtain ⟨lower, upper⟩ := exp_two_bounds
  have lowerSq : (738905609893064 / 100000000000000 : ℝ) ^ 2 ≤ Real.exp 2 ^ 2 := by
    gcongr
  have upperSq : Real.exp 2 ^ 2 ≤ (738905609893066 / 100000000000000 : ℝ) ^ 2 := by
    gcongr
  have den : 0 < 2 * (Real.exp 2 ^ 2 + 6 * Real.exp 2 + 1) := by positivity
  constructor
  · apply (le_div_iff₀ den).2
    nlinarith
  · apply (div_le_iff₀ den).2
    nlinarith

private def affineExp (den a b c d y : ℝ) : ℝ :=
  ((a + b * y) * Real.exp (y + 1) + (c + d * y) * Real.exp (1 - y)) / den

private theorem affineExp_derivative (den a b c d y : ℝ) :
    HasDerivAt (affineExp den a b c d)
      (affineExp den (a + b) b (d - c) (-d) y) y := by
  have hp := ((hasDerivAt_const y a).add ((hasDerivAt_id y).const_mul b)).mul
    ((Real.hasDerivAt_exp (y + 1)).comp y ((hasDerivAt_id y).add_const 1))
  have hm := ((hasDerivAt_const y c).add ((hasDerivAt_id y).const_mul d)).mul
    ((Real.hasDerivAt_exp (1 - y)).comp y ((hasDerivAt_id y).const_sub 1))
  convert (hp.add hm).div_const den using 1 <;>
    first | rfl | ((try dsimp [affineExp]); ring)

private theorem affineExp_smooth (den a b c d : ℝ) :
    ContDiff ℝ 1 (affineExp den a b c d) := by
  unfold affineExp
  fun_prop

private def responseDenominator : ℝ := 2 * (Real.exp 2 ^ 2 + 6 * Real.exp 2 + 1)

private theorem responseDenominator_pos : 0 < responseDenominator := by
  unfold responseDenominator
  positivity

/-- The explicit clamped continuum response, with unit top traction. -/
def response (y : ℝ) : ℝ :=
  affineExp responseDenominator (2 * Real.exp 2) (1 - Real.exp 2)
    (-2 * Real.exp 2) (-(3 * Real.exp 2 + 1)) y

def responseSlope (y : ℝ) : ℝ :=
  affineExp responseDenominator (Real.exp 2 + 1) (1 - Real.exp 2)
    (-Real.exp 2 - 1) (3 * Real.exp 2 + 1) y

def responseCurvature (y : ℝ) : ℝ :=
  affineExp responseDenominator 2 (1 - Real.exp 2)
    (4 * Real.exp 2 + 2) (-(3 * Real.exp 2 + 1)) y

theorem response_derivative (y : ℝ) : HasDerivAt response (responseSlope y) y := by
  convert affineExp_derivative responseDenominator (2 * Real.exp 2) (1 - Real.exp 2)
    (-2 * Real.exp 2) (-(3 * Real.exp 2 + 1)) y using 1 <;>
      first | rfl | ((try dsimp [response, responseSlope, affineExp]); ring)

theorem responseSlope_derivative (y : ℝ) :
    HasDerivAt responseSlope (responseCurvature y) y := by
  convert affineExp_derivative responseDenominator (Real.exp 2 + 1) (1 - Real.exp 2)
    (-Real.exp 2 - 1) (3 * Real.exp 2 + 1) y using 1 <;>
      first | rfl | ((try dsimp [responseSlope, responseCurvature, affineExp]); ring)

def responseProfile : FreeSurfaceVertical.Profile where
  value := response
  slope := responseSlope
  second := responseCurvature
  value_ac := (affineExp_smooth _ _ _ _ _).contDiffOn.absolutelyContinuousOnInterval
  slope_ac := (affineExp_smooth _ _ _ _ _).contDiffOn.absolutelyContinuousOnInterval
  value_derivative := Filter.Eventually.of_forall response_derivative
  slope_derivative := Filter.Eventually.of_forall responseSlope_derivative
  value_memLp := FreeSurfaceVertical.continuous_memLp (affineExp_smooth _ _ _ _ _).continuous
  slope_memLp := FreeSurfaceVertical.continuous_memLp (affineExp_smooth _ _ _ _ _).continuous
  second_memLp := FreeSurfaceVertical.continuous_memLp (affineExp_smooth _ _ _ _ _).continuous
  bottom_value := by
    dsimp [response, affineExp]
    simp only [zero_add, sub_zero, mul_zero, add_zero]
    ring
  bottom_slope := by
    dsimp [responseSlope, affineExp]
    simp only [zero_add, sub_zero, mul_zero, add_zero]
    ring

theorem response_top : responseProfile.top = mobility := by
  dsimp [FreeSurfaceVertical.Profile.top, responseProfile, response, affineExp,
    mobility, mobilityAt, responseDenominator]
  norm_num only [mul_one, sub_self, Real.exp_zero, mul_one]
  ring

private def responseFlux (y : ℝ) : ℝ :=
  affineExp responseDenominator (2 * Real.exp 2 + 2) (2 * (1 - Real.exp 2))
    (2 * Real.exp 2 + 2) (-2 * (3 * Real.exp 2 + 1)) y

private def responseFluxDerivative (y : ℝ) : ℝ :=
  affineExp responseDenominator 4 (2 * (1 - Real.exp 2))
    (-8 * Real.exp 2 - 4) (2 * (3 * Real.exp 2 + 1)) y

private def responseTraction (y : ℝ) : ℝ :=
  affineExp responseDenominator (4 * Real.exp 2) (2 * (1 - Real.exp 2))
    (4 * Real.exp 2) (2 * (3 * Real.exp 2 + 1)) y

private theorem responseFlux_derivative (y : ℝ) :
    HasDerivAt responseFlux (responseFluxDerivative y) y := by
  convert affineExp_derivative responseDenominator (2 * Real.exp 2 + 2)
    (2 * (1 - Real.exp 2)) (2 * Real.exp 2 + 2) (-2 * (3 * Real.exp 2 + 1)) y using 1 <;>
      first | rfl | ((try dsimp [responseFlux, responseFluxDerivative, affineExp]); ring)

private theorem responseTraction_derivative (y : ℝ) :
    HasDerivAt responseTraction (responseFlux y) y := by
  convert affineExp_derivative responseDenominator (4 * Real.exp 2)
    (2 * (1 - Real.exp 2)) (4 * Real.exp 2) (2 * (3 * Real.exp 2 + 1)) y using 1 <;>
      first | rfl | ((try dsimp [responseTraction, responseFlux, affineExp]); ring)

theorem response_represents_top :
    ∀ phi : FreeSurfaceVertical.Profile, responseProfile.form phi = phi.top := by
  apply FreeSurfaceVertical.Profile.represents_top_of_flux responseProfile
    responseFlux responseFluxDerivative responseTraction
  · intro y
    dsimp [responseFlux, responseProfile, response, responseCurvature, affineExp]
    ring
  · intro y
    dsimp [responseProfile, responseSlope, responseFluxDerivative, responseTraction, affineExp]
    ring
  · exact (affineExp_smooth _ _ _ _ _).contDiffOn.absolutelyContinuousOnInterval
  · exact (affineExp_smooth _ _ _ _ _).contDiffOn.absolutelyContinuousOnInterval
  · exact Filter.Eventually.of_forall responseFlux_derivative
  · exact Filter.Eventually.of_forall responseTraction_derivative
  · exact FreeSurfaceVertical.continuous_memLp (affineExp_smooth _ _ _ _ _).continuous
  · exact FreeSurfaceVertical.continuous_memLp (affineExp_smooth _ _ _ _ _).continuous
  · dsimp [responseFlux, affineExp]
    norm_num only [mul_one, sub_self, Real.exp_zero, mul_one]
    ring
  · dsimp [responseTraction, affineExp]
    norm_num only [mul_one, sub_self, Real.exp_zero, mul_one]
    field_simp [ne_of_gt responseDenominator_pos]
    unfold responseDenominator
    ring

theorem response_energy_sq : responseProfile.energyNorm ^ 2 = mobility := by
  rw [← FreeSurfaceVertical.Profile.form_self, response_represents_top, response_top]

/-- The concrete top trace descends through the continuum energy seminorm. -/
theorem top_bound (phi : FreeSurfaceVertical.Profile) :
    |phi.top| ≤ Real.sqrt mobility * phi.energyNorm := by
  have nonnegative : 0 ≤ responseProfile.energyNorm := norm_nonneg responseProfile.strain
  have response_norm : responseProfile.energyNorm = Real.sqrt mobility := by
    rw [← response_energy_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg nonnegative]
  calc
    |phi.top| = |responseProfile.form phi| := by rw [response_represents_top]
    _ ≤ responseProfile.energyNorm * phi.energyNorm :=
      FreeSurfaceVertical.Profile.form_cauchy _ _
    _ = Real.sqrt mobility * phi.energyNorm := by rw [response_norm]

theorem stored_defect_energy_sq (words : FreeSurfacePolynomial.Words) :
    (responseProfile.sub (FreeSurfacePolynomial.profile words)).energyNorm ^ 2 =
      mobility - 2 * (FreeSurfacePolynomial.beta words : ℝ) +
        (FreeSurfacePolynomial.formSquare words : ℝ) := by
  rw [FreeSurfaceVertical.Profile.difference_energy_sq responseProfile _ response_represents_top,
    response_top, FreeSurfacePolynomial.profile_top, FreeSurfacePolynomial.profile_formSquare]

/-- The scalar setup inequality certifies every clamped continuum test. -/
theorem stored_residual_bound_of_mobility_upper (words : FreeSurfacePolynomial.Words)
    (upper : ℚ) (mobility_bound : mobility ≤ (upper : ℝ)) (bound : ℚ)
    (nonnegative : 0 ≤ bound)
    (scalar_bound : upper -
      2 * FreeSurfacePolynomial.beta words + FreeSurfacePolynomial.formSquare words ≤ bound ^ 2) :
    ∀ phi : FreeSurfaceVertical.Profile,
      |phi.top - (FreeSurfacePolynomial.profile words).form phi| ≤
        (bound : ℝ) * phi.energyNorm := by
  apply FreeSurfaceVertical.Profile.residual_bound responseProfile
    (FreeSurfacePolynomial.profile words) response_represents_top
  · exact_mod_cast nonnegative
  · rw [response_top, FreeSurfacePolynomial.profile_top, FreeSurfacePolynomial.profile_formSquare]
    have comparison := (Rat.cast_le (K := ℝ)).2 scalar_bound
    push_cast at comparison
    linarith

theorem stored_residual_bound (words : FreeSurfacePolynomial.Words) (bound : ℚ)
    (nonnegative : 0 ≤ bound)
    (scalar_bound : (120290840592 / 1000000000000 : ℚ) -
      2 * FreeSurfacePolynomial.beta words + FreeSurfacePolynomial.formSquare words ≤ bound ^ 2) :
    ∀ phi : FreeSurfaceVertical.Profile,
      |phi.top - (FreeSurfacePolynomial.profile words).form phi| ≤
        (bound : ℝ) * phi.energyNorm := by
  apply stored_residual_bound_of_mobility_upper words (120290840592 / 1000000000000)
    _ bound nonnegative scalar_bound
  simpa using mobility_bounds.2

theorem cubic_continuum_residual :
    ∀ phi : FreeSurfaceVertical.Profile,
      |phi.top - (FreeSurfacePolynomial.profile FreeSurfacePolynomial.cubicWords).form phi| ≤
        (1 / 100 : ℝ) * phi.energyNorm := by
  simpa using stored_residual_bound _ _ (by norm_num) FreeSurfacePolynomial.cubic_scalar_defect_cap

theorem quintic_continuum_residual :
    ∀ phi : FreeSurfaceVertical.Profile,
      |phi.top - (FreeSurfacePolynomial.profile FreeSurfacePolynomial.quinticWords).form phi| ≤
        (7 / 100000 : ℝ) * phi.energyNorm := by
  simpa using stored_residual_bound _ _ (by norm_num) FreeSurfacePolynomial.quintic_scalar_defect_cap

theorem cubic_q48_continuum_residual :
    ∀ phi : FreeSurfaceVertical.Profile,
      |phi.top - (FreeSurfacePolynomial.profile cubicWords).form phi| ≤
        (cubicStaticCap : ℝ) * phi.energyNorm :=
  stored_residual_bound_of_mobility_upper cubicWords mobilityUpper mobility_rational_bounds.2
    cubicStaticCap (by norm_num [cubicStaticCap]) cubic_q48_scalar_defect_cap

theorem quintic_q48_continuum_residual :
    ∀ phi : FreeSurfaceVertical.Profile,
      |phi.top - (FreeSurfacePolynomial.profile quinticWords).form phi| ≤
        (quinticStaticCap : ℝ) * phi.energyNorm :=
  stored_residual_bound_of_mobility_upper quinticWords mobilityUpper mobility_rational_bounds.2
    quinticStaticCap (by norm_num [quinticStaticCap]) quintic_q48_scalar_defect_cap

end
end Navier.Semantics.FreeSurfaceRiesz
