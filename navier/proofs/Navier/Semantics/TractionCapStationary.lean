import Navier.Semantics.TractionCapBoundary
import Navier.Semantics.TractionCapStationaryMoments
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The report's fixed signed-normal stationary cosine family.

The restoring stress is defined using the derivative of the nonlinear graph
flux, not a linearized curvature. Its complete cap is integrated over the
centered probability area, then applied to arbitrary two-component admitted
slopes. No exact-solution, Korn, energy-balance or footprint premise is proved.
-/

namespace Navier.Semantics.TractionCapStationary

open Set MeasureTheory TractionCapBoundary TractionCapStationaryMoments
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def density : ℝ := 1000
def viscosity : ℝ := 1 / 1000
def gravity : ℝ := 981 / 100
def surfaceTension : ℝ := 9 / 125
def depth : ℝ := 5
def amplitude : ℝ := 125 / 1226259
def maxSlope : ℝ := 2 * amplitude
def defectCap : ℝ := 145 / 10 ^ 6

def curve (u : ℝ) : ℝ := amplitude * Real.cos u
def curveSlope (u : ℝ) : ℝ := -amplitude * Real.sin u
def graphJacobian (u : ℝ) : ℝ := Real.sqrt (1 + curveSlope u ^ 2)
def graphFlux (u : ℝ) : ℝ := curveSlope u / graphJacobian u
def candidate (x : Point) : ℝ := curve (x 0)
def candidateSlope (x : Point) : Horizontal := WithLp.toLp 2 ![curveSlope (x 0), 0]
def graphFluxVector (x : Point) : Horizontal :=
  (graphJacobian (x 0))⁻¹ • candidateSlope x
def curvature (x : Point) : ℝ :=
  ∑ i : Fin 2, deriv (fun u : ℝ => graphFluxVector (Function.update x i u) i) (x i)
def restoring (x : Point) : ℝ :=
  density * gravity * candidate x - surfaceTension * curvature x
def pressure (_x : Point) : ℝ := 0
def load (x : Point) : Cartesian := WithLp.toLp 2 ![0, 0, Real.cos (x 0)]
def remainder (x : Point) : ℝ := restoring x - Real.cos (x 0)
def remainderCoefficient : ℝ := (3 / 2) * surfaceTension * amplitude ^ 3
def remainderBudget : ℝ := (3 / 8) * surfaceTension * amplitude ^ 3
def jacobianExcess : ℝ := maxSlope ^ 2 / 2
def rationalCapSquared : ℝ := maxSlope ^ 2 / 2 + jacobianExcess ^ 2 / 2 +
  jacobianExcess * remainderCoefficient / 4 + remainderCoefficient ^ 2 / 16

theorem amplitude_pos : 0 < amplitude := by norm_num [amplitude]

theorem surfaceTension_pos : 0 < surfaceTension := by norm_num [surfaceTension]

theorem maxSlope_pos : 0 < maxSlope := mul_pos (by norm_num) amplitude_pos

theorem remainderCoefficient_nonneg : 0 ≤ remainderCoefficient := by
  unfold remainderCoefficient
  exact mul_nonneg (mul_nonneg (by norm_num) surfaceTension_pos.le)
    (pow_nonneg amplitude_pos.le 3)

theorem remainderBudget_nonneg : 0 ≤ remainderBudget := by
  unfold remainderBudget
  exact mul_nonneg (mul_nonneg (by norm_num) surfaceTension_pos.le)
    (pow_nonneg amplitude_pos.le 3)

theorem amplitude_balance : (density * gravity + surfaceTension) * amplitude = 1 := by
  norm_num [density, gravity, surfaceTension, amplitude]

theorem graphJacobian_pos (u : ℝ) : 0 < graphJacobian u := by
  unfold graphJacobian
  positivity

theorem graphJacobian_sq (u : ℝ) : graphJacobian u ^ 2 = 1 + curveSlope u ^ 2 := by
  exact Real.sq_sqrt (by positivity)

theorem hasDerivAt_curve (u : ℝ) : HasDerivAt curve (curveSlope u) u := by
  simpa only [curve, curveSlope, mul_neg, neg_mul] using!
    (Real.hasDerivAt_cos u).const_mul amplitude

theorem hasDerivAt_curveSlope (u : ℝ) :
    HasDerivAt curveSlope (-amplitude * Real.cos u) u := by
  exact (Real.hasDerivAt_sin u).const_mul (-amplitude)

theorem hasDerivAt_candidate_coordinate (x : Point) (i : Fin 2) :
    HasDerivAt (fun u : ℝ => candidate (Function.update x i u)) (candidateSlope x i) (x i) := by
  fin_cases i
  · simpa [candidate, candidateSlope] using! hasDerivAt_curve (x 0)
  · simpa [candidate, candidateSlope] using! hasDerivAt_const (x 1) (curve (x 0))

theorem candidateSlope_norm_sq (x : Point) : ‖candidateSlope x‖ ^ 2 = curveSlope (x 0) ^ 2 := by
  simp [candidateSlope, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem candidate_jacobian (x : Point) : jacobian (candidateSlope x) = graphJacobian (x 0) := by
  rw [jacobian, radiusJacobian, candidateSlope_norm_sq]
  rfl

theorem graphFluxVector_normalized_slope (x : Point) :
    graphFluxVector x = (jacobian (candidateSlope x))⁻¹ • candidateSlope x := by
  rw [candidate_jacobian]
  rfl

theorem graphFluxVector_component_zero (x : Point) : graphFluxVector x 0 = graphFlux (x 0) := by
  simp [graphFluxVector, candidateSlope, graphFlux, div_eq_mul_inv, mul_comm]

theorem graphFluxVector_component_one (x : Point) : graphFluxVector x 1 = 0 := by
  simp [graphFluxVector, candidateSlope]

theorem curvature_eq_deriv (x : Point) : curvature x = deriv graphFlux (x 0) := by
  simp only [curvature, Fin.sum_univ_two, graphFluxVector_component_zero,
    graphFluxVector_component_one, Function.update_self, deriv_const, add_zero]

/-- The exact derivative of the nonlinear graph flux `ζ'/sqrt(1+ζ'^2)`.
The second horizontal component is identically zero for this candidate. -/
theorem hasDerivAt_graphFlux (u : ℝ) :
    HasDerivAt graphFlux (-amplitude * Real.cos u / graphJacobian u ^ 3) u := by
  have hs := hasDerivAt_curveSlope u
  have hj : HasDerivAt graphJacobian
      (curveSlope u * (-amplitude * Real.cos u) / graphJacobian u) u := by
    convert! ((hs.pow 2).const_add 1).sqrt
      (by positivity : 1 + curveSlope u ^ 2 ≠ 0) using 1
    simp only [graphJacobian, Pi.pow_apply]
    norm_num
    ring
  have hne : graphJacobian u ≠ 0 := ne_of_gt (graphJacobian_pos u)
  convert! hs.div hj hne using 1
  field_simp
  nlinarith [congrArg (fun z : ℝ => amplitude * Real.cos u * z) (graphJacobian_sq u)]

theorem restoring_formula (x : Point) :
    restoring x = density * gravity * amplitude * Real.cos (x 0) +
      surfaceTension * amplitude * Real.cos (x 0) / graphJacobian (x 0) ^ 3 := by
  rw [restoring, curvature_eq_deriv, (hasDerivAt_graphFlux (x 0)).deriv]
  unfold candidate curve
  ring

theorem curvature_formula (x : Point) :
    curvature x = -amplitude * Real.cos (x 0) / graphJacobian (x 0) ^ 3 := by
  rw [curvature_eq_deriv, (hasDerivAt_graphFlux (x 0)).deriv]

theorem candidate_abs_le (x : Point) : |candidate x| ≤ amplitude := by
  rw [candidate, curve, abs_mul, abs_of_nonneg amplitude_pos.le]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x 0)) amplitude_pos.le

theorem candidate_height_tube (x : Point) :
    -2 * amplitude ≤ candidate x ∧ candidate x ≤ 2 * amplitude := by
  have h := abs_le.mp (candidate_abs_le x)
  have ha := amplitude_pos
  constructor <;> linarith

theorem candidateSlope_le (x : Point) : ‖candidateSlope x‖ ≤ amplitude := by
  apply (sq_le_sq₀ (norm_nonneg _) amplitude_pos.le).mp
  rw [candidateSlope_norm_sq]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (x 0)) 2
  simp only [sq_abs, one_pow] at hs
  simpa [curveSlope, mul_pow] using mul_le_mul_of_nonneg_left hs (sq_nonneg amplitude)

theorem candidateSlope_admitted (x : Point) : ‖candidateSlope x‖ ≤ maxSlope := by
  have h := candidateSlope_le x
  have ha := amplitude_pos
  unfold maxSlope
  linarith

theorem remainder_formula (x : Point) :
    remainder x = surfaceTension * amplitude * Real.cos (x 0) *
      (1 / graphJacobian (x 0) ^ 3 - 1) := by
  rw [remainder, restoring_formula]
  linear_combination Real.cos (x 0) * amplitude_balance

/-- Algebraic form of `0 ≤ 1-(1+s)^(-3/2) ≤ 3s/2`, including `s=0`.
The factorization avoids any numerical differentiation or power approximation. -/
theorem reciprocal_jacobian_remainder {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 1 - 1 / Real.sqrt (1 + s) ^ 3 ∧
      1 - 1 / Real.sqrt (1 + s) ^ 3 ≤ (3 / 2 : ℝ) * s := by
  let j := Real.sqrt (1 + s)
  have hjpos : 0 < j := by dsimp [j]; positivity
  have hjsq : j ^ 2 = 1 + s := Real.sq_sqrt (by positivity)
  have hj : 1 ≤ j := by nlinarith
  have hjcube : 0 < j ^ 3 := pow_pos hjpos 3
  have factor : 0 ≤ (j - 1) ^ 2 * (3 * j ^ 3 + 6 * j ^ 2 + 4 * j + 2) := by
    positivity
  have rewrite : 1 - 1 / j ^ 3 = (j ^ 3 - 1) / j ^ 3 := by
    field_simp
  change 0 ≤ 1 - 1 / j ^ 3 ∧ 1 - 1 / j ^ 3 ≤ (3 / 2 : ℝ) * s
  rw [rewrite]
  constructor
  · apply div_nonneg _ hjcube.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sq_nonneg j)]
  · apply (div_le_iff₀ hjcube).mpr
    nlinarith [factor, congrArg (fun z : ℝ => z * j ^ 3) hjsq]

theorem remainder_abs_le (x : Point) :
    |remainder x| ≤ remainderCoefficient * |Real.cos (x 0)| * Real.sin (x 0) ^ 2 := by
  have h := reciprocal_jacobian_remainder
    (s := amplitude ^ 2 * Real.sin (x 0) ^ 2) (by positivity)
  have hj : graphJacobian (x 0) = Real.sqrt (1 + amplitude ^ 2 * Real.sin (x 0) ^ 2) := by
    simp [graphJacobian, curveSlope, mul_pow]
  rw [← hj] at h
  have error : |1 / graphJacobian (x 0) ^ 3 - 1| ≤
      (3 / 2 : ℝ) * (amplitude ^ 2 * Real.sin (x 0) ^ 2) := by
    rw [abs_of_nonpos (by linarith [h.1])]
    linarith [h.2]
  rw [remainder_formula, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num [surfaceTension]), abs_of_nonneg amplitude_pos.le]
  have scaled := mul_le_mul_of_nonneg_left error
    (mul_nonneg (mul_nonneg surfaceTension_pos.le amplitude_pos.le)
      (abs_nonneg (Real.cos (x 0))))
  calc
    _ ≤ surfaceTension * amplitude * |Real.cos (x 0)| *
        ((3 / 2 : ℝ) * (amplitude ^ 2 * Real.sin (x 0) ^ 2)) := scaled
    _ = _ := by unfold remainderCoefficient; ring

theorem restoring_abs_le (x : Point) : |restoring x| ≤ |Real.cos (x 0)| := by
  have h := reciprocal_jacobian_remainder
    (s := curveSlope (x 0) ^ 2) (sq_nonneg _)
  change 0 ≤ 1 - 1 / graphJacobian (x 0) ^ 3 ∧ _ at h
  have hjpos := graphJacobian_pos (x 0)
  have ha := amplitude_pos
  have hg := surfaceTension_pos
  have inv_nonneg : 0 ≤ 1 / graphJacobian (x 0) ^ 3 := by positivity
  have coefficient_nonneg : 0 ≤ density * gravity * amplitude +
      surfaceTension * amplitude * (1 / graphJacobian (x 0) ^ 3) := by
    dsimp [density, gravity]
    positivity
  have coefficient_le : density * gravity * amplitude +
      surfaceTension * amplitude * (1 / graphJacobian (x 0) ^ 3) ≤ 1 := by
    have scaled := mul_le_mul_of_nonneg_left (by linarith [h.1] :
      1 / graphJacobian (x 0) ^ 3 ≤ 1)
      (by positivity : 0 ≤ surfaceTension * amplitude)
    nlinarith [amplitude_balance]
  have equality : restoring x = (density * gravity * amplitude +
      surfaceTension * amplitude * (1 / graphJacobian (x 0) ^ 3)) * Real.cos (x 0) := by
    rw [restoring_formula]
    ring
  rw [equality, abs_mul, abs_of_nonneg coefficient_nonneg]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right coefficient_le (abs_nonneg _)

theorem restoring_continuous : Continuous restoring := by
  have equality : restoring = fun x => density * gravity * amplitude * Real.cos (x 0) +
      surfaceTension * amplitude * Real.cos (x 0) / graphJacobian (x 0) ^ 3 :=
    funext restoring_formula
  rw [equality]
  unfold graphJacobian curveSlope
  fun_prop (disch := intro x; positivity)

theorem remainder_continuous : Continuous remainder := by
  exact restoring_continuous.sub (Real.continuous_cos.comp (continuous_apply 0))

theorem remainder_square_integral :
    (∫ x, remainder x ^ 2 ∂area) ≤ remainderBudget ^ 2 := by
  have pointwise (x : Point) : remainder x ^ 2 ≤ remainderCoefficient ^ 2 *
      (Real.cos (x 0) ^ 2 * Real.sin (x 0) ^ 4) := by
    have bound := pow_le_pow_left₀ (abs_nonneg _) (remainder_abs_le x) 2
    calc
      _ ≤ (remainderCoefficient * |Real.cos (x 0)| * Real.sin (x 0) ^ 2) ^ 2 := by
        simpa only [sq_abs] using bound
      _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
  calc
    _ ≤ ∫ x, remainderCoefficient ^ 2 *
        (Real.cos (x 0) ^ 2 * Real.sin (x 0) ^ 4) ∂area := by
      apply integral_mono (continuous_integrable (remainder_continuous.pow 2))
        (continuous_integrable (by fun_prop)) pointwise
    _ = remainderCoefficient ^ 2 * (1 / 16) := by
      rw [integral_const_mul, cosine_square_sine_fourth_mean]
    _ = remainderBudget ^ 2 := by unfold remainderCoefficient remainderBudget; ring

theorem remainder_l2_bound :
    Real.sqrt (∫ x, remainder x ^ 2 ∂area) ≤ remainderBudget := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) remainderBudget_nonneg).mp
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  exact remainder_square_integral

theorem radiusJacobian_le_quadratic (r : ℝ) : radiusJacobian r ≤ 1 + r ^ 2 / 2 := by
  have square := radiusJacobian_sq r
  have nonnegative := radiusJacobian_nonneg r
  nlinarith [sq_nonneg (r ^ 2)]

private theorem vertical_abs_le (x : Point) :
    |restoring x - radiusJacobian maxSlope * Real.cos (x 0)| ≤
      (jacobianExcess + remainderCoefficient * Real.sin (x 0) ^ 2) * |Real.cos (x 0)| := by
  have t_nonneg := sub_nonneg.mpr (one_le_radiusJacobian maxSlope)
  have t_le : radiusJacobian maxSlope - 1 ≤ jacobianExcess := by
    unfold jacobianExcess
    linarith [radiusJacobian_le_quadratic maxSlope]
  have equality : restoring x - radiusJacobian maxSlope * Real.cos (x 0) =
      remainder x - (radiusJacobian maxSlope - 1) * Real.cos (x 0) := by
    unfold remainder
    ring
  rw [equality]
  calc
    _ ≤ |remainder x| + |(radiusJacobian maxSlope - 1) * Real.cos (x 0)| := abs_sub _ _
    _ = |remainder x| + (radiusJacobian maxSlope - 1) * |Real.cos (x 0)| := by
      rw [abs_mul, abs_of_nonneg t_nonneg]
    _ ≤ remainderCoefficient * |Real.cos (x 0)| * Real.sin (x 0) ^ 2 +
        jacobianExcess * |Real.cos (x 0)| :=
      add_le_add (remainder_abs_le x) (mul_le_mul_of_nonneg_right t_le (abs_nonneg _))
    _ = _ := by ring

private theorem envelope_integral (t c : ℝ) :
    (∫ x, (t + c * Real.sin (x 0) ^ 2) ^ 2 * Real.cos (x 0) ^ 2 ∂area) =
      t ^ 2 / 2 + t * c / 4 + c ^ 2 / 16 := by
  have identity : (fun x : Point => (t + c * Real.sin (x 0) ^ 2) ^ 2 * Real.cos (x 0) ^ 2) =
      (fun x => t ^ 2 * Real.cos (x 0) ^ 2 +
        (2 * t * c) * (Real.cos (x 0) ^ 2 * Real.sin (x 0) ^ 2) +
        c ^ 2 * (Real.cos (x 0) ^ 2 * Real.sin (x 0) ^ 4)) := by
    funext x
    ring
  rw [identity, integral_add (continuous_integrable (by fun_prop))
    (continuous_integrable (by fun_prop)),
    integral_add (continuous_integrable (by fun_prop)) (continuous_integrable (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    cosine_square_mean, cosine_square_sine_square_mean, cosine_square_sine_fourth_mean]
  ring

theorem load_horizontal (x : Point) : horizontal (load x) = 0 := by
  ext i
  fin_cases i <;> simp [horizontal, load]

theorem load_vertical (x : Point) : load x 2 = Real.cos (x 0) := rfl

theorem signed_normal_capSquared (x : Point) :
    capSquared maxSlope (restoring x) (load x) = maxSlope ^ 2 * restoring x ^ 2 +
      (restoring x - radiusJacobian maxSlope * Real.cos (x 0)) ^ 2 := by
  rw [capSquared, load_horizontal, load_vertical, norm_zero, mul_zero, add_zero]
  rw [mul_pow, sq_abs]

theorem cap_integrable : Integrable (fun x => capSquared maxSlope (restoring x) (load x)) area := by
  have equality := funext signed_normal_capSquared
  rw [equality]
  have hr := restoring_continuous
  apply continuous_integrable
  fun_prop

theorem signed_normal_cap_rational :
    (∫ x, capSquared maxSlope (restoring x) (load x) ∂area) ≤ rationalCapSquared := by
  have pointwise (x : Point) : capSquared maxSlope (restoring x) (load x) ≤
      maxSlope ^ 2 * Real.cos (x 0) ^ 2 +
        (jacobianExcess + remainderCoefficient * Real.sin (x 0) ^ 2) ^ 2 * Real.cos (x 0) ^ 2 := by
    have stress := pow_le_pow_left₀ (abs_nonneg _) (restoring_abs_le x) 2
    have vertical := pow_le_pow_left₀ (abs_nonneg _) (vertical_abs_le x) 2
    simp only [sq_abs, mul_pow] at stress vertical
    rw [signed_normal_capSquared]
    exact add_le_add (mul_le_mul_of_nonneg_left stress (sq_nonneg _)) vertical
  calc
    _ ≤ ∫ x, maxSlope ^ 2 * Real.cos (x 0) ^ 2 +
        (jacobianExcess + remainderCoefficient * Real.sin (x 0) ^ 2) ^ 2 * Real.cos (x 0) ^ 2 ∂area :=
      integral_mono cap_integrable (continuous_integrable (by fun_prop)) pointwise
    _ = rationalCapSquared := by
      rw [integral_add (continuous_integrable (by fun_prop)) (continuous_integrable (by fun_prop)),
        integral_const_mul, cosine_square_mean, envelope_integral]
      unfold rationalCapSquared
      ring

theorem rationalCapSquared_le : rationalCapSquared ≤ defectCap ^ 2 := by
  norm_num [rationalCapSquared, jacobianExcess, remainderCoefficient, maxSlope,
    surfaceTension, amplitude, defectCap]

/-- The nonlinear restoring force and actual-area signed Cartesian load satisfy
the report's unchanged rational `G=145/10^6` whole slope-ball cap. -/
theorem signed_normal_complete_cap :
    (∫ x, capSquared maxSlope (restoring x) (load x) ∂area) ≤ defectCap ^ 2 :=
  signed_normal_cap_rational.trans rationalCapSquared_le

/-- Every admitted two-component unknown slope and every sampled height is
covered on this same centered probability area. Exact graph/solution admission
and integrability of its boundary square remain explicit premises. -/
theorem signed_normal_all_graphs_cap (height : Point → ℝ) (slope : Point → Horizontal)
    (admitted : ∀ᵐ x ∂area, ‖slope x‖ ≤ maxSlope)
    (boundary_integrable : Integrable
      (fun x => ‖stationaryBoundary (restoring x) (pressure x) (load x) (height x) (slope x)‖ ^ 2) area) :
    (∫ x, ‖stationaryBoundary (restoring x) (pressure x) (load x) (height x) (slope x)‖ ^ 2 ∂area) ≤
      defectCap ^ 2 := by
  apply stationary_all_graphs_cap maxSlope_pos.le
    restoring pressure load _ _ height slope admitted boundary_integrable
  · simpa only [pressure, sub_zero] using cap_integrable
  · simpa only [pressure, sub_zero] using signed_normal_complete_cap

end

end Navier.Semantics.TractionCapStationary

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationary.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.density

/-- info: 'Navier.Semantics.TractionCapStationary.viscosity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.viscosity

/-- info: 'Navier.Semantics.TractionCapStationary.gravity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.gravity

/-- info: 'Navier.Semantics.TractionCapStationary.surfaceTension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.surfaceTension

/-- info: 'Navier.Semantics.TractionCapStationary.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.depth

/-- info: 'Navier.Semantics.TractionCapStationary.amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.amplitude

/-- info: 'Navier.Semantics.TractionCapStationary.maxSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.maxSlope

/-- info: 'Navier.Semantics.TractionCapStationary.defectCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.defectCap

/-- info: 'Navier.Semantics.TractionCapStationary.curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.curve

/-- info: 'Navier.Semantics.TractionCapStationary.curveSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.curveSlope

/-- info: 'Navier.Semantics.TractionCapStationary.graphJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphJacobian

/-- info: 'Navier.Semantics.TractionCapStationary.graphFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphFlux

/-- info: 'Navier.Semantics.TractionCapStationary.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidate

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector

/-- info: 'Navier.Semantics.TractionCapStationary.curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.curvature

/-- info: 'Navier.Semantics.TractionCapStationary.restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.restoring

/-- info: 'Navier.Semantics.TractionCapStationary.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.pressure

/-- info: 'Navier.Semantics.TractionCapStationary.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.load

/-- info: 'Navier.Semantics.TractionCapStationary.remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainder

/-- info: 'Navier.Semantics.TractionCapStationary.remainderCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainderCoefficient

/-- info: 'Navier.Semantics.TractionCapStationary.remainderBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainderBudget

/-- info: 'Navier.Semantics.TractionCapStationary.jacobianExcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.jacobianExcess

/-- info: 'Navier.Semantics.TractionCapStationary.rationalCapSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.rationalCapSquared

/-- info: 'Navier.Semantics.TractionCapStationary.amplitude_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.amplitude_pos

/-- info: 'Navier.Semantics.TractionCapStationary.surfaceTension_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.surfaceTension_pos

/-- info: 'Navier.Semantics.TractionCapStationary.maxSlope_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.maxSlope_pos

/-- info: 'Navier.Semantics.TractionCapStationary.remainderCoefficient_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainderCoefficient_nonneg

/-- info: 'Navier.Semantics.TractionCapStationary.remainderBudget_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainderBudget_nonneg

/-- info: 'Navier.Semantics.TractionCapStationary.amplitude_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.amplitude_balance

/-- info: 'Navier.Semantics.TractionCapStationary.graphJacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphJacobian_pos

/-- info: 'Navier.Semantics.TractionCapStationary.graphJacobian_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphJacobian_sq

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_curve

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_curveSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_curveSlope

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_candidate_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_candidate_coordinate

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope_norm_sq

/-- info: 'Navier.Semantics.TractionCapStationary.candidate_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidate_jacobian

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector_normalized_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector_normalized_slope

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector_component_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector_component_zero

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector_component_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector_component_one

/-- info: 'Navier.Semantics.TractionCapStationary.curvature_eq_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.curvature_eq_deriv

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_graphFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_graphFlux

/-- info: 'Navier.Semantics.TractionCapStationary.restoring_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.restoring_formula

/-- info: 'Navier.Semantics.TractionCapStationary.curvature_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.curvature_formula

/-- info: 'Navier.Semantics.TractionCapStationary.candidate_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidate_abs_le

/-- info: 'Navier.Semantics.TractionCapStationary.candidate_height_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidate_height_tube

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope_le

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope_admitted

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainder_formula

/-- info: 'Navier.Semantics.TractionCapStationary.reciprocal_jacobian_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.reciprocal_jacobian_remainder

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainder_abs_le

/-- info: 'Navier.Semantics.TractionCapStationary.restoring_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.restoring_abs_le

/-- info: 'Navier.Semantics.TractionCapStationary.restoring_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.restoring_continuous

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainder_continuous

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_square_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainder_square_integral

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_l2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.remainder_l2_bound

/-- info: 'Navier.Semantics.TractionCapStationary.radiusJacobian_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.radiusJacobian_le_quadratic

/-- info: 'Navier.Semantics.TractionCapStationary.load_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.load_horizontal

/-- info: 'Navier.Semantics.TractionCapStationary.load_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.load_vertical

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_capSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_capSquared

/-- info: 'Navier.Semantics.TractionCapStationary.cap_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.cap_integrable

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_cap_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_cap_rational

/-- info: 'Navier.Semantics.TractionCapStationary.rationalCapSquared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.rationalCapSquared_le

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_complete_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_complete_cap

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_all_graphs_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_all_graphs_cap
