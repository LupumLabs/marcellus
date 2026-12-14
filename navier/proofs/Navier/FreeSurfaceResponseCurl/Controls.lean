import Navier.FreeSurfaceResponseCurl.Semantics
import Navier.FreeSurfaceResponse.Enrichment

/-! Exact control in the three leading transverse shapes of the finite slab. -/

namespace Navier.FreeSurfaceResponseCurl.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.FreeSurfaceResponseVerticalEnstrophy Navier.Semantics

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def shape (i : Fin 8) : Polynomial ℚ := (transversePotential i).polynomial.derivative

theorem shape_zero : shape 0 = X := first_shapes.2.2

theorem shape_one : shape 1 = X ^ 2 - X := by
  unfold shape transversePotential
  rw [if_neg (by decide : (1 : Fin 8) ≠ 0)]
  change (doublePrimitive (legendreCoefficients 1)).derivative = _
  rw [show legendreCoefficients 1 = ![(-1 : ℚ), 2, 0, 0, 0, 0, 0, 0] from rfl]
  norm_num [doublePrimitive, Fin.sum_univ_succ, Polynomial.derivative_sum,
    Polynomial.derivative_monomial, Polynomial.monomial_one_right_eq_X_pow,
    sub_eq_add_neg, add_comm]

private theorem shape_two : shape 2 = C 2 * X ^ 3 - C 3 * X ^ 2 + X := by
  unfold shape transversePotential
  rw [if_neg (by decide : (2 : Fin 8) ≠ 0)]
  change (doublePrimitive (legendreCoefficients 2)).derivative = _
  rw [show legendreCoefficients 2 = ![(1 : ℚ), -6, 6, 0, 0, 0, 0, 0] from rfl]
  norm_num [doublePrimitive, Fin.sum_univ_succ, Polynomial.derivative_sum,
    Polynomial.derivative_monomial, Polynomial.monomial_one_right_eq_X_pow]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_ofNat]
  ring

private def leftPolynomial : Polynomial ℚ := shape 0 + C 3 * shape 1 - shape 2
private def rightPolynomial : Polynomial ℚ := shape 0 + shape 1 + shape 2

/-- The cosine profile with transverse amplitudes (1, 3, -1). -/
def leftProfile (r : ℝ) : ℝ :=
  (transversePotential 0).profile.slope r + 3 * (transversePotential 1).profile.slope r -
    (transversePotential 2).profile.slope r

/-- The cosine profile with transverse amplitudes (1, 1, 1). -/
def rightProfile (r : ℝ) : ℝ :=
  (transversePotential 0).profile.slope r + (transversePotential 1).profile.slope r +
    (transversePotential 2).profile.slope r

private theorem leftProfile_eq : leftProfile = fun r => (realPolynomial leftPolynomial).eval r := by
  funext r
  simp [leftProfile, leftPolynomial, shape, ClampedPolynomial.profile, realPolynomial,
    Polynomial.derivative_map]

private theorem rightProfile_eq : rightProfile = fun r => (realPolynomial rightPolynomial).eval r := by
  funext r
  simp [rightProfile, rightPolynomial, shape, ClampedPolynomial.profile, realPolynomial,
    Polynomial.derivative_map]

private theorem leftPolynomial_eq : leftPolynomial = C (-2) * X ^ 3 + C 6 * X ^ 2 - C 3 * X := by
  simp only [leftPolynomial, shape_zero, shape_one, shape_two, map_ofNat, map_neg]
  ring

private theorem rightPolynomial_eq : rightPolynomial = C 2 * X ^ 3 - C 2 * X ^ 2 + X := by
  simp only [rightPolynomial, shape_zero, shape_one, shape_two, map_ofNat]
  ring

private theorem leftDerivative_eq :
    leftPolynomial.derivative = C (-6) * X ^ 2 + C 12 * X - C 3 := by
  rw [leftPolynomial_eq]
  norm_num [Polynomial.derivative_mul, map_ofNat, map_neg]
  ring

private theorem rightDerivative_eq :
    rightPolynomial.derivative = C 6 * X ^ 2 - C 4 * X + 1 := by
  rw [rightPolynomial_eq]
  norm_num [Polynomial.derivative_mul, map_ofNat]
  ring

private theorem eval_derivative (p : Polynomial ℚ) (r : ℝ) :
    deriv (fun x => (realPolynomial p).eval x) r = (realPolynomial p.derivative).eval r := by
  simpa only [realPolynomial, Polynomial.derivative_map] using
    ((realPolynomial p).hasDerivAt r).deriv

private theorem square_integral (p : Polynomial ℚ) :
    (∫ r in (0 : ℝ)..1, (realPolynomial p).eval r ^ 2) =
      (FreeSurfacePolynomial.moment (p ^ 2) : ℝ) := by
  calc
    (∫ r in (0 : ℝ)..1, (realPolynomial p).eval r ^ 2) =
        (∫ r in (0 : ℝ)..1, (realPolynomial (p ^ 2)).eval r) := by
      apply intervalIntegral.integral_congr
      intro r _
      change (realPolynomial p).eval r ^ 2 = (realPolynomial (p ^ 2)).eval r
      unfold realPolynomial
      rw [Polynomial.map_pow (p := p) (algebraMap ℚ ℝ) 2, Polynomial.eval_pow]
    _ = _ := FreeSurfacePolynomial.integral_eval (p ^ 2)

private theorem moment_term (n : ℕ) (c : ℚ) :
    FreeSurfacePolynomial.moment (C c * X ^ n) = c / (n + 1) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  simp [FreeSurfacePolynomial.moment]

private theorem exact_moments :
    FreeSurfacePolynomial.moment (leftPolynomial ^ 2) = 6 / 35 ∧
    FreeSurfacePolynomial.moment (rightPolynomial ^ 2) = 6 / 35 ∧
    FreeSurfacePolynomial.moment (leftPolynomial.derivative ^ 2) = 21 / 5 ∧
    FreeSurfacePolynomial.moment (rightPolynomial.derivative ^ 2) = 23 / 15 := by
  repeat' constructor
  · rw [show leftPolynomial ^ 2 =
        C 4 * X ^ 6 + C (-24) * X ^ 5 + C 48 * X ^ 4 + C (-36) * X ^ 3 + C 9 * X ^ 2 by
      simp only [leftPolynomial_eq, map_ofNat, map_neg]
      ring]
    simp only [FreeSurfacePolynomial.moment_add, moment_term]
    norm_num
  · rw [show rightPolynomial ^ 2 =
        C 4 * X ^ 6 + C (-8) * X ^ 5 + C 8 * X ^ 4 + C (-4) * X ^ 3 + C 1 * X ^ 2 by
      simp only [rightPolynomial_eq, map_ofNat, map_neg, map_one]
      ring]
    simp only [FreeSurfacePolynomial.moment_add, moment_term]
    norm_num
  · rw [show leftPolynomial.derivative ^ 2 =
        C 36 * X ^ 4 + C (-144) * X ^ 3 + C 180 * X ^ 2 + C (-72) * X ^ 1 + C 9 * X ^ 0 by
      simp only [leftDerivative_eq, map_ofNat, map_neg]
      ring]
    simp only [FreeSurfacePolynomial.moment_add, moment_term]
    norm_num
  · rw [show rightPolynomial.derivative ^ 2 =
        C 36 * X ^ 4 + C (-48) * X ^ 3 + C 28 * X ^ 2 + C (-8) * X ^ 1 + C 1 * X ^ 0 by
      simp only [rightDerivative_eq, map_ofNat, map_neg, map_one]
      ring]
    simp only [FreeSurfacePolynomial.moment_add, moment_term]
    norm_num

theorem equal_vertical_integrals_and_surface_traces :
    (∫ r in (0 : ℝ)..1, leftProfile r ^ 2) = 6 / 35 ∧
    (∫ r in (0 : ℝ)..1, rightProfile r ^ 2) = 6 / 35 ∧
    (∫ r in (0 : ℝ)..1, deriv leftProfile r ^ 2) = 21 / 5 ∧
    (∫ r in (0 : ℝ)..1, deriv rightProfile r ^ 2) = 23 / 15 ∧
    leftProfile 1 = 1 ∧ rightProfile 1 = 1 ∧
    deriv leftProfile 1 = 3 ∧ deriv rightProfile 1 = 3 := by
  rw [leftProfile_eq, rightProfile_eq]
  simp_rw [eval_derivative, square_integral]
  obtain ⟨leftMoment, rightMoment, leftDerivativeMoment, rightDerivativeMoment⟩ := exact_moments
  rw [leftMoment, rightMoment, leftDerivativeMoment, rightDerivativeMoment]
  rw [leftDerivative_eq, rightDerivative_eq, leftPolynomial_eq, rightPolynomial_eq]
  norm_num [realPolynomial]

/-- Put a transverse profile in the cosine phase of the catalogue's \((1,0)\) mode. -/
def cosineMode (b : Polynomial ℚ) : DepthPolynomials :=
  fun mode phase => if mode = 0 ∧ phase = 0 then realPolynomial b else 0

private theorem cosine_norm (b : Polynomial ℚ) (r : ℝ) :
    ‖evaluateDepth (cosineMode b) 0 r‖ ^ 2 = (realPolynomial b).eval r ^ 2 := by
  simp [evaluateDepth, cosineMode, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]

private theorem cosine_curl (p : Parameters) (b : Polynomial ℚ) (r : ℝ) :
    depthCoefficient p 0 (cosineMode b) r 0 0 0 =
      -(p.fundamental / p.physical.1.depth) * (realPolynomial b.derivative).eval r := by
  simp [depthCoefficient, modalCoefficient, Navier.FreeSurfaceResponse.wave,
    Navier.FreeSurfaceResponse.perpendicular, evaluateDepth, differentiateDepth,
    cosineMode, catalogue_words, realPolynomial, Polynomial.derivative_map]

/-- Equal vertical enstrophy and equal top velocity and shear traces can accompany
distinct signed horizontal vorticity at an interior depth. -/
theorem equal_vertical_enstrophy_distinct_horizontal_curl (p : Parameters) :
    let left := cosineMode leftPolynomial
    let right := cosineMode rightPolynomial
    modeVerticalEnstrophy p 0 (evaluateDepth left 0) = modeVerticalEnstrophy p 0 (evaluateDepth right 0) ∧
    evaluateDepth left 0 1 = evaluateDepth right 0 1 ∧
    evaluateDepth (differentiateDepth left) 0 1 = evaluateDepth (differentiateDepth right) 0 1 ∧
    depthCoefficient p 0 left (1 / 2) 0 0 0 = -(p.fundamental / p.physical.1.depth) * (3 / 2) ∧
    depthCoefficient p 0 right (1 / 2) 0 0 0 = -(p.fundamental / p.physical.1.depth) * (1 / 2) ∧
    depthCoefficient p 0 left (1 / 2) 0 0 0 < depthCoefficient p 0 right (1 / 2) 0 0 0 := by
  let left := cosineMode leftPolynomial
  let right := cosineMode rightPolynomial
  have enstrophy : modeVerticalEnstrophy p 0 (evaluateDepth left 0) =
      modeVerticalEnstrophy p 0 (evaluateDepth right 0) := by
    unfold left right modeVerticalEnstrophy phaseSquareIntegral
    simp_rw [cosine_norm, square_integral, exact_moments.1, exact_moments.2.1]
  have value : evaluateDepth left 0 1 = evaluateDepth right 0 1 := by
    apply PiLp.ext
    intro phase
    fin_cases phase <;>
      norm_num [left, right, evaluateDepth, cosineMode, realPolynomial, leftPolynomial_eq, rightPolynomial_eq]
  have gradient : evaluateDepth (differentiateDepth left) 0 1 =
      evaluateDepth (differentiateDepth right) 0 1 := by
    apply PiLp.ext
    intro phase
    fin_cases phase <;> simp [left, right, evaluateDepth, differentiateDepth, cosineMode]
    unfold realPolynomial
    rw [Polynomial.derivative_map, Polynomial.derivative_map, leftDerivative_eq, rightDerivative_eq]
    norm_num
  have leftCurl : depthCoefficient p 0 left (1 / 2) 0 0 0 = -(p.fundamental / p.physical.1.depth) * (3 / 2) := by
    rw [cosine_curl, leftDerivative_eq]
    norm_num [realPolynomial]
  have rightCurl : depthCoefficient p 0 right (1 / 2) 0 0 0 = -(p.fundamental / p.physical.1.depth) * (1 / 2) := by
    rw [cosine_curl, rightDerivative_eq]
    norm_num [realPolynomial]
  refine ⟨enstrophy, value, gradient, leftCurl, rightCurl, ?_⟩
  rw [leftCurl, rightCurl]
  have positive := div_pos p.fundamental_pos p.physical.2.depth
  linarith

/-- The first three actual transverse shapes with amplitudes \(1,2,2\). -/
def blindPolynomial : Polynomial ℚ :=
  ∑ i : Fin 3, C ((![1, 2, 2] : Fin 3 → ℚ) i) *
    (transversePotential (Fin.castLE (by decide : 3 ≤ 8) i)).polynomial.derivative

private theorem blindPolynomial_eq : blindPolynomial = C 4 * X ^ 3 - C 4 * X ^ 2 + X := by
  unfold blindPolynomial
  rw [Fin.sum_univ_three]
  change C 1 * shape 0 + C 2 * shape 1 + C 2 * shape 2 = _
  simp only [shape_zero, shape_one, shape_two, map_ofNat, map_one]
  ring

private theorem blindPolynomial_derivative_eq :
    blindPolynomial.derivative = C 12 * X ^ 2 - C 8 * X + 1 := by
  rw [blindPolynomial_eq]
  norm_num [Polynomial.derivative_mul, map_ofNat]
  ring

theorem blindPolynomial_values (r : ℝ) :
    (realPolynomial blindPolynomial).eval r = 4 * r * (r - 1 / 2) ^ 2 ∧
      (realPolynomial blindPolynomial.derivative).eval r = 12 * r ^ 2 - 8 * r + 1 := by
  constructor
  · rw [blindPolynomial_eq]
    simp [realPolynomial]
    ring
  · rw [blindPolynomial_derivative_eq]
    simp [realPolynomial]

theorem blindPolynomial_square_integrals :
    (∫ r in (0 : ℝ)..1, (realPolynomial blindPolynomial).eval r ^ 2) = 3 / 35 ∧
      (∫ r in (0 : ℝ)..1, (realPolynomial blindPolynomial.derivative).eval r ^ 2) = 47 / 15 := by
  simp only [square_integral]
  constructor
  · rw [show blindPolynomial ^ 2 =
        C 16 * X ^ 6 + C (-32) * X ^ 5 + C 24 * X ^ 4 + C (-8) * X ^ 3 + C 1 * X ^ 2 by
      simp only [blindPolynomial_eq, map_one, map_ofNat, map_neg]
      ring]
    simp only [FreeSurfacePolynomial.moment_add, moment_term]
    norm_num
  · rw [show blindPolynomial.derivative ^ 2 =
        C 144 * X ^ 4 + C (-192) * X ^ 3 + C 88 * X ^ 2 + C (-16) * X ^ 1 + C 1 * X ^ 0 by
      simp only [blindPolynomial_derivative_eq, map_one, map_ofNat, map_neg]
      ring]
    simp only [FreeSurfacePolynomial.moment_add, moment_term]
    norm_num

/-- info: 'Navier.FreeSurfaceResponseCurl.Controls.equal_vertical_integrals_and_surface_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equal_vertical_integrals_and_surface_traces

/-- info: 'Navier.FreeSurfaceResponseCurl.Controls.equal_vertical_enstrophy_distinct_horizontal_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equal_vertical_enstrophy_distinct_horizontal_curl

end
end Navier.FreeSurfaceResponseCurl.Controls
