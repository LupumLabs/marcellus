import Navier.Analysis.ShearColumnExteriorFlow
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Physical scalar on the two-dimensional torus

Use radians and probability Haar measure in each coordinate. Take the
vertical coefficient +1 first, then all horizontal coefficients. This is
a continuous linear map from the uniform norm into the full sector.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

open Complex AddCircle MeasureTheory Set
open scoped Real ComplexConjugate InnerProductSpace

set_option autoImplicit false
noncomputable section

local instance period : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev Angle := AddCircle (2 * π)
abbrev Line := C(Angle, ℂ)
abbrev Scalar := C(Angle, Line)

def series : Line →L[ℂ] Sector :=
  fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousMap.toLp 2 haarAddCircle ℂ)

def mode (j : ℤ) : Line →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp series

def vertical : Scalar →L[ℂ] Line := (mode 1).compLeftContinuous ℂ Angle

def project : Scalar →L[ℂ] Sector := series.comp vertical

theorem mode_eq (j : ℤ) (f : Line) : mode j f = fourierCoeff f j :=
  (fourierBasis_repr _ j).trans (fourierCoeff_toLp f j)

theorem vertical_eq (u : Scalar) (y : Angle) : vertical u y = mode 1 (u y) := rfl

theorem project_eq (u : Scalar) (j : ℤ) : project u j = mode j (vertical u) := rfl

theorem mode_wave (j k : ℤ) : mode j (fourier k) = if j = k then 1 else 0 := by
  rw [mode_eq, fourierCoeff_fourier, Pi.single_apply]

theorem mode_shift (j k : ℤ) (f : Line) :
    mode j (fourier k * f) = mode (j-k) f := by
  rw [mode_eq, mode_eq, fourierCoeff, fourierCoeff]
  apply integral_congr_ae
  filter_upwards with y
  rw [show -(j-k) = -j+k by omega, fourier_add, ContinuousMap.mul_apply,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Classical differentiation on the periodic lift to the real line. -/
def Spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : C(Angle, E)) :=
  ∀ x : ℝ, HasDerivAt (fun r : ℝ => f (r : Angle)) (g (x : Angle)) x

theorem mode_derivative {f g : Line} (h : Spatial f g) (j : ℤ) :
    mode j g = I * j * mode j f := by
  let v (x : ℝ) := fourier (-j) (x : Angle)
  let u (f : Line) (x : ℝ) := v x * f (x : Angle)
  have cv : Continuous v := (fourier (-j)).continuous.comp (AddCircle.continuous_mk' _)
  have cu (f : Line) : Continuous (u f) :=
    cv.mul (f.continuous.comp (AddCircle.continuous_mk' _))
  have dv (x : ℝ) : HasDerivAt v (-(I * j) * v x) x := by
    refine (hasDerivAt_fourier_neg (2 * π) j x).congr_deriv ?_
    unfold v
    push_cast
    field_simp
  have du (x : ℝ) : HasDerivAt (u f) (-(I * j) * u f x + u g x) x := by
    exact ((dv x).mul (h x)).congr_deriv (by simp only [u, mul_assoc])
  have int (f : Line) : IntervalIntegrable (u f) volume 0 (2 * π) := (cu f).intervalIntegrable 0 (2 * π)
  have neg := (int f).const_mul (-(I * j))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => du x)
    (neg.add (int g))
  rw [intervalIntegral.integral_add neg (int g), intervalIntegral.integral_const_mul] at e
  have same : u f (2 * π) = u f 0 := by simp only [u, v, coe_period, coe_zero]
  rw [same, sub_self] at e
  rw [mode_eq, mode_eq, fourierCoeff_eq_intervalIntegral _ _ 0,
    fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul, Complex.real_smul]
  change _ * (∫ x in (0:ℝ)..2 * π, u g x) = _ * (_ * (∫ x in (0:ℝ)..2 * π, u f x))
  linear_combination (↑(1 / (2 * π) : ℝ) : ℂ) * e

theorem vertical_derivative {u v : Scalar} (h : Spatial u v) :
    Spatial (vertical u) (vertical v) := by
  intro y
  exact ((mode 1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (h y)

/-- Parseval with probability measure, before truncating any rows. -/
theorem parseval (f : Line) :
    HasSum (fun j => ‖mode j f‖^2) (∫ y, ‖f y‖^2 ∂haarAddCircle) := by
  have h := hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp, ← mode_eq] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle f] with y hy
  rw [hy]

theorem norm_series (f : Line) : ‖series f‖^2 = ∫ y, ‖f y‖^2 ∂haarAddCircle := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp_rw [real_inner_self_eq_norm_sq]
  exact (parseval f).tsum_eq

def IsReal (u : Scalar) := ∀ y z, conj (u y z) = u y z

theorem reflected {f : Line} (h : ∀ z, conj (f z) = f z) (j : ℤ) :
    mode (-j) f = conj (mode j f) := by
  rw [mode_eq, mode_eq, fourierCoeff, fourierCoeff, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [fourier_neg (n := -j), smul_eq_mul, smul_eq_mul, map_mul, h]

/-- The physical energy counts the two conjugate sectors only once. -/
def energy (u : Scalar) := (∫ y, ∫ z, ‖u y z‖^2 ∂haarAddCircle ∂haarAddCircle) / 2

private theorem integrable {f : Angle → ℝ} (h : Continuous f) :
    Integrable f haarAddCircle := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem energy_le {u : Scalar} (hu : IsReal u) : ‖project u‖^2 ≤ energy u := by
  have h (y : Angle) := (parseval (u y))
  have cont : Continuous (fun y => ∫ z, ‖u y z‖^2 ∂haarAddCircle) := by
    simp_rw [← norm_series]
    exact (series.continuous.comp u.continuous).norm.pow 2
  rw [energy, le_div_iff₀ (by norm_num : (0:ℝ) < 2), project, ContinuousLinearMap.comp_apply,
    norm_series, ← integral_mul_const]
  apply integral_mono (integrable ((vertical u).continuous.norm.pow 2 |>.mul continuous_const))
    (integrable cont)
  intro y
  have two := (h y).summable.sum_le_tsum ({1,-1} : Finset ℤ) (fun j _ => sq_nonneg _)
  rw [(h y).tsum_eq, Finset.sum_pair (by decide : (1:ℤ) ≠ -1), reflected (hu y), norm_conj] at two
  simpa only [vertical_eq, Pi.mul_apply, mul_two] using two

/-- Cosine reading in physical coordinates. -/
def reading (u : Scalar) :=
  ∫ y, ∫ z, (fourier 1 y * fourier 1 z).re * (u y z).re ∂haarAddCircle ∂haarAddCircle


private theorem real_integral {f : Angle → ℂ} (h : Continuous f) :
    (∫ y, f y ∂haarAddCircle).re = ∫ y, (f y).re ∂haarAddCircle :=
  (integral_re (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

theorem reading_eq {u : Scalar} (hu : IsReal u) : reading u = (project u 1).re := by
  rw [reading, project_eq, mode_eq, fourierCoeff, real_integral (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with y
  rw [vertical_eq, mode_eq, fourierCoeff, smul_eq_mul, ← integral_const_mul,
    real_integral (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_eq_mul, ← mul_assoc, fourier_neg, fourier_neg, ← map_mul (starRingEnd ℂ),
    ← (Complex.conj_eq_iff_re.mp (hu y z))]
  simp

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.energy_le

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.reading_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.reading_eq
