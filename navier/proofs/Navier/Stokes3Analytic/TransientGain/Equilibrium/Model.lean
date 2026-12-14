import Navier.Stokes3Analytic.Bilinear
import Navier.Stokes3Analytic.Lattice
import Navier.Stokes3Analytic.TransientGain.WitnessData

/-! The ordinary projected steady equation and its supplied residual estimate. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

noncomputable section

abbrev equilibriumLengths : Lengths := Lattice.fixtureLengths

def PrimitiveMode (l : Mode) : Prop := (-l 0 + 5 * l 1 + 3 * l 2) % 7 = 0

def PrimitiveSupport (z : Coeff) : Prop := ∀ l, ¬ PrimitiveMode l → z l = 0

/-- Integer unshifted normal with `κ_l = (π/15)d_l`. -/
def ordinaryNormal (l : Mode) : Mode := ![15 * l 0, 10 * l 1, 6 * l 2]

theorem kappa_eq_ordinaryNormal (l : Mode) (j : Fin 3) :
    kappa equilibriumLengths l j = Real.pi / 15 * (ordinaryNormal l j : ℝ) := by
  fin_cases j <;> simp [kappa_apply, equilibriumLengths, Lattice.fixtureLengths, ordinaryNormal] <;> ring

theorem kappa_norm_sq_eq_ordinaryNormal (l : Mode) :
    ‖kappa equilibriumLengths l‖ ^ 2 =
      (Real.pi / 15) ^ 2 * ((rowDot (ordinaryNormal l) (ordinaryNormal l) : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [rowDot, Int.cast_sum, Int.cast_mul, kappa_eq_ordinaryNormal]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The convention for the complex Fourier row of an odd field is `-i a_l`. -/
def imaginaryRow (a : RealRow) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j => -Complex.I * (a j : ℂ)

theorem imaginaryRow_apply (a : RealRow) (j : Fin 3) :
    imaginaryRow a j = -Complex.I * (a j : ℂ) := rfl

@[simp] theorem imaginaryRow_zero : imaginaryRow 0 = 0 := by
  ext j
  simp [imaginaryRow_apply]

theorem imaginaryRow_sub (a b : RealRow) : imaginaryRow (a - b) = imaginaryRow a - imaginaryRow b := by
  ext j
  simp [imaginaryRow_apply, mul_sub]

theorem imaginaryRow_norm_sq (a : RealRow) : ‖imaginaryRow a‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [imaginaryRow_apply, Real.norm_eq_abs, sq_abs]

/-- Signed sine amplitudes in units of `1/200`. Their Fourier amplitudes are half as large. -/
def seedNumeratorAt (i : Fin 7) : Mode :=
  ![![0, 0, 0], ![-8, 12, -20], ![-20, 60, -50], ![-10, -45, -25],
    ![10, 45, 25], ![20, -60, 50], ![8, -12, 20]] i

def seedNumerator (l : Mode) : Mode := fun j =>
  ∑ i : Fin 7, if witnessModes i = l then seedNumeratorAt i j else 0

theorem seedNumerator_eq_zero {l : Mode} (hl : l ∉ witnessSupport) : seedNumerator l = 0 := by
  funext j
  have h (i : Fin 7) : witnessModes i ≠ l := fun hi =>
    hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  simp [seedNumerator, h]

def seedAmplitudes (l : Mode) : RationalRow := fun j => (seedNumerator l j : ℚ) / 400

/-- The specified forcing is `ν(-Δ)U`, where `U` is the three-sine seed. -/
def equilibriumForce : Coeff := fun l =>
  ((‖kappa equilibriumLengths l‖ ^ 2 / 20 : ℝ) : ℂ) • imaginaryRow (rowReal (seedAmplitudes l))

/-- Full ordinary steady residual, including every nonlinear output frequency. -/
def steadyResidual (y : Coeff) : Coeff := fun l =>
  ((‖kappa equilibriumLengths l‖ ^ 2 / 20 : ℝ) : ℂ) • y l +
    Bilinear.B equilibriumLengths y y l - equilibriumForce l

/-- Parseval's norm for square-summable coefficient fields. -/
def coefficientL2 (z : Coeff) : ℝ := Real.sqrt (∑' l, ‖z l‖ ^ 2)

def steadyResidualL2 (y : Coeff) : ℝ := coefficientL2 (steadyResidual y)

/-- Admissible trials in the supplied residual estimate. -/
structure EquilibriumPolynomial (y : Coeff) : Prop where
  finiteSupport : ∃ s : Finset Mode, ∀ l ∉ s, y l = 0
  primitive : PrimitiveSupport y
  meanZero : MeanZero y
  real : IsReal y
  solenoidal : Solenoidal equilibriumLengths y

/-- The selected equilibrium of the specified exact ordinary system, with the regularity
and symmetry supplied in the physical problem. -/
structure SelectedEquilibrium where
  coefficients : Coeff
  primitive : PrimitiveSupport coefficients
  meanZero : MeanZero coefficients
  real : IsReal coefficients
  solenoidal : Solenoidal equilibriumLengths coefficients
  pureImaginary : ∀ l j, (coefficients l j).re = 0
  inX : InX 0 equilibriumLengths coefficients
  h2 : Summable fun l => ‖kappa equilibriumLengths l‖ ^ 4 * ‖coefficients l‖ ^ 2
  steady : steadyResidual coefficients = 0

def SelectedEquilibrium.amplitudes (base : SelectedEquilibrium) (l : Mode) : RealRow :=
  fun j => -(base.coefficients l j).im

theorem SelectedEquilibrium.coefficients_eq_imaginaryRow (base : SelectedEquilibrium) (l : Mode) :
    base.coefficients l = imaginaryRow (base.amplitudes l) := by
  ext j
  apply Complex.ext
  · simp [imaginaryRow_apply, Complex.mul_re, base.pureImaginary]
  · simp [imaginaryRow_apply, Complex.mul_im, SelectedEquilibrium.amplitudes]

/-- The supplied residual-to-equilibrium estimates hold for every admissible finite
polynomial using its own full physical residual. -/
structure ResidualAttachment (base : SelectedEquilibrium) : Prop where
  l2_le : ∀ y : Coeff, EquilibriumPolynomial y →
    coefficientL2 (base.coefficients - y) ≤ 8 * steadyResidualL2 y
  wiener_le : ∀ y : Coeff, EquilibriumPolynomial y →
    normRho 0 equilibriumLengths (base.coefficients - y) ≤
      100 * (1 + 112 * (67 / 60) + 8 * H 0 equilibriumLengths y) * steadyResidualL2 y

end

end Navier.Stokes3Analytic.TransientGain
