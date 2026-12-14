import Navier.FreeSurfaceResponseCurl.GraphMechanical.SpectrumFields

/-! An exact rational supremum bound from all Gaussian radical limbs in a
finite Fourier product. The bound uses unit-modulus phases and √2 ≤ 2. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.Semantics.FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum GaussianRadical Radical Spectrum)
open GraphFlux.ExactSpectrum (complexRadical realRadical realRadical_apply value)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def coefficientL1 (z : GaussianRadical) : ℚ :=
  |z.re.re| + |z.im.re| + 2 * (|z.re.im| + |z.im.im|)

theorem coefficientL1_nonneg (z : GaussianRadical) : 0 ≤ coefficientL1 z := by
  unfold coefficientL1
  positivity

def spectrumL1 (a : ExactSpectrum) : ℚ :=
  ∑ k ∈ a.support, coefficientL1 (a k)

theorem spectrumL1_nonneg (a : ExactSpectrum) : 0 ≤ spectrumL1 a :=
  Finset.sum_nonneg fun _ _ => coefficientL1_nonneg _

private theorem realRadical_abs_le (z : Radical) :
    |realRadical z| ≤ |(z.re : ℝ)| + 2 * |(z.im : ℝ)| := by
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  rw [realRadical_apply]
  calc
    _ ≤ |(z.re : ℝ)| + |(z.im : ℝ) * Real.sqrt 2| := abs_add_le _ _
    _ ≤ |(z.re : ℝ)| + 2 * |(z.im : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (2 : ℝ) |(z.im : ℝ)|]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

theorem complexRadical_norm_le (z : GaussianRadical) :
    ‖complexRadical z‖ ≤ (coefficientL1 z : ℝ) := by
  calc
    _ ≤ |realRadical z.re| + |realRadical z.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (|(z.re.re : ℝ)| + 2 * |(z.re.im : ℝ)|) +
        (|(z.im.re : ℝ)| + 2 * |(z.im.im : ℝ)|) :=
      add_le_add (realRadical_abs_le _) (realRadical_abs_le _)
    _ = _ := by unfold coefficientL1; push_cast; ring

theorem value_eq_sum (a : ExactSpectrum) (x : Horizontal) :
    value x a = ∑ k ∈ a.support, complexRadical (a k) * Spectrum.phase k x := by
  have decompose : (∑ k ∈ a.support, AddMonoidAlgebra.single k (a k)) = a :=
    AddMonoidAlgebra.sum_single a
  calc
    _ = value x (∑ k ∈ a.support, AddMonoidAlgebra.single k (a k)) :=
      congrArg (value x) decompose.symm
    _ = _ := by simp [value]

/-- The support is undropped, so this applies to graph products outside the
original three-wave catalogue as well as to the constant mode. -/
theorem norm_value_le_spectrumL1 (a : ExactSpectrum) (x : Horizontal) :
    ‖value x a‖ ≤ (spectrumL1 a : ℝ) := by
  rw [value_eq_sum]
  apply (norm_sum_le _ _).trans
  unfold spectrumL1
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, show ‖Spectrum.phase k x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  exact complexRadical_norm_le _

theorem abs_le_spectrumL1 {a : ExactSpectrum} {x : Horizontal} {v : ℝ}
    (denotation : value x a = (v : ℂ)) : |v| ≤ (spectrumL1 a : ℝ) := by
  simpa only [denotation, Complex.norm_real, Real.norm_eq_abs] using norm_value_le_spectrumL1 a x

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
