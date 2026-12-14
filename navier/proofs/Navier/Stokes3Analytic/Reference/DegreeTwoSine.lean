import Navier.Stokes3Analytic.Reference.DegreeTwoTaylor

/-! The real signed amplitudes of the exact Taylor reference with its original phases set to zero. -/

namespace Navier.Stokes3Analytic.Reference.DegreeTwoSine

open Bilinear FinitePath Supplier

private def PurelyImaginary (z : Coeff) : Prop :=
  ∀ l i, (z l i).re = 0

/-- Signed real amplitudes in the convention `z_l = -i b_l`. -/
def amplitude (z : Coeff) (l : Mode) (i : Fin 3) : ℝ := -(z l i).im

private theorem eq_sine {z : Coeff} (imaginary : PurelyImaginary z) (l : Mode) :
    z l = (-Complex.I) • Residual.complexVector (amplitude z l) := by
  ext i
  change z l i = -Complex.I * (amplitude z l i : ℂ)
  apply Complex.ext
  · simp [amplitude, Complex.mul_re, imaginary l i]
  · simp [amplitude, Complex.mul_im]

private theorem add_imaginary {a b : Coeff} (ha : PurelyImaginary a) (hb : PurelyImaginary b) :
    PurelyImaginary (a + b) := by
  intro l i
  simp only [Pi.add_apply, PiLp.add_apply, Complex.add_re, ha l i, hb l i, add_zero]

private theorem smul_imaginary {z : Coeff} (h : PurelyImaginary z) (r : ℝ) :
    PurelyImaginary (r • z) := by
  intro l i
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, Complex.mul_re, h l i,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero]

private theorem diagonal_imaginary {z : Coeff} (h : PurelyImaginary z) (nu : ℝ) (L : Lengths) :
    PurelyImaginary (Residual.diagonal nu L z) := by
  intro l i
  simp only [Residual.diagonal, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, h l i,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero]

private theorem pair_imaginary {a b : Coeff} (ha : PurelyImaginary a) (hb : PurelyImaginary b)
    (L : Lengths) (l m : Mode) (i : Fin 3) : (term L a b l m i).re = 0 := by
  have dot_re : (dot L m (a (l - m))).re = 0 := by
    unfold dot
    change Complex.reCLM (∑ j, ((kappa L m j : ℝ) : ℂ) * a (l - m) j) = 0
    simp only [map_sum, Complex.reCLM_apply, Complex.mul_re, ha (l - m), Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, Finset.sum_const_zero]
  simp only [term, PiLp.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.mul_im, dot_re, hb m i,
    zero_mul, mul_zero, add_zero, neg_zero]

private theorem B_imaginary {R : Finset Mode} {a b : Coeff} (ha : PurelyImaginary a) (hb : PurelyImaginary b)
    (finite : OnCarrier R b) (L : Lengths) : PurelyImaginary (B L a b) := by
  have convolved : PurelyImaginary (convolve L a b) := by
    intro l i
    rw [Residual.convolve_eq_sum finite]
    change Complex.reCLM ((EuclideanSpace.proj i) (∑ m ∈ R, term L a b l m)) = 0
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun m _ => pair_imaginary ha hb L l m i
  intro l i
  change (leray L l (convolve L a b l) i).re = 0
  rw [eq_sine convolved l, Residual.leray_complex_smul, Residual.leray_complexVector]
  simp [Residual.complexVector, PiLp.smul_apply, smul_eq_mul, Complex.mul_re]

private theorem initial_imaginary (K : IntMatrix) (A : Fin 3 → Fin 3 → ℚ) :
    PurelyImaginary (initialField K 0 A) := by
  intro l i
  rw [initialField_apply]
  change Complex.reCLM (∑ j : Fin 3, pairScalar K (unit j)
    (sineAmplitude 0 (unit j) (fun k => ((A j k / 2 : ℚ) : ℝ))) l i) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have phase_one : Residual.phase (fun _ : Fin 3 => (0 : ℝ)) (unit j) = 1 := by
    simp [Residual.phase, Residual.phaseAngle]
  simp only [Complex.reCLM_apply, pairScalar, sineAmplitude, Pi.zero_apply, Rat.cast_zero, phase_one, mul_one]
  split_ifs <;> simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.neg_re,
    Complex.I_re, Complex.zero_re, neg_zero, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

private theorem coefficients_imaginary (K : IntMatrix) (A : Fin 3 → Fin 3 → ℚ)
    (nu : ℝ) (L : Lengths) (j : Fin 4) : PurelyImaginary (DegreeTwoTaylor.coefficients nu L (initialField K 0 A) j) := by
  let U := initialField K 0 A
  have initial : PurelyImaginary U := initial_imaginary K A
  have finite : OnCarrier (carrier K 1) U := initialField_onCarrier le_rfl K 0 A
  have first : PurelyImaginary (DegreeTwoTaylor.first L U) := by
    simpa only [DegreeTwoTaylor.first, neg_one_smul] using smul_imaginary (B_imaginary initial initial finite L) (-1)
  have first_finite : OnCarrier (DegreeTwoTaylor.carrier (carrier K 1) 1) (DegreeTwoTaylor.first L U) :=
    DegreeTwoTaylor.coefficients_onCarrier finite nu L 1
  fin_cases j
  · exact initial
  · exact first
  · exact smul_imaginary (add_imaginary (add_imaginary (diagonal_imaginary first nu L)
      (B_imaginary first initial finite L)) (B_imaginary initial first first_finite L)) (-(1 / 2))
  · intro l i
    simp

/-- The actual zero-phase Taylor coefficients admit signed real amplitudes at every
physical mode, including modes outside the finite catalogue. -/
theorem coefficient_eq_sine (K : IntMatrix) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths)
    (j : Fin 4) (l : Mode) :
    let z := DegreeTwoTaylor.coefficients nu L (initialField K 0 A) j
    z l = (-Complex.I) • Residual.complexVector (amplitude z l) :=
  eq_sine (coefficients_imaginary K A nu L j) l

/-- Evaluating the polynomial at physical time keeps the same real amplitude convention. -/
theorem polynomial_eq_sine (K : IntMatrix) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths)
    (t : ℝ) (l : Mode) :
    let z := Residual.polynomial (DegreeTwoTaylor.coefficients nu L (initialField K 0 A)) t
    z l = (-Complex.I) • Residual.complexVector (amplitude z l) := by
  intro z
  apply eq_sine (z := z) ?_ l
  let c := DegreeTwoTaylor.coefficients nu L (initialField K 0 A)
  have h := coefficients_imaginary K A nu L
  change PurelyImaginary (Residual.polynomial c t)
  rw [Residual.polynomial_four]
  exact add_imaginary (add_imaginary (add_imaginary (h 0) (smul_imaginary (h 1) t))
    (smul_imaginary (h 2) (t ^ 2))) (smul_imaginary (h 3) (t ^ 3))

end Navier.Stokes3Analytic.Reference.DegreeTwoSine

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoSine.coefficient_eq_sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoSine.coefficient_eq_sine

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoSine.polynomial_eq_sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoSine.polynomial_eq_sine
