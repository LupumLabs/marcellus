import Navier.Stokes3Analytic.LongWaveShear.Primitive
import Navier.Stokes3Analytic.LongWaveShear.Velocity

/-! The two terms of the linearized advection by the repeated sine shear. -/

namespace Navier.Stokes3Analytic.LongWaveShear

open Bilinear

private theorem shear_modes_ne : shearMode 1 ≠ shearMode (-1) := by
  intro h
  have h₁ := congrFun h 1
  norm_num [shearMode] at h₁

private theorem shear_mode_neg_one : shearMode (-1) = -shearMode 1 := by
  funext i
  fin_cases i <;> simp [shearMode]

private theorem shear_at_pos : shear (shearMode 1) =
    (-(Complex.I / 2)) • EuclideanSpace.single 0 (1 : ℂ) := by
  simp [shear]

private theorem shear_at_neg : shear (shearMode (-1)) =
    (Complex.I / 2) • EuclideanSpace.single 0 (1 : ℂ) := by
  simp [shear, shear_modes_ne.symm]

private theorem term_shear_left_shift_zero (L : Lengths) (z : Coeff) (l m : Mode)
    (hm : m ∉ shearSupport) : term L shear z l (l - m) = 0 := by
  simp [term, dot, shear_finiteSupport m hm]

/-- At each output mode, only the two input modes shifted by the shear can contribute. -/
theorem summable_norm_term_shear_left (M : ℕ) (hM : 0 < M) (z : Coeff) (l : Mode) :
    Summable fun m => ‖term (repeatedLengths M hM) shear z l m‖ := by
  apply (Equiv.subLeft l).summable_iff.mp
  exact summable_of_ne_finset_zero (s := shearSupport) fun m hm => by
    change ‖term (repeatedLengths M hM) shear z l (l - m)‖ = 0
    rw [term_shear_left_shift_zero _ _ _ _ hm, norm_zero]

/-- At each output mode, only the two differentiated shear coefficients can contribute. -/
theorem summable_norm_term_shear_right (M : ℕ) (hM : 0 < M) (z : Coeff) (l : Mode) :
    Summable fun m => ‖term (repeatedLengths M hM) z shear l m‖ :=
  summable_of_ne_finset_zero (s := shearSupport) fun m hm => by
    rw [Energy.term_eq_zero_of (shear_finiteSupport m hm), norm_zero]

private theorem dot_smul_single_first (L : Lengths) (m : Mode) (c : ℂ) :
    dot L m (c • EuclideanSpace.single 0 (1 : ℂ)) = (kappa L m 0 : ℂ) * c := by
  simp [dot]

private theorem dot_shearMode (M : ℕ) (hM : 0 < M) (m : ℤ) (v : EuclideanSpace ℂ (Fin 3)) :
    dot (repeatedLengths M hM) (shearMode m) v = (m : ℂ) * v 1 := by
  simp only [dot, Fin.sum_univ_three, repeatedKappa_first, repeatedKappa_second]
  rw [kappa_apply]
  simp [shearMode]

private theorem mul_shear_pos (c : ℂ) : Complex.I * (c * (-(Complex.I / 2))) = c / 2 := by
  calc
    _ = -(Complex.I * Complex.I) * (c / 2) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

private theorem mul_shear_neg (c : ℂ) : Complex.I * (c * (Complex.I / 2)) = -(c / 2) := by
  calc
    _ = (Complex.I * Complex.I) * (c / 2) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_one_mul]

/-- The Fourier coefficients of advection by `(sin y, 0, 0)` on the repeated cell. -/
theorem convolve_shear_left (M : ℕ) (hM : 0 < M) (z : Coeff) (l : Mode) :
    convolve (repeatedLengths M hM) shear z l =
      (↑(kappa (repeatedLengths M hM) l 0 / 2) : ℂ) •
        (z (l - shearMode 1) - z (l + shearMode 1)) := by
  have hfirst (m : ℤ) : kappa (repeatedLengths M hM) (l - shearMode m) 0 =
      kappa (repeatedLengths M hM) l 0 := by
    simp only [repeatedKappa_first, Pi.sub_apply, show shearMode m 0 = 0 from rfl, sub_zero]
  unfold convolve
  rw [← (Equiv.subLeft l).tsum_eq (term (repeatedLengths M hM) shear z l)]
  change (∑' m, term (repeatedLengths M hM) shear z l (l - m)) = _
  rw [tsum_eq_sum (s := shearSupport) (term_shear_left_shift_zero (repeatedLengths M hM) z l),
    shearSupport, Finset.sum_pair shear_modes_ne]
  simp only [term, sub_sub_cancel, shear_at_pos, shear_at_neg, dot_smul_single_first, hfirst,
    smul_smul, mul_shear_pos, mul_shear_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [shear_mode_neg_one, sub_neg_eq_add, neg_smul, ← sub_eq_add_neg, smul_sub]

/-- The Fourier coefficients of `(z₂ cos y, 0, 0)` on the repeated cell. -/
theorem convolve_shear_right (M : ℕ) (hM : 0 < M) (z : Coeff) (l : Mode) :
    convolve (repeatedLengths M hM) z shear l =
      ((z (l - shearMode 1) 1 + z (l + shearMode 1) 1) / 2) •
        EuclideanSpace.single 0 (1 : ℂ) := by
  rw [Energy.convolve_eq_sum shear_finiteSupport, shearSupport, Finset.sum_pair shear_modes_ne]
  simp only [term, dot_shearMode, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
    shear_at_pos, shear_at_neg, smul_smul, mul_shear_pos, mul_shear_neg, neg_div, neg_neg]
  rw [shear_mode_neg_one, sub_neg_eq_add, ← add_smul, ← add_div]

end Navier.Stokes3Analytic.LongWaveShear
