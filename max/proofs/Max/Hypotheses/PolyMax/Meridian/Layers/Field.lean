import Max.Hypotheses.PolyMax.Meridian.Layers.Basic

/-! # The complex Coulomb kernel on the meridian -/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → ℝ}

def kernel (z : ℂ) : ℂ := z / (‖z‖ : ℂ) ^ 3

theorem continuousAt_kernel {z : ℂ} (hz : z ≠ 0) : ContinuousAt kernel z :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp
    continuousAt_id.norm |>.pow 3) (pow_ne_zero _ (by simpa using hz))

theorem kernel_mul (z w : ℂ) : kernel (z*w) = kernel z * kernel w := by
  simp only [kernel, norm_mul, Complex.ofReal_mul, mul_pow, div_mul_div_comm]

private theorem dist_axis (z : ℂ) (b : ℝ) :
    dist (plane (z.re,z.im)) (axis b) = ‖z - b‖ := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Complex.norm_def]
  simp [plane, axis, Fin.sum_univ_three, Complex.normSq_apply, pow_two]

theorem forceC_eq (a q : Fin n → ℝ) (z : ℂ) :
    forceC a q z = ∑ i, (q i : ℂ) * kernel (z-a i) := by
  apply Complex.ext <;> simp only [forceC, force, field, weight, Function.comp_apply, dist_axis,
    kernel, ← Complex.ofReal_pow, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.div_ofReal_re, Complex.mul_im, Complex.div_ofReal_im]
    <;> simp [plane, axis, div_mul_eq_mul_div, mul_div_assoc]

theorem continuousAt_forceC (q : Fin n → ℝ) {z : ℂ} (away : ∀ i, z ≠ (a i : ℂ)) :
    ContinuousAt (forceC a q) z := by
  simp_rw [funext (forceC_eq a q)]
  apply tendsto_finsetSum
  exact fun i _ => continuousAt_const.mul
    ((continuousAt_kernel (sub_ne_zero.mpr (away i))).comp
      (f := fun w : ℂ => w - a i) (continuousAt_id.sub continuousAt_const))

end
end Max.Hypotheses.PolyMax.Meridian.Layers
