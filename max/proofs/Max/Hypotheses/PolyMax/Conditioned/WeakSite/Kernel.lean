import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Basic

/-! # A single inverse-square source

The derivative stretches each direction by at least the unsigned
inverse-cube weight. This gives the needed estimate for the derivative
of the recovered position without differentiating its explicit formula.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.WeakSite

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def source (b : ℝ) (z : Space) := (b / ‖z‖^3) • z

def inverse (b : ℝ) (w : Space) := ((Real.sqrt (|b| / ‖w‖))^3 / b) • w

variable {b : ℝ} {z w : Space}

theorem norm_source (b : ℝ) (hz : z ≠ 0) : ‖source b z‖ = |b| / ‖z‖^2 := by
  rw [source, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (norm_pos_iff.mpr hz) _)]
  have := norm_ne_zero_iff.mpr hz
  field_simp

theorem inverse_source (hb : b ≠ 0) (hz : z ≠ 0) : inverse b (source b z) = z := by
  have nn := norm_ne_zero_iff.mpr hz
  have pos := abs_pos.mpr hb
  rw [inverse, norm_source b hz, div_div_eq_mul_div, mul_div_cancel_left₀ _ pos.ne',
    Real.sqrt_sq (norm_nonneg _), source, smul_smul]
  rw [show ‖z‖^3 / b * (b/‖z‖^3) = 1 by field_simp, one_smul]

theorem source_inverse (hb : b ≠ 0) (hw : w ≠ 0) : source b (inverse b w) = w := by
  let r := Real.sqrt (|b| / ‖w‖)
  have hn := norm_pos_iff.mpr hw
  have pos := abs_pos.mpr hb
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos pos hn)
  have sq : r ^ 2 = |b| / ‖w‖ := Real.sq_sqrt (by positivity)
  have norm : ‖inverse b w‖ = r := by
    change ‖(r^3/b) • w‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr _), pow_succ r, sq]
    field_simp
  rw [source, norm]
  change (b/r^3) • ((r^3/b) • w) = w
  rw [smul_smul, show b/r^3 * (r^3/b) = 1 by field_simp, one_smul]

def derivative (b : ℝ) (z : Space) : Space →L[ℝ] Space :=
  (b / ‖z‖^3) • ContinuousLinearMap.id ℝ Space -
    (3 * b / ‖z‖^5) • (innerSL ℝ z).smulRight z

theorem derivative_apply (b : ℝ) (z v : Space) :
    derivative b z v = (b / ‖z‖^3) • v - (3*b / ‖z‖^5 * ⟪z,v⟫) • z := by
  simp [derivative, smul_smul]

theorem hasFDerivAt_source (b : ℝ) (hz : z ≠ 0) :
    HasFDerivAt (source b) (derivative b z) z := by
  have eq : source b = field (fun _ : Unit => (0 : Space)) (fun _ => b) := by
    funext u
    simp [source, field, weight]
  rw [eq]
  simpa [derivative, jacobian, weight] using
    (hasStrictFDerivAt_field (p := fun _ : Unit => (0 : Space)) (q := fun _ => b)
      (x := z) (fun _ => hz)).hasFDerivAt

theorem derivative_lower (b : ℝ) (hz : z ≠ 0) (v : Space) :
    |b| / ‖z‖^3 * ‖v‖ ≤ ‖derivative b z v‖ := by
  have hn := norm_pos_iff.mpr hz
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have eq : ‖derivative b z v‖^2 = (|b|/‖z‖^3 * ‖v‖)^2 + 3 * (b/‖z‖^4 * ⟪z,v⟫)^2 := by
    rw [derivative_apply, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v z, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, mul_pow (|b|/_), div_pow |b|, sq_abs]
    field_simp
    ring
  rw [eq]
  exact le_add_of_nonneg_right (by positivity)

private theorem derivative_upper (b : ℝ) (hz : z ≠ 0) (v : Space) :
    ‖derivative b z v‖ ≤ 4 * (|b| / ‖z‖^3 * ‖v‖) := by
  have hn := norm_pos_iff.mpr hz
  rw [derivative_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_div, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num),
    abs_of_pos (pow_pos hn 3), abs_of_pos (pow_pos hn 5)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (by positivity)) hn.le)) ?_
  field_simp
  exact le_of_eq (by ring)

theorem jacobian_bound {n : ℕ} {p : Fin n → Space} (q : Fin n → ℝ)
    {x : Space} (off : ∀ j, x ≠ p j) (v : Space) :
    ‖jacobian p q x v‖ ≤ 4 * (slope p q x * ‖v‖) := by
  rw [jacobian_apply, slope, sum_mul, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  simpa only [derivative_apply, ← dist_eq_norm] using
    derivative_upper (q j) (sub_ne_zero.mpr (off j)) v

end
end Max.Hypotheses.PolyMax.Conditioned.WeakSite
