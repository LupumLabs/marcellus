import Max.Hypotheses.PolyMax.Annulus.Duo.Balance

/-! # Comparing the derivatives of two nearly balanced sources

At equal distance the derivative of a source depends only on the direction
of the displacement, and scaling the displacement rescales the strength.
For nearly parallel displacements the two derivatives are then nearly
proportional, with the ratio of the cubic weights as the factor.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Electrostatics Conditioned.WeakSite Sheet
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ca cb ε : ℝ} {u v : Space}

theorem derivative_upper (b : ℝ) {z : Space} (hz : z ≠ 0) (w : Space) :
    ‖derivative b z w‖ ≤ 4 * (|b| / ‖z‖^3 * ‖w‖) := by
  simpa [jacobian_apply, Conditioned.slope, derivative_apply] using
    jacobian_bound (p := fun _ : Fin 1 => (0 : Space)) (fun _ => b) (x := z) (fun _ => hz) w

/-- Scaling the displacement rescales the strength. -/
theorem derivative_smul (b : ℝ) {c : ℝ} (hc : c ≠ 0) {z : Space} (hz : z ≠ 0) (w : Space) :
    derivative b (c • z) w = derivative (b / |c|^3) z w := by
  have pc := abs_pos.mpr hc
  have pz := norm_pos_iff.mpr hz
  have sq : c * c = |c| * |c| := (abs_mul_abs_self c).symm
  rw [derivative_apply, derivative_apply, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
    smul_smul]
  congr 1
  · congr 1
    field_simp
  · congr 1
    rw [show 3 * b / (|c| * ‖z‖)^5 * (c * ⟪z, w⟫) * c =
      3 * b / (|c| * ‖z‖)^5 * ⟪z, w⟫ * (c * c) by ring, sq]
    field_simp

/-- At equal distance only the direction of the displacement matters. -/
theorem derivative_sub_le (b : ℝ) {z w : Space} (hz : z ≠ 0) (same : ‖w‖ = ‖z‖) (t : Space) :
    ‖derivative b z t - derivative b w t‖ ≤ 6 * (|b| / ‖z‖^4) * ‖z - w‖ * ‖t‖ := by
  have pz := norm_pos_iff.mpr hz
  have eq : derivative b z t - derivative b w t =
      -(3 * b / ‖z‖^5) • (⟪z - w, t⟫ • z + ⟪w, t⟫ • (z - w)) := by
    rw [derivative_apply, derivative_apply, same, inner_sub_left]
    module
  rw [eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (pow_pos pz 5),
    abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have b₁ : ‖⟪z - w, t⟫ • z + ⟪w, t⟫ • (z - w)‖ ≤ 2 * (‖z‖ * ‖z - w‖ * ‖t‖) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have i₁ := abs_real_inner_le_norm (z - w) t
    have i₂ := abs_real_inner_le_norm w t
    rw [same] at i₂
    nlinarith [mul_le_mul_of_nonneg_right i₁ pz.le,
      mul_le_mul_of_nonneg_right i₂ (norm_nonneg (z - w))]
  calc
    _ ≤ 3 * |b| / ‖z‖^5 * (2 * (‖z‖ * ‖z - w‖ * ‖t‖)) := by gcongr
    _ = _ := by field_simp; ring

/-- The derivative of the first source is nearly a fixed multiple of the
derivative of the second one. The multiple is the ratio of the cubic weights. -/
theorem Poised.transfer (h : Poised ca cb u v ε) (w : Space) :
    ‖derivative ca u w - derivative cb v ((ca * ‖v‖^3 / (cb * ‖u‖^3)) • w)‖ ≤
      12 * ε * (|ca| / ‖u‖^3) * ‖w‖ := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  let σ := polarity (like ca cb)
  let c := -(σ * (‖u‖ / ‖v‖))
  have absc : |c| = ‖u‖ / ‖v‖ := by
    simp only [c]
    rw [abs_neg, abs_mul, abs_polarity, one_mul, abs_of_pos (by positivity)]
  have hc : c ≠ 0 := abs_pos.mp (by rw [absc]; positivity)
  have same : ‖c • v‖ = ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, absc]
    field_simp
  have move : derivative cb v ((ca * ‖v‖^3 / (cb * ‖u‖^3)) • w) =
      derivative ca (c • v) w := by
    have nb := h.active
    rw [derivative_smul _ hc h.right, absc, map_smul, derivative_apply, derivative_apply]
    match_scalars <;> field_simp
  have gap : ‖u - c • v‖ ≤ 2 * ε * ‖u‖ := by
    have e : u - c • v = u + (σ * (‖u‖ / ‖v‖)) • v := by
      simp only [c]
      module
    rw [e]
    exact h.aligned
  rw [move]
  apply (derivative_sub_le ca h.left same w).trans
  calc
    _ ≤ 6 * (|ca| / ‖u‖^4) * (2 * ε * ‖u‖) * ‖w‖ := by gcongr
    _ = _ := by field_simp; ring

/-- The derivative of the stronger source is nearly a fixed multiple of the
derivative of the weaker one. The multiple is the ratio of the cubic weights. -/
theorem Balanced.transfer (h : Balanced ca cb u v ε) (w : Space) :
    ‖derivative ca u w - derivative cb v ((ca * ‖v‖^3 / (cb * ‖u‖^3)) • w)‖ ≤
      12 * ε * (|ca| / ‖u‖^3) * ‖w‖ :=
  h.poised.transfer w

end
end Max.Hypotheses.PolyMax.Annulus.Duo
