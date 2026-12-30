import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxField

/-! # From the angular zero set to actual circle maxima

The varying tangent contributes the radial correction in the second
variation on the circle. A negative horizontal field to the right of
the pole means the charge at equilibrium exceeds the charge used to
evaluate the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPoint

open Electrostatics Challenge Function Ridge RidgeBoxPlane RidgeBoxTest RidgeBoxValid RidgeBoxField
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {P : Fin 6 → Site ℝ} {x y : ℝ}

theorem tangent : ⟪pt x y - loc P 2, Z P x y⟫ = 0 := by
  rw [loc, Z, pt_sub, pt_inner]
  ring

theorem span (hp : 0 < x - (P 2).a) {u : Space}
    (flat' : ⟪normal, u⟫ = 0) (orth : ⟪pt x y - loc P 2, u⟫ = 0) :
    ∃ d : ℝ, u = d • Z P x y := by
  obtain ⟨s, t, rfl⟩ := coords flat'
  rw [loc, pt_sub, pt_inner] at orth
  refine ⟨t / (x - (P 2).a), ?_⟩
  rw [Z, pt_smul, pt_eq]
  refine ⟨?_, (div_mul_cancel₀ t hp.ne').symm⟩
  field_simp
  linarith

theorem stationary (hp : 0 < x - (P 2).a) (hz : B P x y = 0) :
    Angular (loc P) (strengths P) 2 normal (pt x y) := by
  intro u hu ho
  obtain ⟨d, rfl⟩ := span hp hu ho
  rw [real_inner_smul_right, show ⟪field (loc P) (update (strengths P) 2 0) (pt x y),
    Z P x y⟫ = 0 from hz, mul_zero]

theorem charge_above (away : ∀ i, pt x y ≠ loc P i) (hp : 0 < x - (P 2).a)
    (hz : B P x y = 0) (a : ℝ)
    (hneg : ⟪field (loc P) (update (strengths P) 2 a) (pt x y), pt 1 0⟫ < 0) :
    a < charge (loc P) (strengths P) 2 (pt x y) := by
  have he := equilibrium (p := loc P) (fun _ => flat ..) (flat ..) away (stationary hp hz)
  have eq : ⟪pt x y - loc P 2, pt 1 0⟫ = x - (P 2).a := by
    rw [loc, pt_sub, pt_inner, mul_one, mul_zero, add_zero]
  rw [field_change _ _ _ a (charge (loc P) (strengths P) 2 (pt x y)),
    (mem_iff.mp he).2, zero_add, real_inner_smul_left, eq] at hneg
  have hn := neg_of_mul_neg_left hneg hp.le
  rw [div_lt_iff₀ (pow_pos (dist_pos.mpr (away 2)) 3), zero_mul] at hn
  exact sub_neg.mp hn

theorem positive (away : ∀ i, pt x y ≠ loc P i) (hp : 0 < x - (P 2).a)
    (bounds : Bounds P x y) (hz : B P x y = 0) :
    0 < charge (loc P) (strengths P) 2 (pt x y) :=
  charge_above away hp hz 0 ((background_eq P x y) ▸ bounds.background)

theorem higher (away : ∀ i, pt x y ≠ loc P i) (hp : 0 < x - (P 2).a)
    (bounds : Bounds P x y) (hz : B P x y = 0) (he : x = 3 / 8) :
    strengths P 2 < charge (loc P) (strengths P) 2 (pt x y) := by
  apply charge_above away hp hz
  rw [update_eq_self, ← full_eq]
  exact bounds.exit he ((angular_eq P x y).trans hz)

private theorem test_Z (away : ∀ i, pt x y ≠ loc P i) (bounds : Bounds P x y) :
    -⟪jacobian (loc P) (bg P) (pt x y) (Z P x y), Z P x y⟫ <
      charge (loc P) (strengths P) 2 (pt x y) / dist (pt x y) (loc P 2) ^ 3 *
        ‖Z P x y‖ ^ 2 := by
  have h := bounds.angular
  have turn : pt (-(x - (P 2).a)) ((P 2).c - y) = -(pt x y - loc P 2) := by
    rw [neg_sub, neg_sub, loc, pt_sub]
  rw [RidgeBoxField.deriv_eq, turn, inner_neg_right] at h
  have hn : ‖Z P x y‖ ^ 2 = dist (pt x y) (loc P 2) ^ 2 := by
    rw [Z, pt_norm, loc, dist_sq, sep]
    ring
  have hr := dist_ne_zero.mpr (away 2)
  have hc : charge (loc P) (strengths P) 2 (pt x y) / dist (pt x y) (loc P 2) ^ 3 *
      ‖Z P x y‖ ^ 2 = -⟪field (loc P) (bg P) (pt x y), pt x y - loc P 2⟫ := by
    rw [hn, charge, bg]
    field_simp
  rw [hc, neg_lt_neg_iff]
  exact sub_pos.mp (by rw [sub_eq_add_neg]; exact h)

theorem ridge (away : ∀ i, pt x y ≠ loc P i) (hp : 0 < x - (P 2).a)
    (bounds : Bounds P x y) (hz : B P x y = 0) :
    Point (loc P) (strengths P) 2 normal 0 (pt x y) := by
  refine ⟨away, flat .., stationary hp hz, ?_⟩
  intro u hu ho hn
  obtain ⟨d, rfl⟩ := span hp hu ho
  have hd : d ≠ 0 := fun h => hn (by rw [h, zero_smul])
  rw [hessian_apply away, fderiv_field away, map_smul, real_inner_smul_left,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h := mul_lt_mul_of_pos_left (test_Z away bounds) (sq_pos_of_ne_zero hd)
  unfold bg at h
  convert! h using 1 <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPoint
