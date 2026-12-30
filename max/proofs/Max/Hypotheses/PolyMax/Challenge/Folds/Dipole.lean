import Max.Hypotheses.PolyMax.Regular

/-! # Dipoles and their spatial derivatives

The value and gradient of a dipole are precisely the two components
detected by varying the charge and the location of a source.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def dipole (X v : Space) : ℝ := ⟪X,v⟫ / ‖X‖^3

def action (X v : Space) : Space :=
  (‖X‖^3)⁻¹ • v - (3 * dipole X v / ‖X‖^2) • X

variable {X Y v w : Space}

theorem action_symm (X v w : Space) : ⟪action X v,w⟫ = ⟪v,action X w⟫ := by
  simp only [action,dipole,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm v X]
  ring

theorem action_radial (hx : X ≠ 0) (v : Space) :
    ⟪X,action X v⟫ = -2 * dipole X v := by
  rw [action,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,dipole]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp
  ring

theorem action_recover (hx : X ≠ 0) (v : Space) :
    v = ‖X‖^3 • action X v + (3 * ‖X‖ * dipole X v) • X := by
  rw [action,smul_sub,smul_inv_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),
    smul_smul,show ‖X‖^3 * (3 * dipole X v / ‖X‖^2) = 3 * ‖X‖ * dipole X v by
      have hn := norm_ne_zero_iff.mpr hx
      field_simp,sub_add_cancel]

theorem action_norm (hx : X ≠ 0) (v : Space) :
    ‖v‖^2 = ‖X‖^6 * ‖action X v‖^2 - 3 * ‖X‖^4 * dipole X v ^ 2 := by
  conv_lhs => rw [action_recover hx v]
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm X (action X v),action_radial hx]
  ring

theorem action_ne (hx : X ≠ 0) (hv : v ≠ 0) : action X v ≠ 0 := by
  intro eq
  have h := action_radial hx v
  rw [eq,inner_zero_right] at h
  apply hv
  have d : dipole X v = 0 := by linarith
  simpa [d,eq] using action_recover hx v

/-- Coincidence at a pole of a pair of dipoles to first order. -/
structure Match (X Y v w : Space) : Prop where
  left : X ≠ 0
  right : Y ≠ 0
  scalar : dipole X v = dipole Y w
  vector : action X v = action Y w

namespace Match

variable (h : Match X Y v w)

include h

theorem orthogonal : ⟪X-Y,action X v⟫ = 0 := by
  rw [inner_sub_left,action_radial h.left,h.vector,action_radial h.right,h.scalar,sub_self]

theorem project_left {e : Space} (he : X - Y = e) :
    ⟪e,v⟫ = 3 * ‖X‖ * dipole X v * ⟪e,X⟫ := by
  subst e
  conv_lhs => rw [action_recover h.left v]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h.orthogonal,
    mul_zero, zero_add]

theorem project_right {e : Space} (he : X - Y = e) :
    ⟪e,w⟫ = 3 * ‖Y‖ * dipole X v * ⟪e,Y⟫ := by
  subst e
  conv_lhs => rw [action_recover h.right w]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,← h.vector,
    h.orthogonal, mul_zero, zero_add, h.scalar]

end Match

end
end Max.Hypotheses.PolyMax.Challenge.Folds
