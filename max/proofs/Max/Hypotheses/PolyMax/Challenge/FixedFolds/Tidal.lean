import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Harmonic

/-! # Dipole derivatives and their radial identity -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X v b : Space}

theorem line (X b : Space) : HasDerivAt (fun t : ℝ => X + t • b) b 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add X

theorem slope (f : Space → Space) (df : DifferentiableAt ℝ f X) (b : Space) :
    HasDerivAt (fun t : ℝ => f (X + t • b)) (fderiv ℝ f X b) 0 := by
  have d : HasFDerivAt f (fderiv ℝ f X) (X + (0 : ℝ) • b) := by simpa using df.hasFDerivAt
  exact d.comp_hasDerivAt _ (line X b)

theorem tidal_eq (v X : Space) :
    tidal v X = (1 / ‖X‖^3) • v - (3 * ⟪X,v⟫ / ‖X‖^5) • X := by
  rw [tidal,action,dipole,one_div]
  congr 2
  ring

theorem quad_eq (hx : X ≠ 0) (v b : Space) :
    quad v b X = (-3 / ‖X‖^5) • (⟪X,b⟫ • v + ⟪X,v⟫ • b +
      (⟪b,v⟫ - 5 * ⟪X,b⟫ * ⟪X,v⟫ / ‖X‖^2) • X) := by
  have n := norm_ne_zero_iff.mpr hx
  have dX := line X b
  have dR := dX.norm_sq.sqrt (by simpa using pow_ne_zero 2 n)
  simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero] at dR
  have dl := ((hasDerivAt_const 0 (1 : ℝ)).div (dR.pow 3)
    (by simpa using pow_ne_zero 3 n)).smul_const v
  have dr := ((((dX.inner ℝ (hasDerivAt_const 0 v)).const_mul 3).div (dR.pow 5)
    (by simpa using pow_ne_zero 5 n)).smul dX)
  have d := slope (tidal v) ((tidal_source v).analytic hx).differentiableAt b
  simp_rw [tidal_eq] at d
  have eq := d.unique (dl.sub dr)
  simp only [zero_smul,add_zero,inner_zero_right,zero_add] at eq
  rw [quad,column,eq]
  norm_num
  match_scalars <;> field_simp

theorem quad_swap (hx : X ≠ 0) (v b : Space) : quad v b X = quad b v X := by
  rw [quad_eq hx,quad_eq hx,real_inner_comm b v]
  module

theorem quad_radial (hx : X ≠ 0) (v : Space) : quad v X X = (-3 : ℝ) • tidal v X := by
  rw [quad_eq hx,real_inner_self_eq_norm_sq,tidal_eq]
  have hn := norm_ne_zero_iff.mpr hx
  match_scalars <;> field_simp
  ring

theorem quad_dot (hx : X ≠ 0) (v b u : Space) :
    ⟪quad v b X,u⟫ = -3 / ‖X‖^5 * (⟪X,b⟫ * ⟪v,u⟫ + ⟪X,v⟫ * ⟪b,u⟫ +
      (⟪b,v⟫ - 5 * ⟪X,b⟫ * ⟪X,v⟫ / ‖X‖^2) * ⟪X,u⟫) := by
  simp only [quad_eq hx,real_inner_smul_left,inner_add_left]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
