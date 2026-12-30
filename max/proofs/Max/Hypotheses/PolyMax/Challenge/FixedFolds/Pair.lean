import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Tidal

/-! # Spatial gradients of two dipoles cannot match to first order -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X Y v w b : Space}

theorem quad_ker (hx : X ≠ 0) (hb : b ≠ 0) (h : quad v b X = 0) :
    ⟪X,v⟫ = 0 ∧ ⟪b,v⟫ = 0 := by
  have hn := norm_ne_zero_iff.mpr hx
  have eq : ⟪b,v⟫ * ‖X‖^2 - 3 * ⟪X,b⟫ * ⟪X,v⟫ = 0 := by
    have sym := ((tidal_source v).balanced hx).symm b X
    change ⟪quad v b X,X⟫ = ⟪b,quad v X X⟫ at sym
    rw [h,inner_zero_left,quad_radial hx,real_inner_smul_right,tidal_eq,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm X b] at sym
    field_simp at sym
    linarith
  have h' := quad_dot hx v b b
  rw [h,inner_zero_left,real_inner_self_eq_norm_sq,real_inner_comm b v] at h'
  have vanish : ⟪X,v⟫ * (‖b‖^2 * ‖X‖^2 + ⟪X,b⟫^2) = 0 := by
    field_simp at h'
    linarith only [h',congrArg (· * ⟪X,b⟫) eq]
  have orth := (mul_eq_zero.mp vanish).resolve_right (by positivity)
  rw [orth,mul_zero,sub_zero] at eq
  exact ⟨orth,(mul_eq_zero.mp eq).resolve_right (by positivity)⟩

private theorem radial_recovery (hx : X ≠ 0) (h : ⟪X,v⟫ = 0) :
    quad v (tidal v X) X =
      (-3 * ‖tidal v X‖^2) • ((‖X‖^2)⁻¹ • X) := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [quad_eq hx,tidal_eq,h]
  simp only [mul_zero,zero_div,zero_smul,sub_zero,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,h,zero_add]
  match_scalars
  field_simp

private theorem inversion (hx : X ≠ 0) (hy : Y ≠ 0)
    (eq : (‖X‖^2)⁻¹ • X = (‖Y‖^2)⁻¹ • Y) : X = Y := by
  have nrm (u : Space) (hu : u ≠ 0) : ‖(‖u‖^2)⁻¹ • u‖ = ‖u‖⁻¹ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  have eqr := congrArg norm eq
  rw [nrm X hx,nrm Y hy,inv_inj] at eqr
  rw [eqr] at eq
  exact smul_right_injective Space (by positivity : (‖Y‖^2)⁻¹ ≠ 0) eq

/-- At any zero of the gradient difference, the two Hessians differ. -/
theorem pair_distinct (hx : X ≠ 0) (hy : Y ≠ 0) (ne : X ≠ Y) (hv : v ≠ 0)
    (equal : tidal v X = tidal w Y) :
    fderiv ℝ (tidal v) X ≠ fderiv ℝ (tidal w) Y := by
  intro same
  have link (u : Space) : quad v u X = quad w u Y := DFunLike.congr_fun same u
  have ker : quad v (X-Y) X = 0 := by
    rw [quad,column,map_sub]
    change quad v X X - quad v Y X = 0
    rw [quad_radial hx,link,quad_radial hy,equal,sub_self]
  have left := radial_recovery hx (quad_ker hx (sub_ne_zero.mpr ne) ker).1
  have right := radial_recovery hy (quad_ker hy (sub_ne_zero.mpr ne)
    ((link _).symm.trans ker)).1
  rw [link,equal,right] at left
  have nz : tidal w Y ≠ 0 := equal.symm.trans_ne (action_ne hx hv)
  exact ne (inversion hx hy (smul_right_injective Space
    (show -3 * ‖tidal w Y‖^2 ≠ 0 by positivity) left.symm))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
