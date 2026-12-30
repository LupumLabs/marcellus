import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Gram

/-! # Planar regularity of magnetic nulls -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Submodule ℝ Space} {X Y G v w u : Space}

def inv (X : Space) := (‖X‖^2)⁻¹ • X

theorem inv_ne (hx : X ≠ 0) : inv X ≠ 0 := smul_ne_zero (by positivity) hx

theorem inv_twice (hx : X ≠ 0) : inv (inv X) = X := by
  rw [inv,inv,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul]
  have hn := norm_ne_zero_iff.mpr hx
  match_scalars
  field_simp

def response (G Z u : Space) :=
  (2 : ℝ) • principal G Z u + ⟪G,Z⟫ • (u-radial Z u)

theorem response_eq (hx : X ≠ 0) (v u : Space) :
    response (tidal v X) (inv X) u = (-2/3 : ℝ) • quad v u X := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [response,principal,radial,quad_eq hx,inv,tidal_eq]
  simp only [inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm X v,real_inner_comm u v,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  match_scalars <;> field_simp <;> ring

private theorem separate (dim : Module.finrank ℝ V ≤ 2) (hx : X ∈ V) (hy : Y ∈ V)
    (hg : G ∈ V) (hu : u ∈ V) (nx : X ≠ 0) (ny : Y ≠ 0) (ng : G ≠ 0)
    (nu : u ≠ 0) (ne : X ≠ Y) (le : ‖X‖ ≤ ‖Y‖) :
    response G X u ≠ response G Y u := by
  intro eq
  have both : (2 : ℝ) • principal G (X-Y) u =
      ⟪G,X⟫ • (radial X u-radial Y u) - ⟪G,X-Y⟫ • (u-radial Y u) := by
    rw [response,response] at eq
    simp only [principal,inner_sub_left,inner_sub_right] at eq ⊢
    linear_combination (norm := module) eq
  have strict : ‖⟪G,X⟫ • (radial X u-radial Y u)‖ < ‖G‖ * ‖X-Y‖ * ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm G X) (norm_nonneg _)).trans_lt ?_
    rw [mul_assoc,mul_assoc ‖G‖]
    exact (mul_lt_mul_of_pos_left (chord dim hx hy hu nx ny nu ne le) (norm_pos_iff.mpr ng))
  have weak : ‖⟪G,X-Y⟫ • (u-radial Y u)‖ ≤ ‖G‖ * ‖X-Y‖ * ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (abs_real_inner_le_norm _ _) (remainder_le ny _) (norm_nonneg _)
      (by positivity)
  have h := (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le strict weak)
  rw [← both,norm_smul,principal_norm dim hg (V.sub_mem hx hy) hu,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2),two_mul] at h
  exact (lt_irrefl _) h

theorem nonzero (dim : Module.finrank ℝ V ≤ 2) (hx : X ∈ V) (hy : Y ∈ V)
    (hv : v ∈ V) (hu : u ∈ V) (nx : X ≠ 0) (ny : Y ≠ 0) (nv : v ≠ 0)
    (nu : u ≠ 0) (ne : X ≠ Y) (eq : tidal v X = tidal w Y) :
    quad v u X ≠ quad w u Y := by
  intro same
  have e : response (tidal v X) (inv X) u = response (tidal v X) (inv Y) u := by
    rw [response_eq nx,eq,response_eq ny,same]
  have mem : tidal v X ∈ V := by
    rw [tidal_eq]
    exact V.sub_mem (V.smul_mem _ hv) (V.smul_mem _ hx)
  have ni : inv X ≠ inv Y := fun h => ne
    ((inv_twice nx).symm.trans ((congrArg inv h).trans (inv_twice ny)))
  rcases le_total ‖inv X‖ ‖inv Y‖ with le|le
  · exact separate dim (V.smul_mem _ hx) (V.smul_mem _ hy) mem hu
      (inv_ne nx) (inv_ne ny) (action_ne nx nv) nu ni le e
  exact separate dim (V.smul_mem _ hy) (V.smul_mem _ hx) mem hu
    (inv_ne ny) (inv_ne nx) (action_ne nx nv) nu ni.symm le e.symm

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
