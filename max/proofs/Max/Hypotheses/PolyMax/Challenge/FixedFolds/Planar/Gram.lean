import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Two planar norm identities -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Submodule ℝ Space} {X Y u : Space}

theorem gram (dim : Module.finrank ℝ V ≤ 2) (hx : X ∈ V) (hy : Y ∈ V) (hu : u ∈ V) :
    ‖X‖^2 * ‖Y‖^2 * ‖u‖^2 + 2 * ⟪X,Y⟫ * ⟪X,u⟫ * ⟪Y,u⟫ =
      ‖X‖^2 * ⟪Y,u⟫^2 + ‖Y‖^2 * ⟪X,u⟫^2 + ‖u‖^2 * ⟪X,Y⟫^2 := by
  let f : Fin 3 → V := ![⟨X,hx⟩,⟨Y,hy⟩,⟨u,hu⟩]
  have h : (Matrix.gram ℝ f).det = 0 := by
    by_contra ne
    have le := (Matrix.linearIndependent_of_det_gram_ne_zero ne).fintype_card_le_finrank
    rw [Fintype.card_fin] at le
    omega
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.gram_apply,show f 0 = ⟨X,hx⟩ from rfl,show f 1 = ⟨Y,hy⟩ from rfl,
    show f 2 = ⟨u,hu⟩ from rfl,Submodule.coe_inner,real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm X Y,real_inner_comm X u,real_inner_comm Y u] at h
  linarith only [h]

def principal (X Y u : Space) := ⟪X,u⟫ • Y + ⟪Y,u⟫ • X - ⟪X,Y⟫ • u

theorem principal_norm (dim : Module.finrank ℝ V ≤ 2) (hx : X ∈ V) (hy : Y ∈ V) (hu : u ∈ V) :
    ‖principal X Y u‖ = ‖X‖ * ‖Y‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [principal,norm_sub_sq_real,norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right,inner_add_left,real_inner_comm X Y]
  linarith only [gram dim hx hy hu]

def radial (X u : Space) := (⟪X,u⟫/‖X‖^2) • X

theorem remainder_le (nx : X ≠ 0) (u : Space) : ‖u - radial X u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [radial,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm X u]
  field_simp
  nlinarith [sq_nonneg ⟪X,u⟫]

theorem chord (dim : Module.finrank ℝ V ≤ 2) (hx : X ∈ V) (hy : Y ∈ V) (hu : u ∈ V)
    (nx : X ≠ 0) (ny : Y ≠ 0) (nu : u ≠ 0) (ne : X ≠ Y) (le : ‖X‖ ≤ ‖Y‖) :
    ‖X‖ * ‖radial X u - radial Y u‖ < ‖X-Y‖ * ‖u‖ := by
  have h : ⟪X,Y⟫ < ‖Y‖^2 := by
    have nz := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    rw [norm_sub_sq_real] at nz
    nlinarith [norm_nonneg X]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,radial,radial,norm_sub_sq_real,norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]
  have pos : 0 < ‖u‖^2 * (‖Y‖^2-⟪X,Y⟫)^2 := by
    have h' := sub_pos.mpr h
    positivity
  field_simp
  linarith only [pos,gram dim hx hy hu]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
