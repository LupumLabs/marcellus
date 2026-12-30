import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Field

/-! # Dipole coincidence for parallel axes -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Submodule ℝ Space} {v X Y : Space}

private theorem quadratic (hx : X ≠ 0) (v : Space) :
    2 * ‖v‖^2 = (‖X‖^3)^2 * ‖tidal v X‖^2 + ‖X‖^3 * ⟪v,tidal v X⟫ := by
  have dot : ⟪v,action X v⟫ = ‖X‖^3 * ‖action X v‖^2 - 6 * ‖X‖ * dipole X v^2 := by
    conv_lhs => lhs; rw [action_recover hx v]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,action_radial hx,
      real_inner_self_eq_norm_sq]
    ring
  rw [tidal,dot]
  linear_combination 2 * action_norm hx v

private theorem length (hx : X ≠ 0) (hy : Y ≠ 0) (nv : v ≠ 0)
    (eq : tidal v X = tidal v Y) : ‖X‖ = ‖Y‖ := by
  have hx' := quadratic hx v
  have hy' := quadratic hy v
  rw [eq] at hx'
  have h : (‖X‖^3 - ‖Y‖^3) * (2 * ‖v‖^2 + ‖X‖^3 * ‖Y‖^3 * ‖tidal v Y‖^2) = 0 := by
    linear_combination ‖X‖^3 * hy' - ‖Y‖^3 * hx'
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective e

theorem parallel (dim : Module.finrank ℝ V ≤ 2) (hx : X ∈ V) (hy : Y ∈ V) (hv : v ∈ V)
    (nx : X ≠ 0) (ny : Y ≠ 0) (nv : v ≠ 0) (eq : tidal v X = tidal v Y) :
    Y = X ∨ Y = -X := by
  have r := length nx ny nv eq
  have h : ⟪X,v⟫ • X = ⟪Y,v⟫ • Y := by
    rw [tidal_eq,tidal_eq,r,sub_right_inj] at eq
    apply (smul_right_inj (by positivity : (3 : ℝ)/‖Y‖^5 ≠ 0)).mp
    rw [smul_smul,smul_smul]
    simpa only [div_mul_eq_mul_div] using eq
  have dx := congrArg (fun Z => ⟪Z,X⟫) h
  have dy := congrArg (fun Z => ⟪Z,Y⟫) h
  simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,r,real_inner_comm X Y] at dx dy
  have gr := gram dim hx hy hv
  rw [r] at gr
  have eq' : ‖Y‖^4 = ⟪X,Y⟫^2 := by
    apply mul_right_cancel₀ (by positivity : ‖v‖^2 ≠ 0)
    linear_combination gr + ⟪X,v⟫ * dx - ⟪Y,v⟫ * dy
  rw [show ‖Y‖^4 = (‖Y‖^2)^2 by ring] at eq'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq' with e | e
  · left
    apply sub_eq_zero.mp
    rw [← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,r,real_inner_comm X Y]
    linarith
  · right
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← norm_eq_zero,← sq_eq_zero_iff,norm_add_sq_real,r,real_inner_comm X Y]
    linarith

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
