import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquatorMixed

/-! # Radial derivative of the kernel cubic

Differentiate the axial second derivative while moving the observation
along an arbitrary vector v. This is the cubic tested on the critical
direction of the corresponding dipole. The two contractions with v
combine into the radial component and a single mixed Jacobian entry.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquatorCubic

open RayEquatorMixed Resolution.BranchCuspKernel RayExposeChord Filter Topology
open scoped RealInnerProductSpace Resolution.BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {x e : Space}

def value (e z : Space) := 15 * ⟪z,e⟫^3 / ‖z‖^7 - 9 * ⟪z,e⟫ / ‖z‖^5

theorem axial (he : ‖e‖ = 1) (hx : x ≠ 0) : ⟪e,B x e e⟫ = value e x := by
  rw [diagonal hx,Resolution.BranchMoment.angular,NormedSpace.normalize,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm e x,real_inner_self_eq_norm_sq,he,value,
    real_inner_comm x e]
  have xp := norm_pos_iff.mpr hx
  field_simp
  ring

theorem slope (hx : ‖x‖ = 1) (v e : Space) :
    HasDerivAt (fun t : ℝ => value e (x+t • v))
      ((45 * ⟪x,e⟫^2 - 9)*⟪v,e⟫ + (45 * ⟪x,e⟫ - 105 * ⟪x,e⟫^3)*⟪x,v⟫) 0 := by
  have dp := path x v 0
  have nz : ‖x + (0:ℝ) • v‖ ≠ 0 := by simp [hx]
  have r := dp.norm_sq.sqrt (pow_ne_zero 2 nz)
  simp only [Real.sqrt_sq (norm_nonneg _)] at r
  have l := dp.inner ℝ (hasDerivAt_const 0 e)
  have a := ((l.fun_pow 3).const_mul 15).fun_div (r.fun_pow 7) (pow_ne_zero _ nz)
  have b := (l.const_mul 9).fun_div (r.fun_pow 5) (pow_ne_zero _ nz)
  apply (a.sub b).congr_deriv
  simp only [zero_smul,add_zero,hx,inner_zero_right]
  ring

theorem derivative (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (v : Space) :
    ⟪e,D x v e e⟫ =
      (45 * ⟪x,e⟫^2 - 9)*⟪v,e⟫ + (45 * ⟪x,e⟫ - 105 * ⟪x,e⟫^3)*⟪x,v⟫ := by
  have ne : x + (0 : ℝ) • v ≠ 0 :=
    norm_pos_iff.mp (by simp [hx])
  have h := (radial.smooth _ ne).fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 (path x v 0)
  have c := hasDerivAt_const (0:ℝ) e
  have j := c.inner ℝ ((h.clm_apply c).clm_apply c)
  have eq : (fun t : ℝ => ⟪e,B (x+t • v) e e⟫) =ᶠ[𝓝 0]
      (fun t => value e (x+t • v)) := by
    filter_upwards [(path x v 0).continuousAt.eventually_ne ne] with t away
    exact axial he away
  have real : HasDerivAt (fun t : ℝ => ⟪e,B (x+t • v) e e⟫) ⟪e,D x v e e⟫ 0 := by
    simpa only [Function.comp_def,inner_zero_left,map_zero,zero_smul,add_zero,zero_add,D,B,L]
      using j
  exact real.unique ((slope hx v e).congr_of_eventuallyEq eq)

theorem formula (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (v : Space) :
    ⟪e,D x v e e⟫ = 6*⟪x,e⟫*(3+5*⟪x,e⟫^2)*⟪x,v⟫ +
      (3-15*⟪x,e⟫^2)*⟪x,B x v e⟫ := by
  rw [derivative hx he,mixed hx,real_inner_self_eq_norm_sq,hx]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquatorCubic
