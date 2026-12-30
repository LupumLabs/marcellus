import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayPair

/-! # Kernel and transverse directions at the rational critical point

The left and right kernels agree. The varying charge has projection
−1 onto the kernel, and varying position along that kernel changes its
Jacobian image by 18 times the same vector.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayKernel

open Electrostatics Challenge Folds ReplaySites ReplayAxis ReplayCalculus

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

attribute [local simp] Matrix.cons_val_two

variable {u t : ℝ}

theorem inner (v : Space) : ⟪axis,v⟫ = v 0 := by
  simp [axis,point,PiLp.inner_apply,Fin.sum_univ_three]

theorem norm : ‖axis‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq,inner]; rfl

theorem fixed (v : Space) :
    jacobian p (q 1) (point 0) v = !₂[0,-9 * v 1,9 * v 2] := by
  rw [derivative near.self_of_nhds,center.2.1,center.2.2.1,center.2.2.2,zero_mul]

theorem horizontal (v : Space) (h : jacobian p (q 1) (point 0) v = 0) :
    v = v 0 • axis := by
  rw [fixed] at h
  have a := congrArg (fun z : Space => z 1) h
  have b := congrArg (fun z : Space => z 2) h
  norm_num at a b
  ext j
  fin_cases j <;> simp [axis,point,a,b]

theorem ker : jacobian p (q 1) (point 0) axis = 0 := by
  rw [fixed]
  ext j
  fin_cases j <;> norm_num [axis,point]

theorem critical (h : u+t = 1) :
    Critical (Prepared.line p (q u) 0 t) (point 0) axis := by
  rw [line,h]
  exact ⟨by simpa only [center.1] using root near.self_of_nhds,norm,ker⟩

theorem ray : ⟪Polar.ray p 0 (point 0),axis⟫ = -1 := by
  rw [real_inner_comm,inner,Polar.ray,distance near.self_of_nhds]
  norm_num [p,gaps,point]

theorem dp : HasDerivAt point axis 0 := by
  simpa only [funext vector,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const axis)

theorem dj :
    HasDerivAt (fun s => jacobian p (q 1) (point s) axis) ((18:ℝ) • axis) 0 := by
  have d := (ReplayCalculus.slope (hasDerivAt_const (0:ℝ) (1:ℝ)) rfl).smul_const axis
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [near] with s hs
  rw [derivative hs]
  ext j
  fin_cases j <;> norm_num [axis,point]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayKernel
