import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayKernel

/-! # Two columns of the augmented differential

The field row handles the changing charge and transverse displacement.
The remaining equations below concern displacement along the kernel
and variation of its normalized representative.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayDifferential

open Electrostatics Challenge Folds ReplaySites ReplayKernel

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {u t : ℝ}

def D (u t : ℝ) := fderiv ℝ (system (Prepared.line p (q u) 0)) (t,point 0,axis)

theorem smooth (u : ℝ) : ContDiff ℝ 1 (Prepared.line p (q u) 0) :=
  contDiff_const.add (Generic.smooth _)

theorem df (h : u+t = 1) :
    HasFDerivAt (system (Prepared.line p (q u) 0)) (D u t) (t,point 0,axis) :=
  ((smooth_system (s := (t,point 0,axis)) (smooth u) (critical h).root.1).differentiableAt
    one_ne_zero).hasFDerivAt

theorem spatial (h : u+t = 1) : D u t (0,axis,0) = (0,0,(18:ℝ) • axis) := by
  have c : HasDerivAt (fun s => (t,point s,axis)) (0,axis,0) 0 :=
    (hasDerivAt_const _ _).prodMk (dp.prodMk (hasDerivAt_const _ _))
  have field' : HasDerivAt (fun s => field p (q 1) (point s)) 0 0 := by
    have ha := (hasStrictFDerivAt_field (q := q 1) (off near.self_of_nhds)).hasFDerivAt
    have a := ha.comp_hasDerivAt 0 dp
    rw [ker] at a
    exact a
  have e : HasDerivAt (fun s => system (Prepared.line p (q u) 0) (t,point s,axis))
      (0,0,(18:ℝ) • axis) 0 := by
    simp only [system,Folds.test,line,h]
    exact (hasDerivAt_const _ _).prodMk (field'.prodMk dj)
  have a := (df h).comp_hasDerivAt 0 c
  exact a.unique e

theorem kernel (h : u+t = 1) (v : Space) :
    D u t (0,0,v) = (2 * v 0,0,jacobian p (q 1) (point 0) v) := by
  let a : ℝ → Space := fun z => axis + z • v
  have hz : a 0 = axis := by simp [a]
  have da : HasDerivAt a v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add axis)
  have c : HasDerivAt (fun s => (t,point 0,a s)) (0,0,v) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk da)
  have d : HasDerivAt (fun s => ‖a s‖^2 - 1) (2 * v 0) 0 := by
    simpa only [hz,ReplayKernel.inner] using da.norm_sq.sub_const 1
  have e : HasDerivAt (fun s => system (Prepared.line p (q u) 0) (t,point 0,a s))
      (2*v 0,0,jacobian p (q 1) (point 0) v) 0 := by
    simp only [system,Folds.test,line,h]
    exact d.prodMk ((hasDerivAt_const _ _).prodMk
      ((jacobian p (q 1) (point 0)).hasFDerivAt.comp_hasDerivAt 0 da))
  have der := df h
  rw [← hz] at der
  have a' := der.comp_hasDerivAt 0 c
  exact a'.unique e

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayDifferential
