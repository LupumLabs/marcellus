import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistAtom
import Max.Hypotheses.PolyMax.Challenge.Folds.Dual

/-! # A Jacobian test along one physical variation

The variation of sites and strengths depends on the tested point
and direction. No independence of the charges or positions is
assumed. Even the identity of the original numbers of active labels
and distinct sites is unnecessary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistArray

open Electrostatics Challenge Challenge.Folds RayTwistAtom Finset
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {z : Path.P n} {x v : Space}

def path (z : Path.P n) (x v : Space) (s : ℝ) : Path.P n :=
  (fun i => x - move (x-z.1 i) v s,fun i => z.2 i * scale (x-z.1 i) v s)

theorem initial (off : ∀ i, x ≠ z.1 i) (v : Space) : path z x v 0 = z := by
  apply Prod.ext
  · funext i
    simp [path,base]
  funext i
  simp [path,start (sub_ne_zero.mpr (off i))]

theorem smooth (off : ∀ i, x ≠ z.1 i) (v : Space) :
    DifferentiableAt ℝ (path z x v) 0 := by
  refine DifferentiableAt.prodMk (differentiableAt_pi.mpr fun i => ?_)
    (differentiableAt_pi.mpr fun i => ?_)
  · unfold move
    fun_prop
  exact (RayTwistAtom.smooth (sub_ne_zero.mpr (off i)) v).const_mul (z.2 i)

theorem rate (off : ∀ i, x ≠ z.1 i) (unit : ‖v‖ = 1) :
    HasDerivAt (fun s =>
      ⟪jacobian (path z x v s).1 (path z x v s).2 x v,v⟫)
        (-4*⟪field z.1 z.2 x,v⟫) 0 := by
  have eq (s : ℝ) : ⟪jacobian (path z x v s).1 (path z x v s).2 x v,v⟫ =
      ∑ i, z.2 i * (scale (x-z.1 i) v s * ⟪action (move (x-z.1 i) v s) v,v⟫) := by
    rw [jacobian_scalar]
    simp only [path,sub_sub_cancel,mul_assoc]
  simp only [eq,field_scalar,mul_sum]
  refine HasDerivAt.fun_sum (u := univ) (A := fun i s =>
    z.2 i * (scale (x-z.1 i) v s * ⟪action (move (x-z.1 i) v s) v,v⟫)) fun i _ => ?_
  rw [mul_left_comm]
  exact (derivative (sub_ne_zero.mpr (off i)) unit).const_mul (z.2 i)

theorem detects (off : ∀ i, x ≠ z.1 i) (unit : ‖v‖ = 1)
    (hit : ⟪field z.1 z.2 x,v⟫ ≠ 0)
    (flat : Flat (fun a : Path.P n => ⟪jacobian a.1 a.2 x v,v⟫) z) : False :=
  mul_ne_zero (by norm_num) hit ((rate off unit).unique
    (flat (path z x v) (initial off v) (smooth off v)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistArray
