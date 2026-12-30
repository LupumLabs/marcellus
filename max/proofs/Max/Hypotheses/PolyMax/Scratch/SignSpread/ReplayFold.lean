import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayDifferential

/-! # Invertibility of the augmented system at the test event

Project the force row onto the critical axis to fix the charge.
The spatial variation is then axial. Its effect in the Jacobian row
is nonzero along this same axis, forcing it to vanish. Normalization
removes the final variation of the kernel representative.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayFold

open Electrostatics Challenge Folds ReplaySites ReplayKernel ReplayDifferential

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {u t : ℝ}

theorem direction (h : u+t = 1) {d : ℝ} {x v : Space}
    (eq : D u t (d,x,v) = 0) : d = 0 ∧ x = x 0 • axis := by
  have crit := critical h
  have force0 := system_force (smooth u) crit.root.1 axis (d,x,v)
  change forcePart (D u t (d,x,v)) =
    fderiv ℝ (Folds.force (Prepared.line p (q u) 0)) (t,point 0) (d,x) at force0
  rw [eq,map_zero] at force0
  have pr := PolarRegular.projection crit d x
  rw [← force0,inner_zero_left,ReplayKernel.ray] at pr
  have a : d = 0 := by linarith
  rw [a,force_fixed (smooth u) crit.root.1,line,h] at force0
  exact ⟨a,horizontal _ force0.symm⟩

theorem trivial (h : u+t = 1) (w : Folds.State) (eq : D u t w = 0) : w = 0 := by
  obtain ⟨d,x,v⟩ := w
  obtain ⟨rfl,hx⟩ := direction h eq
  have split : ((0:ℝ),x,v) = x 0 • ((0:ℝ),axis,(0:Space)) + ((0:ℝ),(0:Space),v) := by
    simp [Prod.smul_mk,Prod.mk_add_mk,hx.symm]
  rw [split,map_add,map_smul,spatial h,kernel h,Prod.smul_mk,Prod.smul_mk,Prod.mk_add_mk,
    Prod.mk_add_mk] at eq
  have norm0 := congrArg Prod.fst eq
  have sum0 := congrArg (fun s : Folds.State => s.2.2) eq
  change x 0 • ((18:ℝ) • axis) + jacobian p (q 1) (point 0) v = 0 at sum0
  have along := congrArg (fun z : Space => z 0) sum0
  rw [fixed] at along
  norm_num [axis,point] at along norm0
  have b : x 0 = 0 := by linarith
  have c : v 0 = 0 := by linarith
  rw [b,zero_smul,zero_add] at sum0
  rw [hx,horizontal v sum0,b,c,zero_smul]
  rfl

theorem fold (h : u+t = 1) :
    Fold (Prepared.line p (q u) 0) t (point 0) axis := by
  have inj : Function.Injective (D u t) := by
    intro x y e
    exact sub_eq_zero.mp (trivial h (x-y) (by rw [map_sub,e,sub_self]))
  exact ⟨inj,(LinearMap.injective_iff_surjective (f := (D u t).toLinearMap)).mp inj⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayFold
