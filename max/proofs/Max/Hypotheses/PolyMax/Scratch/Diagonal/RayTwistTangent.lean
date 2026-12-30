import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistSystem
import Max.Hypotheses.PolyMax.SignSpread.FoldTangent

/-! # The cubic of a regular augmented ray solution

Freeze the sites, strengths and two target slopes. To lift the right hand
side with the last row equal to the kernel vector, the time increment must
vanish. Its spatial increment is then axial, so the cubic is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistTangent

open Electrostatics Challenge RaySurface RayAngle RayTwistFrame
open Resolution.BranchCuspImplicit
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {z : Path.P n} {a : Plane} {x v : Space} {t : ℝ}

abbrev fixed (z : Path.P n) (a : Plane) (s : Folds.State) :=
  RayTwistSystem.system ((z,a),s)

theorem derivative (h : Frame z a t x v) (r : ℝ) (w b : Space) :
    fderiv ℝ (fixed z a) (t,x,v) (r,w,b) =
      (2*⟪v,b⟫,J z.1 z.2 x w - r • dir a,H z.1 z.2 x w v + J z.1 z.2 x b) := by
  let g (s : ℝ) := x+s • w
  let j (s : ℝ) := v+s • b
  let l (s : ℝ) := t+s*r
  have x0 : g 0 = x := by simp [g]
  have v0 : j 0 = v := by simp [j]
  have l0 : l 0 = t := by simp [l]
  have da : HasDerivAt g w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have db : HasDerivAt j b 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add v)
  have dr : HasDerivAt l r 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add t)
  have one : HasDerivAt (fun s => ‖j s‖^2-1) (2*⟪v,b⟫) 0 := by
    simpa only [v0] using db.norm_sq.sub_const 1
  have two := (hasStrictFDerivAt_field (q := z.2) h.off).hasFDerivAt
  have f := ((show HasFDerivAt _ _ (g 0) by rw [x0]; exact two).comp_hasDerivAt 0 da).sub
    (dr.smul_const (dir a))
  have three := SignSpread.FoldTangent.along h.off z.2 x0 da db
  rw [v0] at three
  have c := dr.prodMk (da.prodMk db)
  have d : DifferentiableAt ℝ (fixed z a) (t,x,v) :=
    ((RayTwistSystem.smooth h.off a t v).differentiableAt one_ne_zero).comp (t,x,v)
      (hasFDerivAt_prodMk_right (z,a) (t,x,v)).differentiableAt
  have e := (show HasFDerivAt (fixed z a) (fderiv ℝ (fixed z a) (t,x,v)) (l 0,g 0,j 0) by
    rw [x0,v0,l0]; exact d.hasFDerivAt).comp_hasDerivAt 0 c
  rw [J,fderiv_field h.off]
  exact e.unique (one.prodMk (f.prodMk three))

theorem ordinary (h : Frame z a t x v)
    (onto : Function.Surjective (fderiv ℝ (fixed z a) (t,x,v))) :
    RayMomentAxis.Ordinary z.1 z.2 x v := by
  obtain ⟨⟨s,w,b⟩,eq⟩ := onto (0,0,v)
  rw [derivative h,Prod.mk.injEq,Prod.mk.injEq] at eq
  have u := congrArg (fun u : Space => ⟪u,v⟫) eq.2.1
  rw [inner_sub_left,normal h,real_inner_smul_left,inner_zero_left] at u
  have zero : s = 0 :=
    (mul_eq_zero.mp (by linarith only [u] : s*⟪dir a,v⟫ = 0)).resolve_right (against h)
  obtain ⟨r,rfl⟩ := parallel h (show J z.1 z.2 x w = 0 by simpa [zero] using eq.2.1)
  have k := congrArg (fun u : Space => ⟪u,v⟫) eq.2.2
  rw [inner_add_left,normal h,map_smul,_root_.smul_apply,real_inner_smul_left,
    real_inner_self_eq_norm_sq,h.unit,real_inner_comm v _] at k
  refine ⟨h.off,⟨h.unit,h.kill⟩,live h,abs_pos.mpr ?_⟩
  intro bad
  simp [bad] at k

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistTangent
