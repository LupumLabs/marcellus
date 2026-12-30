import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistArray
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentAxis
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPanels

/-! # The linear algebra of a transverse ray

At a normalized nonzero target the two consequences of the rank-one
augmentation are a one-dimensional kernel and nonzero pairing of its
unit vector with the field. Neither conclusion needs a cubic hypothesis.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistFrame

open Electrostatics Challenge RayTransverse RaySurface RayAngle RayNormal
open Resolution.BranchCuspImplicit
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {z : Path.P n} {a : Plane} {x v w : Space} {t : ℝ}

structure Frame (z : Path.P n) (a : Plane) (t : ℝ) (x v : Space) : Prop where
  off : ∀ i, x ≠ z.1 i
  pos : 0 < t
  hit : field z.1 z.2 x = t • dir a
  unit : ‖v‖ = 1
  kill : J z.1 z.2 x v = 0
  transverse : Transverse z.1 z.2 (dir a) x

theorem live (h : Frame z a t x v) : 0 < ‖J z.1 z.2 x‖ := by
  apply norm_pos_iff.mpr
  intro eq
  obtain ⟨L,_,onto⟩ := h.transverse
  obtain ⟨y,hy⟩ := onto !₂[0,1,0]
  change J z.1 z.2 x y + L y • dir a = _ at hy
  rw [eq,_root_.zero_apply,zero_add] at hy
  have zero := congrArg (fun u : Space => u 0) hy
  have one := congrArg (fun u : Space => u 1) hy
  simp [dir] at zero
  simp [zero] at one

theorem normal (h : Frame z a t x v) (w : Space) : ⟪J z.1 z.2 x w,v⟫ = 0 := by
  have sym := symmetric_fderiv_field h.off z.2 w v
  exact sym.trans (by rw [show fderiv ℝ (field z.1 z.2) x v = 0 from h.kill,inner_zero_right])

theorem against (h : Frame z a t x v) : ⟪dir a,v⟫ ≠ 0 := by
  intro eq
  obtain ⟨L,_,onto⟩ := h.transverse
  obtain ⟨y,hy⟩ := onto v
  change J z.1 z.2 x y + L y • dir a = v at hy
  have test := congrArg (fun u : Space => ⟪u,v⟫) hy
  rw [inner_add_left,normal h,real_inner_smul_left,eq,real_inner_self_eq_norm_sq,h.unit] at test
  norm_num at test

theorem moves (h : Frame z a t x v) : ⟪field z.1 z.2 x,v⟫ ≠ 0 := by
  rw [h.hit,real_inner_smul_left]
  exact mul_ne_zero h.pos.ne' (against h)

theorem parallel (h : Frame z a t x v) (hw : J z.1 z.2 x w = 0) : ∃ r : ℝ, w = r • v := by
  obtain ⟨L,inj,_⟩ := h.transverse
  have nz : L v ≠ 0 := by
    intro zero
    have e : v = 0 := inj (by
      rw [map_zero]
      change J z.1 z.2 x v + L v • dir a = 0
      rw [h.kill,zero,zero_smul,add_zero])
    exact zero_ne_one ((norm_zero (E := Space)).symm.trans (e ▸ h.unit))
  refine ⟨L w / L v,inj ?_⟩
  change J z.1 z.2 x w + L w • dir a =
    J z.1 z.2 x (_ • v) + L (_ • v) • dir a
  rw [hw,map_smul,map_smul,h.kill,smul_zero,smul_eq_mul,div_mul_cancel₀ _ nz]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistFrame
