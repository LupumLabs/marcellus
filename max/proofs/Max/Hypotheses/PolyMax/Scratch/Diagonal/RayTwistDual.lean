import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistFrame

/-! # Testing the three rows of the augmented equations

A free target variation detects the field multiplier. A unit-vector
variation tests normalization and leaves a single kernel multiplier.
The latter is then tested by the physical source variation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistDual

open Electrostatics Challenge Challenge.Folds RaySurface RayAngle RayTwistFrame
open Resolution.BranchCuspImplicit Filter Topology

open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {z : Path.P n} {a : Plane} {x v A B : Space} {t c : ℝ}

theorem target (h : Frame z a t x v)
    (flat : Flat (fun w : Space => ⟪field z.1 z.2 x - w 0 • dir (angle w),A⟫)
      (field z.1 z.2 x)) : A = 0 := by
  let f (s : ℝ) := field z.1 z.2 x + s • A
  have df : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have eq : f 0 = field z.1 z.2 x := by simp [f]
  have nz : f 0 0 ≠ 0 := by simpa [eq,h.hit,dir] using h.pos.ne'
  have cont : ContinuousAt (fun s => f s 0) 0 :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.comp df.continuousAt
  have adjust : (fun s : ℝ => s * (-⟪A,A⟫)) =ᶠ[𝓝 0]
      (fun w : Space => ⟪field z.1 z.2 x - w 0 • dir (angle w),A⟫) ∘ f := by
    filter_upwards [cont.eventually_ne nz] with s hs
    rw [Function.comp_apply,← recover (y := f s) hs]
    simp [f,real_inner_smul_left]
  have zero := (flat f eq df).congr_of_eventuallyEq adjust
  have e := ((hasDerivAt_id' (0:ℝ)).mul_const (-⟪A,A⟫)).unique zero
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by simpa using e)

theorem kernel (h : Frame z a t x v)
    (flat : Flat (fun u : Space =>
      c*(‖u‖^2-1) + ⟪J z.1 z.2 x u,B⟫) v) : c = 0 ∧ J z.1 z.2 x B = 0 := by
  let D := J z.1 z.2 x
  have eq (w : Space) : c*(2*⟪v,w⟫) + ⟪D w,B⟫ = 0 := by
    let f (s : ℝ) := v + s • w
    have df : HasDerivAt f w 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
    have norm := (df.norm_sq.sub_const 1).const_mul c
    have form := (D.hasFDerivAt.comp_hasDerivAt 0 df).inner ℝ (hasDerivAt_const 0 B)
    have st : f 0 = v := by simp [f]
    simpa only [st,inner_zero_right,zero_add] using
      (norm.add form).unique (flat f st df.differentiableAt)
  have zero : c = 0 := by
    have e := eq v
    rw [show D v = 0 from h.kill,inner_zero_left,real_inner_self_eq_norm_sq,h.unit] at e
    linarith only [e]
  refine ⟨zero,?_⟩
  have u := eq (D B)
  rw [zero,zero_mul,zero_add] at u
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp
    ((symmetric_fderiv_field h.off z.2 (D B) B).symm.trans u)

theorem sites (h : Frame z a t x v) (kill : J z.1 z.2 x B = 0)
    (flat : Flat (fun w : Path.P n => ⟪jacobian w.1 w.2 x v,B⟫) z) : B = 0 := by
  obtain ⟨k,rfl⟩ := parallel h kill
  have rate := RayTwistArray.rate h.off h.unit
  have still := flat (RayTwistArray.path z x v) (RayTwistArray.initial h.off v)
    (RayTwistArray.smooth h.off v)
  simp only [Function.comp_def,real_inner_smul_right] at still
  have e := (rate.const_mul k).unique still
  rw [(mul_eq_zero.mp e).resolve_right (mul_ne_zero (by norm_num) (moves h)),zero_smul]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistDual
