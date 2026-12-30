import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleCritical
import Max.Hypotheses.PolyMax.Resolution.BranchMoment
import Max.Hypotheses.PolyMax.SignSpread.FoldAcceleration

/-! # Axial curvature of the transverse four-source example

Both moving sites lie on the equator of the kernel axis. The two
exterior sites have cancelling axial Jacobians and leave a strictly
negative axial second derivative. We evaluate the physical derivative,
holding both the positions and the strengths fixed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleAxis

open Electrostatics RayDipoleSites RayDipoleCritical Resolution.BranchMoment
open SignSpread Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {a u : ℝ}

theorem unit : ‖axis‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num [axis,Matrix.cons_val_two]

theorem third (v : Space) : ⟪axis,v⟫ = v 2 := by
  norm_num [axis,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]

theorem evaluate (h : Shape a u) :
    moment (sites a u) (charges u) 0 axis axis = -3*u/524288 := by
  rw [axial _ _ _ unit,Fin.sum_univ_four]
  simp only [RayDipoleSites.length h,real_inner_comm axis,NormedSpace.normalize,
    ← dist_eq_norm]
  norm_num [sites,charges,axis,radii,PiLp.inner_apply,Fin.sum_univ_three,
    Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem physical {n : ℕ} {p : Fin n → Space} (off : ∀ i, (0:Space) ≠ p i)
    (q : Fin n → ℝ) (v : Space) :
    FoldDetRate.cubic p q 0 v = moment p q 0 v v := by
  have line : HasDerivAt (fun s : ℝ => (0:Space) + s • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (0:Space))
  have at0 : ∀ i, (0:Space) + (0:ℝ) • v ≠ p i := by simpa
  have d := (FoldDetRate.smooth at0 q).hasFDerivAt.comp_hasDerivAt 0 line
  have e := (hasDerivAt_const (0:ℝ) v).inner ℝ (d.clm_apply (hasDerivAt_const 0 v))
  have f := second at0 q v
  have eq : (fun s : ℝ => ⟪v,fderiv ℝ (field p q) (0 + s • v) v⟫) =ᶠ[𝓝 0]
      (fun s => first p q (0 + s • v) v v) := by
    have near : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, (0:Space) + s • v ≠ p i :=
      eventually_all.mpr fun i => line.continuousAt.eventually_ne (at0 i)
    filter_upwards [near] with s hs using (first_eq hs q v v).symm
  simpa [FoldDetRate.cubic] using (e.unique (f.congr_of_eventuallyEq eq))

theorem curvature (h : Shape a u) :
    (fderiv ℝ (fderiv ℝ (field (sites a u) (charges u))) 0 axis axis) 2 =
      -3*u/524288 := by
  rw [← third]
  exact (physical (away h) _ _).trans (evaluate h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleAxis
