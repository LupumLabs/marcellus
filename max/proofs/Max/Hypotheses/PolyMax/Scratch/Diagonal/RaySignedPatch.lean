import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedList
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairRefusal

/-! # Bounded nonzero Jacobian on the six-site test patch

At exact coincidence the operator is independent of the diverging
charge. Choose one neighborhood of the spatial origin at the limit,
then a perturbation tolerance for each strength. The uniform conclusion
allows every actual observation in that neighborhood.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPatch

open Electrostatics RayPairSplit RayPairSample RayExposeExtend RayBiasSites
open Resolution.BranchCuspImplicit Filter Topology Metric
set_option autoImplicit false
noncomputable section

variable {A t u r : ℝ} {x : Space}

theorem baseline : 1 < ‖J sites (charges 0) 0‖ ∧ ‖J sites (charges 0) 0‖ < 32 := by
  have n : ‖sites 0‖ = 1 := by rw [← dist_zero_left,radius]; rfl
  have eq : J sites (charges 0) 0 (sites 0) = (-3:ℝ) • sites 0 := by
    rw [J,matrix]
    ext i
    fin_cases i <;> norm_num [sites]
  have lo := (J sites (charges 0) 0).le_opNorm (sites 0)
  rw [eq,norm_smul,Real.norm_eq_abs,n] at lo
  refine ⟨by norm_num at lo; linarith only [lo],lt_of_le_of_lt ?_
    (show (12:ℝ) < 32 by norm_num)⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro v hv
  rw [J,fderiv_field RayBiasSites.off]
  apply (Conditioned.WeakSite.jacobian_bound _ RayBiasSites.off _).trans
  rw [hv,Conditioned.slope,Fin.sum_univ_five]
  simp only [radius]
  norm_num [charges,radii,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]

def Good (p : Fin 6 → Space) (q : Fin 6 → ℝ) (x : Space) :=
  1 < ‖J p q x‖ ∧ ‖J p q x‖ < 32

theorem center :
    ∃ r > 0, r ≤ 1/2 ∧ ∀ x ∈ closedBall (0:Space) r,
      ∀ A : ℝ, Good (P 0) (Q A 0 0) x := by
  have c : ContinuousAt (fun x => ‖J sites (charges 0) x‖) 0 :=
    ((RayPairSample.jac RayBiasSites.off (charges 0)).comp
      (f := fun x => ((sites,charges 0),x)) (continuousAt_const.prodMk continuousAt_id)).norm
  have pass := (c.eventually (lt_mem_nhds baseline.1)).and
    (c.eventually (gt_mem_nhds baseline.2))
  obtain ⟨r,rp,h⟩ := nhds_basis_closedBall.mem_iff.mp pass
  refine ⟨min r (1/2),by positivity,min_le_right ..,fun x hx A => ?_⟩
  rw [Good,J,identical]
  exact h (closedBall_subset_closedBall (min_le_left ..) hx)

theorem common :
    ∃ r > 0, ∀ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ x : Space, ‖x‖ < r → Good (P u) (Q A t u) x := by
  obtain ⟨r,rp,rh,ok⟩ := center
  refine ⟨r,rp,fun A => ?_⟩
  apply transfer (V := fun a => ∀ x : Space, ‖x‖ < r → Good a.1 a.2 x)
  have all : ∀ᶠ a in 𝓝 (data A 0 0), ∀ x ∈ closedBall (0:Space) r, Good a.1 a.2 x := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x hx
    have d := (RayPairSample.jac (RayPairQuiet.off
      (closedBall_subset_closedBall rh hx)) (Q A 0 0)).norm
    exact (d.eventually (lt_mem_nhds (ok x hx A).1)).and
      (d.eventually (gt_mem_nhds (ok x hx A).2))
  exact all.mono fun _ h x hx => h x (by rw [mem_closedBall,dist_zero_right]; exact hx.le)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPatch
