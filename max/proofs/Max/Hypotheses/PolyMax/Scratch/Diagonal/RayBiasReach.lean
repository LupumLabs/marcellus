import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasSites
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasShield

/-! # The five-source family loses a fixed start in a small ball

Every compact family of directions in the positive axial halfspace
works simultaneously. The radius can be fixed before selecting the
perturbation. The sample consists of one actual regular zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasReach

open Electrostatics RayDipoleCritical RayTransverse RayBiasShield RayBiasSites
open RayAngle RaySurface RayDirection Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {d : Space} {R η : ℝ}

theorem transverse (up : 0 < d 2) : Transverse sites (charges 0) d 0 := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj 2
  let D := fderiv ℝ (field sites (charges 0)) 0 + L.smulRight d
  have val (v : Space) : D v = !₂[-3*v 0,3*v 1,0] + v 2 • d := by
    change fderiv ℝ (field sites (charges 0)) 0 v + v 2 • d = _
    rw [RayBiasSites.matrix]
    norm_num
  have inj : Function.Injective D := by
    intro u v eq
    rw [val,val] at eq
    have a := congrArg (fun x : Space => x 2) eq
    simp [Matrix.cons_val_two] at a
    have same : u 2 = v 2 := a.resolve_right up.ne'
    rw [same,add_left_inj] at eq
    ext j
    fin_cases j
    · exact mul_left_cancel₀ (by norm_num : (-3:ℝ) ≠ 0) (congrArg (fun x : Space => x 0) eq)
    · exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) (congrArg (fun x : Space => x 1) eq)
    exact same
  exact ⟨L,inj,show Function.Surjective D.toLinearMap from
    LinearMap.injective_iff_surjective.mp inj⟩

theorem reject (up : 0 < d 2) : Reject sites (charges 0) d := by
  apply RayBiasBarrier.barrier (b := 0) off (by rw [zero,zero_smul]) (transverse up)
  · rw [RayBiasSites.matrix]
    ext i
    fin_cases i <;> norm_num [axis,Matrix.cons_val_two]
  · intro v
    rw [RayBiasSites.matrix]
    simp [Matrix.cons_val_two]
  · exact up
  rw [curvature]
  norm_num

def strip (η : ℝ) : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc η 1

theorem protected_strip (high : 0 < η) (small : 0 < R) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ∈ strip η, Protected sites (charges t) (dir a) R := by
  have cd : Continuous dir := by unfold dir; fun_prop
  have compact : IsCompact (dir '' strip η) :=
    (isCompact_Icc.prod isCompact_Icc).image cd
  have ok : ∀ d ∈ dir '' strip η, Reject sites (charges 0) d := by
    rintro _ ⟨a,ha,rfl⟩
    exact reject (high.trans_le ha.2.1)
  filter_upwards [varying.continuousAt.eventually (RayBiasShield.cap off compact ok small)] with t h
  exact fun _ ha => h _ (mem_image_of_mem dir ha)

theorem reached (high : 0 < η) (small : 0 < R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (tp : 0 < t) (short : t < 1/16),
      ∀ a ∈ strip η, ∃ x, Accessible (dir a) (RayBiasSites.sample tp short) x ∧ ‖x‖ < R := by
  filter_upwards [self_mem_nhdsWithin,
    (protected_strip high small).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)).filter_mono nhdsWithin_le_nhds] with t tp h tiny
  exact ⟨tp,tiny,fun a ha => RayBiasShield.inside inj (fun i => (pos tiny i).ne')
    (RayBiasSites.sample tp tiny) 0 rfl (RayAngle.live a) (h a ha)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasReach
