import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRoute
import Max.Hypotheses.PolyMax.Diagonal.RayTransverse

/-! # The same rank augmentation on the closed angular strip

A transverse inverse exists before the array is perturbed. The
same covector, evaluation on the vertical axis, completes the
spatial derivative to an invertible map at every nearby observation.
This includes all limiting critical positions of the trapped starts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRank

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchPairsDirections BranchPairsRayJet BranchPairsRayRoute Diagonal Diagonal.RaySurface
open Diagonal.RayAngle Diagonal.RayTransverse Set Filter Topology
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space}

def A (z : Joint (N m)) :=
  (fderiv ℝ (full m) z).comp (ContinuousLinearMap.inr ℝ (Data (N m)) Space)

def augmented (z : Joint (N m)) (d : Plane) :=
  A z + (innerSL ℝ Z).smulRight (dir d)

theorem exact_deriv (z : Joint (N m)) (reg : DifferentiableAt ℝ (full m) z) :
    A z = fderiv ℝ (evaluate z.1) z.2 := by
  have pair : HasFDerivAt (fun y => (z.1,y))
      (ContinuousLinearMap.inr ℝ (Data (N m)) Space) z.2 :=
    (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2)
  exact (reg.hasFDerivAt.comp z.2 pair).fderiv.symm

theorem invert (mp : 0 < m) (good : Good u) {d : Plane} (hd : 0 < d.2) :
    Function.Bijective (augmented (base u,0) d) := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  let T := augmented (base u,0) d
  have ker : LinearMap.ker T.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change A (base u,0) v + ⟪Z,v⟫ • dir d = 0 at hv
    rw [exact_deriv _ ((BranchPairsRayJet.smooth C).differentiableAt (by simp))] at hv
    change J u v + ⟪Z,v⟫ • dir d = 0 at hv
    have eq : ⟪Z,dir d⟫ = d.2 := by
      simp [Z,BranchCircleData.e,EuclideanSpace.inner_single_left,dir]
    have h := congrArg (innerSL ℝ Z) hv
    change ⟪Z,J u v + ⟪Z,v⟫ • dir d⟫ = ⟪Z,0⟫ at h
    rw [inner_add_right,kills mp good,real_inner_smul_right,eq,inner_zero_right,zero_add] at h
    have zero := (mul_eq_zero.mp h).resolve_right hd.ne'
    rw [zero,zero_smul,add_zero] at hv
    have inv := recover C v
    rw [side,axial,zero,zero_smul,sub_zero,hv,map_zero] at inv
    exact inv.symm
  exact ⟨LinearMap.ker_eq_bot.mp ker,
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)⟩

theorem uniform (mp : 0 < m) (good : Good u) :
    ∀ᶠ z in 𝓝 (base u,0), ∀ d ∈ strip, Transverse z.1.1 z.1.2 (dir d) z.2 := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  have cd : Continuous dir := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (f := fun d : Plane => (dir d).ofLp)
    apply continuous_pi
    intro i
    fin_cases i <;> simp [dir] <;> fun_prop
  have ca : ContinuousAt (A (m := m)) (base u,0) :=
    ((BranchPairsRayJet.smooth C).continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have ok : ∀ᶠ z in 𝓝 (base u,0), ∀ d ∈ Icc ((0:ℝ),(1:ℝ)/2) (1,1),
      (augmented z d).det ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro d hd
    have c : ContinuousAt (fun t : Joint (N m) × Plane => augmented t.1 t.2)
        ((base u,0),d) := by
      unfold augmented
      have cs := (ContinuousLinearMap.smulRightL ℝ Space Space (innerSL ℝ Z)).continuous
      exact (ca.comp (f := Prod.fst) (x := ((base u,0),d)) continuousAt_fst).add
        (cs.comp (cd.comp continuous_snd)).continuousAt
    apply (ContinuousLinearMap.continuous_det.continuousAt.comp c).eventually_ne
    exact (det_ne_iff_bijective _).mpr (invert mp good (by linarith [hd.1.2]))
  filter_upwards [ok,(BranchPairsRayJet.smooth C).eventually (by simp)] with z h reg d hd
  have e := (det_ne_iff_bijective _).mp (h d ⟨⟨hd.1.1.le,hd.2.1.le⟩,hd.1.2.le,hd.2.2.le⟩)
  rw [augmented,exact_deriv _ (reg.differentiableAt (by simp))] at e
  exact ⟨innerSL ℝ Z,e⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRank
