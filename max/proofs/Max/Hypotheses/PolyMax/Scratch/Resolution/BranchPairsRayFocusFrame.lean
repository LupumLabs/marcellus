import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusArc

/-! # Transverse capacity all the way down to a prescribed angle

The same vertical augmentation works in a neighborhood of the input
jointly for every direction with second bearing coordinate at least
γ. The positive cutoff may be arbitrarily small, and the neighborhood
is chosen after it. All actual contacts then fall under the physical
two-start theorem, without an exceptional set of directions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusFrame

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchPairsDirections BranchPairsRayJet BranchPairsRayRank BranchPairsRayWeakWide
open Diagonal RaySurface RayAngle RayTransverse Set Filter Topology
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {γ : ℝ}

theorem uniform (mp : 0 < m) (good : Good u) (gp : 0 < γ) :
    ∀ᶠ z in 𝓝 (base u,0), ∀ d ∈ window γ, Transverse z.1.1 z.1.2 (dir d) z.2 := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  have cd : Continuous dir := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (f := fun d : Plane => (dir d).ofLp)
    apply continuous_pi
    intro i
    fin_cases i <;> simp [dir] <;> fun_prop
  have ca : ContinuousAt (A (m := m)) (base u,0) :=
    ((BranchPairsRayJet.smooth C).continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have ok : ∀ᶠ z in 𝓝 (base u,0), ∀ d ∈ Icc ((0:ℝ),γ) (1,1),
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
    exact (det_ne_iff_bijective _).mpr (invert mp good (gp.trans_le hd.1.2))
  filter_upwards [ok,(BranchPairsRayJet.smooth C).eventually (by simp)] with z h reg d hd
  have e := (det_ne_iff_bijective _).mp (h d ⟨⟨hd.1.1.1.le,hd.2.le⟩,
    hd.1.1.2.le,hd.1.2.2.le⟩)
  rw [augmented,exact_deriv _ (reg.differentiableAt (by simp))] at e
  exact ⟨innerSL ℝ Z,e⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusFrame
