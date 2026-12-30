import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFrame
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsChart
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcVariation

/-! # Moving just one pole in the normal direction

At the limiting circle the reduced response has directional derivative
one under this physical perturbation. The displacement of the lifted
observer contributes zero because the normal is in the kernel.
A fixed cone of input directions retains half the absolute effect.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsKick

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchPairsChart BranchCircleInverse BranchCirclePath BranchCircleVariation
open BranchCircleMove Filter Metric Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)

def kick (m : ℕ) : Data (N m) :=
  (fun i => if i = 0 then (-(q 0 0 (0 : Fin (N m)))⁻¹) • Z else 0,0)

theorem motion_one (good : Good u) :
    motion (p u 0) (q 0 0) 0 Z (kick m) = 1 := by
  rw [motion,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · have v := (circle good).plane 0
    rw [sub_zero] at v
    simp [atom,kick,BranchPairsFrame.distance good,v,real_inner_smul_right,
      BranchSixData.norm_Z,live]
  intro i _ ne
  simp [atom,kick,ne]

theorem one (mp : 0 < m) (good : Good u) : variation D (kick m) 0 = 1 := by
  have eq := (BranchArcVariation.identity D (BranchPairsFrame.frame good)
    (BranchPairsFrame.balanced mp good)).self_of_nhds (kick m)
  simpa [BranchArcFrame.axial,BranchArcFrame.point,BranchArcFrame.step,
    BranchArcTangent.T,motion_one good] using eq

theorem uniform (mp : 0 < m) (good : Good u) :
    ∃ r, BranchCircleWindow.Window (response D) 0 (base u) (kick m) (1/2) r := by
  apply BranchCircleWindow.persist (analytic D) (by norm_num)
  rw [iteratedDeriv_zero]
  change (1:ℝ)/2 < |variation D (kick m) 0|
  rw [one D mp good]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsKick
