import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleChart
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendLead

/-! # Large lower moments can cancel on the true curve

The balanced four-site array has straight axial cubic coefficient
−1728 and first horizontal moment −144u. Its inverse quadratic form
is −384, making the actual reduced cubic vanish. Both visible moments
remain at least this large under the positive perturbation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMoments

open Electrostatics BranchCircleChart BranchCircleData BranchChartLine
open BranchJetShellMoment BranchJetShellLine BranchBendPlanar BranchBendLead Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem projected (ε : ℝ) : moment p (q ε) 0 1 1 = 1152+342*ε := by
  rw [moment,← BranchJetShell.gather p (q ε) 0 (fun a => (a*1^2)^1)]
  simp [weights,BranchJetShell.node,distance,w,r,Fin.sum_univ_four]
  ring

theorem gather (ε : ℝ) (j : ℕ) :
    horizontal p (q ε) 0 j =
      ∑ i, BranchJetShell.node p 0 i ^ j • (weight p (q ε) 0 i • (0-p i)) := by
  rw [horizontal,← sum_fiberwise_of_maps_to (fun i _ => BranchJetShell.member p 0 i)]
  apply sum_congr rfl
  intro a _
  rw [dipole,smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem first (ε : ℝ) : horizontal p (q ε) 0 1 = (-144-48*ε) • u := by
  rw [gather]
  ext i
  simp only [weights,BranchJetShell.node,distance,Fin.sum_univ_four]
  fin_cases i <;> simp [w,p,r,u] <;> ring

theorem inverse (C : Chart 0) : C.B u = (-54:ℝ)⁻¹ • u := by
  have eq : fderiv ℝ (field p (q 0)) 0 u = (-54:ℝ) • u := by
    ext i
    rw [derivative]
    fin_cases i <;> norm_num [u,BranchCircleData.diag]
  have h := C.inv.left u
  rw [eq,map_smul,BranchCone.perp,frame.orth,zero_smul,sub_zero] at h
  nth_rw 2 [← h]
  rw [inv_smul_smul₀ (by norm_num : (-54:ℝ) ≠ 0)]

theorem quadratic (C : Chart 0) :
    let v := horizontal p (q 0) 0 1
    ⟪v,C.B v⟫ = -384 := by
  simp only [first,map_smul,inverse,real_inner_smul_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq,frame.horiz]
  norm_num

theorem cancellation (C : Chart 0) : lead C 1 = 0 := by
  have f : factor 1 = -3/2 := by norm_num [factor,HeightAdaptiveOrder.poly]
  simp only [lead,show 2*1-1=1 by decide,projected,quadratic C,f]
  norm_num

theorem cubic (C : Chart 0) : iteratedDeriv 3 (residual C) 0 = 0 := by
  have low : ∀ j < 1, horizontal p (q 0) 0 j = 0 := by
    intro j hj
    rw [show j = 0 by omega,gather]
    simpa [field] using (root 0).2
  have eq := formula C (show 0 < 1 by decide) frame.plane low
  rw [cancellation] at eq
  norm_num [Nat.factorial] at eq
  exact eq

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMoments
