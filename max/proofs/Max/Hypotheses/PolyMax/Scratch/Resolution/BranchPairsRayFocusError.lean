import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocus

/-! # Canceling the common derivative in the data variables

Subtract a second secant at the origin before applying the transverse
inverse. The two array perturbations agree exactly. The remaining cost
depends on their size multiplied by an arbitrarily small coefficient,
even when the axial distance is much larger than that size.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusError

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments
open BranchPairsData BranchPairsDirections BranchPairsRayJet BranchPairsChart
open Filter Topology Metric Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} (C : Model u L) {η : ℝ}

include C in
theorem raw (ep : 0 < η) :
    ∃ r > 0, ∀ a ∈ ball (base u) r, ∀ b ∈ ball (base u) r, ∀ y : Space, ‖y‖ < r →
      ‖evaluate a y - evaluate b (axial y • Z) - J u (side y) - slope u (a-b,0)‖ ≤
        η * max (dist a b) ‖side y‖ := by
  obtain ⟨r,rp,near⟩ := Metric.eventually_nhds_iff.mp
    (((smooth C).hasStrictFDerivAt (by simp)).isLittleO.def ep)
  refine ⟨r,rp,fun a ha b hb y hy => ?_⟩
  let z := axial y • Z
  have small : ‖z‖ < r := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,BranchSixData.norm_Z,mul_one]
    exact (abs_real_inner_le_norm Z y).trans_lt (by rwa [BranchSixData.norm_Z,one_mul])
  have step : dist ((a,y),(b,z)) ((base u,0),(base u,0)) < r := by
    change max (max (dist a (base u)) (dist y 0)) (max (dist b (base u)) (dist z 0)) < r
    rw [dist_zero_right,dist_zero_right]
    exact max_lt (max_lt ha hy) (max_lt hb small)
  have h := near step
  rw [show (a,y)-(b,z) = ((a-b),side y) by rfl,Prod.norm_def,← dist_eq_norm] at h
  change ‖evaluate a y - evaluate b z - slope u (a-b,side y)‖ ≤ _ at h
  have eq : slope u (a-b,side y) = J u (side y) + slope u (a-b,0) := by
    rw [← spatial C,← map_add]
    simp
  rwa [eq,← sub_sub] at h

theorem small (ep : 0 < η) (good : Good u) :
    ∃ r > 0, ∀ a ∈ ball (base u) r, ∀ t h : ℝ, 0 ≤ t → data u (t,h) ∈ ball (base u) r →
      ∀ y : Space, ‖y‖ < r →
        ‖C.B (evaluate a y - evaluate a 0) - side y‖ ≤
          η * max (dist a (data u (t,h))) ‖side y‖ := by
  let e := η / (2*(‖C.B‖+1))
  obtain ⟨r,rp,jet⟩ := raw C (show 0 < e by unfold e; positivity)
  refine ⟨r,rp,fun a ha t h tp hb y hy => ?_⟩
  let b := data u (t,h)
  have old (z : ℝ) : C.B (evaluate b (z • Z)) = 0 := by
    change C.B (field (p u t) (q t h) (z • Z)) = _
    rw [BranchPairsAxis.actual good tp,map_smul,C.inv.zero,smul_zero]
  let E (w : Space) := evaluate a w - evaluate b (axial w • Z) -
    J u (side w) - slope u (a-b,0)
  let H := max (dist a b) ‖side y‖
  have diff : ‖E y-E 0‖ ≤ 2*e*H := by
    have first : ‖E y‖ ≤ e*H := jet a ha b hb y hy
    have last : ‖E 0‖ ≤ e * dist a b := by
      refine (jet a ha b hb 0 (by simpa using rp)).trans ?_
      simp [side,axial]
    have le : e * dist a b ≤ e * H :=
      mul_le_mul_of_nonneg_left (le_max_left ..) (by unfold e; positivity)
    exact (norm_sub_le ..).trans (by linarith only [first,last,le])
  have eq : C.B (E y-E 0) = C.B (evaluate a y - evaluate a 0) - side y := by
    simp only [E,map_sub,old,BranchPairsRayJet.recover]
    simp [side,axial]
    abel
  rw [← eq]
  refine ((C.B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left diff (norm_nonneg _))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (le_max_of_le_left dist_nonneg)
  unfold e
  field_simp
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusError
