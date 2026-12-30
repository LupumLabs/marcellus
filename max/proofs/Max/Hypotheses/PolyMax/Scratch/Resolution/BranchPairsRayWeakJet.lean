import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWall

/-! # Height confinement with an arbitrarily shallow viewing angle

The original comparison takes a field whose projection onto the
axis is at least a quarter of its norm. To approach horizontal
viewing directions, tighten the transverse estimate by a factor
P ≥ 1, leaving the dependence on data unchanged. The scalar proof
then applies to P times the axial comparison and error.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakJet

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchPairsChart BranchCircleInverse BranchPairsRayJet Metric Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} (C : Model u L) {P : ℝ}

theorem axis (y : Space) :
    ‖axial y • Z‖ ≤ ‖y‖ ∧ axial (axial y • Z) = axial y ∧ side (axial y • Z) = 0 := by
  have eq : axial (axial y • Z) = axial y := by
    rw [axial,real_inner_smul_right,real_inner_self_eq_norm_sq,BranchSixData.norm_Z]
    simp [axial]
  refine ⟨?_,eq,by unfold side; rw [eq,sub_self]⟩
  rw [norm_smul,Real.norm_eq_abs,BranchSixData.norm_Z,mul_one]
  exact (abs_real_inner_le_norm Z y).trans (by rw [BranchSixData.norm_Z,one_mul])

theorem tighter (pp : 0 < P) :
    ∃ r > 0, ∀ a ∈ ball (base u) r, ∀ b ∈ ball (base u) r, ∀ y : Space, ‖y‖ < r →
      P * ‖evaluate a y - evaluate b (axial y • Z) - J u (side y)‖ ≤
        ‖side y‖ / (64 * cost C) + P * (cost C * dist a b) := by
  have cp := positive C
  obtain ⟨r,rp,small⟩ := Metric.eventually_nhds_iff.mp
    (((smooth C).hasStrictFDerivAt (by simp)).isLittleO.def
      (by positivity : 0 < 1/(P * (64 * cost C))))
  obtain ⟨s,sp,coarse⟩ := uniform C
  refine ⟨min r s,lt_min rp sp,fun a ha b hb y hy => ?_⟩
  let z := axial y • Z
  have hz : ‖z‖ < min r s := (axis y).1.trans_lt hy
  have fine : ‖evaluate a y - evaluate a z - J u (side y)‖ ≤
      1 / (P * (64 * cost C)) * ‖side y‖ := by
    have step : dist ((a,y),(a,z)) ((base u,0),(base u,0)) < r := by
      change max (max (dist a (base u)) (dist y 0)) (max (dist a (base u)) (dist z 0)) < r
      rw [dist_zero_right,dist_zero_right]
      have h := (lt_min_iff.mp (mem_ball.mp ha)).1
      exact max_lt (max_lt h (lt_min_iff.mp hy).1) (max_lt h (lt_min_iff.mp hz).1)
    have t := small step
    rw [show (a,y)-(a,z) = ((0 : Data (N m)),side y) by simp [z,side],
      Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at t
    rw [← spatial C]
    exact t
  have rough : ‖evaluate a z - evaluate b z‖ ≤ cost C * dist a b := by
    have t := coarse a (ball_subset_ball (min_le_right ..) ha)
      b (ball_subset_ball (min_le_right ..) hb) z (lt_min_iff.mp hz).2
    simpa only [z,(axis y).2.1,(axis y).2.2,map_zero,sub_zero,norm_zero,zero_div,zero_add] using t
  have tri := norm_add_le (evaluate a y - evaluate a z - J u (side y))
    (evaluate a z - evaluate b z)
  rw [show evaluate a y - evaluate a z - J u (side y) + (evaluate a z - evaluate b z) =
    evaluate a y - evaluate b z - J u (side y) by abel] at tri
  refine (mul_le_mul_of_nonneg_left (tri.trans (add_le_add fine rough)) pp.le).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

def Wide (P : ℝ) (w : Space) := ‖w‖ ≤ 4 * P * axial w

theorem gain (mp : 0 < m) (good : Good u) {y w : Space} {f δ : ℝ} (pl : 1 ≤ P)
    (dp : 0 ≤ δ) (up : Wide P w)
    (err : P * ‖w-f • Z-J u (side y)‖ ≤ ‖side y‖/(64*cost C)+δ/8) :
    ‖w‖ ≤ 5*(P*f)+δ ∧ ‖side y‖ ≤ cost C*(2*‖w‖+δ) := by
  let e := w-f • Z-J u (side y)
  have diff : C.B (w-e) = side y := by
    unfold e
    rw [map_sub,map_sub,map_sub,map_smul,C.inv.zero,smul_zero,recover C]
    abel
  have low : ‖side y‖ ≤ cost C*(‖w‖+P*‖e‖) := by
    have hi : ‖C.B‖ ≤ cost C := by unfold cost; linarith [norm_nonneg (slope u)]
    have h := C.B.le_opNorm (w-e)
    rw [diff] at h
    refine h.trans (mul_le_mul hi ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (positive C).le)
    exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) pl)
  have proj : axial e = axial w - f := by
    simp only [axial,e,inner_sub_right,kills mp good,real_inner_smul_right]
    simp [BranchSixData.norm_Z]
  have ceil : ‖w‖ ≤ 4 * (P*f+P*‖e‖) := by
    have h := real_inner_le_norm Z e
    rw [BranchSixData.norm_Z,one_mul] at h
    change axial e ≤ _ at h
    rw [proj] at h
    unfold Wide at up
    linarith only [up,mul_le_mul_of_nonneg_left h (zero_le_one.trans pl)]
  exact BranchPairsRayCone.scalar (positive C) (norm_nonneg _) dp low err ceil

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakJet
