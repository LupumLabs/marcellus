import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailComponent

/-! # A small-field component viewed from a point with nonzero field

At a comparison sphere control the difference of the two field values.
The centre may lie anywhere in the component. A lower bound on the
linearization there allows at most one equilibrium in the entire cell.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRing

open Electrostatics Resolution Resolution.SplitScale Resolution.Component
open Resolution.BranchCone Resolution.BranchFold Resolution.BranchMoment
open Resolution.BranchPhysical JointTailComponent Set
open Conditioned (slope slope_pos scale_eq)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n r M L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y z : Space}

theorem difference (act : ∃ i, q i ≠ 0) (hx : x ∈ smallField p q (tau r))
    (le : L ≤ M) (fine : 2*M+26 ≤ 2^r) (edge : dist x y = reach p x L)
    (hy : y ∈ smallField p q (tau r)) :
    (2:ℝ)^M * ‖field p q y - field p q x‖ ≤ slope p q x * dist x y / 8 := by
  have far := BranchTrap.edge_field act hx.1 (show L ≤ M+1 by omega) (by omega) edge hy
  rw [pow_succ] at far
  have rate : tau r ≤ ((2:ℝ)^(2*M+24))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have small := hx.2.trans_le (mul_le_mul_of_nonneg_right rate
    (scale_positive act hx.1).le)
  have mono : reach p x M ≤ reach p x L := by
    unfold reach
    exact div_le_div_of_nonneg_left (gap_pos hx.1).le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (by norm_num))
  have near : (2:ℝ)^M * ‖field p q x‖ ≤ slope p q x * dist x y / 64 := by
    apply (mul_le_mul_of_nonneg_left small.le (by positivity : (0:ℝ) ≤ 2^M)).trans
    rw [edge]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left mono (slope_pos act hx.1).le) (by norm_num))
    rw [scale_eq,reach,pow_add,mul_comm 2 M,pow_mul]
    unfold gap
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity : (0:ℝ) ≤ 2^M)).trans
  linarith only [near,far,mul_nonneg (slope_pos act hx.1).le (dist_nonneg (x := x) (y := y))]

theorem trapped (hx : x ∈ smallField p q (tau r))
    (bar : ∀ y, dist x y = reach p x L → y ∉ smallField p q (tau r))
    (hy : y ∈ cell p q r x) : dist x y < reach p x L := by
  by_contra! far
  have cont : Continuous (fun w => dist x w) := continuous_const.dist continuous_id
  obtain ⟨w,hw,hit⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hx) hy cont.continuousOn
    (show reach p x L ∈ Icc (dist x x) (dist x y) from
      ⟨by rw [dist_self]; exact (reach_pos hx.1 _).le,far⟩)
  exact bar w hit (connectedComponentIn_subset _ _ hw)

theorem unique (act : ∃ i, q i ≠ 0) (hx : x ∈ smallField p q (tau r))
    (fine : 2*M+26 ≤ 2^r) (g : Gain p q x M) :
    (cluster p q x r).encard ≤ 1 := by
  have reject (a b : Space) (ha : dist x a ≤ reach p x M) (hb : dist x b ≤ reach p x M)
      (small : (2:ℝ)^M * ‖field p q b - field p q a‖ ≤ slope p q x * dist a b / 8) :
      a = b := by
    by_contra ne
    have high := mul_pos (slope_pos act hx.1)
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne)))
    have low := (g _).trans (BranchShift.chord act hx.1 ha hb small)
    linarith only [high,low]
  have bar (y) (edge : dist x y = reach p x M) (hy : y ∈ smallField p q (tau r)) : False :=
    dist_pos.mp (edge.trans_gt (reach_pos hx.1 M)) (reject x y
      (by rw [dist_self]; exact (reach_pos hx.1 M).le) edge.le
      (difference act hx le_rfl fine edge hy))
  apply encard_le_one_iff_subsingleton.mpr
  rintro a ⟨ha,ra⟩ b ⟨hb,rb⟩
  apply reject a b (trapped hx bar ha).le (trapped hx bar hb).le
  rw [ra.2,rb.2,sub_self,norm_zero,mul_zero]
  have := slope_pos act hx.1
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRing
