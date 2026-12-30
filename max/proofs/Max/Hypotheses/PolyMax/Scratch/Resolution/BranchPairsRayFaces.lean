import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsBlowup

/-! # Two negative endpoints enclosing all but the highest lattice point

The normalized odd polynomial has negative values at −(2m+1)
and 2m−1. The exact axial response retains a fixed multiple of
that margin for all sufficiently small positive t and h.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFaces

open BranchPairsTarget BranchPairsScale BranchPairsLattice Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {t h : ℝ}

def left (m : ℕ) (h : ℝ) := h * (-(2*(m:ℝ)+1))
def right (m : ℕ) (h : ℝ) := h * (2*(m:ℝ)-1)

theorem length (hp : 0 < h) (z : ℝ) (hz : z ∈ Icc (left m h) (right m h)) :
    |z| ≤ (2*(m:ℝ)+1) * h := by
  unfold left right at hz
  exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem high (m : ℕ) : 0 < odd m (2*(m:ℝ)+1) := by
  rw [split]
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr ((abs_le.mp (bound i)).2.trans_lt (lt_add_one _))

theorem low (mp : 0 < m) : odd m (2*(m:ℝ)-1) < 0 := by
  have neg := BranchPairsTarget.cross (show m-1<m by omega)
  rw [Nat.sub_add_cancel mp,show test (m-1) = 2*(m:ℝ)-1 by
    rw [test,Nat.cast_sub mp]; push_cast; ring] at neg
  exact neg_of_mul_neg_left neg (high m).le

theorem both (mp : 0 < m) :
    ∃ c > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∀ z, z = left m w.2 ∨ z = right m w.2 →
        axial m w.1 w.2 z < -(c*size m w.1 w.2) := by
  obtain ⟨U,cu,eu,lu⟩ := scaled m (-(2*(m:ℝ)+1))
  obtain ⟨V,cv,ev,lv⟩ := scaled m (2*(m:ℝ)-1)
  have first : 0 < -U 0 := by rw [eu,mirror,neg_neg]; exact high _
  have last : 0 < -V 0 := by rw [ev]; exact neg_pos.mpr (low mp)
  obtain ⟨c,cp,lc⟩ := exists_between (lt_min first last)
  have a : U 0 < -c := by linarith [(lt_min_iff.mp lc).1]
  have b : V 0 < -c := by linarith [(lt_min_iff.mp lc).2]
  refine ⟨c,cp,?_⟩
  filter_upwards [lu,lv,cu.continuousAt.eventually (gt_mem_nhds a),
    cv.continuousAt.eventually (gt_mem_nhds b)] with w eq eq' sa sb tp hp z endpt
  have pos := BranchPairsMargin.positive m tp hp
  rcases endpt with rfl|rfl
  · rw [left,eq,mul_comm c,← mul_neg]
    exact mul_lt_mul_of_pos_left sa pos
  rw [right,eq',mul_comm c,← mul_neg]
  exact mul_lt_mul_of_pos_left sb pos

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFaces
