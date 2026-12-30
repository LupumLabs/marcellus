import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFaces

/-! # A common interior for both transfer signs

An interval of absolute heights encloses all but the first and
last nonzero pairs. The faces depend on the sign of the donor
rate. The enclosed starts are the same for either sign.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendWalls

open BranchPairsTarget BranchPairsScale BranchPairsRayFaces Set Filter Topology

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {t h σ : ℝ}

def Faces (m : ℕ) (t h σ : ℝ) :=
  ∃ l r : ℝ, h ≤ l ∧ l ≤ 3*h ∧ (2*(m:ℝ)-1)*h ≤ r ∧ r ≤ (2*(m:ℝ)+1)*h ∧
    0 < σ * axial m t h l ∧ 0 < σ * axial m t h r

theorem retain (m : ℕ) (v : ℝ) (up : 0 < σ * odd m v) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      0 < σ * axial m w.1 w.2 (w.2 * v) := by
  obtain ⟨U,cu,eu,lu⟩ := scaled m v
  rw [← eu] at up
  have ct : ContinuousAt (fun v => σ*U v) 0 := continuousAt_const.mul cu.continuousAt
  filter_upwards [lu,ct.eventually (lt_mem_nhds up)] with w eq pos tp hp
  rw [eq,mul_left_comm]
  exact mul_pos (BranchPairsMargin.positive m tp hp) pos

theorem choose (mp : 0 < m) (sn : σ ≠ 0) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → Faces m w.1 w.2 σ := by
  have opposite : odd m 1 * odd m 3 < 0 := by
    convert cross mp using 2 <;> norm_num [test]
  have first : ∃ v : ℝ, 1 ≤ v ∧ v ≤ 3 ∧ 0 < σ*odd m v := by
    rcases mul_neg_iff.mp opposite with ⟨p,n⟩|⟨n,p⟩ <;>
      rcases lt_or_gt_of_ne sn with s|s
    · exact ⟨3,by norm_num,le_rfl,mul_pos_of_neg_of_neg s n⟩
    · exact ⟨1,le_rfl,by norm_num,mul_pos s p⟩
    · exact ⟨1,le_rfl,by norm_num,mul_pos_of_neg_of_neg s n⟩
    · exact ⟨3,by norm_num,le_rfl,mul_pos s p⟩
  have last : ∃ v : ℝ, 2*(m:ℝ)-1 ≤ v ∧ v ≤ 2*(m:ℝ)+1 ∧ 0 < σ*odd m v := by
    rcases lt_or_gt_of_ne sn with s|s
    · exact ⟨_,le_rfl,by linarith,mul_pos_of_neg_of_neg s (low mp)⟩
    exact ⟨_,by linarith,le_rfl,mul_pos s (high m)⟩
  obtain ⟨a,la,ha,pa⟩ := first
  obtain ⟨b,lb,hb,pb⟩ := last
  filter_upwards [retain m a pa,retain m b pb] with w fa fb tp hp
  exact ⟨w.2*a,w.2*b,by nlinarith,by nlinarith,by nlinarith,by nlinarith,fa tp hp,fb tp hp⟩

theorem both (mp : 0 < m) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → ∀ σ : ℝ, |σ| = 1 → Faces m w.1 w.2 σ := by
  filter_upwards [choose mp (one_ne_zero (α := ℝ)),choose mp (by norm_num : (-1:ℝ) ≠ 0)]
    with w a b tp hp σ hσ
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact a tp hp
  exact b tp hp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendWalls
