import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeKernel

/-! # Angular estimates at a fixed source ray
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeAngle

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}

theorem dot (hv : ‖v‖ = 1) (w : Space) : |⟪v,w⟫| ≤ ‖w‖ :=
  (abs_real_inner_le_norm _ _).trans_eq (by rw [hv,one_mul])

theorem dot' (hv : ‖v‖ = 1) (w : Space) : |⟪w,v⟫| ≤ ‖w‖ := by
  rw [real_inner_comm]
  exact dot hv w

theorem cosine (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |⟪v,w⟫| ≤ 1 :=
  (dot hv w).trans_eq hw

theorem linear (hv : ‖v‖ = 1) (w e : Space) :
    |tilt v w e| ≤ 4*‖w‖*‖e‖ := by
  unfold tilt
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [abs_real_inner_le_norm e w,
    mul_le_mul (dot hv w) (dot hv e) (abs_nonneg _) (norm_nonneg _)]

theorem square (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (w : Space) :
    |angular v e w| ≤ 24*‖w‖ := by
  have h := cosine hv he
  have h2 : |⟪v,e⟫|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
  unfold angular
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_mul,he,one_pow,one_mul]
  norm_num
  have a := abs_add_le ⟪w,v⟫ (2 * ⟪v,e⟫ * ⟪w,e⟫)
  rw [abs_mul,abs_mul] at a
  norm_num at a
  rw [sq_abs] at h2
  linarith only [a,dot' hv w,
    mul_le_of_le_one_left (abs_nonneg ⟪w,v⟫) h2,
    mul_le_of_le_one_left (abs_nonneg ⟪w,e⟫) h,dot' he w]

theorem fourth (hv : ‖v‖ = 1) (he : ‖e‖ = 1) :
    |line ⟪v,e⟫| ≤ 204 := by
  have h := cosine hv he
  have hi (k : ℕ) : |⟪v,e⟫|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) h
  unfold line
  refine (abs_sub ..).trans ?_
  apply le_trans (add_le_add_left (abs_add_le ..) _)
  simp only [abs_mul,abs_neg,abs_pow]
  norm_num
  linarith only [hi 4,hi 2,sq_abs ⟪v,e⟫]

variable [NeZero n]

def short (p : Fin n → Space) (x : Space) (i : Fin n) := gap p x / dist x (p i)

theorem radius (off : ∀ i, x ≠ p i) (i : Fin n) : |short p x i| ≤ 1 := by
  have hd := dist_pos.mpr (off i)
  rw [short,abs_of_pos (div_pos (gap_pos off) hd),div_le_one hd]
  exact nearest ..

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeAngle
