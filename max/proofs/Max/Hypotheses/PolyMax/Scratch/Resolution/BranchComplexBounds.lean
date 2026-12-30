import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexField

/-! # Estimates for the full signed Taylor remainder

The sum of absolute inverse-cube weights controls the Lipschitz error
uniformly on a complex box. Its value has the sharper quadratic bound
in the displacement, even before inversion of the two transverse modes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexBounds

open Electrostatics Finset Conditioned SplitScale BranchComplexField BranchComplexVector

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {z w : V} {r : ℝ}

theorem smooth (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (small : r ≤ 1/32)
    (near : ‖z‖ ≤ r*gap p x) : DifferentiableAt ℂ (remainder p q x) z := by
  have rp : 0 ≤ r := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans near) (gap_pos off)
  apply DifferentiableAt.fun_sum
  intro i _
  exact (differentiableAt_const (weight p q x i : ℂ)).smul
    (BranchComplexAtom.smooth (dist_pos.mpr (off i)) small
    ((BranchComplexVector.size _).trans_eq (dist_eq_norm x (p i)).symm)
    (near.trans (mul_le_mul_of_nonneg_left (nearest p x i) rp)))

theorem lip (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (small : r ≤ 1/32)
    (hz : ‖z‖ ≤ r*gap p x) (hw : ‖w‖ ≤ r*gap p x) :
    ‖remainder p q x z - remainder p q x w‖ ≤ 4096*r*slope p q x*‖z-w‖ := by
  have rp : 0 ≤ r := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) (gap_pos off)
  rw [remainder,remainder,← sum_sub_distrib,Conditioned.slope,mul_sum,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  have room := mul_le_mul_of_nonneg_left (nearest p x i) rp
  have le := BranchComplexAtom.lip (dist_pos.mpr (off i)) small
    ((BranchComplexVector.size _).trans_eq (dist_eq_norm x (p i)).symm)
    (hz.trans room) (hw.trans room)
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,weight,abs_div,
    abs_of_nonneg (pow_nonneg dist_nonneg 3)]
  exact (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)

theorem quadratic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (near : 32*‖z‖ ≤ gap p x) :
    gap p x * ‖remainder p q x z‖ ≤ 4096*slope p q x*‖z‖^2 := by
  have gp := gap_pos off
  have small : ‖z‖/gap p x ≤ 1/32 := by rw [div_le_iff₀ gp]; linarith
  have hz := (div_mul_cancel₀ ‖z‖ gp.ne').ge
  have h := lip off q small hz (show ‖(0:V)‖ ≤ ‖z‖/gap p x*gap p x by
    rw [norm_zero]
    positivity)
  rw [zero,sub_zero,sub_zero] at h
  exact (mul_le_mul_of_nonneg_left h gp.le).trans_eq (by field_simp)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexBounds
