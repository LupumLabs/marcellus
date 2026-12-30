import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualAtom
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDual
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatPopulation

/-! # Every failed flat start has a small matrix test on a harmonic tensor

Taking the absolute inverse-cube slope before cancellation bounds the
normalized entries by twelve, regardless of the number and placement
of the sites. For a cap of at least four, every failed start has a
real unit-sup vector on which the transpose of the degree-four matrix
is smaller than 2^(4−d). The vector may be different at each start.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualPhysical

open Electrostatics Conditioned NormedSpace SplitScale Finset
open BranchFlatDualMatrix BranchFlatDualAtom BranchFlatNormal BranchFlatField

set_option autoImplicit false
noncomputable section

variable {n b d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- The dimensionless physical cubic tensor at a point. -/
def tensor (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Tensor := fun a k l =>
  gap p x / slope p q x *
    ∑ i, q i / dist x (p i)^4 * atom (normalize (x-p i)) a k l

theorem represents (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    Represents (leading p q x) (tensor p q x) := by
  intro w a
  simp only [leading,term,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    BranchFlatDualAtom.represents _ w a,tensor,← mul_assoc,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

theorem harmonic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    Harmonic (tensor p q x) := by
  have h (i) := BranchFlatDualAtom.harmonic (norm_normalize (sub_ne_zero.mpr (off i)))
  constructor
  · intro a k l
    unfold tensor
    exact congrArg (_ * ·) (sum_congr rfl fun i _ => congrArg (_ * ·) ((h i).left a k l))
  · intro a k l
    unfold tensor
    exact congrArg (_ * ·) (sum_congr rfl fun i _ => congrArg (_ * ·) ((h i).right a k l))
  intro a
  simp only [tensor,← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum,fun i => (h i).trace a,mul_zero,sum_const_zero]

theorem bounded (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (a k l : Axis) :
    |tensor p q x a k l| ≤ 12 := by
  have sp := slope_pos live off
  have gp := gap_pos off
  rw [tensor,abs_mul,abs_of_pos (div_pos gp sp),div_mul_eq_mul_div,div_le_iff₀ sp]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) gp.le).trans
  rw [Conditioned.slope,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have unit := norm_normalize (sub_ne_zero.mpr (off i))
  have dp := dist_pos.mpr (off i)
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < dist x (p i)^4)]
  refine (mul_le_mul (nearest p x i)
    (mul_le_mul_of_nonneg_left (BranchFlatDualAtom.bounded unit a k l) (by positivity))
    (by positivity) dp.le).trans_eq ?_
  field_simp

theorem obstruction (failed : BranchFlatPopulation.Failed p q x b d) (cap : 4 ≤ b) :
    ∃ u, Nearly (tensor p q x) (d-4) u :=
  BranchFlatDual.obstruction (represents p q x) (failed.2 _ cap)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualPhysical
