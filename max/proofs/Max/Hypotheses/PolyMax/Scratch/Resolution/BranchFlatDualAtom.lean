import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualMatrix
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatKernel

/-! # A symmetric trace-free cubic gives the vector quadratic at one pole

The tensor includes the factor 1/2 in the second-order Taylor formula
for the physical field. Contraction with two copies of a displacement
gives its quadratic response. The trace over any two indices vanishes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualAtom

open BranchFlatDualMatrix BranchFlatKernel Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u : Space}

/-- Symmetry under adjacent swaps and vanishing of one trace. -/
structure Harmonic (T : Tensor) : Prop where
  left : ∀ a k l, T a k l = T k a l
  right : ∀ a k l, T a k l = T a l k
  trace : ∀ a, ∑ k, T a k k = 0

private def delta (i j : Axis) : ℝ := if i=j then 1 else 0

private theorem flip (i j : Axis) : delta i j = delta j i := by
  simp only [delta,eq_comm]

def atom (u : Space) : Tensor := fun a k l =>
  (15/2)*u a*u k*u l - (3/2)*(delta k l*u a + delta a k*u l + delta a l*u k)

private theorem contract (a : Axis) (u : Space) :
    ∑ k, atom u a k k = (15/2)*u a*‖u‖^2 - (3/2)*(3*u a + u a + u a) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [atom,delta,if_true,one_mul,ite_mul,zero_mul,mul_assoc]
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,sum_ite_eq,mem_univ,if_true,
    sq]

theorem harmonic (unit : ‖u‖ = 1) : Harmonic (atom u) := by
  constructor
  · intro a k l
    rw [atom,atom,flip a k]
    ring
  · intro a k l
    rw [atom,atom,flip k l]
    ring
  intro a
  rw [contract,unit]
  ring

private theorem abs_delta (i j : Axis) : |delta i j| ≤ 1 := by
  unfold delta
  split <;> norm_num

theorem bounded (unit : ‖u‖ = 1) (a k l : Axis) : |atom u a k l| ≤ 12 := by
  have small (i : Axis) := coordinate unit.le i
  have h (i j b : Axis) : |delta i j * u b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_delta i j) (small b) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [atom]
  apply (abs_sub _ _).trans
  have big : |(15/2)*u a*u k*u l| ≤ 15/2 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 15/2)]
    exact le_trans (mul_le_of_le_one_right (by positivity) (small l))
      ((mul_le_of_le_one_right (by positivity) (small k)).trans
        (mul_le_of_le_one_right (by positivity) (small a)))
  rw [abs_mul (3/2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have le := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (h k l a) (h a k l))) (h a l k))
  linarith only [big,le]

/-- Summing the ordered monomials recovers all three angular contributions. -/
theorem represents (u : Space) : Represents (quad u) (atom u) := by
  intro w a
  have eq (k l : Axis) : atom u a k l * w k * w l =
      (15/2)*u a*((u k*w k)*(u l*w l)) -
      (3/2)*(u a*(delta k l*w k^2) + (delta a k*w k)*(u l*w l) +
        (u k*w k)*(delta a l*w l)) := by
    by_cases same : k = l
    · subst l
      rw [atom]
      ring
    rw [atom,show delta k l = 0 by simp [delta,same]]
    ring
  simp only [eq,sum_sub_distrib,← mul_sum,sum_add_distrib,← sum_mul]
  simp only [delta,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  simp only [quad,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,EuclideanSpace.real_norm_sq_eq,
    PiLp.inner_apply,Real.inner_apply]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualAtom
