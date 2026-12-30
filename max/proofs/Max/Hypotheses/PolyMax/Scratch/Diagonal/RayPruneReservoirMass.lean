import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoir
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Testing every signed projection after the common choice

Every sender outside the fixed receiver set costs k copies of
its observed magnitude on receivers alone. This holds for every
linear combination of the measurements with fresh coefficients
at every sender. A zero observation creates no strict inequality.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirMass

open Finset RayPruneReservoir
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] {X : I → D → ℝ} {S : Finset I}
  {i : I} {k : ℕ} {f : I → ℝ}

def Test (X : I → D → ℝ) (f : I → ℝ) :=
  ∃ a : D → ℝ, ∀ i, ∑ r, a r * X i r = f i

theorem expand (a : D → ℝ) (ok : Keeps X S k) (hi : i ∉ S) :
    ∃ w : I → ℝ, (∀ j, |w j| ≤ 1) ∧
      (∑ j ∈ S, w j * ∑ r, a r * X j r) = (k : ℝ) * ∑ r, a r * X i r := by
  obtain ⟨w,small,away,eq⟩ := ok i hi
  refine ⟨w,small,?_⟩
  rw [Finset.sum_subset (subset_univ S) (fun j _ no => by rw [away j no,zero_mul])]
  simp_rw [Finset.mul_sum,mul_left_comm (w _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,eq,mul_left_comm (a _)]
  rw [Finset.mul_sum]

theorem subtotal (test : Test X f) (ok : Keeps X S k) (hi : i ∉ S) :
    (k : ℝ) * |f i| ≤ ∑ j ∈ S, |f j| := by
  obtain ⟨a,ha⟩ := test
  obtain ⟨w,small,eq⟩ := expand a ok hi
  simp_rw [ha] at eq
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ k),← abs_mul,← eq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (small j)

theorem full (test : Test X f) (ok : Keeps X S k) (hi : i ∉ S) :
    ((k : ℝ)+1) * |f i| ≤ ∑ j, |f j| := by
  rw [add_mul,one_mul,add_comm]
  apply le_trans (add_le_add le_rfl (subtotal test ok hi))
  rw [← Finset.sum_insert (f := fun j => |f j|) hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

theorem strict (test : Test X f) (ok : Keeps X S k) (hi : i ∉ S) (live : f i ≠ 0) :
    (k : ℝ) * |f i| < ∑ j, |f j| :=
  (mul_lt_mul_of_pos_right (lt_add_one _) (abs_pos.mpr live)).trans_le (full test ok hi)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirMass
