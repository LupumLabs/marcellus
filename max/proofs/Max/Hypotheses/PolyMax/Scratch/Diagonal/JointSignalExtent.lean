import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalPressure

/-! # A net-charge radius from the actual force equation

Multiply the force by the cube of a nearest distance.
The error of replacing each resulting vector by its
value at that nearest label costs four site distances.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalExtent

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointDoseBalance (radial)
open JointSignalField Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l c : Fin n}
  {x v : Space} {k : Axis} {A B D P R t : ℝ} {E : Labels n}

private theorem cube {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (le : a ≤ b) :
    |1 - a^3*(1/b^3)| * b ≤ 3*(b-a) := by
  have h : a^3*(1/b^3) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact pow_le_pow_left₀ ha.le le _
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ a+2*b by positivity)]

theorem single (off : ∀ t, x ≠ p t) (near : dist x (p i) ≤ dist x (p l)) :
    ‖x-p i - (dist x (p i)^3 * (1/dist x (p l)^3)) • (x-p l)‖ ≤
      4*dist (p i) (p l) := by
  let c := dist x (p i)^3 * (1/dist x (p l)^3)
  have eq : x-p i - c • (x-p l) = p l-p i + (1-c) • (x-p l) := by
    rw [sub_smul,one_smul]
    abel
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm,dist_comm (p l)]
  unfold c
  linarith only [cube (dist_pos.mpr (off i)) (dist_pos.mpr (off l)) near,
    dist_triangle x (p i) (p l)]

variable (root : Equilibrium p q x)
include root

theorem moment (i : Fin n) (near : ∀ l, dist x (p i) ≤ dist x (p l)) :
    |∑ l, q l| * dist x (p i) ≤ 4*∑ l, |q l| * dist (p i) (p l) := by
  let f (l : Fin n) := x-p i - (dist x (p i)^3 * (1/dist x (p l)^3)) • (x-p l)
  have eq : (∑ l, q l) • (x-p i) = ∑ l, q l • f l := by
    have clear : ∑ l, q l • ((dist x (p i)^3 * (1/dist x (p l)^3)) • (x-p l)) =
        dist x (p i)^3 • field p q x := by
      rw [field,smul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_smul,smul_smul,weight]
      congr 1
      ring
    rw [root.2,smul_zero] at clear
    simp only [f,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at clear ⊢
    rw [clear,sub_zero]
  rw [dist_eq_norm,← Real.norm_eq_abs,← norm_smul,eq,Finset.mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun l _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (single root.1 (near l)) (abs_nonneg _)

theorem radius [NeZero n] (wide : ∀ i l, dist (p i) (p l) ≤ D) (l : Fin n) :
    |∑ i, q i| * dist x (p l) ≤ 5*(∑ i, |q i|)*D := by
  obtain ⟨i,_,near⟩ := exists_min_image univ (fun a => dist x (p a)) univ_nonempty
  have e := moment root i (fun a => near a (mem_univ _))
  have r : ∑ a, |q a| * dist (p i) (p a) ≤ (∑ a, |q a|)*D := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (wide i a) (abs_nonneg _)
  have h := (dist_triangle x (p i) (p l)).trans (add_le_add le_rfl (wide i l))
  linarith only [e,r,mul_le_mul_of_nonneg_left h (abs_nonneg (∑ i, q i)),
    mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs q univ) (dist_nonneg.trans (wide i i))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalExtent
