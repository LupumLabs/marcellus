import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeSource

/-! # The three physical contractions with their original scales

Use the same full spatial derivative in the transverse
equation and in the effective quartic.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTest

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

omit [NeZero n] in
theorem gradient (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    action p q x (slope p q x) (fun i => tilt (ray p x i) v w) =
      ⟪w,J p q x v⟫ / slope p q x := by
  rw [JointThreeKernel.first off,Finset.sum_div,action]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem quadratic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e w : Space) :
    action p q x (slope p q x) (fun i => short p x i * angular (ray p x i) e w) =
      gap p x * ⟪w,H p q x e e⟫ / slope p q x := by
  rw [second off,Finset.mul_sum,Finset.sum_div,action]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [short,weight]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem cubic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (he : ‖e‖ = 1) :
    action p q x (slope p q x) (fun i => short p x i^2 * line ⟪ray p x i,e⟫) =
      gap p x^2 * ⟪e,T p q x e e e⟫ / slope p q x := by
  rw [third off q he,Finset.mul_sum,Finset.sum_div,action]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [short,weight]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem angular_bound (off : ∀ i, x ≠ p i) (he : ‖e‖ = 1) (w : Space) (i : Fin n) :
    |short p x i * angular (ray p x i) e w| ≤ 24*‖w‖ := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (radius off i)).trans (square (unit off i) he w)

variable (h : Model ι p q Q x δ)
include h

theorem first_error (v w : Space) :
    |(∑ i, coeff ι p q Q x i * tilt (ray p x (ι i)) v w) -
      ⟪w,J p q x v⟫ / slope p q x| ≤ δ*(4*‖v‖*‖w‖) := by
  rw [← gradient h.root.1]
  exact h.error (fun i => linear (unit h.root.1 i) v w)

theorem second_error (he : ‖e‖ = 1) (w : Space) :
    |(∑ i, coeff ι p q Q x i * (short p x (ι i)*angular (ray p x (ι i)) e w)) -
      gap p x * ⟪w,H p q x e e⟫ / slope p q x| ≤ δ*(24*‖w‖) := by
  rw [← quadratic h.root.1]
  exact h.error (angular_bound h.root.1 he w)

theorem third_error (he : ‖e‖ = 1) :
    |(∑ i, coeff ι p q Q x i * (short p x (ι i)^2*line ⟪ray p x (ι i),e⟫)) -
      gap p x^2 * ⟪e,T p q x e e e⟫ / slope p q x| ≤ δ*204 := by
  rw [← cubic h.root.1 q he]
  apply h.error (a := fun i => short p x i^2 * line ⟪ray p x i,e⟫)
  intro i
  rw [abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (radius h.root.1 i))).trans (fourth (unit h.root.1 i) he)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTest
