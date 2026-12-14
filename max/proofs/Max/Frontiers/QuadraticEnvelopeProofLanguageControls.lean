import Max.Frontiers.ActiveQuadraticQuartic
import Max.Frontiers.QuadraticEnvelopeDirectModuleObstruction

/-! # A quartic proof at a contact that excludes the direct sphere module -/

namespace Max.QuadraticEnvelopeProofLanguageControls

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope ActiveQuadraticQuartic
open QuadraticEnvelopeDirectModuleObstruction (guardX guardY determinant zeroContact)
open scoped Matrix

private def derivative : Form (Fin 4) := diagonal ![1, 1, -1, -1]

private def equality : Form (Fin 4) :=
  vecMulVec ![0, 0, 1, 0] ![0, 0, 0, 1] - vecMulVec ![1, 0, 0, 0] ![0, 1, 0, 0]

private def guards : Fin 4 → Form (Fin 4) :=
  ![diagonal ![-1, 0, 0, 1], diagonal ![0, -1, 0, 1], equality, -equality]

private def terms : List (Term (Fin 4) (Fin 4)) :=
  [.product 1 .derivative (.guard 0), .product 1 .derivative (.guard 1),
   .linearSquareMul 1 ![0, 0, 1, 0] .derivative, .product 1 (.guard 0) (.guard 1),
   .linearSquareMul (1/4) ![0, 0, 1, 1] (.guard 2),
   .linearSquareMul (1/4) ![1, 1, 0, 0] (.guard 2),
   .linearSquareMul (1/4) ![0, 0, 1, -1] (.guard 3),
   .linearSquareMul (1/4) ![1, -1, 0, 0] (.guard 3)]

private theorem checked : check derivative guards terms = true := by decide +kernel

private theorem eval_derivative (y : Fin 4 → ℝ) : eval derivative y = -zeroContact y := by
  norm_num [derivative, zeroContact, eval, mulVec, dotProduct, Fin.sum_univ_four,
    diagonal_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  simp +decide
  ring

private theorem eval_guards (k : Fin 4) (y : Fin 4 → ℝ) :
    eval (guards k) y = ![guardX y, guardY y, determinant y, -determinant y] k := by
  fin_cases k <;> norm_num [guards, equality, guardX, guardY, determinant, eval, mulVec, dotProduct,
    vecMulVec, Fin.sum_univ_four, diagonal_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals
    try simp +decide
    ring

/-- The quartic identity reaches the same zero contact on the entire equality cone. -/
theorem quartic_zero_contact (y : Fin 4 → ℝ) (hx : 0 ≤ guardX y) (hy : 0 ≤ guardY y)
    (he : determinant y = 0) : 0 ≤ zeroContact y := by
  have nonnegative (k : Fin 4) : 0 ≤ eval (guards k) y := by
    rw [eval_guards]
    fin_cases k
    · exact hx
    · exact hy
    · change 0 ≤ determinant y
      simp [he]
    · change 0 ≤ -determinant y
      simp [he]
  simpa only [eval_derivative, neg_nonpos] using eval_nonpos_of_check checked y nonnegative

/-- Products of guards and derivative factors prove this row even though the
direct sphere module with the two equality ideals omits its target. -/
theorem zero_contact_language_separation :
    (∀ y : Fin 4 → ℝ, 0 ≤ guardX y → 0 ≤ guardY y → determinant y = 0 → 0 ≤ zeroContact y) ∧
      ¬ QuadraticEnvelopeDirectModuleObstruction.InDirectSphereModule (zeroContact MvPolynomial.X) :=
  ⟨quartic_zero_contact, QuadraticEnvelopeDirectModuleObstruction.zeroContact_not_mem_directSphereModule⟩

/-- info: 'Max.QuadraticEnvelopeProofLanguageControls.zero_contact_language_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_contact_language_separation

end Max.QuadraticEnvelopeProofLanguageControls
