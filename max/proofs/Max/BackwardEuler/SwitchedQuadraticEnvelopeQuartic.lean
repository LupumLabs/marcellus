import Max.Frontiers.ActiveQuadraticQuartic
import Max.BackwardEuler.SwitchedQuadraticEnvelopeData

/-! # Exact quartic replay on the realized switched row -/

namespace Max.SwitchedQuadraticEnvelope

set_option autoImplicit false

open Max.ActiveQuadraticQuartic
open Matrix RemeshingQuadraticEnvelope

private def uAxis : Aug → ℚ := four 1 0 0 0
private def vAxis : Aug → ℚ := four 0 1 0 0
private def wAxis : Aug → ℚ := four 0 0 1 0

/-- The guard indices refer to the actual comparisons with Ju, Jw, and Jc. -/
def selectedTerms : List (Term Aug Piece) :=
  [.square (8/5) (vecMulVec uAxis (uAxis - wAxis)),
   .square (8/5) (vecMulVec wAxis (uAxis - wAxis)),
   .square 1 (diagonal (four 1 0 (-1) 0)),
   .product (81/10) (.guard 3) (.guard 4),
   .linearSquareMul (81/20) vAxis .derivative,
   .linearSquareMul (81/25) uAxis (.guard 5),
   .linearSquareMul (81/25) wAxis (.guard 5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem selected_quartic_checked :
    checkActiveRow (model.generator 0) pieces 2 selectedTerms = true := by
  decide +kernel

/-- Replay proves the J derivative on its whole closed active region. -/
theorem selected_derivative_nonpos (y : Aug → ℝ)
    (active : ∀ j, eval (pieces j) y ≤ eval (pieces 2) y) :
    eval (generatorDerivative (model.generator 0) (pieces 2)) y ≤ 0 :=
  derivative_nonpos_of_checkActiveRow selected_quartic_checked y active

set_option maxRecDepth 8192 in
/-- Dropping the product of the Ju and Jw comparisons breaks the identity. -/
theorem missing_guard_product_rejected :
    checkActiveRow (model.generator 0) pieces 2 (selectedTerms.eraseIdx 3) = false := by
  decide +kernel

/-- A cancellation by a negative square weight cannot admit a positive derivative. -/
theorem negative_square_rejected :
    check (1 : Form (Fin 1)) (fun _ : Unit => 0) [.square (-1) 1] = false := by
  decide +kernel

/-- info: 'Max.SwitchedQuadraticEnvelope.selected_derivative_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_derivative_nonpos

end Max.SwitchedQuadraticEnvelope
