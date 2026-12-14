import Max.BackwardEuler.SwitchedQuadraticEnvelopeData

/-! # The rate-complete boundary of the six-piece switched fixture -/

namespace Max.SwitchedQuadraticEnvelope.Endpoint

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix NNReal

private def plus : Aug → ℚ := four 1 0 1 0

private def minus : Aug → ℚ := four 1 0 (-1) 0

private def vAxis : Aug → ℚ := four 0 1 0 0

private def centeredV : Aug → ℚ := four (-1/8) 1 (-1/8) 0

private def factor (r s : ℚ) (a b : Aug → ℚ) : PsdFactor Aug :=
  ⟨four r s 0 0, four a b 0 0⟩

private def rateTo (i : Piece) (j : Piece) : ℚ := if j = i then 1 else 0

private def rates : Piece → Piece → ℚ :=
  ![rateTo 1, 0, 0, rateTo 2, rateTo 2, 0]

private def factors (m : Mode) (i : Piece) : PsdFactor Aug :=
  ![![factor (3/2) 3 plus minus, factor 3 0 minus 0, factor 1 0 plus 0,
      factor 1 0 plus 0, factor 1 0 plus 0, factor 2 1 plus minus],
    ![factor (3/2) 6 plus vAxis, factor 6 0 vAxis 0, factor 1 2 plus vAxis,
      factor 2 (31/32) centeredV plus, factor 2 (31/32) centeredV plus,
      factor 2 0 plus 0]] m i

/-- At `τ = 1/2`, the same piece formulas admit ordinary rate rows in both modes. -/
def certificate : GeneratorCertificate Coord Mode Piece where
  piece := piecesAt (1/2)
  row m i := ⟨rates i, factors m i⟩
  cap := capFactorsAt (1/2) (by norm_num)
  terminal := terminal

theorem accepted : checkGeneratorCertificate model certificate = true := by
  decide +kernel

theorem read_sq_le (word : List (Mode × ℝ≥0)) (x : Coord → ℝ) :
    (model.read (run model.apply word x) - model.read x)^2 ≤
      3 * (eval model.gram x - eval model.gram (run model.apply word x)) := by
  simpa only [show (model.budget : ℝ) = 3 by norm_num [model]] using
    read_sq_le_of_checkGeneratorCertificate accepted word x

end Max.SwitchedQuadraticEnvelope.Endpoint

/-- info: 'Max.SwitchedQuadraticEnvelope.Endpoint.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SwitchedQuadraticEnvelope.Endpoint.accepted
