import Navier.RadauEndpointTermsCapture.Selection
import Navier.RadauEndpointDivergenceCapture.Exact

open Aeneas Aeneas.Std Result
open NavierArithmeticSource.reference.triple (Term)
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.TripleRow
open NavierGrid3Source.cartesian.grid3
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau.endpoint_divergence
open Navier.RadauEndpointDivergenceCapture (leftTerms rightTerms two_nines_returns)
open scoped NNReal

set_option autoImplicit false

namespace Navier.RadauEndpointTermsCapture

open Grid3 FaceTable RadauEndpointDivergence RadauMomentumTransport

noncomputable section

/-- Read the same complete face field through its stored rational words. -/
def faceValues (p : PreparedRadauTransport3) (v : StoredVec)
    (fit : v.val.length = (sourceLayout p).faces.val) (face : Faces (sourceLayout p)) : ℝ :=
  rationalWord (v.val[face.val]'(by rw [fit]; exact face.isLt)).bits

def stageValues (p : PreparedRadauTransport3) (fit : FieldsFit p) : Stages (sourceLayout p) :=
  Fin.cases (faceValues p p.receipt.one_third.velocity.values fit.oneThird)
    (fun _ => faceValues p p.candidate.velocity.values fit.endpoint)

def inverseValue (p : PreparedRadauTransport3) (axis : Axis3) : ℝ :=
  rationalWord (p.source.current.velocity.operator.inverse_spacing.val[(axisPosition axis).val]'(by
    simp)).bits

def inverseValues (p : PreparedRadauTransport3) (nonnegative : ∀ axis, 0 ≤ inverseValue p axis)
    (axis : Axis3) : ℝ≥0 := ⟨inverseValue p axis, nonnegative axis⟩

private theorem axisPosition_axisOf (axis : Fin 3) : axisPosition (axisOf axis) = axis := by
  fin_cases axis <;> rfl

theorem stored_fields_captured (p : PreparedRadauTransport3)
    (a : AdmittedIntegerLayout (sourceLayout p)) (fit : FieldsFit p)
    (cell : Cells (sourceLayout p)) (nonnegative : ∀ axis, 0 ≤ inverseValue p axis) :
    CapturedFields (sourceLayout p) a cell (storedWords p a fit cell)
      (inverseValues p nonnegative) (rationalWord p.receipt.timestep.bits)
      (faceValues p p.source.current.velocity.values fit.source) (stageValues p fit) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro axis
    exact ⟨rfl, rfl⟩
  · intro axis
    exact ⟨rfl, rfl⟩
  · intro axis
    exact ⟨rfl, rfl⟩
  · intro axis
    change (rationalWord ((storedWords p a fit cell).inverseSpacing axis) : ℝ) =
      rationalWord (p.source.current.velocity.operator.inverse_spacing.val[
        (axisPosition (axisOf axis)).val]'(by simp)).bits
    rw [axisPosition_axisOf]
    rfl

theorem selection_merges (p : PreparedRadauTransport3)
    (a : AdmittedIntegerLayout (sourceLayout p)) (fit : FieldsFit p)
    (cell : Cells (sourceLayout p)) (finite : WordsFinite (storedWords p a fit cell)) :
    ∃ (terms : Std.Array Term 18#usize) (negative : Bool)
        (numerator : NavierArithmeticSource.reference.Register 99#usize),
      select_terms p (wordOfFin (sourceLayout p).cells cell) = ok (some terms) ∧
      terms.val = signedTerms (storedWords p a fit cell) ∧
      NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines terms =
        ok (.Ok (negative, numerator)) ∧
      (if negative then -(denote numerator : Int) else denote numerator) =
        wordValue (terms.to_slice) ∧
      negative = decide (wordValue (terms.to_slice) < 0) := by
  let words := storedWords p a fit cell
  let terms := Array.make 18#usize (signedTerms words) (by simp [signedTerms, axisTerms])
  have ⟨first, last⟩ := groups_admitted words finite
  obtain ⟨negative, n, merged, _, exact_n, sign⟩ := two_nines_returns terms first last
  exact ⟨terms, negative, n, selection_returns p a fit cell, rfl, merged, exact_n, sign⟩

end

end Navier.RadauEndpointTermsCapture

/-- info: 'Navier.RadauEndpointTermsCapture.stored_fields_captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.stored_fields_captured

/-- info: 'Navier.RadauEndpointTermsCapture.selection_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.selection_merges
