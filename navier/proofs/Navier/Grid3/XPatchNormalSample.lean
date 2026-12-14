import Navier.Grid3.XPatchRadauPressure
import Navier.Grid3Source.StressIncidence

/-! Exact meaning of the six-term X-normal sample defect, using the
source-backed backward X stress pair and retained endpoint frame words. -/

open Aeneas Aeneas.Std Result
open NavierArithmeticSource.reference.triple (Term Row evaluate)
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.stress (velocity_pair)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.MomentumAssembly (tripleTerm tripleTerm_rational)
open Navier.SourceProofs.Arithmetic.TripleAdmission
open Navier.SourceProofs.Arithmetic.TripleRow
open Navier.RadauEndpointTermsCapture
open Navier.Grid3Source
open Navier.Semantics.TransientStokes (dot)

set_option autoImplicit false
set_option exponentiation.threshold 8192

namespace Navier.Grid3.XPatchNormalSample

open FaceTable RadauMomentumTransport

noncomputable section

structure Words where
  sample : U64
  pressure : U64
  viscosity : U64
  inverse : U64
  positiveVelocity : U64
  negativeVelocity : U64

private abbrev one : U64 := NavierArithmeticSource.reference.momentum.ONE

def terms (words : Words) : Std.Array Term 6#usize :=
  let subtractPositive := tripleTerm true words.viscosity words.inverse words.positiveVelocity
  let addNegative := tripleTerm false words.viscosity words.inverse words.negativeVelocity
  Std.Array.make 6#usize [
    tripleTerm false one one words.sample,
    tripleTerm false one one words.pressure,
    subtractPositive, subtractPositive, addNegative, addNegative
  ]

def rationalDefect (words : Words) : ℚ :=
  rationalWord words.sample + rationalWord words.pressure -
    2 * rationalWord words.viscosity * rationalWord words.inverse *
      (rationalWord words.positiveVelocity - rationalWord words.negativeVelocity)

private theorem one_rational : rationalWord one = 1 :=
  MomentumAssembly.one_rational

private theorem terms_sum (words : Words) :
    (((terms words).to_slice.val.map rationalTerm).sum) = rationalDefect words := by
  simp only [terms, Std.Array.to_slice, Std.Array.make, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, tripleTerm_rational, one_rational, Bool.false_eq_true,
    ↓reduceIte, one_mul, add_zero]
  unfold rationalDefect
  ring

def FiniteWords (words : Words) : Prop :=
  Word.exponent words.sample < 2047 ∧ Word.exponent words.pressure < 2047 ∧
    Word.exponent words.viscosity < 2047 ∧ Word.exponent words.inverse < 2047 ∧
    Word.exponent words.positiveVelocity < 2047 ∧ Word.exponent words.negativeVelocity < 2047

private theorem terms_admitted (words : Words) (finite : FiniteWords words) :
    InputAdmitted (terms words).to_slice := by
  obtain ⟨sample, pressure, viscosity, inverse, positive, negative⟩ := finite
  have unit : Word.exponent one < 2047 := MomentumAssembly.one_finite
  refine ⟨by simp [terms, Std.Array.to_slice], ?_⟩
  intro index _
  let term := rawAt (terms words).to_slice index
  change RawFinite term
  have member : term ∈ (terms words).to_slice.val :=
    List.getElem_mem (l := (terms words).to_slice.val) index.isLt
  simp only [terms, Std.Array.to_slice, Std.Array.make, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with h | h | h | h | h | h <;> rw [h]
  · exact ⟨unit, unit, sample⟩
  · exact ⟨unit, unit, pressure⟩
  · exact ⟨viscosity, inverse, positive⟩
  · exact ⟨viscosity, inverse, positive⟩
  · exact ⟨viscosity, inverse, negative⟩
  · exact ⟨viscosity, inverse, negative⟩

theorem evaluated_defect (words : Words) (row : Row)
    (called : evaluate (terms words).to_slice = ok (.Ok row)) :
    MomentumMeaning.returnedReal row = (rationalDefect words : ℝ) := by
  exact congrArg (fun value : ℚ => (value : ℝ))
    ((successful_rational _ row called).trans (terms_sum words))

theorem evaluate_returns (words : Words) (finite : FiniteWords words) :
    ∃ row, evaluate (terms words).to_slice = ok (.Ok row) ∧
      MomentumMeaning.returnedReal row = (rationalDefect words : ℝ) := by
  obtain ⟨row, called, _⟩ := evaluate_admitted _ (terms_admitted words finite)
  exact ⟨row, called, evaluated_defect words row called⟩

/-- The candidate operator's actual Layout3 call selects the backward X pair. -/
theorem prepared_pair (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (cell : Cells (sourceLayout p)) :
    velocity_pair p.candidate.velocity.operator.grid.layout
      (wordOfFin (sourceLayout p).cells cell) Axis3.X Axis3.X false =
      ok (some (StressIncidence.pair (sourceLayout p) inputs.admitted cell 0 0 false)) := by
  rw [inputs.endpointOperator]
  exact StressIncidence.pair_source (sourceLayout p) inputs.admitted cell 0 0 false

private def candidateWord (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (face : Faces (sourceLayout p)) : U64 :=
  (p.candidate.velocity.values.val[face.val]'(by
    rw [inputs.velocity.endpoint]
    exact face.isLt)).bits

/-- Pressure, viscosity, inverse spacing and the two selected face words
are read from the candidate. The sample word comes from the retained normal column. -/
def preparedWords (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (cell : Cells (sourceLayout p)) (sample : U64) : Words where
  sample := sample
  pressure := (p.candidate.pressure.values.val[cell.val]'(by
    have length : p.candidate.pressure.values.val.length = (sourceLayout p).cells.val :=
      inputs.pressureLength 1
    rw [length]
    exact cell.isLt)).bits
  viscosity := p.candidate.velocity.operator.viscosity.bits
  inverse := (p.candidate.velocity.operator.inverse_spacing.val[0]'(by simp)).bits
  positiveVelocity := candidateWord p inputs
    (StressIncidence.positiveIndex (sourceLayout p) inputs.admitted cell 0 0 false)
  negativeVelocity := candidateWord p inputs
    (StressIncidence.negativeIndex (sourceLayout p) inputs.admitted cell 0 0 false)

/-- The emitted evaluator receives the selected terms for the supplied sample
word. The outer producer identifies that word with its retained X column. -/
theorem prepared_sample_eq (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (cell : Cells (sourceLayout p)) (retained : Cells (sourceLayout p) → U64)
    (sample : U64) (sampleWord : sample = retained cell) (row : Row)
    (called : evaluate (terms (preparedWords p inputs cell sample)).to_slice = ok (.Ok row)) :
    MomentumMeaning.returnedReal row =
      (rationalWord (retained cell) : ℝ) -
        StressFlux.normal (sourceLayout p) inputs.admitted
          (inverseValues p inputs.inverseNonnegative)
          (rationalWord p.candidate.velocity.operator.viscosity.bits)
          (stageValues p inputs.velocity 1) (pressureValues p inputs 1) 0 cell := by
  rw [evaluated_defect _ row called, ← sampleWord, ← StressIncidence.sourceNormal_eq]
  unfold rationalDefect StressIncidence.sourceNormal StressIncidence.difference preparedWords
  push_cast
  have inverse :
      (rationalWord (p.candidate.velocity.operator.inverse_spacing.val[0]'(by simp)).bits : ℝ) =
        (inverseValues p inputs.inverseNonnegative (axisOf 0) : ℝ) := by
    rw [inputs.endpointOperator]
    rfl
  rw [inverse]
  change (rationalWord sample : ℝ) + pressureValues p inputs 1 cell -
      2 * (rationalWord p.candidate.velocity.operator.viscosity.bits : ℝ) *
        (inverseValues p inputs.inverseNonnegative (axisOf 0) : ℝ) *
        (stageValues p inputs.velocity 1 (StressIncidence.positiveIndex
            (sourceLayout p) inputs.admitted cell 0 0 false) -
          stageValues p inputs.velocity 1 (StressIncidence.negativeIndex
            (sourceLayout p) inputs.admitted cell 0 0 false)) = _
  ring

/-- The exact viscous part of the X-normal sample on the retained endpoint. -/
def viscousX (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (cell : Cells (sourceLayout p)) : ℝ :=
  2 * (rationalWord p.candidate.velocity.operator.viscosity.bits : ℝ) *
    StressFlux.normalStrain (sourceLayout p) inputs.admitted
      (inverseValues p inputs.inverseNonnegative) (stageValues p inputs.velocity 1) 0 cell

/-- The retained X-normal words use the same grid and signed patch weights
as the exact discrete viscous reference. -/
theorem sample_defect_eq (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : XPatchRadauPressure.PatchGeometry) (sample : Cells (sourceLayout p) → U64)
    (rows : Cells (sourceLayout p) → Row)
    (calls : ∀ cell, evaluate (terms (preparedWords p inputs cell (sample cell))).to_slice =
      ok (.Ok (rows cell))) :
    XPatchRadauPressure.sampleDefect p inputs geometry sample (viscousX p inputs) =
      XPatchPressure.orientation (geometry.words p) * ∑ cell,
        XPatchPressure.rawWeight inputs.admitted (geometry.words p) cell *
          MomentumMeaning.returnedReal (rows cell) := by
  unfold XPatchRadauPressure.sampleDefect dot
  refine congrArg (fun total : ℝ => XPatchPressure.orientation (geometry.words p) * total) ?_
  apply Finset.sum_congr rfl
  intro cell _
  apply congrArg (fun value : ℝ =>
    XPatchPressure.rawWeight inputs.admitted (geometry.words p) cell * value)
  exact (prepared_sample_eq p inputs cell sample (sample cell) rfl (rows cell) (calls cell)).symm

/-- Outward signed term limits can cancel before the final absolute value.
This supplies the sample allowance in the rounded patch comparison. -/
theorem sample_bound_of_rows (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : XPatchRadauPressure.PatchGeometry) (sample : Cells (sourceLayout p) → U64)
    (rows : Cells (sourceLayout p) → Row)
    (calls : ∀ cell, evaluate (terms (preparedWords p inputs cell (sample cell))).to_slice =
      ok (.Ok (rows cell)))
    (lower upper : Cells (sourceLayout p) → ℝ)
    (bounds : ∀ cell,
      lower cell ≤
        XPatchPressure.rawWeight inputs.admitted (geometry.words p) cell *
          MomentumMeaning.returnedReal (rows cell) ∧
      XPatchPressure.rawWeight inputs.admitted (geometry.words p) cell *
        MomentumMeaning.returnedReal (rows cell) ≤ upper cell)
    (radius : ℝ) (lowerMargin : -radius ≤ ∑ cell, lower cell)
    (upperMargin : (∑ cell, upper cell) ≤ radius) :
    |XPatchRadauPressure.sampleDefect p inputs geometry sample (viscousX p inputs)| ≤ radius := by
  have orientation : |XPatchPressure.orientation (geometry.words p)| = 1 := by
    unfold XPatchPressure.orientation
    split <;> simp
  rw [sample_defect_eq p inputs geometry sample rows calls, abs_mul, orientation, one_mul]
  exact abs_le.mpr ⟨lowerMargin.trans (Finset.sum_le_sum fun cell _ => (bounds cell).1),
    (Finset.sum_le_sum fun cell _ => (bounds cell).2).trans upperMargin⟩

end
end Navier.Grid3.XPatchNormalSample

/-- info: 'Navier.Grid3.XPatchNormalSample.evaluate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchNormalSample.evaluate_returns

/-- info: 'Navier.Grid3.XPatchNormalSample.prepared_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchNormalSample.prepared_pair

/-- info: 'Navier.Grid3.XPatchNormalSample.prepared_sample_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchNormalSample.prepared_sample_eq

/-- info: 'Navier.Grid3.XPatchNormalSample.sample_defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchNormalSample.sample_defect_eq

/-- info: 'Navier.Grid3.XPatchNormalSample.sample_bound_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchNormalSample.sample_bound_of_rows
