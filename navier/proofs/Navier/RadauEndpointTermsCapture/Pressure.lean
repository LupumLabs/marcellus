import Navier.RadauEndpointTermsCapture.Real
import Navier.Grid3.PressureDual

/-! The signed pressure residual of the same prepared Radau step whose
derivative terms were selected and merged for each admitted grid cell. -/

open Aeneas Aeneas.Std Result
open NavierArithmeticSource.reference.triple (Term)
open NavierGrid3Source.cartesian.grid3
open NavierRadauEndpointTermsCapture.cartesian.stokes3
  (FaceAcceleration3 KinematicPressure3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau.endpoint_divergence
  (select_terms)
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.endpoint_divergence
  (RadauEndpointDerivativeDivergence3)
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.Semantics.PressureBounds (squareSum)
open Navier.Semantics.TransientStokes (dot)
open scoped NNReal

set_option autoImplicit false

namespace Navier.RadauEndpointTermsCapture

open Grid3 FaceTable MomentumTransport RadauMomentumTransport RadauEndpointDivergence

noncomputable section

/-- The stored physical force at each stage of the accepted step. -/
def stageForce (p : PreparedRadauTransport3) : Fin 2 → FaceAcceleration3 :=
  Fin.cases p.receipt.forcing.one_third (fun _ => p.receipt.forcing.endpoint)

/-- The second-stage pressure is the pressure in the candidate frame. -/
def stagePressure (p : PreparedRadauTransport3) : Fin 2 → KinematicPressure3 :=
  Fin.cases p.receipt.one_third.pressure (fun _ => p.candidate.pressure)

def rateWord (p : PreparedRadauTransport3) (axis : Axis3) : U64 :=
  (p.source.current.velocity.operator.rates.val[(axisPosition axis).val]'(by simp)).bits

def rateValue (p : PreparedRadauTransport3) (axis : Axis3) : ℝ :=
  rationalWord (rateWord p axis)

/-- All physical fields have the source operator and their full lengths in
its admitted layout. The finite-word and coefficient premises apply to the
values read from the prepared step. -/
structure PressureInputs (p : PreparedRadauTransport3) : Prop where
  admitted : AdmittedIntegerLayout (sourceLayout p)
  velocity : FieldsFit p
  forceLength : ∀ stage, (stageForce p stage).values.val.length = (sourceLayout p).faces.val
  pressureLength : ∀ stage, (stagePressure p stage).values.val.length = (sourceLayout p).cells.val
  oneThirdOperator : p.receipt.one_third.velocity.operator = p.source.current.velocity.operator
  endpointOperator : p.candidate.velocity.operator = p.source.current.velocity.operator
  forceOperator : ∀ stage, (stageForce p stage).operator = p.source.current.velocity.operator
  pressureOperator : ∀ stage, (stagePressure p stage).operator = p.source.current.velocity.operator
  forceFinite : ∀ stage word, word ∈ (stageForce p stage).values.val →
    Word.exponent word.bits < 2047
  pressureFinite : ∀ stage word, word ∈ (stagePressure p stage).values.val →
    Word.exponent word.bits < 2047
  selectedFinite : ∀ cell, WordsFinite (storedWords p admitted velocity cell)
  timestepFinite : Word.exponent p.receipt.timestep.bits < 2047
  timestepPositive : 0 < timestepValue p
  inverseNonnegative : ∀ axis, 0 ≤ inverseValue p axis
  rateFinite : ∀ axis, Word.exponent (rateWord p axis) < 2047
  rateNonnegative : ∀ axis, 0 ≤ rateValue p axis

def forceValues (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    Stages (sourceLayout p) :=
  fun stage => faceValues p (stageForce p stage).values (inputs.forceLength stage)

def pressureValues (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    Pressures (sourceLayout p) :=
  fun stage cell => rationalWord ((stagePressure p stage).values.val[cell.val]'(by
    rw [inputs.pressureLength stage]
    exact cell.isLt)).bits

/-- The stored viscous rates are decoded independently of the inverse spacings. -/
def rateValues (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (axis : Axis3) : ℝ≥0 :=
  ⟨rateValue p axis, inputs.rateNonnegative axis⟩

/-- One exact selection and signed merge for every cell of the same owner. -/
structure EndpointRows (p : PreparedRadauTransport3) where
  terms : Cells (sourceLayout p) → Std.Array Term 18#usize
  negative : Cells (sourceLayout p) → Bool
  numerator : Cells (sourceLayout p) → NavierArithmeticSource.reference.Register 99#usize
  selected : ∀ cell, select_terms p (wordOfFin (sourceLayout p).cells cell) = ok (some (terms cell))
  merged : ∀ cell,
    NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines (terms cell) =
      ok (.Ok (negative cell, numerator cell))

theorem endpoint_rows_exist (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    Nonempty (EndpointRows p) := by
  have calls := fun cell =>
    selected_merge_real p inputs.admitted inputs.velocity cell (inputs.selectedFinite cell)
      inputs.inverseNonnegative inputs.timestepPositive
  choose terms negative numerator selected merged _ using calls
  exact ⟨⟨terms, negative, numerator, selected, merged⟩⟩

/-- The wrapper supplies the owner and cell identities together with the
retained selector and merge calls. -/
def EndpointRows.ofRetained (p : PreparedRadauTransport3)
    (rows : Cells (sourceLayout p) → RadauEndpointDerivativeDivergence3)
    (owner : ∀ cell, (rows cell).prepared = p)
    (calls : ∀ cell, RowCalls (rows cell)
      (Fin.cast (congrArg (fun q => (sourceLayout q).cells.val) (owner cell).symm) cell)) :
    EndpointRows p where
  terms cell := (rows cell).terms
  negative cell := (rows cell).negative
  numerator cell := (rows cell).numerator
  selected cell := by
    have sameCell : (rows cell).cell = wordOfFin (sourceLayout p).cells cell := by
      apply UScalar.eq_of_val_eq
      rw [(calls cell).cellWord, wordOfFin_val, wordOfFin_val]
      rfl
    simpa only [owner cell, sameCell] using (calls cell).selected
  merged cell := (calls cell).merged

def EndpointRows.value {p : PreparedRadauTransport3} (rows : EndpointRows p)
    (cell : Cells (sourceLayout p)) : ℝ :=
  (signedUnits (rows.negative cell) (rows.numerator cell) : ℝ) / 2 ^ 3222

theorem EndpointRows.value_eq {p : PreparedRadauTransport3} (rows : EndpointRows p)
    (inputs : PressureInputs p) (cell : Cells (sourceLayout p)) :
    rows.value cell =
      2 * timestepValue p * endpointDivergence p inputs.admitted inputs.velocity cell
        inputs.inverseNonnegative := by
  obtain ⟨terms, negative, numerator, selected, merged, value⟩ :=
    selected_merge_real p inputs.admitted inputs.velocity cell (inputs.selectedFinite cell)
      inputs.inverseNonnegative inputs.timestepPositive
  have sameTerms := Option.some.inj (Result.ok.inj ((rows.selected cell).symm.trans selected))
  have retained := rows.merged cell
  rw [sameTerms] at retained
  have sameOutput : (rows.negative cell, rows.numerator cell) = (negative, numerator) :=
    core.result.Result.Ok.inj (Result.ok.inj (retained.symm.trans merged))
  exact (congrArg (fun pair => (signedUnits pair.1 pair.2 : ℝ) / 2 ^ 3222) sameOutput).trans value

/-- The exact momentum defect uses the retained stage pressures and forces
with the inverse-tableau derivative and the stored coefficient words. -/
def momentumResidual (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    Stages (sourceLayout p) :=
  residual (sourceLayout p) inputs.admitted (inverseValues p inputs.inverseNonnegative)
    (rateValues p inputs) (timestepValue p)
    (faceValues p p.source.current.velocity.values inputs.velocity.source)
    (stageValues p inputs.velocity) (forceValues p inputs) (pressureValues p inputs)

private def endpointRhs (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    Faces (sourceLayout p) → ℝ :=
  fun face => forceValues p inputs 1 face -
    CenteredMomentumTransport.transport (sourceLayout p) inputs.admitted
      (inverseValues p inputs.inverseNonnegative) (stageValues p inputs.velocity 1) face +
    (Viscosity.model (sourceLayout p) inputs.admitted (rateValues p inputs)).rhs
      (stageValues p inputs.velocity 1) face +
    momentumResidual p inputs 1 face

/-- The signed pressure residual preserves the original doubled timestep
and the full endpoint momentum defect. -/
def pressureResidual (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (pRef : Cells (sourceLayout p) → ℝ) : Cells (sourceLayout p) → ℝ :=
  fun cell => rows.value cell -
    (2 * timestepValue p) * divergence (sourceLayout p) inputs.admitted
      (inverseValues p inputs.inverseNonnegative) (endpointRhs p inputs) cell -
    (2 * timestepValue p) *
      (model (sourceLayout p) inputs.admitted (inverseValues p inputs.inverseNonnegative)).laplacian
        pRef cell

theorem pressure_residual_eq (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (pRef : Cells (sourceLayout p) → ℝ) :
    pressureResidual p inputs rows pRef =
      (2 * timestepValue p) •
        (model (sourceLayout p) inputs.admitted (inverseValues p inputs.inverseNonnegative)).laplacian
          (pressureValues p inputs 1 - pRef) := by
  funext cell
  let c := inverseValues p inputs.inverseNonnegative
  have compat := pressure_compatibility_inexact (sourceLayout p) inputs.admitted c
    (rateValues p inputs) (timestepValue p)
    (faceValues p p.source.current.velocity.values inputs.velocity.source)
    (stageValues p inputs.velocity) (forceValues p inputs) (pressureValues p inputs) 1 cell
  have laplace :
      endpointDivergence p inputs.admitted inputs.velocity cell inputs.inverseNonnegative -
        divergence (sourceLayout p) inputs.admitted c (endpointRhs p inputs) cell =
        (model (sourceLayout p) inputs.admitted c).laplacian (pressureValues p inputs 1) cell := by
    unfold endpointDivergence endpointRhs momentumResidual
    simpa only [MomentumTransport.divergence, Semantics.CartesianProjection.Model.laplacian,
      neg_sub] using
      (congrArg (fun value : ℝ => -value) compat).symm
  dsimp only [c] at laplace
  simp only [pressureResidual, rows.value_eq inputs cell, PressureKernel.laplacian_sub,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← mul_sub, laplace]

/-- The squared margin uses the full signed residual and the actual dual defect
at the same scale and with the centered pressure observation. -/
theorem pressure_correction_radius (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (pRef row dual : Cells (sourceLayout p) → ℝ)
    (positive : ∀ axis, 0 < inverseValue p axis)
    {radius : ℝ} (nonnegative : 0 ≤ radius)
    (margin : squareSum (PressureDual.dualDefect inputs.admitted
      (inverseValues p inputs.inverseNonnegative) (2 * timestepValue p) row dual) *
      squareSum (pressureResidual p inputs rows pRef) ≤
        (2 * timestepValue p *
          PressureEstimate.chordGap (sourceLayout p) (inverseValues p inputs.inverseNonnegative) *
          radius) ^ 2) :
    |PressureDual.observe row (pressureValues p inputs 1) - PressureDual.observe row pRef -
      dot dual (pressureResidual p inputs rows pRef)| ≤ radius :=
  PressureDual.correction_radius inputs.admitted (inverseValues p inputs.inverseNonnegative)
    positive (mul_pos (by norm_num) inputs.timestepPositive) row dual
    (pressureValues p inputs 1) pRef _ (pressure_residual_eq p inputs rows pRef) nonnegative margin

end
end Navier.RadauEndpointTermsCapture

/-- info: 'Navier.RadauEndpointTermsCapture.endpoint_rows_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.endpoint_rows_exist

/-- info: 'Navier.RadauEndpointTermsCapture.EndpointRows.ofRetained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.EndpointRows.ofRetained

/-- info: 'Navier.RadauEndpointTermsCapture.EndpointRows.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.EndpointRows.value_eq

/-- info: 'Navier.RadauEndpointTermsCapture.pressure_residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.pressure_residual_eq

/-- info: 'Navier.RadauEndpointTermsCapture.pressure_correction_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.pressure_correction_radius
