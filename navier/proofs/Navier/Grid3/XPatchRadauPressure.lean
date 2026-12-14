import Navier.RadauEndpointTermsCapture.Pressure
import Navier.Grid3.XPatchPressureGauge

/-! The X-normal patch and the signed dual pressure correction use the same
original endpoint pressure and tangent length words of one prepared Radau step. -/

namespace Navier.Grid3.XPatchRadauPressure

open Aeneas Aeneas.Std
open NavierGrid3Source.cartesian.grid3.layout
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Semantics.PressureBounds (centered mean squareSum)
open Navier.Semantics.TransientStokes (dot)
open FaceTable

set_option autoImplicit false

noncomputable section

/-- The exact turn words and orientation of an admitted X-normal request. -/
structure PatchGeometry where
  negative : Bool
  plane : XPatchPressure.TurnWords
  startY : XPatchPressure.TurnWords
  startZ : XPatchPressure.TurnWords
  spanY : XPatchPressure.TurnWords
  spanZ : XPatchPressure.TurnWords

/-- The X patch reads the prepared grid's original tangent words in Y,Z order. -/
def PatchGeometry.words (geometry : PatchGeometry) (p : PreparedRadauTransport3) : XPatchPressure.Words :=
  let lengths := p.source.current.velocity.operator.grid.lengths
  { negative := geometry.negative
    plane := geometry.plane
    startY := geometry.startY
    startZ := geometry.startZ
    spanY := geometry.spanY
    spanZ := geometry.spanZ
    lengthY := (lengths.val[1]'(by rw [lengths.property]; decide)).bits
    lengthZ := (lengths.val[2]'(by rw [lengths.property]; decide)).bits }

theorem tangentLengths_eq_candidate (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) :
    let lengths := p.candidate.velocity.operator.grid.lengths
    XPatchPressureGauge.lengths (geometry.words p) = Array.make 2#usize
      [(lengths.val[1]'(by rw [lengths.property]; decide)).bits,
        (lengths.val[2]'(by rw [lengths.property]; decide)).bits] := by
  dsimp only
  rw [inputs.endpointOperator]
  rfl

/-- These are the candidate frame's stored pressure words in source cell order. -/
def endpointWords (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    Cells (sourceLayout p) → U64 :=
  fun cell => (p.candidate.pressure.values.val[cell.val]'(by
    have length : p.candidate.pressure.values.val.length = (sourceLayout p).cells.val :=
      inputs.pressureLength 1
    rw [length]
    exact cell.isLt)).bits

theorem endpointWords_decode (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    XPatchPressure.decode (endpointWords p inputs) = pressureValues p inputs 1 := rfl

/-- The normal sample discrepancy uses the signed patch weights once. The
specified viscous field is on the same layout and excludes pressure. -/
def sampleDefect (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) (sample : Cells (sourceLayout p) → U64)
    (viscous : Cells (sourceLayout p) → ℝ) : ℝ :=
  let words := geometry.words p
  XPatchPressure.orientation words * dot (XPatchPressure.rawWeight inputs.admitted words)
    (fun cell => XPatchPressure.decode sample cell - (viscous cell - pressureValues p inputs 1 cell))

/-- Retain the exact signed patch functional of the specified viscous field.
The pressure part is the centered reference pressure plus the signed dual
correction of the same prepared endpoint. -/
def correctedReference (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (geometry : PatchGeometry)
    (viscous pRef dual : Cells (sourceLayout p) → ℝ) : ℝ :=
  let words := geometry.words p
  XPatchPressure.orientation words * dot (XPatchPressure.rawWeight inputs.admitted words) viscous +
    PressureDual.observe (XPatchPressure.signedRow inputs.admitted words) pRef +
    dot dual (pressureResidual p inputs rows pRef)

/-- The squared threshold is for this patch's signed row, the original
doubled timestep and the full signed pressure residual. -/
def PressureMargin (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (geometry : PatchGeometry)
    (pRef dual : Cells (sourceLayout p) → ℝ) (radius : ℝ) : Prop :=
  squareSum (PressureDual.dualDefect inputs.admitted (inverseValues p inputs.inverseNonnegative)
    (2 * timestepValue p) (XPatchPressure.signedRow inputs.admitted (geometry.words p)) dual) *
    squareSum (pressureResidual p inputs rows pRef) ≤
      (2 * timestepValue p * PressureEstimate.chordGap (sourceLayout p)
        (inverseValues p inputs.inverseNonnegative) * radius) ^ 2

theorem fold_sub_corrected (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (geometry : PatchGeometry) (sample : Cells (sourceLayout p) → U64)
    (viscous pRef dual : Cells (sourceLayout p) → ℝ) :
    let words := geometry.words p
    let row := XPatchPressure.signedRow inputs.admitted words
    XPatchPressure.fold inputs.admitted words (XPatchPressure.decode sample) (pressureValues p inputs 1) -
      correctedReference p inputs rows geometry viscous pRef dual =
        (PressureDual.observe row (pressureValues p inputs 1) - PressureDual.observe row pRef -
          dot dual (pressureResidual p inputs rows pRef)) + sampleDefect p inputs geometry sample viscous := by
  dsimp only
  have split := XPatchPressure.fold_with_sample_error inputs.admitted (geometry.words p) sample
    (endpointWords p inputs) viscous
  rw [endpointWords_decode] at split
  rw [split, correctedReference, sampleDefect]
  ring

theorem fold_error (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (geometry : PatchGeometry) (sample : Cells (sourceLayout p) → U64)
    (viscous pRef dual : Cells (sourceLayout p) → ℝ) (positive : ∀ axis, 0 < inverseValue p axis)
    {pressureRadius sampleRadius : ℝ} (nonnegative : 0 ≤ pressureRadius)
    (margin : PressureMargin p inputs rows geometry pRef dual pressureRadius)
    (sampleBound : |sampleDefect p inputs geometry sample viscous| ≤ sampleRadius) :
    |XPatchPressure.fold inputs.admitted (geometry.words p) (XPatchPressure.decode sample)
      (pressureValues p inputs 1) -
      correctedReference p inputs rows geometry viscous pRef dual| ≤ pressureRadius + sampleRadius := by
  have pressureBound := pressure_correction_radius p inputs rows pRef
    (XPatchPressure.signedRow inputs.admitted (geometry.words p)) dual positive nonnegative margin
  rw [fold_sub_corrected]
  exact (abs_add_le _ _).trans (add_le_add pressureBound sampleBound)

/-- With zero sampled normal words and zero viscous field, the sample defect
cancels the pressure observation exactly whenever the pressure has zero mean.
This holds in both patch orientations even for a nonzero pressure observation. -/
theorem zero_samples_cancel_pressure (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) (sample : Cells (sourceLayout p) → U64)
    (sampleZero : XPatchPressure.decode sample = 0) (pressureMean : mean (pressureValues p inputs 1) = 0) :
    sampleDefect p inputs geometry sample 0 =
      -PressureDual.observe (XPatchPressure.signedRow inputs.admitted (geometry.words p))
        (pressureValues p inputs 1) := by
  have meanZero : centered (pressureValues p inputs 1) = pressureValues p inputs 1 := by
    funext cell
    simp only [centered, pressureMean, sub_zero]
  rw [PressureDual.observe, meanZero, sampleDefect, sampleZero]
  simp only [Pi.zero_apply, zero_sub, neg_neg, dot, XPatchPressure.signedRow, neg_mul, mul_assoc,
    Finset.sum_neg_distrib, Finset.mul_sum]

end
end Navier.Grid3.XPatchRadauPressure

/-- info: 'Navier.Grid3.XPatchRadauPressure.tangentLengths_eq_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPressure.tangentLengths_eq_candidate

/-- info: 'Navier.Grid3.XPatchRadauPressure.endpointWords_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPressure.endpointWords_decode

/-- info: 'Navier.Grid3.XPatchRadauPressure.fold_sub_corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPressure.fold_sub_corrected

/-- info: 'Navier.Grid3.XPatchRadauPressure.fold_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPressure.fold_error

/-- info: 'Navier.Grid3.XPatchRadauPressure.zero_samples_cancel_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPressure.zero_samples_cancel_pressure
