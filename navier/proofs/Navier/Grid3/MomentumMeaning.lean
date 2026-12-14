import Navier.Grid3.MomentumStencil
import Navier.Grid3.Stencils
import Navier.Arithmetic.MomentumAssembly
import Navier.Semantics.PeriodicStokesResidual

/-!
Exact-real meaning of a captured momentum row. The interpretation of the raw
binary64 words is an explicit external premise. This module does not prove
native floating capture, error bounds, or installed timestep acceptance.
-/

open Aeneas Aeneas.Std Result Finset NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open NavierArithmeticSource.reference.momentum
open scoped NNReal
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3.stencil

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.MomentumMeaning

noncomputable section

open FaceTable MomentumStencil

/-- Exact residual using precisely the finite indices proved source-backed. -/
def fieldResidual (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ) (face : Faces grid) : ℝ :=
  u face - old face - tau *
    (∑ direction : Fin 3, (rate (axisOf direction) : ℝ) *
      (u (velocityFace grid admitted face direction true) - u face +
        u (velocityFace grid admitted face direction false) - u face)) +
    tau * (c (FaceTable.axis grid admitted face) : ℝ) *
      (p (FaceTable.head grid admitted face) - p (FaceTable.tail grid admitted face)) -
    tau * force face

/-- The gradient and viscosity identities supply the complete scaled momentum. -/
theorem fieldResidual_eq_scaledMomentum (grid : Layout3)
    (admitted : AdmittedIntegerLayout grid) (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ) (face : Faces grid) :
    fieldResidual grid admitted c rate tau old u force p face =
      Semantics.PeriodicStokesResidual.scaledMomentum
        (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
        tau old u force p face := by
  have gradient := Stencils.gradient_encode grid admitted c p
    (FaceTable.decode grid admitted face).1 (FaceTable.decode grid admitted face).2
  rw [FaceTable.encode_decode grid admitted face] at gradient
  have viscosity := congrFun
    (Stencils.viscosity_generator_component grid admitted rate u
      (FaceTable.decode grid admitted face).1)
    (FaceTable.decode grid admitted face).2
  rw [FaceTable.encode_decode grid admitted face] at viscosity
  simp only [Stencils.scalarViscosity_apply] at viscosity
  rw [FaceTable.encode_decode grid admitted face] at viscosity
  simp only [fieldResidual, Semantics.PeriodicStokesResidual.scaledMomentum,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [gradient, viscosity]
  simp only [velocityFace, FaceTable.head, FaceTable.tail, FaceTable.axis]
  ring

/-- Word interpretations, derived by `MomentumCapture` for the selected reader.
Native preparation-to-field binding and binary64 representation remain external. -/
structure CapturedFields (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (words : MomentumWords) (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ) : Prop where
  velocity : (TripleRow.rationalWord words.velocity : ℝ) = u face
  source : (TripleRow.rationalWord words.source : ℝ) = old face
  force : (TripleRow.rationalWord words.force : ℝ) = force face
  timestep : (TripleRow.rationalWord words.timestep : ℝ) = tau
  inverseSpacing : (TripleRow.rationalWord words.inverse_spacing : ℝ) =
    (c (FaceTable.axis grid admitted face) : ℝ)
  pressureHead : (TripleRow.rationalWord words.pressure_head : ℝ) =
    p (FaceTable.head grid admitted face)
  pressureTail : (TripleRow.rationalWord words.pressure_tail : ℝ) =
    p (FaceTable.tail grid admitted face)
  rates : ∀ direction : Fin 3,
    (TripleRow.rationalWord (MomentumAssembly.rateWord words direction) : ℝ) =
      (rate (axisOf direction) : ℝ)
  ahead : ∀ direction : Fin 3,
    (TripleRow.rationalWord (MomentumAssembly.aheadWord words direction) : ℝ) =
      u (velocityFace grid admitted face direction true)
  back : ∀ direction : Fin 3,
    (TripleRow.rationalWord (MomentumAssembly.backWord words direction) : ℝ) =
      u (velocityFace grid admitted face direction false)

/-- This implication uses the declared field interpretations as a premise. -/
theorem captured_residual (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (words : MomentumWords) (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (capture : CapturedFields grid admitted face words c rate tau old u force p) :
    (MomentumAssembly.rationalResidual words : ℝ) =
      fieldResidual grid admitted c rate tau old u force p face := by
  unfold MomentumAssembly.rationalResidual fieldResidual
  push_cast
  simp only [capture.velocity, capture.source, capture.force, capture.timestep,
    capture.inverseSpacing, capture.pressureHead, capture.pressureTail,
    capture.rates, capture.ahead, capture.back, mul_sum, mul_assoc]

/-- Cast the exact returned rational into the real semantic field. -/
def returnedReal (row : NavierArithmeticSource.reference.triple.Row) : ℝ :=
  (((if row.negative then -(denote row.numerator : ℚ)
      else denote row.numerator) / 2 ^ 3222 : ℚ) : ℝ)

/-- A successful actual triple evaluator denotes the exact scaled momentum. -/
theorem successful_momentum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (words : MomentumWords) (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (capture : CapturedFields grid admitted face words c rate tau old u force p)
    (row : NavierArithmeticSource.reference.triple.Row)
    (actual : NavierArithmeticSource.reference.triple.evaluate
      (MomentumAssembly.termSlice words) = ok (.Ok row)) :
    returnedReal row = Semantics.PeriodicStokesResidual.scaledMomentum
      (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
      tau old u force p face := by
  have rational := congrArg (fun value : ℚ => (value : ℝ))
    (MomentumAssembly.successful_rational words row actual)
  exact rational.trans
    ((captured_residual grid admitted face words c rate tau old u force p capture).trans
      (fieldResidual_eq_scaledMomentum grid admitted c rate tau old u force p face))

/-- Compose actual source stencil construction and exact row evaluation. The
captured-word interpretation remains a separate declared premise. -/
theorem source_momentum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (stencil : MomentumStencil3)
    (constructed : MomentumStencil3.new grid (wordOfFin grid.faces face) = ok (some stencil))
    (words : MomentumWords) (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (capture : CapturedFields grid admitted face words c rate tau old u force p)
    (terms : Std.Array NavierArithmeticSource.reference.triple.Term 17#usize)
    (assembled : MomentumWords.terms words = ok terms)
    (row : NavierArithmeticSource.reference.triple.Row)
    (evaluated : NavierArithmeticSource.reference.triple.evaluate
      terms.to_slice = ok (.Ok row)) :
    IndexCorrespondence grid admitted face stencil ∧
      returnedReal row = Semantics.PeriodicStokesResidual.scaledMomentum
        (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
        tau old u force p face := by
  rw [MomentumAssembly.terms_source_inv words terms assembled] at evaluated
  exact ⟨new_correspondence grid admitted face stencil constructed,
    successful_momentum grid admitted face words c rate tau old u force p capture row evaluated⟩

end
end Navier.Grid3.MomentumMeaning

/-- info: 'Navier.Grid3.MomentumMeaning.fieldResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumMeaning.fieldResidual

/-- info: 'Navier.Grid3.MomentumMeaning.fieldResidual_eq_scaledMomentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumMeaning.fieldResidual_eq_scaledMomentum

/-- info: 'Navier.Grid3.MomentumMeaning.CapturedFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumMeaning.CapturedFields

/-- info: 'Navier.Grid3.MomentumMeaning.captured_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumMeaning.captured_residual

/-- info: 'Navier.Grid3.MomentumMeaning.returnedReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumMeaning.returnedReal

/-- info: 'Navier.Grid3.MomentumMeaning.successful_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumMeaning.successful_momentum

/-- info: 'Navier.Grid3.MomentumMeaning.source_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumMeaning.source_momentum
