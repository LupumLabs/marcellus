import Navier.MomentumCaptureSource.Funs
import Navier.Grid3.MomentumMeaning

/-!
The actual shared-field reader returns precisely the selected stored words.
Input field interpretation remains explicit. Native preparation association,
binary64 representation, borrow restoration and installation are not proved here.
-/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3.stencil
open NavierMomentumCaptureSource.cartesian.stokes3.momentum.capture
open NavierArithmeticSource.reference.momentum
open Navier.SourceProofs.Arithmetic
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.MomentumCapture

noncomputable section

open FaceTable MomentumStencil

private def sliceAt (values : Slice NavierSource.F64) (index : Nat)
    (inside : index < values.val.length) : NavierSource.F64 :=
  values.val[index]'inside

private def arrayAt (values : Std.Array NavierSource.F64 3#usize)
    (direction : Fin 3) : NavierSource.F64 :=
  values.val[direction.val]'(by rw [values.property]; exact direction.isLt)

private theorem slice_index_read (values : Slice NavierSource.F64) (index : Std.Usize)
    (inside : index.val < values.val.length) :
    Slice.index_usize values index = ok (sliceAt values index.val inside) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Slice.index_usize_spec values index (by simpa only [Slice.length] using inside))
  simpa only [sliceAt, same] using called

private theorem array_index_read (values : Std.Array NavierSource.F64 3#usize)
    (index : Std.Usize) (inside : index.val < 3) :
    Std.Array.index_usize values index = ok (arrayAt values ⟨index.val, inside⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Std.Array.index_usize_spec values index (by scalar_tac))
  simpa only [arrayAt, same] using called

private theorem triple_index_read (values : Triple) (index : Std.Usize)
    (inside : index.val < 3) :
    Std.Array.index_usize values index = ok (tripleAt values ⟨index.val, inside⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Std.Array.index_usize_spec values index (by scalar_tac))
  simpa only [tripleAt, same] using called

/-- Admitted slice lengths for the source-backed finite carriers. -/
structure FieldShapes (grid : Layout3) (fields : MomentumFields3) : Prop where
  velocity : fields.velocity.val.length = grid.faces.val
  source : fields.source.val.length = grid.faces.val
  force : fields.force.val.length = grid.faces.val
  pressure : fields.pressure.val.length = grid.cells.val

/-- Every dynamic read of the actual helper has an in-range index. -/
structure ReadBounds (fields : MomentumFields3) (stencil : MomentumStencil3) : Prop where
  velocity : stencil.face.val < fields.velocity.val.length
  source : stencil.face.val < fields.source.val.length
  force : stencil.face.val < fields.force.val.length
  component : stencil.component.val < 3
  ahead : ∀ direction : Fin 3,
    (tripleAt stencil.ahead direction).val < fields.velocity.val.length
  back : ∀ direction : Fin 3,
    (tripleAt stencil.back direction).val < fields.velocity.val.length
  head : stencil.head.val < fields.pressure.val.length
  tail : stencil.tail.val < fields.pressure.val.length

/-- Actual stencil correspondence and field shapes discharge all read bounds. -/
theorem read_bounds (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (fields : MomentumFields3) (shapes : FieldShapes grid fields)
    (stencil : MomentumStencil3)
    (indices : IndexCorrespondence grid admitted face stencil) : ReadBounds fields stencil := by
  constructor
  · rw [indices.face_word, wordOfFin_val, shapes.velocity]
    exact face.isLt
  · rw [indices.face_word, wordOfFin_val, shapes.source]
    exact face.isLt
  · rw [indices.face_word, wordOfFin_val, shapes.force]
    exact face.isLt
  · rw [indices.component, wordOfFin_val]
    exact (FaceTable.decode grid admitted face).1.isLt
  · intro direction
    rw [indices.ahead direction, wordOfFin_val, shapes.velocity]
    exact (velocityFace grid admitted face direction true).isLt
  · intro direction
    rw [indices.back direction, wordOfFin_val, shapes.velocity]
    exact (velocityFace grid admitted face direction false).isLt
  · rw [indices.head, wordOfFin_val, shapes.pressure]
    exact (FaceTable.head grid admitted face).isLt
  · rw [indices.tail, wordOfFin_val, shapes.pressure]
    exact (FaceTable.tail grid admitted face).isLt

/-- The complete output footprint, including each stored coefficient and neighbor. -/
def expectedWords (fields : MomentumFields3) (stencil : MomentumStencil3)
    (bounds : ReadBounds fields stencil) : MomentumWords where
  velocity := (sliceAt fields.velocity stencil.face.val bounds.velocity).bits
  source := (sliceAt fields.source stencil.face.val bounds.source).bits
  force := (sliceAt fields.force stencil.face.val bounds.force).bits
  timestep := fields.timestep.bits
  inverse_spacing := (arrayAt fields.inverse_spacing
    ⟨stencil.component.val, bounds.component⟩).bits
  rates := Std.Array.make 3#usize
    [(arrayAt fields.rates 0).bits, (arrayAt fields.rates 1).bits, (arrayAt fields.rates 2).bits]
  ahead := Std.Array.make 3#usize
    [(sliceAt fields.velocity (tripleAt stencil.ahead 0).val (bounds.ahead 0)).bits,
     (sliceAt fields.velocity (tripleAt stencil.ahead 1).val (bounds.ahead 1)).bits,
     (sliceAt fields.velocity (tripleAt stencil.ahead 2).val (bounds.ahead 2)).bits]
  back := Std.Array.make 3#usize
    [(sliceAt fields.velocity (tripleAt stencil.back 0).val (bounds.back 0)).bits,
     (sliceAt fields.velocity (tripleAt stencil.back 1).val (bounds.back 1)).bits,
     (sliceAt fields.velocity (tripleAt stencil.back 2).val (bounds.back 2)).bits]
  pressure_head := (sliceAt fields.pressure stencil.head.val bounds.head).bits
  pressure_tail := (sliceAt fields.pressure stencil.tail.val bounds.tail).bits

/-- The generated helper terminates ordinarily and reads exactly this footprint. -/
theorem words_spec (fields : MomentumFields3) (stencil : MomentumStencil3)
    (bounds : ReadBounds fields stencil) :
    MomentumFields3.words fields stencil = ok (expectedWords fields stencil bounds) := by
  have velocity := slice_index_read fields.velocity stencil.face bounds.velocity
  have source := slice_index_read fields.source stencil.face bounds.source
  have force := slice_index_read fields.force stencil.face bounds.force
  have component := array_index_read fields.inverse_spacing stencil.component bounds.component
  have rate0 := array_index_read fields.rates 0#usize (by decide)
  have rate1 := array_index_read fields.rates 1#usize (by decide)
  have rate2 := array_index_read fields.rates 2#usize (by decide)
  have ahead0 := triple_index_read stencil.ahead 0#usize (by decide)
  have ahead1 := triple_index_read stencil.ahead 1#usize (by decide)
  have ahead2 := triple_index_read stencil.ahead 2#usize (by decide)
  have back0 := triple_index_read stencil.back 0#usize (by decide)
  have back1 := triple_index_read stencil.back 1#usize (by decide)
  have back2 := triple_index_read stencil.back 2#usize (by decide)
  have zero : (0#usize : Std.Usize).val = 0 := by scalar_tac
  have one : (1#usize : Std.Usize).val = 1 := by scalar_tac
  have two : (2#usize : Std.Usize).val = 2 := by scalar_tac
  simp only [zero, one, two] at rate0 rate1 rate2 ahead0 ahead1 ahead2 back0 back1 back2
  change Std.Array.index_usize stencil.ahead 0#usize = ok (tripleAt stencil.ahead 0) at ahead0
  change Std.Array.index_usize stencil.ahead 1#usize = ok (tripleAt stencil.ahead 1) at ahead1
  change Std.Array.index_usize stencil.ahead 2#usize = ok (tripleAt stencil.ahead 2) at ahead2
  change Std.Array.index_usize stencil.back 0#usize = ok (tripleAt stencil.back 0) at back0
  change Std.Array.index_usize stencil.back 1#usize = ok (tripleAt stencil.back 1) at back1
  change Std.Array.index_usize stencil.back 2#usize = ok (tripleAt stencil.back 2) at back2
  have velocity_ahead0 := slice_index_read fields.velocity (tripleAt stencil.ahead 0) (bounds.ahead 0)
  have velocity_ahead1 := slice_index_read fields.velocity (tripleAt stencil.ahead 1) (bounds.ahead 1)
  have velocity_ahead2 := slice_index_read fields.velocity (tripleAt stencil.ahead 2) (bounds.ahead 2)
  have velocity_back0 := slice_index_read fields.velocity (tripleAt stencil.back 0) (bounds.back 0)
  have velocity_back1 := slice_index_read fields.velocity (tripleAt stencil.back 1) (bounds.back 1)
  have velocity_back2 := slice_index_read fields.velocity (tripleAt stencil.back 2) (bounds.back 2)
  have head := slice_index_read fields.pressure stencil.head bounds.head
  have tail := slice_index_read fields.pressure stencil.tail bounds.tail
  simp only [MomentumFields3.words,
    NavierMomentumCaptureSource.cartesian.grid3.stencil.MomentumStencil3.impl.face,
    NavierMomentumCaptureSource.cartesian.grid3.stencil.MomentumStencil3.impl.component,
    NavierMomentumCaptureSource.cartesian.grid3.stencil.MomentumStencil3.impl.ahead,
    NavierMomentumCaptureSource.cartesian.grid3.stencil.MomentumStencil3.impl.back,
    NavierMomentumCaptureSource.cartesian.grid3.stencil.MomentumStencil3.impl.head,
    NavierMomentumCaptureSource.cartesian.grid3.stencil.MomentumStencil3.impl.tail,
    NavierMomentumCaptureSource.core.f64.F64.to_bits, bind_tc_ok,
    velocity, source, force, component, rate0, rate1, rate2,
    ahead0, ahead1, ahead2, back0, back1, back2,
    velocity_ahead0, velocity_ahead1, velocity_ahead2,
    velocity_back0, velocity_back1, velocity_back2, head, tail, expectedWords]
  rfl

private theorem expected_rate (fields : MomentumFields3) (stencil : MomentumStencil3)
    (bounds : ReadBounds fields stencil) (direction : Fin 3) :
    MomentumAssembly.rateWord (expectedWords fields stencil bounds) direction =
      (arrayAt fields.rates direction).bits := by
  fin_cases direction <;> rfl

private theorem expected_ahead (fields : MomentumFields3) (stencil : MomentumStencil3)
    (bounds : ReadBounds fields stencil) (direction : Fin 3) :
    MomentumAssembly.aheadWord (expectedWords fields stencil bounds) direction =
      (sliceAt fields.velocity (tripleAt stencil.ahead direction).val (bounds.ahead direction)).bits := by
  fin_cases direction <;> rfl

private theorem expected_back (fields : MomentumFields3) (stencil : MomentumStencil3)
    (bounds : ReadBounds fields stencil) (direction : Fin 3) :
    MomentumAssembly.backWord (expectedWords fields stencil bounds) direction =
      (sliceAt fields.velocity (tripleAt stencil.back direction).val (bounds.back direction)).bits := by
  fin_cases direction <;> rfl

/-- A returned word bundle is the actual helper's unique bounded output. -/
theorem returned_words (fields : MomentumFields3) (stencil : MomentumStencil3)
    (bounds : ReadBounds fields stencil) (words : MomentumWords)
    (actual : MomentumFields3.words fields stencil = ok words) :
    words = expectedWords fields stencil bounds :=
  Result.ok.inj (actual.symm.trans (words_spec fields stencil bounds))

/-- Source construction supplies a total ordinary capture equation. -/
theorem source_words (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (fields : MomentumFields3) (shapes : FieldShapes grid fields)
    (stencil : MomentumStencil3)
    (constructed : MomentumStencil3.new grid (wordOfFin grid.faces face) = ok (some stencil)) :
    MomentumFields3.words fields stencil = ok (expectedWords fields stencil
      (read_bounds grid admitted face fields shapes stencil
        (new_correspondence grid admitted face stencil constructed))) :=
  words_spec fields stencil _

/-- Input interpretations bind the shared fields, not an assumed captured output. -/
structure FieldBinding (grid : Layout3) (fields : MomentumFields3)
    (shapes : FieldShapes grid fields) (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ) : Prop where
  velocity : ∀ face : Faces grid,
    (TripleRow.rationalWord (sliceAt fields.velocity face.val
      (by rw [shapes.velocity]; exact face.isLt)).bits : ℝ) = u face
  source : ∀ face : Faces grid,
    (TripleRow.rationalWord (sliceAt fields.source face.val
      (by rw [shapes.source]; exact face.isLt)).bits : ℝ) = old face
  force : ∀ face : Faces grid,
    (TripleRow.rationalWord (sliceAt fields.force face.val
      (by rw [shapes.force]; exact face.isLt)).bits : ℝ) = force face
  pressure : ∀ cell : Cells grid,
    (TripleRow.rationalWord (sliceAt fields.pressure cell.val
      (by rw [shapes.pressure]; exact cell.isLt)).bits : ℝ) = p cell
  timestep : (TripleRow.rationalWord fields.timestep.bits : ℝ) = tau
  inverseSpacing : ∀ direction : Fin 3,
    (TripleRow.rationalWord (arrayAt fields.inverse_spacing direction).bits : ℝ) =
      (c (axisOf direction) : ℝ)
  rates : ∀ direction : Fin 3,
    (TripleRow.rationalWord (arrayAt fields.rates direction).bits : ℝ) =
      (rate (axisOf direction) : ℝ)

/-- The actual helper equation derives every existing captured-field premise. -/
theorem captured_fields (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (fields : MomentumFields3) (shapes : FieldShapes grid fields)
    (stencil : MomentumStencil3) (indices : IndexCorrespondence grid admitted face stencil)
    (words : MomentumWords) (actual : MomentumFields3.words fields stencil = ok words)
    (c rate : Axis3 → ℝ≥0) (tau : ℝ) (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (binding : FieldBinding grid fields shapes c rate tau old u force p) :
    MomentumMeaning.CapturedFields grid admitted face words c rate tau old u force p := by
  rw [returned_words fields stencil (read_bounds grid admitted face fields shapes stencil indices)
    words actual]
  constructor
  · simpa only [expectedWords, indices.face_word, wordOfFin_val] using binding.velocity face
  · simpa only [expectedWords, indices.face_word, wordOfFin_val] using binding.source face
  · simpa only [expectedWords, indices.face_word, wordOfFin_val] using binding.force face
  · exact binding.timestep
  · simpa only [expectedWords, indices.component, wordOfFin_val, FaceTable.axis]
      using binding.inverseSpacing (FaceTable.decode grid admitted face).1
  · simpa only [expectedWords, indices.head, wordOfFin_val]
      using binding.pressure (FaceTable.head grid admitted face)
  · simpa only [expectedWords, indices.tail, wordOfFin_val]
      using binding.pressure (FaceTable.tail grid admitted face)
  · intro direction
    simpa only [expected_rate] using binding.rates direction
  · intro direction
    simpa only [expected_ahead, indices.ahead, wordOfFin_val]
      using binding.velocity (velocityFace grid admitted face direction true)
  · intro direction
    simpa only [expected_back, indices.back, wordOfFin_val]
      using binding.velocity (velocityFace grid admitted face direction false)

/-- A successful evaluator denotes the momentum of the actual captured fields. -/
theorem successful_momentum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (fields : MomentumFields3) (shapes : FieldShapes grid fields)
    (stencil : MomentumStencil3) (indices : IndexCorrespondence grid admitted face stencil)
    (words : MomentumWords) (captured : MomentumFields3.words fields stencil = ok words)
    (c rate : Axis3 → ℝ≥0) (tau : ℝ) (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (binding : FieldBinding grid fields shapes c rate tau old u force p)
    (row : NavierArithmeticSource.reference.triple.Row)
    (evaluated : NavierArithmeticSource.reference.triple.evaluate
      (MomentumAssembly.termSlice words) = ok (.Ok row)) :
    MomentumMeaning.returnedReal row = Semantics.PeriodicStokesResidual.scaledMomentum
      (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
      tau old u force p face :=
  MomentumMeaning.successful_momentum grid admitted face words c rate tau old u force p
    (captured_fields grid admitted face fields shapes stencil indices words captured
      c rate tau old u force p binding) row evaluated

/-- Compose actual stencil construction, field reading, assembly and evaluation. -/
theorem source_momentum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (fields : MomentumFields3) (shapes : FieldShapes grid fields)
    (stencil : MomentumStencil3)
    (constructed : MomentumStencil3.new grid (wordOfFin grid.faces face) = ok (some stencil))
    (words : MomentumWords) (captured : MomentumFields3.words fields stencil = ok words)
    (c rate : Axis3 → ℝ≥0) (tau : ℝ) (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (binding : FieldBinding grid fields shapes c rate tau old u force p)
    (terms : Std.Array NavierArithmeticSource.reference.triple.Term 17#usize)
    (assembled : MomentumWords.terms words = ok terms)
    (row : NavierArithmeticSource.reference.triple.Row)
    (evaluated : NavierArithmeticSource.reference.triple.evaluate terms.to_slice = ok (.Ok row)) :
    IndexCorrespondence grid admitted face stencil ∧
      MomentumMeaning.returnedReal row = Semantics.PeriodicStokesResidual.scaledMomentum
        (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
        tau old u force p face :=
  MomentumMeaning.source_momentum grid admitted face stencil constructed words
    c rate tau old u force p
    (captured_fields grid admitted face fields shapes stencil
      (new_correspondence grid admitted face stencil constructed) words captured
      c rate tau old u force p binding) terms assembled row evaluated

end
end Navier.Grid3.MomentumCapture

/-- info: 'Navier.Grid3.MomentumCapture.FieldShapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.FieldShapes

/-- info: 'Navier.Grid3.MomentumCapture.ReadBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.ReadBounds

/-- info: 'Navier.Grid3.MomentumCapture.read_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.read_bounds

/-- info: 'Navier.Grid3.MomentumCapture.expectedWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.expectedWords

/-- info: 'Navier.Grid3.MomentumCapture.words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.words_spec

/-- info: 'Navier.Grid3.MomentumCapture.returned_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.returned_words

/-- info: 'Navier.Grid3.MomentumCapture.source_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.source_words

/-- info: 'Navier.Grid3.MomentumCapture.FieldBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.FieldBinding

/-- info: 'Navier.Grid3.MomentumCapture.captured_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.captured_fields

/-- info: 'Navier.Grid3.MomentumCapture.successful_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.successful_momentum

/-- info: 'Navier.Grid3.MomentumCapture.source_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumCapture.source_momentum
