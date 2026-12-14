import Navier.Grid3ConstructorCapture.Geometry
import Navier.Grid3.Admission
import Navier.PeriodicPatchTractionSource.SharedArithmetic

/-! Integer admission and word custody for the emitted grid constructor.
The emitted geometry uses the same original shape and length words. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result
open NavierGrid3ConstructorCapture (GeometryOperations)
open NavierGrid3ConstructorCapture.cartesian.grid (GridLimits)
open NavierGrid3ConstructorCapture.cartesian.grid3 (Grid3 Grid3Error grid3_geometry)
open NavierGrid3ConstructorCapture.cartesian.grid3.Grid3 (new)
open NavierGrid3Source.cartesian.grid3.layout (Layout3)
open Navier.Grid3 (Triple ShapeAdmitted AdmittedIntegerLayout layout_new_success_inv)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false

noncomputable section

/-- Invalid dimensions return immediately, before either storage-limit check
or the call that computes spacing and volume. -/
theorem refuses_dimensions (numerical : GeometryOperations)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits)
    (invalid : Layout3.new shape = ok none) :
    new numerical shape lengths limits = ok (.Err Grid3Error.Dimensions) := by
  unfold new
  change (do
    let o ← Layout3.new shape
    _) = _
  rw [invalid]
  rfl

/-- Too many cells has priority over a face-limit or numerical refusal. -/
theorem refuses_cells (numerical : GeometryOperations)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits)
    (layout : Layout3) (built : Layout3.new shape = ok (some layout))
    (cells : limits.cells < layout.cells) :
    new numerical shape lengths limits = ok (.Err (.Cells layout.cells limits.cells)) := by
  simp only [new, NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.new, built,
    NavierGrid3ConstructorCapture.core.option.Option.ok_or,
    NavierPeriodicPatchTractionSource.core.option.Option.ok_or, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.impl.cells, Layout3.impl.cells,
    NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.face_count, Layout3.face_count,
    cells, if_true]

/-- A face-limit refusal precedes the numerical suffix once the cells fit. -/
theorem refuses_faces (numerical : GeometryOperations)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits)
    (layout : Layout3) (built : Layout3.new shape = ok (some layout))
    (cells : ¬ limits.cells < layout.cells) (faces : limits.faces < layout.faces) :
    new numerical shape lengths limits = ok (.Err (.Faces layout.faces limits.faces)) := by
  simp only [new, NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.new, built,
    NavierGrid3ConstructorCapture.core.option.Option.ok_or,
    NavierPeriodicPatchTractionSource.core.option.Option.ok_or, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.impl.cells, Layout3.impl.cells,
    NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.face_count, Layout3.face_count,
    cells, faces, if_false, if_true]

/-- On integer admission the exact returned spacing and volume come from the
same numerical call. Its ordinary error is propagated unchanged. -/
theorem after_limits (numerical : GeometryOperations)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits)
    (layout : Layout3) (built : Layout3.new shape = ok (some layout))
    (cells : ¬ limits.cells < layout.cells) (faces : ¬ limits.faces < layout.faces) :
    new numerical shape lengths limits = (do
      let result ← grid3_geometry numerical shape lengths
      match result with
      | .Ok (spacing, volume) => ok (.Ok {layout, lengths, spacing, volume})
      | .Err cause => ok (.Err cause)) := by
  simp only [new, NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.new, built,
    NavierGrid3ConstructorCapture.core.option.Option.ok_or,
    NavierPeriodicPatchTractionSource.core.option.Option.ok_or, bind_tc_ok,
    NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.impl.cells, Layout3.impl.cells,
    NavierGrid3ConstructorCapture.cartesian.grid3.layout.Layout3.face_count, Layout3.face_count,
    core.result.Result.Insts.CoreOpsTry.branch, cells, faces, if_false]
  apply congrArg (fun next => grid3_geometry numerical shape lengths >>= next)
  funext result
  cases result with
  | Ok words => cases words; rfl
  | Err cause => rfl

/-- Original constructor provenance of the same grid retained by the owner.
The full layout and original floating words appear in the conclusion. -/
structure Constructed (numerical : GeometryOperations) (shape : Triple) (lengths : GridWords)
    (limits : GridLimits) (grid : Grid3) : Prop where
  layoutBuilt : Layout3.new shape = ok (some grid.layout)
  shapeAdmitted : ShapeAdmitted shape
  layoutAdmitted : AdmittedIntegerLayout grid.layout
  shapeExact : grid.layout.shape = shape
  lengthsExact : grid.lengths = lengths
  cellsFit : grid.layout.cells.val ≤ limits.cells.val
  facesFit : grid.layout.faces.val ≤ limits.faces.val
  numericalCall : grid3_geometry numerical shape lengths = ok (.Ok (grid.spacing, grid.volume))
  geometry : GeometryReturned numerical shape lengths grid.spacing grid.volume

/-- Success of the actual emitted assembly yields its retained integer layout,
the two admitted storage bounds and unchanged length words. -/
theorem successful (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits) (grid : Grid3)
    (actual : new numerical shape lengths limits = ok (.Ok grid)) :
    Constructed numerical shape lengths limits grid := by
  obtain ⟨result, built, _⟩ := Navier.Grid3.layout_new_total shape
  cases result with
  | none =>
    rw [refuses_dimensions numerical shape lengths limits built] at actual
    cases actual
  | some layout =>
    by_cases cells : limits.cells < layout.cells
    · rw [refuses_cells numerical shape lengths limits layout built cells] at actual
      cases actual
    by_cases faces : limits.faces < layout.faces
    · rw [refuses_faces numerical shape lengths limits layout built cells faces] at actual
      cases actual
    rw [after_limits numerical shape lengths limits layout built cells faces] at actual
    obtain ⟨status, called, returned⟩ := bind_success _ _ _ actual
    cases status with
    | Err cause => cases returned
    | Ok spacingWords =>
      obtain ⟨spacing, volume⟩ := spacingWords
      have same : ({layout, lengths, spacing, volume} : Grid3) = grid :=
        core.result.Result.Ok.inj (Result.ok.inj returned)
      subst grid
      obtain ⟨admitted, shapeExact, layoutAdmitted⟩ := layout_new_success_inv shape layout built
      exact ⟨built, admitted, layoutAdmitted, shapeExact, rfl,
        Nat.le_of_not_gt (by simpa only [UScalar.lt_equiv] using cells),
        Nat.le_of_not_gt (by simpa only [UScalar.lt_equiv] using faces), called,
        geometry_successful numerical words shape lengths spacing volume called⟩

/-- A successful return suffices to replay the admitted layout at its stored
shape, without requesting a separate caller-supplied layout computation. -/
theorem layout_replays (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits) (grid : Grid3)
    (actual : new numerical shape lengths limits = ok (.Ok grid)) :
    Layout3.new grid.layout.shape = ok (some grid.layout) := by
  have built := successful numerical words shape lengths limits grid actual
  simpa only [built.shapeExact] using built.layoutBuilt

private theorem refuses_x_length (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits)
    (layout : Layout3) (built : Layout3.new shape = ok (some layout))
    (cells : ¬ limits.cells < layout.cells) (faces : ¬ limits.faces < layout.faces)
    (invalid : ¬AdmittedLength (wordAt lengths 0)) :
    new numerical shape lengths limits = ok (.Err (.Length .X)) := by
  rw [after_limits numerical shape lengths limits layout built cells faces,
    geometry_refuses_x numerical words shape lengths invalid]
  rfl

private theorem rational_zero : rationalWord 0#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem rational_negative_zero : rationalWord 0x8000000000000000#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

/-- Both zero words refuse at the same native length gate once shape and
storage have passed. This holds for every implementation of the numerical leaves. -/
theorem refuses_zero_length (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits)
    (layout : Layout3) (built : Layout3.new shape = ok (some layout))
    (cells : ¬ limits.cells < layout.cells) (faces : ¬ limits.faces < layout.faces)
    (zero : (wordAt lengths 0).bits = 0#u64 ∨ (wordAt lengths 0).bits = 0x8000000000000000#u64) :
    new numerical shape lengths limits = ok (.Err (.Length .X)) := by
  apply refuses_x_length numerical words shape lengths limits layout built cells faces
  intro admitted
  rcases zero with forward | backward
  · simpa only [forward, rational_zero, lt_self_iff_false] using admitted.2
  · simpa only [backward, rational_negative_zero, lt_self_iff_false] using admitted.2

/-- An exponent field of 2047 refuses at the finite test, covering both
infinities and all NaNs independently of rounding operations. -/
theorem refuses_nonfinite_length (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths : GridWords) (limits : GridLimits)
    (layout : Layout3) (built : Layout3.new shape = ok (some layout))
    (cells : ¬ limits.cells < layout.cells) (faces : ¬ limits.faces < layout.faces)
    (nonfinite : Word.exponent (wordAt lengths 0).bits = 2047) :
    new numerical shape lengths limits = ok (.Err (.Length .X)) := by
  apply refuses_x_length numerical words shape lengths limits layout built cells faces
  intro admitted
  have finite : Word.exponent (wordAt lengths 0).bits < 2047 := admitted.1
  rw [nonfinite] at finite
  exact (Nat.lt_irrefl 2047) finite

end
end Navier.Grid3ConstructorCapture

/-- info: 'Navier.Grid3ConstructorCapture.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.successful

/-- info: 'Navier.Grid3ConstructorCapture.layout_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.layout_replays

/-- info: 'Navier.Grid3ConstructorCapture.refuses_zero_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.refuses_zero_length

/-- info: 'Navier.Grid3ConstructorCapture.refuses_nonfinite_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.refuses_nonfinite_length
