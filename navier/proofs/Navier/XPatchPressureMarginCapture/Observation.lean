import Navier.XPatchPressureMarginCapture.Geometry
import Navier.XPatchNormalSampleCapture.Observation
import Navier.Grid3.XPatchRadauScaledDual

/-! Relate the accepted pressure scan to the original retained X observation
and the two exact input slices, through the prepared candidate's layout. -/

namespace Navier.XPatchPressureMarginCapture

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3 (Axis3)
open NavierGrid3Source.cartesian.grid3.layout (Layout3)
open NavierRadauEndpointLimitCapture.cartesian.grid3 (Grid3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout pressureValues inverseValues inverseValue)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.weights (PatchWeight3)
open NavierXPatchPressureMarginCapture.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchPressureMarginCapture.cartesian.stokes3.certificate.patch_pressure (FrameCheck within_margin)
open NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure (PatchInputs)
open Navier.XPatchPressureScanCapture
  (Admitted Table arrayAt retainedTable tableAt tableWords tables_fit_of_admitted words)
open Navier.XPatchPressureLaplacianCapture (dualAt residualAt laplacian_coefficients_outward inverse_word_matches)
open Navier.XPatchNormalSampleBoundCapture.Geometry (geometry OutwardTables)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.Semantics.PressureBounds (centered squareSum)
open Navier.Grid3 FaceTable
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

noncomputable section

private theorem admitted_grid {p : PreparedRadauTransport3} (pressure : PressureInputs p)
    {obs : PatchTraction3} {reference dual : Slice U64} {inputs : PatchInputs}
    (selected : Admitted p obs reference dual inputs) :
    inputs.grid = p.source.current.velocity.operator.grid :=
  selected.grid.trans (congrArg (fun operator => operator.grid) pressure.endpointOperator)

private theorem admitted_layout {p : PreparedRadauTransport3} (pressure : PressureInputs p)
    {obs : PatchTraction3} {reference dual : Slice U64} {inputs : PatchInputs}
    (selected : Admitted p obs reference dual inputs) : inputs.grid.layout = sourceLayout p :=
  congrArg Grid3.layout (admitted_grid pressure selected)

private theorem words_match {p : PreparedRadauTransport3} (pressure : PressureInputs p)
    {obs : PatchTraction3} {reference dual : Slice U64} {inputs : PatchInputs}
    (selected : Admitted p obs reference dual inputs) : words inputs = (geometry obs).words p := by
  unfold words
  rw [selected.patch, admitted_grid pressure selected]
  rfl

private def slotZero (row : Array PatchWeight3 2#usize) : XPatchPressure.StoredWeight :=
  let weight := arrayAt row ⟨0, by decide⟩
  ⟨weight.lower, weight.upper⟩

private theorem same_table_entry {left right : Nat} {xs ys : Table} (same : xs = ys)
    (count : left = right) (fitX : xs.val.length = left) (fitY : ys.val.length = right)
    (i : Fin left) :
    slotZero (xs.val[i.val]'(by rw [fitX]; exact i.isLt)) =
      slotZero (ys.val[(Fin.cast count i).val]'(by rw [fitY]; exact (Fin.cast count i).isLt)) := by
  subst ys
  rfl

private theorem enclosure_across_layout {left right : Layout3} (same : left = right)
    (words : XPatchPressure.Words) (a : XPatchPressure.Tables left) (b : XPatchPressure.Tables right)
    (x : ∀ i, a.x i 0 = b.x (Fin.cast (congrArg nx same) i) 0)
    (y : ∀ i, a.y i 0 = b.y (Fin.cast (congrArg ny same) i) 0)
    (z : ∀ i, a.z i 0 = b.z (Fin.cast (congrArg nz same) i) 0)
    (outward : XPatchPressure.TablesEnclose words b) : XPatchPressure.TablesEnclose words a := by
  subst right
  refine ⟨?_, ?_, ?_⟩
  · intro i; rw [x i]; exact outward.x i
  · intro i; rw [y i]; exact outward.y i
  · intro i; rw [z i]; exact outward.z i

/-- The pressure scan uses the same outward words in slot zero of each native
axis row, at the same coordinate in the admitted source layout. -/
theorem retained_tables_outward {p : PreparedRadauTransport3} (pressure : PressureInputs p)
    {obs : PatchTraction3} {reference dual : Slice U64} {inputs : PatchInputs}
    (selected : Admitted p obs reference dual inputs) (outward : OutwardTables p obs) :
    XPatchPressure.TablesEnclose (words inputs) (tableWords inputs (tables_fit_of_admitted selected)) := by
  let fit := tables_fit_of_admitted selected
  have same := admitted_layout pressure selected
  rw [words_match pressure selected]
  apply enclosure_across_layout same _ (tableWords inputs fit) _ _ _ _ outward.enclosure
  · intro i
    exact same_table_entry (selected.tables .X) (congrArg nx same) fit.x outward.fits.x i
  · intro i
    exact same_table_entry (selected.tables .Y) (congrArg ny same) fit.y outward.fits.y i
  · intro i
    exact same_table_entry (selected.tables .Z) (congrArg nz same) fit.z outward.fits.z i

/-- Interpret the original passed binary64 words in the exact native cell order. -/
def decodeSlice {grid : Layout3} (slice : Slice U64) (length : slice.val.length = grid.cells.val)
    (i : Cells grid) : ℝ :=
  rationalWord (slice.val[i.val]'(by rw [length]; exact i.isLt))

private def pullField {left right : Layout3} (layout : left = right)
    (field : Cells right → ℝ) (i : Cells left) : ℝ :=
  field (Fin.cast (congrArg (fun g => g.cells.val) layout) i)

private theorem slice_entry {T : Type} {left right : Layout3} (layout : left = right)
    {xs ys : Slice T} (same : xs = ys)
    (fitX : xs.val.length = left.cells.val) (fitY : ys.val.length = right.cells.val)
    (i : Cells left) :
    let j := Fin.cast (congrArg (fun g => g.cells.val) layout) i
    xs.val[i.val]'(by rw [fitX]; exact i.isLt) = ys.val[j.val]'(by rw [fitY]; exact j.isLt) := by
  subst right
  subst ys
  rfl

private theorem dual_matches {p : PreparedRadauTransport3}
    {obs : PatchTraction3} {reference dual : Slice U64} {inputs : PatchInputs}
    (selected : Admitted p obs reference dual inputs)
    (layout : inputs.grid.layout = sourceLayout p) (dualLength : dual.val.length = (sourceLayout p).cells.val) :
    (fun i => (dualAt selected.fields i : ℝ)) = pullField layout (decodeSlice dual dualLength) := by
  funext i
  simp only [dualAt, pullField, decodeSlice]
  rw [slice_entry layout selected.dualStored selected.fields.dual dualLength i]

private theorem residual_matches {p : PreparedRadauTransport3} (pressure : PressureInputs p)
    {obs : PatchTraction3} {reference dual : Slice U64} {inputs : PatchInputs}
    (selected : Admitted p obs reference dual inputs)
    (layout : inputs.grid.layout = sourceLayout p)
    (refLength : reference.val.length = (sourceLayout p).cells.val) :
    (fun i => (residualAt selected.fields i : ℝ)) =
      pullField layout (pressureValues p pressure 1 - decodeSlice reference refLength) := by
  funext i
  have pressureLength : (alloc.vec.Vec.deref p.candidate.pressure.values).val.length =
      (sourceLayout p).cells.val := pressure.pressureLength 1
  simp only [residualAt, Rat.cast_sub, pullField, Pi.sub_apply, decodeSlice]
  rw [slice_entry layout selected.referenceStored selected.fields.reference refLength i,
    slice_entry layout selected.endpoint selected.fields.endpoint pressureLength i]
  rfl

private theorem square_sums_across_layout {left right : Layout3} (same : left = right)
    (a : AdmittedIntegerLayout left) (b : AdmittedIntegerLayout right)
    (inverse : Axis3 → ℝ≥0) (words : XPatchPressure.Words) (w residual : Cells right → ℝ) :
    (∑ i, (centered (XPatchPressure.signedRow a words) i -
      (model left a inverse).laplacian (pullField same w) i) ^ 2) =
      squareSum (centered (XPatchPressure.signedRow b words) - (model right b inverse).laplacian w) ∧
    (∑ i, (model left a inverse).laplacian (pullField same residual) i ^ 2) =
      squareSum ((model right b inverse).laplacian residual) := by
  subst right
  exact ⟨rfl, rfl⟩

/-- A successful check gives the pressure margin of the same observation.
The reference and dual functions use the original passed words and the
lengths obtained from that call's native admission. -/
theorem margin_of_checked_observation (sameFrame : FrameCheck) (p : PreparedRadauTransport3)
    (pressure : PressureInputs p) (obs : PatchTraction3) (frame : obs.frame = p.candidate)
    (tables : OutwardTables p obs) (reference dual : Slice U64) (bits : U64)
    (before after : Stokes3Budget)
    (actual : within_margin sameFrame p obs reference dual bits before = ok (.Ok true, after)) :
    ∃ (refLength : reference.val.length = (sourceLayout p).cells.val)
        (dualLength : dual.val.length = (sourceLayout p).cells.val),
      (∀ axis, 0 < inverseValue p axis) ∧ 0 ≤ (rationalWord bits : ℝ) ∧
      XPatchRadauScaledDual.PressureMargin p pressure (geometry obs)
        (decodeSlice reference refLength) (decodeSlice dual dualLength) (rationalWord bits) := by
  obtain ⟨bounds, _, trace, selected, layout, _, _, _, outward, nonnegative, comparison⟩ :=
    within_margin_sound sameFrame p obs frame reference dual bits before after pressure
      (fun _ selected => retained_tables_outward pressure selected tables) actual
  have same := admitted_layout pressure selected
  have count := congrArg (fun grid : Layout3 => grid.cells.val) same
  have refLength : reference.val.length = (sourceLayout p).cells.val := by
    simpa only [selected.referenceStored, count] using selected.fields.reference
  have dualLength : dual.val.length = (sourceLayout p).cells.val := by
    simpa only [selected.dualStored, count] using selected.fields.dual
  let pRef := decodeSlice reference refLength
  let w := decodeSlice dual dualLength
  have sums := square_sums_across_layout same layout pressure.admitted
    (inverseValues p pressure.inverseNonnegative) ((geometry obs).words p) w (pressureValues p pressure 1 - pRef)
  have defect := outward.defectUpper
  have residual := outward.residualUpper
  dsimp only at defect residual
  rw [words_match pressure selected, dual_matches selected same dualLength, sums.1] at defect
  rw [residual_matches pressure selected same refLength, sums.2] at residual
  obtain ⟨_, _, _, _, x, y, z⟩ := laplacian_coefficients_outward p trace.coefficients trace.coefficientCall
  have positive (axis : Axis3) : 0 < inverseValue p axis := by
    rw [← inverse_word_matches p pressure axis]
    cases axis
    · exact_mod_cast x.1
    · exact_mod_cast y.1
    · exact_mod_cast z.1
  refine ⟨refLength, dualLength, positive, nonnegative,
    XPatchRadauScaledDual.margin_of_outward p pressure (geometry obs) pRef w ?_ ?_
      outward.gapPositive outward.gapLower nonnegative comparison⟩
  · simpa only [XPatchRadauScaledDual.dualDefect] using defect
  · simpa only [XPatchRadauScaledDual.residual] using residual

end
end Navier.XPatchPressureMarginCapture

/-- info: 'Navier.XPatchPressureMarginCapture.retained_tables_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.retained_tables_outward

/-- info: 'Navier.XPatchPressureMarginCapture.margin_of_checked_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.margin_of_checked_observation
