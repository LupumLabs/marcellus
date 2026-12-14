import Navier.XPatchNormalSampleBoundCapture.Geometry
import Navier.XPatchNormalSampleBoundCapture.Cap

open Aeneas Aeneas.Std Result WP
open NavierXPatchNormalSampleBoundCapture
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable
open Navier.SourceProofs

namespace Navier.XPatchNormalSampleBoundCapture.Entry

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.stress.patch.arithmetic (Integer Interval)
open cartesian.stokes3.stress.patch.normal_sample_bound
  (within_absolute_limit within_absolute_limit_loop positive_length capped_product)
open Navier.XPatchNormalSampleCapture (ObservationFits)
open Navier.PeriodicPatchTractionSource
open SharedArithmetic (bind_success)
open Push (TablesFit)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private abbrev BoundError := cartesian.stokes3.stress.patch.normal_sample_bound.Error
private abbrev Returned := Result (core.result.Result Bool BoundError × Stokes3Budget)

private def arrayAt {T : Type} {n : Usize} (array : Array T n) (index : Fin n.val) : T :=
  array.val[index.val]'(by rw [array.property]; exact index.isLt)

private abbrev xSlot : Fin (3#usize).val := ⟨(0#usize).val, by decide⟩
private abbrev ySlot : Fin (3#usize).val := ⟨(1#usize).val, by decide⟩
private abbrev zSlot : Fin (3#usize).val := ⟨(2#usize).val, by decide⟩

private theorem array_read {T : Type} {n : Usize} (array : Array T n)
    (index : Usize) (within : index.val < n.val) :
    Array.index_usize array index = ok (arrayAt array ⟨index.val, within⟩) :=
  Gauge.array_read array index (by rw [array.property]; exact within)

private theorem array_component (array : Triple) (index : Fin 3) :
    arrayAt array index = component array index.val := by
  unfold arrayAt component
  rw [getElem!_pos array.val index.val (by rw [array.property]; exact index.isLt)]

private def otherAxis : cartesian.grid3.Axis3 → Bool
  | .X => false
  | .Y | .Z => true

private theorem axis_flag (axis : cartesian.grid3.Axis3) :
    core.cmp.PartialEq.ne.trait_default cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3 axis
      cartesian.grid3.Axis3.X = ok (otherAxis axis) := by
  cases axis <;> simp [otherAxis, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    NavierGrid3Source.cartesian.grid3.Axis3.read_discriminant,
    NavierGrid3Source.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq]

private theorem guard_clear (flag : Bool) (reason : BoundError) (before : Stokes3Budget)
    (next : Returned) (passed : Bool) (after : Stokes3Budget)
    (actual : (if flag then ok (.Err reason, before) else next) = ok (.Ok passed, after)) :
    flag = false ∧ next = ok (.Ok passed, after) := by
  cases flag <;> simp_all

private theorem exact_length {T : Type} (vec : alloc.vec.Vec T) (expected : Usize)
    (clear : (vec.len != expected) = false) : vec.val.length = expected.val := by
  have eq : vec.len = expected := by simpa only [bne_eq_false_iff_eq] using clear
  simpa only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] using congrArg UScalar.val eq

private theorem bits_call (word : F64) : core.f64.F64.to_bits word = ok word.bits := rfl

private theorem decode_parts (word : binary64.Nonnegative) :
    binary64.Nonnegative.parts word = ok (word.significand, word.shift) := rfl

/-- The actual positive-length gate yields its original finite decoded word
and excludes both signs of zero before any scan credit is consumed. -/
theorem positive_length_successful (word : F64) (decoded : binary64.Nonnegative)
    (actual : positive_length word = ok (.Ok decoded)) :
    binary64.Nonnegative.from_bits word.bits = ok (.Ok decoded) ∧
      Word.Decoded word.bits decoded ∧ 0 < decoded.significand.val := by
  obtain ⟨status, returned, exactDecode⟩ := spec_imp_exists (Word.from_bits_spec word.bits)
  have decode : binary64.Nonnegative.from_bits word.bits = ok status := returned
  cases status with
  | Err error =>
    simp only [positive_length, bits_call, bind_tc_ok, decode] at actual
    cases actual
  | Ok value =>
    simp only [positive_length, bits_call, bind_tc_ok, decode,
      NavierXPatchNormalSampleBoundCapture.core.result.Result.map_err,
      NavierPeriodicPatchTractionSource.core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, decode_parts] at actual
    by_cases zero : value.significand = 0#u64
    · with_unfolding_all
        simp! only [zero, ↓reduceIte] at actual
      cases actual
    · with_unfolding_all
        simp! only [if_neg zero] at actual
      have same : value = decoded := core.result.Result.Ok.inj (Result.ok.inj actual)
      subst decoded
      exact ⟨decode, exactDecode, by scalar_tac⟩

/-- The wider comparison receives the endpoint of largest absolute magnitude.
Equality follows the native lower-endpoint branch. -/
def selectedEndpoint (out : Interval) (order : Ordering) : Integer :=
  if order = Ordering.lt then out.upper else out.lower

private theorem endpoint_call (out : Interval) (order : Ordering) :
    (if decide (order = Ordering.lt) then ok out.upper else ok out.lower : Result Integer) =
      ok (selectedEndpoint out order) := by
  unfold selectedEndpoint
  cases order <;> rfl

/-- An ordinary successful return traversed exactly the retained entry gates,
the clear original scan, the final one-credit charge, and the actual wider
cap comparison. The frame binding itself is the stated borrowed premise. -/
theorem stages (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (frame : obs.frame = p.candidate) (limit : F64)
    (budget after : Stokes3Budget) (passed : Bool)
    (actual : within_absolute_limit obs limit budget = ok (.Ok passed, after)) :
    ∃ (_ : ObservationFits p obs) (_ : TablesFit p obs)
      (cap y z : binary64.Nonnegative) (scanned : Stokes3Budget) (out : Interval) (order : Ordering),
      binary64.Nonnegative.from_bits limit.bits = ok (.Ok cap) ∧
      Word.Decoded limit.bits cap ∧
      positive_length (Geometry.tangentY obs) = ok (.Ok y) ∧
      positive_length (Geometry.tangentZ obs) = ok (.Ok z) ∧
      within_absolute_limit_loop obs budget (sourceLayout p).cells
        ⟨PressureSum.initial, PressureSum.initial⟩ 0#usize none = ok (scanned, out, none) ∧
      Stokes3Budget.charge scanned 1#usize = ok (.Ok (), after) ∧
      Integer.compare_abs out.lower out.upper = ok order ∧
      capped_product (selectedEndpoint out order).magnitude y z cap = ok (.Ok passed) := by
  let grid := obs.frame.velocity.operator.grid
  have sameLayout : grid.layout = sourceLayout p := by
    dsimp only [grid]
    rw [frame, inputs.endpointOperator]
    rfl
  have axisCall : cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis obs.patch =
      ok obs.patch.axis := rfl
  unfold within_absolute_limit at actual
  simp only [axisCall, axis_flag, bind_tc_ok] at actual
  obtain ⟨axisFalse, actual⟩ := guard_clear _ _ _ _ _ _ actual
  have axis : obs.patch.axis = cartesian.grid3.Axis3.X := by
    cases selected : obs.patch.axis <;> simp [otherAxis, selected] at axisFalse ⊢
  obtain ⟨status, capSource, capMeaning⟩ := spec_imp_exists (Word.from_bits_spec limit.bits)
  have capCall : binary64.Nonnegative.from_bits limit.bits = ok status := capSource
  have cellsCall : cartesian.grid3.Grid3.cells obs.frame.velocity.operator.grid = ok (sourceLayout p).cells := by
    change ok grid.layout.cells = _
    rw [sameLayout]
  have shapeCall : cartesian.grid3.Grid3.shape obs.frame.velocity.operator.grid = ok (sourceLayout p).shape := by
    change ok grid.layout.shape = _
    rw [sameLayout]
  have lengthsCall : cartesian.grid3.Grid3.impl.lengths obs.frame.velocity.operator.grid =
      ok obs.frame.velocity.operator.grid.lengths := rfl
  have xRead : Array.index_usize (sourceLayout p).shape 0#usize =
      ok (component (sourceLayout p).shape 0) := by
    rw [array_read _ _ (by decide), array_component]
    rfl
  have yRead : Array.index_usize (sourceLayout p).shape 1#usize =
      ok (component (sourceLayout p).shape 1) := by
    rw [array_read _ _ (by decide), array_component]
    rfl
  have zRead : Array.index_usize (sourceLayout p).shape 2#usize =
      ok (component (sourceLayout p).shape 2) := by
    rw [array_read _ _ (by decide), array_component]
    rfl
  cases status with
  | Err error =>
    simp only [bits_call, capCall, bind_tc_ok] at actual
    cases actual
  | Ok cap =>
    change Word.Decoded limit.bits cap at capMeaning
    have yLength : Array.index_usize obs.frame.velocity.operator.grid.lengths 1#usize = ok (Geometry.tangentY obs) :=
      array_read _ _ (by decide)
    have zLength : Array.index_usize obs.frame.velocity.operator.grid.lengths 2#usize = ok (Geometry.tangentZ obs) :=
      array_read _ _ (by decide)
    simp only [bits_call, capCall, bind_tc_ok, NavierXPatchNormalSampleBoundCapture.core.result.Result.map_err,
      NavierPeriodicPatchTractionSource.core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      cellsCall, shapeCall, xRead, yRead, zRead, array_read obs.tables 0#usize (by decide),
      array_read obs.tables 1#usize (by decide), array_read obs.tables 2#usize (by decide),
      lengthsCall, yLength, zLength, Scan.zero_call] at actual
    obtain ⟨sampleLength, actual⟩ := guard_clear _ _ _ _ _ _ actual
    obtain ⟨xLength, actual⟩ := guard_clear _ _ _ _ _ _ actual
    obtain ⟨yShape, actual⟩ := guard_clear _ _ _ _ _ _ actual
    obtain ⟨zShape, actual⟩ := guard_clear _ _ _ _ _ _ actual
    have fits : ObservationFits p obs :=
      ⟨frame, axis, exact_length _ _ sampleLength⟩
    have tablesFit : TablesFit p obs :=
      ⟨exact_length _ _ xLength, exact_length _ _ yShape, exact_length _ _ zShape⟩
    obtain ⟨yStatus, yCall, actual⟩ := bind_success (positive_length (Geometry.tangentY obs)) _ _ actual
    cases yStatus with
    | Err error => cases actual
    | Ok y =>
      obtain ⟨zStatus, zCall, actual⟩ := bind_success (positive_length (Geometry.tangentZ obs)) _ _ actual
      cases zStatus with
      | Err error => cases actual
      | Ok z =>
        obtain ⟨⟨scanned, out, refusal⟩, scannedCall, actual⟩ := bind_success
          (within_absolute_limit_loop obs budget (sourceLayout p).cells
            ⟨PressureSum.initial, PressureSum.initial⟩ 0#usize none) _ _ actual
        cases refusal with
        | some error => cases actual
        | none =>
          obtain ⟨⟨debit, chargedBudget⟩, charge, actual⟩ := bind_success
            (Stokes3Budget.charge scanned 1#usize) _ _ actual
          cases debit with
          | Err error => cases actual
          | Ok charged =>
            cases charged
            obtain ⟨order, orderCall, actual⟩ := bind_success (Integer.compare_abs out.lower out.upper) _ _ actual
            simp only [NavierXPatchNormalSampleBoundCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
              NavierPeriodicPatchTractionSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
              bind_tc_ok, endpoint_call] at actual
            obtain ⟨returned, capCompared, actual⟩ := bind_success
              (capped_product (selectedEndpoint out order).magnitude y z cap) _ _ actual
            cases actual
            exact ⟨fits, tablesFit, cap, y, z, scanned, out, order, capCall, capMeaning,
              yCall, zCall, scannedCall, charge, orderCall, capCompared⟩

end
end Navier.XPatchNormalSampleBoundCapture.Entry

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Entry.positive_length_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Entry.positive_length_successful

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Entry.stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Entry.stages
