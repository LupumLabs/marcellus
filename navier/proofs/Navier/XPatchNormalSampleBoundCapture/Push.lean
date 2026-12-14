import Navier.XPatchNormalSampleBoundCapture.Widen
import Navier.XPatchNormalSampleCapture.Link
import Navier.XPatchReductionSource.Push
import Navier.PeriodicPatchTractionSource.Term

open Aeneas Aeneas.Std Result WP
open NavierXPatchNormalSampleBoundCapture
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable
open Navier.SourceProofs.Arithmetic (denote)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

namespace Navier.XPatchNormalSampleBoundCapture.Push

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchTraction3 PatchTraction3Error)
open cartesian.stokes3.stress.patch.arithmetic (Integer Interval)
open cartesian.stokes3.stress.patch.normal_sample_bound (push_cell widen)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Navier.PeriodicPatchTractionSource
open Gauge (Contains realDenote dyadic)
open SharedArithmetic (bind_success intDenote)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def arrayAt {T : Type} {n : Usize} (array : Array T n) (index : Fin n.val) : T :=
  array.val[index.val]'(by rw [array.property]; exact index.isLt)

private theorem array_read {T : Type} {n : Usize} (array : Array T n) (index : Usize)
    (within : index.val < n.val) :
    Array.index_usize array index = ok (arrayAt array ⟨index.val, within⟩) :=
  Gauge.array_read array index (by rw [array.property]; exact within)

private theorem array_component (array : Triple) (index : Fin 3) :
    arrayAt array index = component array index.val := by
  unfold arrayAt component
  rw [getElem!_pos array.val index.val (by rw [array.property]; exact index.isLt)]

private def rowAt {T : Type} (table : alloc.vec.Vec T) (position : Nat)
    (within : position < table.val.length) : T :=
  table.val[position]'within

private theorem vec_read {T : Type} (table : alloc.vec.Vec T) (index : Usize) (position : Nat)
    (same : index.val = position) (within : position < table.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref table) index =
      ok (some (rowAt table position within)) := by
  change ok table.val[index.val]? = _
  simp only [same, List.getElem?_eq_getElem within, rowAt]

private abbrev xSlot : Fin (3#usize).val := ⟨(0#usize).val, by decide⟩
private abbrev ySlot : Fin (3#usize).val := ⟨(1#usize).val, by decide⟩
private abbrev zSlot : Fin (3#usize).val := ⟨(2#usize).val, by decide⟩
private abbrev zeroSlot : Fin (2#usize).val := ⟨(0#usize).val, by decide⟩

structure Weights where
  x : PatchWeight3
  y : PatchWeight3
  z : PatchWeight3

/-- The three exact words are read at this cell's source coordinates and
slot zero of the observation's native tables. -/
def retainedWeights (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (tables : TablesFit p obs) (cell : Cells (sourceLayout p)) : Weights :=
  let xyz := Coordinates.decode (sourceLayout p) inputs.admitted cell
  let x := rowAt (arrayAt obs.tables xSlot) xyz.1.val (by rw [show (arrayAt obs.tables xSlot).val.length = nx (sourceLayout p) from tables.x]; exact xyz.1.isLt)
  let y := rowAt (arrayAt obs.tables ySlot) xyz.2.1.val (by rw [show (arrayAt obs.tables ySlot).val.length = ny (sourceLayout p) from tables.y]; exact xyz.2.1.isLt)
  let z := rowAt (arrayAt obs.tables zSlot) xyz.2.2.val (by rw [show (arrayAt obs.tables zSlot).val.length = nz (sourceLayout p) from tables.z]; exact xyz.2.2.isLt)
  ⟨arrayAt x zeroSlot, arrayAt y zeroSlot, arrayAt z zeroSlot⟩

private abbrev BoundError := cartesian.stokes3.stress.patch.normal_sample_bound.Error
private abbrev Returned (T : Type) := Result (core.result.Result T BoundError × Stokes3Budget)

private def withArithmetic {T U : Type} (call : Result (core.result.Result T PatchTraction3Error))
    (after : Stokes3Budget) (next : T → Returned U) : Returned U := do
  let status ← call
  let flow ← core.result.Result.Insts.CoreOpsTry.branch status
  match flow with
  | .Continue value => next value
  | .Break residual =>
    let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      U cartesian.stokes3.stress.patch.normal_sample_bound.Error.Insts.CoreConvertFromPatchTraction3Error residual
    ok (refused, after)

private theorem withArithmetic_successful {T U : Type}
    (call : Result (core.result.Result T PatchTraction3Error)) (after : Stokes3Budget)
    (next : T → Returned U) (out : U) (returnedBudget : Stokes3Budget)
    (actual : withArithmetic call after next = ok (.Ok out, returnedBudget)) :
    ∃ value, call = ok (.Ok value) ∧ next value = ok (.Ok out, returnedBudget) := by
  unfold withArithmetic at actual
  obtain ⟨status, called, rest⟩ := bind_success _ _ _ actual
  cases status with
  | Ok value => exact ⟨value, called, rest⟩
  | Err error => cases rest

private def arithmeticTail (sum : Interval) (row : Integer) (weights : Weights)
    (after : Stokes3Budget) : Returned Interval :=
  let exactRow : Interval := ⟨row, row⟩
  withArithmetic (Interval.weight exactRow weights.x) after fun first =>
  withArithmetic (Interval.weight first weights.y) after fun second =>
  withArithmetic (Interval.weight second weights.z) after fun third =>
  withArithmetic (Interval.add sum third) after fun total =>
  ok (.Ok total, after)

private theorem push_cell_factorization (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (tables : TablesFit p obs)
    (cell : Cells (sourceLayout p)) (sum : Interval) (before after : Stokes3Budget)
    (negative : Bool) (numerator : reference.Register 99#usize) (wide : reference.Register 104#usize)
    (charged : Stokes3Budget.charge before 2#usize = ok (.Ok (), after))
    (evaluated : cartesian.stokes3.stress.patch.normal_sample.evaluate obs
      (wordOfFin (sourceLayout p).cells cell) = ok (.Ok (some (negative, numerator))))
    (widened : widen 104#usize numerator = ok (.Ok wide)) :
    push_cell obs sum (wordOfFin (sourceLayout p).cells cell) before =
      arithmeticTail sum ⟨negative, wide⟩ (retainedWeights p inputs obs tables cell) after := by
  let grid := sourceLayout p
  let xyz := Coordinates.decode grid inputs.admitted cell
  let coordinates := Coordinates.triple grid xyz
  have sameLayout : obs.frame.velocity.operator.grid.layout = grid := by
    rw [fits.frame, inputs.endpointOperator]
    rfl
  have coordinatesCall :
      cartesian.grid3.Grid3.coordinates obs.frame.velocity.operator.grid
        (wordOfFin (sourceLayout p).cells cell) = ok (some coordinates) := by
    change NavierGrid3Source.cartesian.grid3.layout.Layout3.coordinates
      obs.frame.velocity.operator.grid.layout (wordOfFin (sourceLayout p).cells cell) = ok (some coordinates)
    rw [sameLayout]
    exact Coordinates.decode_source grid inputs.admitted cell
  have components := Coordinates.triple_components grid xyz
  have atX : (arrayAt coordinates xSlot).val = xyz.1.val := by
    rw [array_component]
    exact components.1
  have atY : (arrayAt coordinates ySlot).val = xyz.2.1.val := by
    rw [array_component]
    exact components.2.1
  have atZ : (arrayAt coordinates zSlot).val = xyz.2.2.val := by
    rw [array_component]
    exact components.2.2
  have rowX := vec_read (arrayAt obs.tables xSlot) _ _ atX (by rw [show (arrayAt obs.tables xSlot).val.length = nx (sourceLayout p) from tables.x]; exact xyz.1.isLt)
  have rowY := vec_read (arrayAt obs.tables ySlot) _ _ atY (by rw [show (arrayAt obs.tables ySlot).val.length = ny (sourceLayout p) from tables.y]; exact xyz.2.1.isLt)
  have rowZ := vec_read (arrayAt obs.tables zSlot) _ _ atZ (by rw [show (arrayAt obs.tables zSlot).val.length = nz (sourceLayout p) from tables.z]; exact xyz.2.2.isLt)
  unfold push_cell
  rw [charged, bind_tc_ok]
  dsimp only
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    evaluated, coordinatesCall, NavierXPatchNormalSampleBoundCapture.core.option.Option.ok_or, NavierXPatchReductionSource.core.option.Option.ok_or,
    NavierPeriodicPatchTractionSource.core.option.Option.ok_or,
    array_read coordinates 0#usize (by decide), array_read coordinates 1#usize (by decide),
    array_read coordinates 2#usize (by decide), array_read obs.tables 0#usize (by decide),
    array_read obs.tables 1#usize (by decide), array_read obs.tables 2#usize (by decide),
    rowX, rowY, rowZ, array_read _ 0#usize (by decide : (0#usize).val < (2#usize).val),
    Term.exact_call, arithmeticTail, withArithmetic, retainedWeights]
  with_unfolding_all
    simp! only [widened, bind_tc_ok]
    simp [xyz, grid, zeroSlot]
    intro _ _ first _
    cases first with
    | Break _ => rfl
    | Continue _ =>
      simp
      intro _ _ second _
      cases second with
      | Break _ => rfl
      | Continue _ =>
        simp
        intro _ _ third _
        cases third with
        | Break _ => rfl
        | Continue _ =>
          simp
          intro _ _ fourth _
          cases fourth <;> rfl

private theorem charge_of_success (obs : PatchTraction3) (sum out : Interval) (cell : Usize)
    (before after : Stokes3Budget) (actual : push_cell obs sum cell before = ok (.Ok out, after)) :
    ∃ middle, Stokes3Budget.charge before 2#usize = ok (.Ok (), middle) := by
  unfold push_cell at actual
  obtain ⟨⟨returned, middle⟩, called, rest⟩ := bind_success _ _ _ actual
  cases returned with
  | Ok value => cases value; exact ⟨middle, called⟩
  | Err error => cases rest

/-- Signed cell discrepancy of the borrowed sample and the same endpoint. -/
def defect (p : PreparedRadauTransport3) (inputs : PressureInputs p) (obs : PatchTraction3)
    (fits : ObservationFits p obs) (cell : Cells (sourceLayout p)) : ℝ :=
  (rationalWord (sampleWords p obs fits cell) : ℝ) -
    (XPatchNormalSample.viscousX p inputs cell - pressureValues p inputs 1 cell)

/-- A successful native cell call exposes the exact two-credit debit, the
original signed row, its widening, the three retained weights, and its signed addition. -/
theorem push_cell_stages (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (tables : TablesFit p obs)
    (cell : Cells (sourceLayout p))
    (finite : XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))
    (sum out : Interval) (before after : Stokes3Budget)
    (actual : push_cell obs sum (wordOfFin (sourceLayout p).cells cell) before = ok (.Ok out, after)) :
    let weights := retainedWeights p inputs obs tables cell
    Stokes3Budget.charge before 2#usize = ok (.Ok (), after) ∧
      ∃ negative numerator wide first second third,
        cartesian.stokes3.stress.patch.normal_sample.evaluate obs (wordOfFin (sourceLayout p).cells cell) =
          ok (.Ok (some (negative, numerator))) ∧
        (signedUnits negative numerator : ℝ) / 2 ^ 3222 = defect p inputs obs fits cell ∧
        widen 104#usize numerator = ok (.Ok wide) ∧ denote wide = denote numerator ∧
        Interval.weight ⟨⟨negative, wide⟩, ⟨negative, wide⟩⟩ weights.x = ok (.Ok first) ∧
        Interval.weight first weights.y = ok (.Ok second) ∧
        Interval.weight second weights.z = ok (.Ok third) ∧
        Interval.add sum third = ok (.Ok out) := by
  obtain ⟨middle, charged⟩ := charge_of_success obs sum out _ before after actual
  obtain ⟨negative, numerator, evaluated, exactDefect⟩ :=
    Navier.XPatchNormalSampleCapture.emitted_defect p inputs obs fits cell finite
  obtain ⟨wide, widened, exactWide, _, _⟩ := Widen.exact_99_104 numerator
  rw [push_cell_factorization p inputs obs fits tables cell sum before middle
    negative numerator wide charged evaluated widened] at actual
  unfold arithmeticTail at actual
  obtain ⟨first, firstCall, rest⟩ := withArithmetic_successful _ _ _ _ _ actual
  obtain ⟨second, secondCall, rest⟩ := withArithmetic_successful _ _ _ _ _ rest
  obtain ⟨third, thirdCall, rest⟩ := withArithmetic_successful _ _ _ _ _ rest
  obtain ⟨total, added, returned⟩ := withArithmetic_successful _ _ _ _ _ rest
  cases returned
  exact ⟨charged, negative, numerator, wide, first, second, third, evaluated, exactDefect,
    widened, exactWide, firstCall, secondCall, thirdCall, added⟩

def ContainsDyadic (sum : Interval) (number : ℝ) : Prop :=
  dyadic 3366 sum.lower ≤ number ∧ number ≤ dyadic 3366 sum.upper

private theorem scaleWeight (weight : PatchWeight3) (x : ℝ) (inside : Term.Q48Contains weight x) :
    Term.WeightContains weight (x * (2 : ℝ) ^ 48) :=
  ⟨(div_le_iff₀ (by positivity)).mp inside.1, (le_div_iff₀ (by positivity)).mp inside.2⟩

private theorem units_add (left right out : Interval) (x y : ℝ)
    (insideX : Contains left x) (insideY : Contains right y)
    (called : Interval.add left right = ok (.Ok out)) :
    Contains out (x + y) := by
  have exactAdd := Navier.XPatchReductionSource.interval_add_successful left right out called
  have lo : realDenote out.lower = realDenote left.lower + realDenote right.lower := by
    simp only [realDenote, exactAdd.1, Int.cast_add]
  have hi : realDenote out.upper = realDenote left.upper + realDenote right.upper := by
    simp only [realDenote, exactAdd.2, Int.cast_add]
  exact ⟨lo.symm ▸ add_le_add insideX.1 insideY.1, hi.symm ▸ add_le_add insideX.2 insideY.2⟩

private theorem physical_units (x y z delta : ℝ) :
    delta * (2 : ℝ) ^ 3222 * (x * (2 : ℝ) ^ 48) * (y * (2 : ℝ) ^ 48) * (z * (2 : ℝ) ^ 48) =
      (delta * x * y * z) * (2 : ℝ) ^ 3366 := by
  calc
    _ = (delta * x * y * z) * ((2 : ℝ) ^ 3222 * 2 ^ 48 * 2 ^ 48 * 2 ^ 48) := by
      generalize (2 : ℝ) ^ 3222 = large
      generalize (2 : ℝ) ^ 48 = factor
      ring
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]

/-- The actual one-cell update encloses the signed prior sum plus the same
endpoint's discrepancy times its three retained Q48 factors, in units of
2⁻³³⁶⁶. The factor arguments may have either sign. -/
theorem push_cell_encloses (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (tables : TablesFit p obs)
    (cell : Cells (sourceLayout p))
    (finite : XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))
    (sum out : Interval) (before after : Stokes3Budget) (prior x y z : ℝ)
    (insidePrior : ContainsDyadic sum prior)
    (insideX : Term.Q48Contains (retainedWeights p inputs obs tables cell).x x)
    (insideY : Term.Q48Contains (retainedWeights p inputs obs tables cell).y y)
    (insideZ : Term.Q48Contains (retainedWeights p inputs obs tables cell).z z)
    (actual : push_cell obs sum (wordOfFin (sourceLayout p).cells cell) before = ok (.Ok out, after)) :
    Stokes3Budget.charge before 2#usize = ok (.Ok (), after) ∧
      ContainsDyadic out (prior + defect p inputs obs fits cell * x * y * z) := by
  obtain ⟨charged, negative, numerator, wide, first, second, third, _, row, _, widening,
    firstCall, secondCall, thirdCall, added⟩ :=
    push_cell_stages p inputs obs fits tables cell finite sum out before after actual
  let exactRow : Integer := ⟨negative, wide⟩
  have widenedRow : realDenote exactRow = (signedUnits negative numerator : ℝ) := by
    change ((if negative then -(denote wide : ℤ) else denote wide : ℤ) : ℝ) = _
    rw [widening]
    rfl
  have exactUnits : realDenote exactRow =
      defect p inputs obs fits cell * (2 : ℝ) ^ 3222 := by
    rw [widenedRow]
    exact (div_eq_iff (by positivity)).mp row
  have byX := Term.weight_successful ⟨exactRow, exactRow⟩ first _ (realDenote exactRow) _
    ⟨le_rfl, le_rfl⟩ (scaleWeight _ x insideX) firstCall
  have byY := Term.weight_successful first second _ _ _ byX (scaleWeight _ y insideY) secondCall
  have byZ := Term.weight_successful second third _ _ _ byY (scaleWeight _ z insideZ) thirdCall
  rw [exactUnits, physical_units] at byZ
  have positive : (0 : ℝ) < 2 ^ (3366 : ℕ) := by positivity
  have priorUnits : Contains sum (prior * (2 : ℝ) ^ 3366) :=
    ⟨(div_le_iff₀ positive).mp insidePrior.1, (le_div_iff₀ positive).mp insidePrior.2⟩
  have total := units_add sum third out _ _ priorUnits byZ added
  rw [← add_mul] at total
  exact ⟨charged, (div_le_iff₀ positive).mpr total.1, (le_div_iff₀ positive).mpr total.2⟩

end
end Navier.XPatchNormalSampleBoundCapture.Push

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Push.push_cell_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Push.push_cell_stages

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Push.push_cell_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Push.push_cell_encloses
