import Navier.XPatchReductionSource.Funs
import Navier.Grid3.Coordinates
import Navier.PeriodicPatchTractionSource.Signed104
import Navier.PeriodicPatchTractionSource.SuccessfulCall

/-! A successful emitted `push_cell` adds the X term of the same original
sample and slot-zero table rows. All quantities remain on the owner grid. -/

namespace Navier.XPatchReductionSource

open Aeneas Aeneas.Std Result WP
open Navier.Grid3 FaceTable
open NavierXPatchReductionSource
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchTraction3Error)
open cartesian.stokes3.stress.patch.arithmetic (Integer Interval)
open cartesian.stokes3.stress.patch.reduction (PreparedPatch weight_slot)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open Navier.PeriodicPatchTractionSource
open SharedArithmetic (intDenote bind_success)

set_option autoImplicit false

noncomputable section

abbrev Sums := Interval × Interval × Interval

private def arrayAt {T : Type} {n : Usize} (values : Std.Array T n) (slot : Fin n.val) : T :=
  values.val[slot.val]'(by rw [values.property]; exact slot.isLt)

private def sliceAt {T : Type} (values : Slice T) (position : Nat) (inside : position < values.val.length) : T :=
  values.val[position]'inside

private theorem array_read {T : Type} {n : Usize} (values : Std.Array T n) (slot : Usize)
    (within : slot.val < n.val) :
    Std.Array.index_usize values slot = ok (arrayAt values ⟨slot.val, within⟩) := by
  have inside : slot.val < values.length := by simpa only [Std.Array.length, values.property] using within
  obtain ⟨read, called, same⟩ := spec_imp_exists (Std.Array.index_usize_spec values slot inside)
  simpa only [arrayAt, same] using called

private theorem slice_read {T : Type} (values : Slice T) (slot : Usize) (position : Nat)
    (samePosition : slot.val = position) (inside : position < values.val.length) :
    Slice.index_usize values slot = ok (sliceAt values position inside) := by
  have bounded : slot.val < values.length := by simpa only [Slice.length, samePosition] using inside
  obtain ⟨read, called, same⟩ := spec_imp_exists (Slice.index_usize_spec values slot bounded)
  simpa only [sliceAt, same, samePosition] using called

private theorem arrayAt_component (values : Triple) (i : Fin 3) :
    arrayAt values i = component values i.val := by
  unfold arrayAt component
  rw [getElem!_pos values.val i.val (by rw [values.property]; exact i.isLt)]

private abbrev xSlot : Fin (3#usize).val := ⟨(0#usize).val, by decide⟩
private abbrev ySlot : Fin (3#usize).val := ⟨(1#usize).val, by decide⟩
private abbrev zSlot : Fin (3#usize).val := ⟨(2#usize).val, by decide⟩
private abbrev normalSlot : Fin (2#usize).val := ⟨(0#usize).val, by decide⟩

/-- Bounds for the native arrays attached to the same prepared reduction. -/
structure XInputs (prepared : PreparedPatch) : Prop where
  admitted : AdmittedIntegerLayout prepared.grid.layout
  normal : prepared.patch.axis = cartesian.grid3.Axis3.X
  samples : prepared.samples.val.length = prepared.grid.layout.cells.val
  xTable : (arrayAt prepared.tables xSlot).val.length = nx prepared.grid.layout
  yTable : (arrayAt prepared.tables ySlot).val.length = ny prepared.grid.layout
  zTable : (arrayAt prepared.tables zSlot).val.length = nz prepared.grid.layout

private def sampleRow (self : PreparedPatch) (fit : XInputs self) (cell : Cells self.grid.layout) :
    Std.Array U64 3#usize :=
  sliceAt self.samples cell.val (by rw [fit.samples]; exact cell.isLt)

/-- The diagonal normal word is slot zero of the original sample. -/
def sampleX (self : PreparedPatch) (fit : XInputs self) (cell : Cells self.grid.layout) : U64 :=
  arrayAt (sampleRow self fit cell) xSlot

private def coordinates (self : PreparedPatch) (fit : XInputs self) (cell : Cells self.grid.layout) : Triple :=
  Coordinates.triple self.grid.layout (Coordinates.decode self.grid.layout fit.admitted cell)

/-- Use source coordinates and read slot zero of the three actual tables. -/
def weightsX (self : PreparedPatch) (fit : XInputs self) (cell : Cells self.grid.layout) :
    Std.Array PatchWeight3 3#usize :=
  let xyz := Coordinates.decode self.grid.layout fit.admitted cell
  let x := sliceAt (arrayAt self.tables xSlot) xyz.1.val (by rw [fit.xTable]; exact xyz.1.isLt)
  let y := sliceAt (arrayAt self.tables ySlot) xyz.2.1.val (by rw [fit.yTable]; exact xyz.2.1.isLt)
  let z := sliceAt (arrayAt self.tables zSlot) xyz.2.2.val (by rw [fit.zTable]; exact xyz.2.2.isLt)
  Std.Array.make 3#usize [arrayAt x normalSlot, arrayAt y normalSlot, arrayAt z normalSlot]

private theorem coordinates_call (self : PreparedPatch) (fit : XInputs self) (cell : Cells self.grid.layout) :
    cartesian.grid3.Grid3.coordinates self.grid (wordOfFin self.grid.layout.cells cell) =
      ok (some (coordinates self fit cell)) :=
  Coordinates.decode_source self.grid.layout fit.admitted cell

private theorem weight_slot_diagonal (axis : cartesian.grid3.Axis3) :
    weight_slot axis cartesian.grid3.Axis3.X cartesian.grid3.Axis3.X = ok 0#usize := by
  simp [weight_slot, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq,
    NavierGrid3Source.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq]

private def withBudget {T U : Type} (call : Result (core.result.Result T PatchTraction3Error × Stokes3Budget))
    (next : T → Stokes3Budget → Result (core.result.Result U PatchTraction3Error × Stokes3Budget)) :
    Result (core.result.Result U PatchTraction3Error × Stokes3Budget) := do
  let (status, budget) ← call
  let flow ← core.result.Result.Insts.CoreOpsTry.branch status
  match flow with
  | .Continue value => next value budget
  | .Break residual =>
    let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      U (core.convert.FromSame PatchTraction3Error) residual
    ok (refused, budget)

private theorem withBudget_successful {T U : Type}
    (call : Result (core.result.Result T PatchTraction3Error × Stokes3Budget))
    (next : T → Stokes3Budget → Result (core.result.Result U PatchTraction3Error × Stokes3Budget))
    (out : U) (after : Stokes3Budget) (actual : withBudget call next = ok (.Ok out, after)) :
    ∃ value middle, call = ok (.Ok value, middle) ∧ next value middle = ok (.Ok out, after) := by
  unfold withBudget at actual
  obtain ⟨⟨returned, middle⟩, first, rest⟩ := bind_success _ _ _ actual
  cases returned with
  | Err error => cases rest
  | Ok value => exact ⟨value, middle, first, rest⟩

private theorem push_cell_factorization (self : PreparedPatch) (fit : XInputs self)
    (cell : Cells self.grid.layout) (sums : Sums) (budget : Stokes3Budget) :
    PreparedPatch.push_cell self sums (wordOfFin self.grid.layout.cells cell) budget =
      withBudget (PreparedPatch.push self sums.1 (sampleX self fit cell) (coordinates self fit cell)
        cartesian.grid3.Axis3.X budget) fun x first =>
      withBudget (PreparedPatch.push self sums.2.1 (arrayAt (sampleRow self fit cell) ySlot)
        (coordinates self fit cell) cartesian.grid3.Axis3.Y first) fun y second =>
      withBudget (PreparedPatch.push self sums.2.2 (arrayAt (sampleRow self fit cell) zSlot)
        (coordinates self fit cell) cartesian.grid3.Axis3.Z second) fun z after =>
      ok (.Ok (x, y, z), after) := by
  have readSample : Slice.index_usize self.samples (wordOfFin self.grid.layout.cells cell) =
      ok (sampleRow self fit cell) :=
    slice_read self.samples _ cell.val (wordOfFin_val _ _) (by rw [fit.samples]; exact cell.isLt)
  rcases sums with ⟨x, y, z⟩
  unfold PreparedPatch.push_cell
  dsimp only
  rw [coordinates_call self fit cell]
  simp only [bind_tc_ok,
    core.option.Option.ok_or, NavierPeriodicPatchTractionSource.core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, readSample,
    array_read (sampleRow self fit cell) 0#usize (by decide),
    array_read (sampleRow self fit cell) 1#usize (by decide),
    array_read (sampleRow self fit cell) 2#usize (by decide), sampleX, withBudget]
  simp [xSlot, ySlot, zSlot]
  intro _ _ _ first _
  cases first with
  | Break error => rfl
  | Continue xOut =>
    simp
    intro _ _ _ second _
    cases second with
    | Break error => rfl
    | Continue yOut =>
      simp
      intro _ _ _ third _
      cases third <;> rfl

theorem interval_add_successful (left right out : Interval)
    (actual : Interval.add left right = ok (.Ok out)) :
    intDenote out.lower = intDenote left.lower + intDenote right.lower ∧
    intDenote out.upper = intDenote left.upper + intDenote right.upper := by
  unfold Interval.add at actual
  obtain ⟨lo, loCall, rest⟩ := bind_success (Integer.add left.lower right.lower) _ _ actual
  cases lo with
  | Err error => cases rest
  | Ok lower =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨hi, hiCall, returned⟩ := bind_success (Integer.add left.upper right.upper) _ _ rest
    cases hi with
    | Err error => cases returned
    | Ok upper =>
      have same : (⟨lower, upper⟩ : Interval) = out := core.result.Result.Ok.inj (Result.ok.inj returned)
      subst out
      exact ⟨Signed104.add_successful _ _ _ loCall, Signed104.add_successful _ _ _ hiCall⟩

private theorem push_x_successful (self : PreparedPatch) (fit : XInputs self)
    (cell : Cells self.grid.layout) (prior out : Interval) (budget after : Stokes3Budget)
    (actual : PreparedPatch.push self prior (sampleX self fit cell) (coordinates self fit cell)
      cartesian.grid3.Axis3.X budget = ok (.Ok out, after)) :
    Stokes3Budget.charge budget 1#usize = ok (.Ok (), after) ∧
    ∃ term, cartesian.stokes3.stress.patch.kernel.term (sampleX self fit cell) self.lengths
      (weightsX self fit cell) = ok (.Ok term) ∧ Interval.add prior term = ok (.Ok out) := by
  unfold PreparedPatch.push at actual
  obtain ⟨⟨charged, nextBudget⟩, first, rest⟩ := bind_success _ _ _ actual
  cases charged with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error.from] at rest
  | Ok value =>
    cases value
    let xyz := Coordinates.decode self.grid.layout fit.admitted cell
    have components := Coordinates.triple_components self.grid.layout xyz
    have atX : (arrayAt (coordinates self fit cell) xSlot).val = xyz.1.val := by
      rw [arrayAt_component]
      exact components.1
    have atY : (arrayAt (coordinates self fit cell) ySlot).val = xyz.2.1.val := by
      rw [arrayAt_component]
      exact components.2.1
    have atZ : (arrayAt (coordinates self fit cell) zSlot).val = xyz.2.2.val := by
      rw [arrayAt_component]
      exact components.2.2
    have readX := slice_read (arrayAt self.tables xSlot) _ xyz.1.val atX (by rw [fit.xTable]; exact xyz.1.isLt)
    have readY := slice_read (arrayAt self.tables ySlot) _ xyz.2.1.val atY (by rw [fit.yTable]; exact xyz.2.1.isLt)
    have readZ := slice_read (arrayAt self.tables zSlot) _ xyz.2.2.val atZ (by rw [fit.zTable]; exact xyz.2.2.isLt)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fit.normal, weight_slot_diagonal,
      array_read (coordinates self fit cell) 0#usize (by decide),
      array_read (coordinates self fit cell) 1#usize (by decide),
      array_read (coordinates self fit cell) 2#usize (by decide),
      array_read self.tables 0#usize (by decide), array_read self.tables 1#usize (by decide),
      array_read self.tables 2#usize (by decide), readX, readY, readZ,
      array_read _ 0#usize (by decide : (0#usize).val < (2#usize).val)] at rest
    obtain ⟨product, evaluated, tail⟩ := bind_success
      (cartesian.stokes3.stress.patch.kernel.term (sampleX self fit cell) self.lengths
        (weightsX self fit cell)) _ _ rest
    cases product with
    | Err error => cases tail
    | Ok term =>
      simp only [bind_tc_ok] at tail
      obtain ⟨added, calledAdd, returned⟩ := bind_success (Interval.add prior term) _ _ tail
      cases returned
      exact ⟨first, term, evaluated, calledAdd⟩

/-- An actual successful cell update exposes its X charge, term, checked
interval addition and exact signed endpoint increments. -/
theorem push_cell_successful (self : PreparedPatch) (fit : XInputs self) (cell : Cells self.grid.layout)
    (sums out : Sums) (budget after : Stokes3Budget)
    (actual : PreparedPatch.push_cell self sums (wordOfFin self.grid.layout.cells cell) budget = ok (.Ok out, after)) :
    ∃ term afterX, Stokes3Budget.charge budget 1#usize = ok (.Ok (), afterX) ∧
      cartesian.stokes3.stress.patch.kernel.term (sampleX self fit cell) self.lengths
        (weightsX self fit cell) = ok (.Ok term) ∧ Interval.add sums.1 term = ok (.Ok out.1) ∧
      intDenote out.1.lower = intDenote sums.1.lower + intDenote term.lower ∧
      intDenote out.1.upper = intDenote sums.1.upper + intDenote term.upper := by
  rw [push_cell_factorization self fit] at actual
  obtain ⟨x, afterX, readX, rest⟩ := withBudget_successful _ _ _ _ actual
  obtain ⟨y, _, _, rest⟩ := withBudget_successful _ _ _ _ rest
  obtain ⟨z, _, _, rest⟩ := withBudget_successful _ _ _ _ rest
  have out_eq : (x, y, z) = out := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj rest)).1
  subst out
  obtain ⟨charge, term, termCall, addCall⟩ := push_x_successful self fit cell sums.1 x budget afterX readX
  exact ⟨term, afterX, charge, termCall, addCall, interval_add_successful _ _ _ addCall⟩

end
end Navier.XPatchReductionSource

/-- info: 'Navier.XPatchReductionSource.push_cell_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.push_cell_successful

/-- info: 'Navier.XPatchReductionSource.interval_add_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.interval_add_successful
