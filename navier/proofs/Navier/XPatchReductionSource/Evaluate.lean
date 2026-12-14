import Navier.XPatchReductionSource.Loop
import Navier.PeriodicPatchTractionSource.PressureSum
import Mathlib.Data.List.Forall2

/-! The emitted prepared X evaluation exposes the actual gauge addition and
rounded interval returned in component zero. -/

namespace Navier.XPatchReductionSource

open Aeneas Aeneas.Std Result WP Finset
open Navier.Grid3 FaceTable
open NavierXPatchReductionSource
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchOrientation3 PatchTraction3Component PatchTraction3Error)
open cartesian.stokes3.stress.patch.arithmetic (Interval)
open cartesian.stokes3.stress.patch.reduction (PreparedPatch finish_component)
open Navier.PeriodicPatchTractionSource
open SharedArithmetic (intDenote bind_success)

set_option autoImplicit false

noncomputable section

abbrev Components := Std.Array PatchTraction3Component 3#usize

/-- Component zero of the original native result array. -/
def xComponent (components : Components) : PatchTraction3Component :=
  components.val[0]'(by rw [components.property]; decide)

def isNegative : PatchOrientation3 → Bool
  | .Positive => false
  | .Negative => true

private theorem negative_call (orientation : PatchOrientation3) :
    PatchOrientation3.Insts.CoreCmpPartialEqPatchOrientation3.eq orientation .Negative =
      ok (isNegative orientation) := by
  cases orientation <;>
    simp [PatchOrientation3.Insts.CoreCmpPartialEqPatchOrientation3.eq, PatchOrientation3.read_discriminant, isNegative]

private def zeroInterval : Interval := ⟨PressureSum.initial, PressureSum.initial⟩

private theorem zero_call : Interval.zero = ok zeroInterval := rfl

private theorem count_eq (self : PreparedPatch) (fit : XInputs self) :
    Slice.len self.samples = self.grid.layout.cells := by
  apply UScalar.eq_of_val_eq
  simpa only [Slice.len_val, Slice.length] using fit.samples

private theorem cells_call (self : PreparedPatch) : cartesian.grid3.Grid3.cells self.grid =
    ok self.grid.layout.cells := rfl

private abbrev scan (self : PreparedPatch) (budget : Stokes3Budget) :=
  PreparedPatch.evaluate_loop self budget zeroInterval zeroInterval zeroInterval self.grid.layout.cells 0#usize none

/-- An ordinary scan refusal returns its exact error and spent budget directly. -/
theorem evaluate_scan_refused (self : PreparedPatch) (fit : XInputs self)
    (budget after : Stokes3Budget) (sums : Sums) (reason : PatchTraction3Error)
    (refused : scan self budget = ok (after, sums.1, sums.2.1, sums.2.2, some reason)) :
    PreparedPatch.evaluate self budget = ok (.Err reason, after) := by
  unfold PreparedPatch.evaluate
  simp only [zero_call, bind_tc_ok, count_eq self fit, refused]
  rfl

private theorem oriented_endpoints (before after : Interval) (negative : Bool)
    (oriented : (if negative then Interval.negate before else ok before) = ok after) :
    intDenote after.lower = (if negative then -intDenote before.upper else intDenote before.lower) ∧
    intDenote after.upper = (if negative then -intDenote before.lower else intDenote before.upper) := by
  cases negative with
  | false =>
    have same : before = after := Result.ok.inj oriented
    subst after
    exact ⟨rfl, rfl⟩
  | true =>
    obtain ⟨lower, lowerCall, lo, _⟩ := spec_imp_exists (Register104.negate_spec before.upper)
    obtain ⟨upper, upperCall, hi, _⟩ := spec_imp_exists (Register104.negate_spec before.lower)
    simp only [if_true, Interval.negate, lowerCall, upperCall, bind_tc_ok] at oriented
    have same : (⟨lower, upper⟩ : Interval) = after := Result.ok.inj oriented
    subst after
    exact ⟨lo, hi⟩

/-- A successful native finish returns the actual oriented interval and its
rounded centre and radius. Negative orientation exchanges the endpoints. -/
theorem finish_successful (before : Interval) (orientation : PatchOrientation3)
    (budget after : Stokes3Budget) (component : PatchTraction3Component)
    (actual : finish_component before orientation budget = ok (.Ok component, after)) :
    Interval.rounded component.interval = ok (.Ok (component.center, component.radius)) ∧
    intDenote component.interval.lower =
      (if isNegative orientation then -intDenote before.upper else intDenote before.lower) ∧
    intDenote component.interval.upper =
      (if isNegative orientation then -intDenote before.lower else intDenote before.upper) := by
  unfold finish_component at actual
  obtain ⟨⟨charged, nextBudget⟩, _, continued⟩ := bind_success (Stokes3Budget.charge budget 2#usize) _ _ actual
  cases charged with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error.from] at continued
  | Ok admission =>
    cases admission
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, negative_call] at continued
    obtain ⟨interval, oriented, rounded⟩ := bind_success
      (if isNegative orientation then Interval.negate before else ok before) _ _ continued
    obtain ⟨encoded, roundCall, returned⟩ := bind_success (Interval.rounded interval) _ _ rounded
    cases encoded with
    | Err error => cases returned
    | Ok fields =>
      obtain ⟨center, radius⟩ := fields
      have same : (⟨center, radius, interval⟩ : PatchTraction3Component) = component :=
        core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj returned)).1
      subst component
      exact ⟨roundCall, oriented_endpoints before interval (isNegative orientation) oriented⟩

private theorem evaluate_x_calls (self : PreparedPatch) (fit : XInputs self)
    (budget after : Stokes3Budget) (output : Components)
    (actual : PreparedPatch.evaluate self budget = ok (.Ok output, after)) :
    ∃ (scanBudget gaugeBudget finishBudget : Stokes3Budget) (sums : Sums) (gauge total : Interval),
      scan self budget = ok (scanBudget, sums.1, sums.2.1, sums.2.2, none) ∧
      Stokes3Budget.charge scanBudget 2#usize = ok (.Ok (), gaugeBudget) ∧
      cartesian.stokes3.stress.patch.kernel.gauge self.pressure self.lengths self.patch.spans self.grid.layout.cells =
        ok (.Ok gauge) ∧
      Interval.add sums.1 gauge = ok (.Ok total) ∧
      finish_component total self.patch.orientation gaugeBudget = ok (.Ok (xComponent output), finishBudget) := by
  unfold PreparedPatch.evaluate at actual
  simp only [zero_call, bind_tc_ok, count_eq self fit] at actual
  obtain ⟨⟨scanBudget, x, y, z, refused⟩, scanned, rest⟩ := bind_success (scan self budget) _ _ actual
  cases refused with
  | some reason => cases rest
  | none =>
    obtain ⟨⟨charged, gaugeBudget⟩, chargedCall, rest⟩ :=
      bind_success (Stokes3Budget.charge scanBudget 2#usize) _ _ rest
    cases charged with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error.from] at rest
    | Ok admission =>
      cases admission
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, cells_call] at rest
      obtain ⟨returnedGauge, gaugeCall, rest⟩ := bind_success
        (cartesian.stokes3.stress.patch.kernel.gauge self.pressure self.lengths self.patch.spans self.grid.layout.cells)
        _ _ rest
      cases returnedGauge with
      | Err error => cases rest
      | Ok gauge =>
        simp only [bind_tc_ok, fit.normal] at rest
        obtain ⟨returnedTotal, addCall, rest⟩ := bind_success (Interval.add x gauge) _ _ rest
        cases returnedTotal with
        | Err error => cases rest
        | Ok total =>
          simp only [bind_tc_ok] at rest
          obtain ⟨⟨returnedX, finishBudget⟩, xCall, rest⟩ :=
            bind_success (finish_component total self.patch.orientation gaugeBudget) _ _ rest
          cases returnedX with
          | Err error => cases rest
          | Ok xOut =>
            obtain ⟨⟨returnedY, afterY⟩, _, rest⟩ :=
              bind_success (finish_component y self.patch.orientation finishBudget) _ _ rest
            cases returnedY with
            | Err error => cases rest
            | Ok yOut =>
              obtain ⟨⟨returnedZ, _⟩, _, rest⟩ :=
                bind_success (finish_component z self.patch.orientation afterY) _ _ rest
              cases returnedZ with
              | Err error => cases rest
              | Ok zOut =>
                have same : Std.Array.make 3#usize [xOut, yOut, zOut] = output :=
                  core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj rest)).1
                subst output
                exact ⟨scanBudget, gaugeBudget, finishBudget, (x, y, z), gauge, total,
                  scanned, chargedCall, gaugeCall, addCall, xCall⟩

private theorem term_indexing (self : PreparedPatch) (fit : XInputs self) (terms : List Interval)
    (ordered : List.Forall₂ (CellTerm self fit) (List.finRange self.grid.layout.cells.val) terms) :
    ∃ indexed : Cells self.grid.layout → Interval,
      (∀ cell, CellTerm self fit cell (indexed cell)) ∧ terms = List.ofFn indexed := by
  have length : terms.length = self.grid.layout.cells.val :=
    ordered.length_eq.symm.trans List.length_finRange
  let indexed : Cells self.grid.layout → Interval := fun cell => terms[cell.val]'(by rw [length]; exact cell.isLt)
  refine ⟨indexed, ?_, ?_⟩
  · intro cell
    have before : cell.val < (List.finRange self.grid.layout.cells.val).length := by simp
    have after : cell.val < terms.length := by rw [length]; exact cell.isLt
    have item := ordered.get before after
    change CellTerm self fit cell (indexed cell)
    have first : (List.finRange self.grid.layout.cells.val).get ⟨cell.val, before⟩ = cell := by simp
    rw [first] at item
    exact item
  · apply List.ext_getElem (by simpa only [List.length_ofFn] using length)
    intro i left right
    rw [List.getElem_ofFn]

/-- Both returned X endpoint integers are the actual term sums plus the
actual gauge, with exactly the emitted orientation. -/
theorem evaluate_x_signed (self : PreparedPatch) (fit : XInputs self)
    (budget after : Stokes3Budget) (output : Components)
    (actual : PreparedPatch.evaluate self budget = ok (.Ok output, after)) :
    let component := xComponent output
    ∃ (terms : Cells self.grid.layout → Interval) (gauge : Interval),
      (∀ cell, CellTerm self fit cell (terms cell)) ∧
      cartesian.stokes3.stress.patch.kernel.gauge self.pressure self.lengths self.patch.spans self.grid.layout.cells =
        ok (.Ok gauge) ∧
      Interval.rounded component.interval = ok (.Ok (component.center, component.radius)) ∧
      let lo := (∑ cell, intDenote (terms cell).lower) + intDenote gauge.lower
      let hi := (∑ cell, intDenote (terms cell).upper) + intDenote gauge.upper
      intDenote component.interval.lower = (if isNegative self.patch.orientation then -hi else lo) ∧
      intDenote component.interval.upper = (if isNegative self.patch.orientation then -lo else hi) := by
  obtain ⟨scanBudget, gaugeBudget, finishBudget, sums, gauge, total,
    scanned, _, gaugeCall, addCall, finished⟩ := evaluate_x_calls self fit budget after output actual
  obtain ⟨termList, ordered, lo, hi⟩ := evaluate_loop_sums self fit 0#usize budget scanBudget
    (zeroInterval, zeroInterval, zeroInterval) sums scanned
  have originalOrder : List.Forall₂ (CellTerm self fit) (List.finRange self.grid.layout.cells.val) termList := by
    simpa only [UScalar.ofNatCore_val_eq, List.drop_zero] using ordered
  obtain ⟨terms, termCalls, listOfFn⟩ := term_indexing self fit termList originalOrder
  have loSum : intDenote sums.1.lower = ∑ cell, intDenote (terms cell).lower := by
    simpa only [zeroInterval, PressureSum.initial_exact, zero_add, listOfFn, List.map_ofFn, List.sum_ofFn,
      Function.comp_def] using lo
  have hiSum : intDenote sums.1.upper = ∑ cell, intDenote (terms cell).upper := by
    simpa only [zeroInterval, PressureSum.initial_exact, zero_add, listOfFn, List.map_ofFn, List.sum_ofFn,
      Function.comp_def] using hi
  obtain ⟨totalLo, totalHi⟩ := interval_add_successful sums.1 gauge total addCall
  obtain ⟨rounded, finalLo, finalHi⟩ :=
    finish_successful total self.patch.orientation gaugeBudget finishBudget (xComponent output) finished
  refine ⟨terms, gauge, termCalls, gaugeCall, rounded, ?_, ?_⟩
  · rw [finalLo, totalLo, totalHi, loSum, hiSum]
  · rw [finalHi, totalLo, totalHi, loSum, hiSum]

end
end Navier.XPatchReductionSource

/-- info: 'Navier.XPatchReductionSource.evaluate_scan_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.evaluate_scan_refused

/-- info: 'Navier.XPatchReductionSource.finish_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.finish_successful

/-- info: 'Navier.XPatchReductionSource.evaluate_x_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.evaluate_x_signed
