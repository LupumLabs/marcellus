import Navier.XPatchReductionSource.Evaluate
import Navier.Grid3.XPatchPressureRounded

/-! The native returned X interval encloses the same signed exact fold as
`XPatchPressureRounded`. The rounding proof uses that returned interval. -/

namespace Navier.XPatchReductionSource

open Aeneas Aeneas.Std Result Finset
open Navier.Grid3 FaceTable
open NavierXPatchReductionSource
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch.reduction (PreparedPatch)
open cartesian.stokes3.stress.patch.arithmetic (Integer)
open Navier.PeriodicPatchTractionSource
open SharedArithmetic (intDenote)

set_option autoImplicit false

noncomputable section

private def first {T : Type} (values : Std.Array T 2#usize) : T :=
  values.val[0]'(by rw [values.property]; decide)

private def second {T : Type} (values : Std.Array T 2#usize) : T :=
  values.val[1]'(by rw [values.property]; decide)

private theorem repack {T : Type} (values : Std.Array T 2#usize) :
    Std.Array.make 2#usize [first values, second values] = values := by
  apply Subtype.ext
  apply List.ext_getElem (by simp [Std.Array.make, values.property])
  intro i inside _
  have below : i < 2 := inside
  have slot : i = 0 ∨ i = 1 := by omega
  rcases slot with rfl | rfl <;> rfl

/-- Original turn, orientation and tangent words of this prepared request. -/
def patchWords (self : PreparedPatch) : XPatchPressure.Words :=
  let startY := first self.patch.starts
  let startZ := second self.patch.starts
  let spanY := first self.patch.spans
  let spanZ := second self.patch.spans
  { negative := isNegative self.patch.orientation
    plane := ⟨self.patch.plane.numerator, self.patch.plane.denominator⟩
    startY := ⟨startY.numerator, startY.denominator⟩
    startZ := ⟨startZ.numerator, startZ.denominator⟩
    spanY := ⟨spanY.numerator, spanY.denominator⟩
    spanZ := ⟨spanZ.numerator, spanZ.denominator⟩
    lengthY := first self.lengths
    lengthZ := second self.lengths }

private theorem lengths_eq (self : PreparedPatch) :
    XPatchPressureGauge.lengths (patchWords self) = self.lengths := repack self.lengths

private theorem spans_eq (self : PreparedPatch) :
    XPatchPressureGauge.spans (patchWords self) = self.patch.spans := repack self.patch.spans

private theorem dyadic_sum {n : ℕ} (term : Fin n → Integer) (gauge : Integer) :
    (((∑ i, intDenote (term i)) + intDenote gauge : ℤ) : ℝ) / 2 ^ 3366 =
      (∑ i, Gauge.dyadic 3366 (term i)) + Gauge.dyadic 3366 gauge := by
  simp only [Gauge.dyadic, Gauge.realDenote, Int.cast_add, Int.cast_sum, add_div, sum_div]

private theorem dyadic_oriented (negative : Bool) (lo hi : ℤ) :
    ((↑(if negative then -hi else lo) : ℝ) / 2 ^ 3366) =
      (if negative then -(hi / (2 : ℝ)^3366) else lo / (2 : ℝ)^3366) := by
  cases negative <;> simp [neg_div]

/-- Supply the original pressure scan and outward table facts from the same
borrowed frame. The samples and returned centre/radius are read directly
from the prepared evaluation. -/
theorem evaluate_encloses_fold (self : PreparedPatch) (fit : XInputs self)
    (budget after : Stokes3Budget) (output : Components)
    (pressure : Cells self.grid.layout → U64) (tables : XPatchPressure.Tables self.grid.layout)
    (table : XPatchPressure.TablesEnclose (patchWords self) tables)
    (tableReads : ∀ cell, weightsX self fit cell = XPatchPressureTerm.weightsAt fit.admitted tables cell)
    (summed : PressureSum.accumulate (List.ofFn pressure) PressureSum.initial = ok (.Ok self.pressure))
    (actual : PreparedPatch.evaluate self budget = ok (.Ok output, after)) :
    let component := xComponent output
    Word104.FiniteWord component.center ∧ Word104.FiniteWord component.radius ∧ 0 ≤ Word104.decoded component.radius ∧
    |XPatchPressure.fold fit.admitted (patchWords self) (XPatchPressure.decode (sampleX self fit))
      (XPatchPressure.decode pressure) - Word104.decoded component.center| ≤ Word104.decoded component.radius := by
  obtain ⟨terms, gauge, termCalls, gaugeCall, rounding, lo, hi⟩ :=
    evaluate_x_signed self fit budget after output actual
  have calledTerm : ∀ cell, NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.kernel.term
      (sampleX self fit cell) (XPatchPressureGauge.lengths (patchWords self))
      (XPatchPressureTerm.weightsAt fit.admitted tables cell) = ok (.Ok (terms cell)) := by
    intro cell
    simpa only [CellTerm, lengths_eq, ← tableReads cell] using termCalls cell
  have calledGauge : NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.kernel.gauge self.pressure
      (XPatchPressureGauge.lengths (patchWords self)) (XPatchPressureGauge.spans (patchWords self))
      self.grid.layout.cells = ok (.Ok gauge) := by
    simpa only [lengths_eq, spans_eq] using gaugeCall
  have foldBounds := XPatchPressureTerm.fold_enclosed_of_calls fit.admitted (patchWords self) tables table
    (sampleX self fit) pressure terms self.pressure gauge calledTerm summed calledGauge
  obtain ⟨finiteCenter, finiteRadius, radiusNonnegative, enclosed⟩ :=
    ActualCentre.successful _ _ _ rounding
  dsimp only
  refine ⟨finiteCenter, finiteRadius, radiusNonnegative, enclosed _ ?_ ?_⟩
  · rw [lo, dyadic_oriented, dyadic_sum, dyadic_sum]
    exact foldBounds.1
  · rw [hi, dyadic_oriented, dyadic_sum, dyadic_sum]
    exact foldBounds.2

end
end Navier.XPatchReductionSource

/-- info: 'Navier.XPatchReductionSource.evaluate_encloses_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchReductionSource.evaluate_encloses_fold
