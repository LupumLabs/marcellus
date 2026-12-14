import Navier.XPatchNormalSampleBoundCapture.Completion

/-! Every completed native sample scan has decoded the original six operands
of each selected X-normal row. The decoder checks their binary64 exponents. -/

namespace Navier.XPatchNormalSampleBoundCapture

open Aeneas Aeneas.Std Result
open Navier.RadauEndpointTermsCapture
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.Grid3 FaceTable
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords selected_terms)
open NavierXPatchNormalSampleBoundCapture (F64)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch.arithmetic (Interval)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch.normal_sample_bound
  (push_cell within_absolute_limit)
open NavierArithmeticSource.reference.triple (Row evaluate)
open Navier.SourceProofs.Arithmetic.TripleRow (successful_exact)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private abbrev BoundError :=
  NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch.normal_sample_bound.Error

/-- Acceptance by the emitted triple evaluator implies finiteness of all six
original words, including a factor whose product with another factor is zero. -/
theorem finite_words_of_row_success (words : XPatchNormalSample.Words) (row : Row)
    (called : evaluate (XPatchNormalSample.terms words).to_slice = ok (.Ok row)) :
    XPatchNormalSample.FiniteWords words := by
  have admitted := (successful_exact _ _ called).1.2
  have checked (index : Fin (XPatchNormalSample.terms words).to_slice.val.length) :=
    admitted index index.isLt
  have sample := checked ⟨0, by simp [XPatchNormalSample.terms, Std.Array.to_slice]⟩
  have pressure := checked ⟨1, by simp [XPatchNormalSample.terms, Std.Array.to_slice]⟩
  have positive := checked ⟨2, by simp [XPatchNormalSample.terms, Std.Array.to_slice]⟩
  have negative := checked ⟨4, by simp [XPatchNormalSample.terms, Std.Array.to_slice]⟩
  exact ⟨sample.2.2, pressure.2.2, positive.1, positive.2.1, positive.2.2, negative.2.2⟩

private theorem evaluated_of_push (obs : PatchTraction3) (cell : Usize)
    (sum out : Interval) (before after : Stokes3Budget)
    (actual : push_cell obs sum cell before = ok (.Ok out, after)) :
    ∃ returned, NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.normal_sample.evaluate
      obs cell = ok (.Ok (some returned)) := by
  unfold push_cell at actual
  obtain ⟨⟨debited, middle⟩, _, next⟩ := bind_success _ _ _ actual
  cases debited with
  | Err error => cases next
  | Ok charged =>
    cases charged
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Aeneas.Std.bind] at next
    obtain ⟨returned, evaluated, next⟩ := bind_success
      (NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.normal_sample.evaluate obs cell) _ _ next
    cases returned with
    | Err error => cases next
    | Ok payload =>
      cases payload with
      | none => cases next
      | some row => exact ⟨row, evaluated⟩

/-- A successful native push proves the finite domain for the retained sample
and its selected pressure, viscosity, inverse spacing and two velocity words. -/
theorem finite_words_of_push_success (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (cell : Cells (sourceLayout p))
    (sum out : Interval) (before after : Stokes3Budget)
    (actual : push_cell obs sum (wordOfFin (sourceLayout p).cells cell) before = ok (.Ok out, after)) :
    XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)) := by
  obtain ⟨_, evaluated⟩ := evaluated_of_push obs _ sum out before after actual
  unfold NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.normal_sample.evaluate at evaluated
  simp only [selected_terms p inputs obs fits cell, bind_tc_ok, lift] at evaluated
  obtain ⟨status, called, returned⟩ := bind_success (evaluate _) _ _ evaluated
  cases status with
  | Err error => cases returned
  | Ok row => exact finite_words_of_row_success _ row called

private theorem push_of_clear_prefix (obs : PatchTraction3) (cells target : Usize)
    (inside : target < cells) (cursor : Usize) (budget final : Stokes3Budget)
    (sum out : Interval) (status : Option BoundError)
    (ran : Scan.Prefix obs cells cursor budget sum final out status)
    (clear : status = none) (ordered : cursor.val ≤ target.val) :
    ∃ (prior after : Stokes3Budget) (initial added : Interval),
      push_cell obs initial target prior = ok (.Ok added, after) := by
  induction ran with
  | finished cursor budget sum exhausted =>
    have endReached : cells.val ≤ cursor.val := exhausted
    have belowEnd : target.val < cells.val := inside
    omega
  | refused cursor budget after sum reason active called => cases clear
  | advanced cursor next budget after final sum added out status active called increment value rest ih =>
    by_cases same : cursor = target
    · subst cursor
      exact ⟨budget, after, sum, added, called⟩
    · have diff : cursor.val ≠ target.val := fun eq => same (UScalar.eq_of_val_eq eq)
      exact ih clear (by omega)

/-- A completed check decodes every original X-normal row in the admitted
layout. Either ordinary Boolean result suffices for this domain conclusion. -/
theorem finite_words_of_check_success (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (limit : F64)
    (budget after : Stokes3Budget) (passed : Bool)
    (actual : within_absolute_limit obs limit budget = ok (.Ok passed, after)) :
    ∀ cell, XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)) := by
  obtain ⟨scanned, out, scan, _, _, _⟩ :=
    Completion.enclosure_gate p inputs obs fits.frame limit budget after passed actual
  have ran := Scan.trace obs (sourceLayout p).cells 0#usize budget scanned _ out none scan
  intro cell
  have inside : wordOfFin (sourceLayout p).cells cell < (sourceLayout p).cells := by
    change (wordOfFin (sourceLayout p).cells cell).val < (sourceLayout p).cells.val
    rw [wordOfFin_val]
    exact cell.isLt
  obtain ⟨before, afterCell, initial, added, called⟩ :=
    push_of_clear_prefix obs _ _ inside _ budget scanned _ out none ran rfl (Nat.zero_le _)
  exact finite_words_of_push_success p inputs obs fits cell initial added before afterCell called

end
end Navier.XPatchNormalSampleBoundCapture

/-- info: 'Navier.XPatchNormalSampleBoundCapture.finite_words_of_row_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.finite_words_of_row_success

/-- info: 'Navier.XPatchNormalSampleBoundCapture.finite_words_of_push_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.finite_words_of_push_success

/-- info: 'Navier.XPatchNormalSampleBoundCapture.finite_words_of_check_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.finite_words_of_check_success
