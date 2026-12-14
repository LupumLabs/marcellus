import Navier.Grid3.MomentumStepShared

/-!
Ordinary eligibility, debit and row returns of the actual emitted helpers.
Preparation association, native polling, shell restoration and commit remain
separate. Field finiteness is not assumed, so reached evaluation refusal remains.
-/

open Aeneas Aeneas.Std Result WP
open NavierMomentumStepSource.cartesian.grid3 (Grid3)
open NavierMomentumStepSource.cartesian.stokes3.squares.step
open NavierMomentumStepSource.cartesian.stokes3.work
open NavierMomentumCaptureSource.cartesian.stokes3.momentum.capture (MomentumFields3)
open NavierArithmeticSource.reference.triple (Row Term)
open NavierArithmeticSource.reference.squares (RowSquares)
open Navier.SourceProofs.Arithmetic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.MomentumStep

open FaceTable

/-- Eligibility derives the cursor from the complete actual accumulator. -/
def NextFaceOutcome (sum : RowSquares) (quota : Std.Usize)
    (returned : core.result.Result (Option Std.Usize) CursorError) : Prop :=
  match returned with
  | .Ok none => quota = 0#usize ∨ sum.limit.val ≤ sum.count.val
  | .Ok (some face) => quota ≠ 0#usize ∧ sum.count.val < sum.limit.val ∧
      face.val = sum.count.val
  | .Err error => quota ≠ 0#usize ∧ sum.count.val < sum.limit.val ∧
      Usize.max < sum.count.val ∧ error.face = sum.count

/-- All ordinary debit branches retain either the allowance or its exact debit. -/
def DebitOutcome (remaining : Std.U64) (count : Std.Usize) (cancelled : Bool)
    (returned : core.result.Result Unit DebitError × Std.U64) : Prop :=
  match returned.1 with
  | .Ok _ => cancelled = false ∧ count.val ≤ U64.max ∧
      returned.2.val + count.val = remaining.val
  | .Err .Cancelled => cancelled = true ∧ returned.2 = remaining
  | .Err .Work => cancelled = false ∧
      (U64.max < count.val ∨ remaining.val < count.val) ∧ returned.2 = remaining

/-- One actual successful debit records the observed flag and exact cost. -/
def Charged (remaining : Std.U64) (cancelled : Bool) (next : Std.U64) : Prop :=
  debit remaining 1#usize cancelled = ok (.Ok (), next) ∧
    cancelled = false ∧ next.val + 1 = remaining.val

/-- Actual stencil, field reader and assembler equations for the selected row. -/
def CapturedTerms (grid : Grid3) (fields : MomentumFields3) (face : Std.Usize)
    (terms : Std.Array Term 17#usize) : Prop :=
  ∃ stencil words,
    NavierMomentumStepSource.cartesian.grid3.Grid3.momentum_stencil grid face =
      ok (some stencil) ∧
    NavierMomentumStepSource.cartesian.stokes3.momentum.capture.MomentumFields3.words
      fields stencil = ok words ∧
    NavierMomentumStepSource.reference.momentum.MomentumWords.terms words = ok terms

/-- The successful row remains bound to actual capture and evaluation calls. -/
def CapturedRow (grid : Grid3) (fields : MomentumFields3) (face : Std.Usize)
    (row : Row) : Prop :=
  ∃ terms, CapturedTerms grid fields face terms ∧
    NavierMomentumStepSource.reference.triple.evaluate terms.to_slice = ok (.Ok row)

/-- The complete ordinary return separates uncharged and charged refusals. -/
def StepOutcome (grid : Grid3) (fields : MomentumFields3) (face : Std.Usize)
    (cancelled : Bool) (remaining : Std.U64) (sum : RowSquares)
    (returned : core.result.Result Unit StepError × Std.U64 × RowSquares) : Prop :=
  match returned.1 with
  | .Ok _ => Charged remaining cancelled returned.2.1 ∧
      ∃ row, CapturedRow grid fields face row ∧
        NavierArithmeticSource.reference.squares.RowSquares.push sum row =
          ok (.Ok (), returned.2.2) ∧
        RowSquares.PushOutcome sum row (.Ok (), returned.2.2)
  | .Err (.Budget error) =>
      debit remaining 1#usize cancelled = ok (.Err error, returned.2.1) ∧
      DebitOutcome remaining 1#usize cancelled (.Err error, returned.2.1) ∧
      returned.2.2 = sum
  | .Err .Capture => Charged remaining cancelled returned.2.1 ∧
      NavierMomentumStepSource.cartesian.grid3.Grid3.momentum_stencil grid face = ok none ∧
      returned.2.2 = sum
  | .Err (.Evaluation error) => Charged remaining cancelled returned.2.1 ∧
      returned.2.2 = sum ∧ ∃ terms, CapturedTerms grid fields face terms ∧
        NavierMomentumStepSource.reference.triple.evaluate terms.to_slice = ok (.Err error)
  | .Err (.Accumulation error) => Charged remaining cancelled returned.2.1 ∧
      ∃ row, CapturedRow grid fields face row ∧
        NavierArithmeticSource.reference.squares.RowSquares.push sum row =
          ok (.Err error, returned.2.2) ∧
        RowSquares.PushOutcome sum row (.Err error, returned.2.2) ∧ returned.2.2 = sum

private theorem checked_cast_total {source : UScalarTy} (target : UScalarTy)
    (value : UScalar source) :
    ∃ returned, core.num.tryFromUScalar target value = ok returned ∧
      match returned with
      | .Ok word => value.val ≤ UScalar.max target ∧ word.val = value.val
      | .Err _ => UScalar.max target < value.val := by
  by_cases within : value.val ≤ UScalar.max target
  · have captured := UScalar.cast_inBounds_spec (src_ty := source) (tgt_ty := target)
      value within
    refine ⟨.Ok (UScalar.cast target value), ?_, within, ?_⟩
    · simp only [core.num.tryFromUScalar, within, ↓reduceIte]
    · simpa only [lift, spec_ok] using captured
  · exact ⟨.Err (), by simp only [core.num.tryFromUScalar, within, ↓reduceIte], by omega⟩

/-- Every actual eligibility call returns ordinarily and derives its face. -/
theorem next_face_actual (sum : RowSquares) (quota : Std.Usize) :
    ∃ returned, next_face sum quota = ok returned ∧ NextFaceOutcome sum quota returned := by
  by_cases no_quota : quota = 0#usize
  · refine ⟨.Ok none, ?_, Or.inl no_quota⟩
    simp only [next_face, no_quota, ↓reduceIte]
  · by_cases complete : sum.limit.val ≤ sum.count.val
    · have ge : sum.count ≥ sum.limit := by scalar_tac
      refine ⟨.Ok none, ?_, Or.inr complete⟩
      simp only [next_face, no_quota,
        NavierMomentumStepSource.reference.squares.RowSquares.impl.count,
        NavierMomentumStepSource.reference.squares.RowSquares.impl.limit,
        bind_tc_ok, ge, ↓reduceIte]
    · have lt : ¬sum.count ≥ sum.limit := by scalar_tac
      obtain ⟨result, converted, range⟩ := checked_cast_total .Usize sum.count
      have actual : NavierMomentumStepSource.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
          sum.count = ok result := converted
      cases result with
      | Ok face =>
        refine ⟨.Ok (some face), ?_, no_quota, by omega, range.2⟩
        simp only [next_face, no_quota,
          NavierMomentumStepSource.reference.squares.RowSquares.impl.count,
          NavierMomentumStepSource.reference.squares.RowSquares.impl.limit,
          bind_tc_ok, lt, actual, ↓reduceIte]
      | Err error =>
        have outside : Usize.max < sum.count.val := by
          simpa only [UScalar.max_USize_eq] using range
        refine ⟨.Err ⟨sum.count⟩, ?_, no_quota, by omega, outside, rfl⟩
        simp only [next_face, no_quota,
          NavierMomentumStepSource.reference.squares.RowSquares.impl.count,
          NavierMomentumStepSource.reference.squares.RowSquares.impl.limit,
          bind_tc_ok, lt, actual, ↓reduceIte]

theorem next_face_returned (sum : RowSquares) (quota : Std.Usize)
    (returned : core.result.Result (Option Std.Usize) CursorError)
    (actual : next_face sum quota = ok returned) : NextFaceOutcome sum quota returned := by
  obtain ⟨result, computed, outcome⟩ := next_face_actual sum quota
  have same : result = returned := Result.ok.inj (computed.symm.trans actual)
  simpa only [same] using outcome

/-- The actual successful eligibility equation supplies the canonical cursor. -/
theorem next_face_success (sum : RowSquares) (quota face : Std.Usize)
    (actual : next_face sum quota = ok (.Ok (some face))) :
    quota ≠ 0#usize ∧ sum.count.val < sum.limit.val ∧ face.val = sum.count.val :=
  next_face_returned sum quota (.Ok (some face)) actual

/-- Eligibility has no mutable output and retains every accumulator readout. -/
theorem next_face_readouts (sum : RowSquares) (quota : Std.Usize)
    (returned : core.result.Result (Option Std.Usize) CursorError)
    (actual : next_face sum quota = ok returned) :
    NextFaceOutcome sum quota returned ∧
      NavierArithmeticSource.reference.squares.RowSquares.impl.count sum = ok sum.count ∧
      NavierArithmeticSource.reference.squares.RowSquares.impl.limit sum = ok sum.limit ∧
      NavierArithmeticSource.reference.squares.RowSquares.impl.numerator sum = ok sum.numerator :=
  ⟨next_face_returned sum quota returned actual, RowSquares.getters_retain sum⟩

/-- Debit is total for both observed cancellation values and every count. -/
theorem debit_actual (remaining : Std.U64) (count : Std.Usize) (cancelled : Bool) :
    ∃ returned, debit remaining count cancelled = ok returned ∧
      DebitOutcome remaining count cancelled returned := by
  cases cancelled with
  | true => exact ⟨(.Err .Cancelled, remaining), rfl, rfl, rfl⟩
  | false =>
    obtain ⟨result, converted, range⟩ := checked_cast_total .U64 count
    have actual : NavierMomentumStepSource.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
        count = ok result := converted
    cases result with
    | Err error =>
      have outside : U64.max < count.val := by
        simpa only [UScalar.max_UScalarTy_U64_eq] using range
      refine ⟨(.Err .Work, remaining), ?_, rfl, Or.inl outside, rfl⟩
      simp only [debit, actual, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    | Ok needed =>
      have count_bound : count.val ≤ U64.max := by
        simpa only [UScalar.max_UScalarTy_U64_eq] using range.1
      have converted_value : needed.val = count.val := range.2
      have subtraction := U64.checked_sub_bv_spec remaining needed
      cases checked : U64.checked_sub remaining needed with
      | none =>
        rw [checked] at subtraction
        refine ⟨(.Err .Work, remaining), ?_, rfl, Or.inr ?_, rfl⟩
        · simp only [debit, actual, checked, lift, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
        · omega
      | some next =>
        rw [checked] at subtraction
        have within : needed.val ≤ remaining.val := subtraction.1
        have difference : next.val = remaining.val - needed.val := subtraction.2.1
        refine ⟨(.Ok (), next), ?_, rfl, count_bound, ?_⟩
        · simp only [debit, actual, checked, lift, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
        · change next.val + count.val = remaining.val
          omega

theorem debit_returned (remaining : Std.U64) (count : Std.Usize) (cancelled : Bool)
    (returned : core.result.Result Unit DebitError × Std.U64)
    (actual : debit remaining count cancelled = ok returned) :
    DebitOutcome remaining count cancelled returned := by
  obtain ⟨result, computed, outcome⟩ := debit_actual remaining count cancelled
  have same : result = returned := Result.ok.inj (computed.symm.trans actual)
  simpa only [same] using outcome

theorem debit_cancelled (remaining : Std.U64) (count : Std.Usize) :
    debit remaining count true = ok (.Err .Cancelled, remaining) := rfl

/-- The checked conversion refusal is ordinary and retains all credit. -/
theorem debit_conversion_refusal (remaining : Std.U64) (count : Std.Usize)
    (outside : U64.max < count.val) :
    debit remaining count false = ok (.Err .Work, remaining) := by
  have refused : ¬count.val ≤ UScalar.max .U64 := by
    simpa only [UScalar.max_UScalarTy_U64_eq] using (Nat.not_le_of_gt outside)
  simp only [debit,
    NavierMomentumStepSource.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    core.num.tryFromUScalar, refused, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

/-- A successful one-credit call binds its actual returned allowance. -/
theorem debit_one_returned (remaining next : Std.U64) (cancelled : Bool)
    (actual : debit remaining 1#usize cancelled = ok (.Ok (), next)) :
    Charged remaining cancelled next := by
  have outcome := debit_returned remaining 1#usize cancelled (.Ok (), next) actual
  exact ⟨actual, outcome.1, by simpa only [show (1#usize : Std.Usize).val = 1 from rfl]
    using outcome.2.2⟩

/-- Completion or zero quota returns before any attempted conversion. -/
theorem next_face_noop (sum : RowSquares) (quota : Std.Usize)
    (stopped : quota = 0#usize ∨ sum.limit.val ≤ sum.count.val) :
    next_face sum quota = ok (.Ok none) := by
  obtain ⟨returned, actual, outcome⟩ := next_face_actual sum quota
  cases returned with
  | Ok face =>
    cases face with
    | none => exact actual
    | some face =>
      rcases stopped with no_quota | complete
      · exact False.elim (outcome.1 no_quota)
      · exact False.elim (Nat.not_le_of_gt outcome.2.1 complete)
  | Err error =>
    rcases stopped with no_quota | complete
    · exact False.elim (outcome.1 no_quota)
    · exact False.elim (Nat.not_le_of_gt outcome.2.1 complete)

theorem next_face_conversion_refusal (sum : RowSquares) (quota : Std.Usize)
    (no_quota : quota ≠ 0#usize) (within : sum.count.val < sum.limit.val)
    (outside : Usize.max < sum.count.val) :
    next_face sum quota = ok (.Err ⟨sum.count⟩) := by
  have lt : ¬sum.count ≥ sum.limit := by scalar_tac
  have refused : ¬sum.count.val ≤ UScalar.max .Usize := by
    simpa only [UScalar.max_USize_eq] using (Nat.not_le_of_gt outside)
  simp only [next_face, no_quota,
    NavierMomentumStepSource.reference.squares.RowSquares.impl.count,
    NavierMomentumStepSource.reference.squares.RowSquares.impl.limit,
    NavierMomentumStepSource.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar, refused, lt, bind_tc_ok, ↓reduceIte]

/-- Ordinary no-funds refusal preserves the entire allowance. -/
theorem debit_no_funds (remaining : Std.U64) (count : Std.Usize)
    (short : remaining.val < count.val) :
    debit remaining count false = ok (.Err .Work, remaining) := by
  obtain ⟨⟨result, next⟩, actual, outcome⟩ := debit_actual remaining count false
  cases result with
  | Ok success =>
    have accounted : next.val + count.val = remaining.val := outcome.2.2
    omega
  | Err error =>
    cases error with
    | Cancelled => cases outcome.1
    | Work =>
      have retained : next = remaining := outcome.2.2
      simpa only [retained] using actual

/-- Available credit forces an actual successful ordinary numeric debit. -/
theorem debit_available (remaining : Std.U64) (count : Std.Usize)
    (available : count.val ≤ remaining.val) :
    ∃ next, debit remaining count false = ok (.Ok (), next) ∧
      next.val + count.val = remaining.val := by
  have representable : count.val ≤ U64.max := by scalar_tac
  obtain ⟨⟨result, next⟩, actual, outcome⟩ := debit_actual remaining count false
  cases result with
  | Ok success =>
    cases success
    exact ⟨next, actual, outcome.2.2⟩
  | Err error =>
    cases error with
    | Cancelled => cases outcome.1
    | Work =>
      rcases outcome.2.1 with outside | short
      · exact False.elim (Nat.not_lt_of_ge representable outside)
      · exact False.elim (Nat.not_lt_of_ge available short)

/-- The actual grid wrapper reads only its retained integer layout. -/
theorem grid_stencil_shared (grid : Grid3) (face : Std.Usize) :
    NavierMomentumStepSource.cartesian.grid3.Grid3.momentum_stencil grid face =
      NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.new grid.layout face := by
  unfold NavierMomentumStepSource.cartesian.grid3.Grid3.momentum_stencil
  rw [Shared.cartesian_grid3_stencil_MomentumStencil3_new_shared]

theorem captured_row_valid (grid : Grid3) (fields : MomentumFields3) (face : Std.Usize)
    (row : Row) (captured : CapturedRow grid fields face row) : RowSquares.RowValid row := by
  obtain ⟨terms, _, evaluated⟩ := captured
  apply RowSquares.evaluated_valid terms.to_slice row
  simpa only [Shared.reference_triple_evaluate_shared] using evaluated

private theorem step_budget_call (grid : Grid3) (fields : MomentumFields3)
    (face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum : RowSquares)
    (error : DebitError) (charged : debit remaining 1#usize cancelled = ok (.Err error, next)) :
    step_row grid fields face cancelled remaining sum = ok (.Err (.Budget error), next, sum) := by
  simp only [step_row, charged, bind_tc_ok]
  rfl

private theorem step_capture_call (grid : Grid3) (fields : MomentumFields3)
    (face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum : RowSquares)
    (charged : debit remaining 1#usize cancelled = ok (.Ok (), next))
    (refused : NavierMomentumStepSource.cartesian.grid3.Grid3.momentum_stencil grid face = ok none) :
    step_row grid fields face cancelled remaining sum = ok (.Err .Capture, next, sum) := by
  simp only [step_row, charged, refused, bind_tc_ok]
  rfl

private theorem step_evaluation_call (grid : Grid3) (fields : MomentumFields3)
    (face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum : RowSquares)
    (terms : Std.Array Term 17#usize) (error : NavierArithmeticSource.reference.triple.Error)
    (charged : debit remaining 1#usize cancelled = ok (.Ok (), next))
    (captured : CapturedTerms grid fields face terms)
    (evaluated : NavierMomentumStepSource.reference.triple.evaluate terms.to_slice = ok (.Err error)) :
    step_row grid fields face cancelled remaining sum = ok (.Err (.Evaluation error), next, sum) := by
  obtain ⟨stencil, words, constructed, read, assembled⟩ := captured
  simp only [step_row, charged, constructed, read, assembled, lift, evaluated, bind_tc_ok]
  rfl

private theorem step_accumulation_call (grid : Grid3) (fields : MomentumFields3)
    (face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum output : RowSquares)
    (row : Row) (error : NavierArithmeticSource.reference.squares.Error)
    (charged : debit remaining 1#usize cancelled = ok (.Ok (), next))
    (captured : CapturedRow grid fields face row)
    (pushed : NavierArithmeticSource.reference.squares.RowSquares.push sum row = ok (.Err error, output)) :
    step_row grid fields face cancelled remaining sum = ok (.Err (.Accumulation error), next, output) := by
  obtain ⟨terms, ⟨stencil, words, constructed, read, assembled⟩, evaluated⟩ := captured
  simp only [step_row, charged, constructed, read, assembled, lift, evaluated, bind_tc_ok,
    Shared.reference_squares_RowSquares_push_shared, pushed]
  rfl

private theorem step_success_call (grid : Grid3) (fields : MomentumFields3)
    (face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum output : RowSquares)
    (row : Row) (charged : debit remaining 1#usize cancelled = ok (.Ok (), next))
    (captured : CapturedRow grid fields face row)
    (pushed : NavierArithmeticSource.reference.squares.RowSquares.push sum row = ok (.Ok (), output)) :
    step_row grid fields face cancelled remaining sum = ok (.Ok (), next, output) := by
  obtain ⟨terms, ⟨stencil, words, constructed, read, assembled⟩, evaluated⟩ := captured
  simp only [step_row, charged, constructed, read, assembled, lift, evaluated, bind_tc_ok,
    Shared.reference_squares_RowSquares_push_shared, pushed]
  rfl

/-- Admitted layout and lengths suffice for every ordinary result, without finiteness. -/
theorem step_row_actual (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (face : Std.Usize) (cancelled : Bool) (remaining : Std.U64) (sum : RowSquares) :
    ∃ returned, step_row grid fields face cancelled remaining sum = ok returned ∧
      StepOutcome grid fields face cancelled remaining sum returned := by
  obtain ⟨⟨result, next⟩, charged, debit_outcome⟩ := debit_actual remaining 1#usize cancelled
  cases result with
  | Err error =>
    exact ⟨(.Err (.Budget error), next, sum),
      step_budget_call grid fields face cancelled remaining next sum error charged,
      charged, debit_outcome, rfl⟩
  | Ok success =>
    cases success
    have cost := debit_one_returned remaining next cancelled charged
    by_cases outside : grid.layout.faces.val ≤ face.val
    · have refused : NavierMomentumStepSource.cartesian.grid3.Grid3.momentum_stencil grid face =
          ok none := by
        rw [grid_stencil_shared]
        exact MomentumStencil.new_out_of_range grid.layout face outside
      exact ⟨(.Err .Capture, next, sum),
        step_capture_call grid fields face cancelled remaining next sum charged refused,
        cost, refused, rfl⟩
    · let typed : Faces grid.layout := ⟨face.val, by omega⟩
      have same : wordOfFin grid.layout.faces typed = face := by
        apply UScalar.eq_of_val_eq
        simp only [wordOfFin_val]
        rfl
      let stencil := MomentumStencil.expected grid.layout admitted typed
      have constructed : NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.new
          grid.layout face = ok (some stencil) := by
        simpa only [same] using MomentumStencil.new_spec grid.layout admitted typed
      have indices := MomentumStencil.new_correspondence grid.layout admitted typed stencil
        (by simpa only [same] using constructed)
      let bounds := MomentumCapture.read_bounds grid.layout admitted typed fields shapes stencil indices
      let words := MomentumCapture.expectedWords fields stencil bounds
      have read : NavierMomentumStepSource.cartesian.stokes3.momentum.capture.MomentumFields3.words
          fields stencil = ok words := by
        rw [Shared.cartesian_stokes3_momentum_capture_MomentumFields3_words_shared]
        exact MomentumCapture.words_spec fields stencil bounds
      let terms := MomentumAssembly.sourceTerms words
      have assembled : NavierMomentumStepSource.reference.momentum.MomentumWords.terms words =
          ok terms := by
        rw [Shared.reference_momentum_MomentumWords_terms_shared]
        exact MomentumAssembly.terms_source words
      have captured : CapturedTerms grid fields face terms :=
        ⟨stencil, words, by simpa only [grid_stencil_shared] using constructed, read, assembled⟩
      obtain ⟨evaluated_result, evaluated, _⟩ := spec_imp_exists (TripleRow.evaluate_spec terms.to_slice)
      have actual_evaluation : NavierMomentumStepSource.reference.triple.evaluate terms.to_slice =
          ok evaluated_result := by
        simpa only [Shared.reference_triple_evaluate_shared] using evaluated
      cases evaluated_result with
      | Err error =>
        exact ⟨(.Err (.Evaluation error), next, sum),
          step_evaluation_call grid fields face cancelled remaining next sum terms error charged
            captured actual_evaluation,
          cost, rfl, terms, captured, actual_evaluation⟩
      | Ok row =>
        have row_capture : CapturedRow grid fields face row := ⟨terms, captured, actual_evaluation⟩
        obtain ⟨pushed_result, output, pushed, push_outcome⟩ := RowSquares.push_total sum row
        cases pushed_result with
        | Ok pushed_unit =>
          cases pushed_unit
          exact ⟨(.Ok (), next, output),
            step_success_call grid fields face cancelled remaining next sum output row charged
              row_capture pushed,
            cost, row, row_capture, pushed, push_outcome⟩
        | Err error =>
          have retained : output = sum := by
            cases error with
            | RowLimit => exact push_outcome.2
            | Capacity => exact push_outcome.2.2
          exact ⟨(.Err (.Accumulation error), next, output),
            step_accumulation_call grid fields face cancelled remaining next sum output row error
              charged row_capture pushed,
            cost, row, row_capture, pushed, push_outcome, retained⟩

theorem step_row_returned (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (face : Std.Usize) (cancelled : Bool) (remaining : Std.U64) (sum : RowSquares)
    (returned : core.result.Result Unit StepError × Std.U64 × RowSquares)
    (actual : step_row grid fields face cancelled remaining sum = ok returned) :
    StepOutcome grid fields face cancelled remaining sum returned := by
  obtain ⟨result, computed, outcome⟩ := step_row_actual grid admitted fields shapes face cancelled remaining sum
  have same : result = returned := Result.ok.inj (computed.symm.trans actual)
  simpa only [same] using outcome

/-- Success retains actual row calls and performs exactly one transactional append. -/
theorem step_row_success (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum output : RowSquares)
    (actual : step_row grid fields face cancelled remaining sum = ok (.Ok (), next, output)) :
    Charged remaining cancelled next ∧ ∃ row, CapturedRow grid fields face row ∧
      RowSquares.RowValid row ∧
      NavierArithmeticSource.reference.squares.RowSquares.push sum row = ok (.Ok (), output) ∧
      output.limit = sum.limit ∧ output.count.val = sum.count.val + 1 ∧
      denote output.numerator = denote sum.numerator + RowSquares.rowSquare row := by
  obtain ⟨cost, row, captured, pushed, outcome⟩ :=
    step_row_returned grid admitted fields shapes face cancelled remaining sum (.Ok (), next, output) actual
  exact ⟨cost, row, captured, captured_row_valid grid fields face row captured,
    pushed, outcome.2⟩

/-- Canonicality is supplied by the actual eligibility equation before the step. -/
theorem canonical_success (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (quota face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum output : RowSquares)
    (eligible : next_face sum quota = ok (.Ok (some face)))
    (actual : step_row grid fields face cancelled remaining sum = ok (.Ok (), next, output)) :
    face.val = sum.count.val ∧ Charged remaining cancelled next ∧
      ∃ row, CapturedRow grid fields face row ∧ RowSquares.RowValid row ∧
        NavierArithmeticSource.reference.squares.RowSquares.push sum row = ok (.Ok (), output) ∧
        output.limit = sum.limit ∧ output.count.val = sum.count.val + 1 ∧
        denote output.numerator = denote sum.numerator + RowSquares.rowSquare row :=
  ⟨(next_face_success sum quota face eligible).2.2,
    step_row_success grid admitted fields shapes face cancelled remaining next sum output actual⟩

/-- Ordinary refusal retains the complete prefix; only reached refusals spend credit. -/
theorem step_row_refusal (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (face : Std.Usize) (cancelled : Bool) (remaining next : Std.U64) (sum output : RowSquares)
    (error : StepError)
    (actual : step_row grid fields face cancelled remaining sum = ok (.Err error, next, output)) :
    output = sum ∧ match error with
      | .Budget _ => next = remaining
      | _ => Charged remaining cancelled next := by
  have outcome := step_row_returned grid admitted fields shapes face cancelled remaining sum
    (.Err error, next, output) actual
  cases error with
  | Budget error =>
    cases error with
    | Cancelled => exact ⟨outcome.2.2, outcome.2.1.2⟩
    | Work => exact ⟨outcome.2.2, outcome.2.1.2.2⟩
  | Capture => exact ⟨outcome.2.2, outcome.1⟩
  | Evaluation error => exact ⟨outcome.2.1, outcome.1⟩
  | Accumulation error =>
    obtain ⟨row, captured, pushed, push_outcome, retained⟩ := outcome.2
    exact ⟨retained, outcome.1⟩

/-- The returned successful row extends the existing actual-call prefix. -/
theorem step_row_success_reachable (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (face : Std.Usize) (cancelled : Bool) (remaining next limit : Std.U64)
    (rows : List Row) (sum output : RowSquares) (history : RowSquares.Reachable limit rows sum)
    (actual : step_row grid fields face cancelled remaining sum = ok (.Ok (), next, output)) :
    Charged remaining cancelled next ∧ ∃ row, CapturedRow grid fields face row ∧
      RowSquares.RowValid row ∧
      NavierArithmeticSource.reference.squares.RowSquares.push sum row = ok (.Ok (), output) ∧
      RowSquares.Reachable limit (rows ++ [row]) output ∧
      output.limit = limit ∧ output.count.val = rows.length + 1 := by
  obtain ⟨cost, row, captured, valid, pushed, _⟩ :=
    step_row_success grid admitted fields shapes face cancelled remaining next sum output actual
  have reached := RowSquares.Reachable.push history valid pushed
  have exact_prefix := RowSquares.reachable_exact limit (rows ++ [row]) output reached
  exact ⟨cost, row, captured, valid, pushed, reached, exact_prefix.1,
    by simpa only [List.length_append, List.length_singleton] using exact_prefix.2.1⟩

/-- Defensive accumulation refusal is impossible after canonical eligible reachable input. -/
theorem reachable_accumulation_excluded (grid : Grid3)
    (admitted : AdmittedIntegerLayout grid.layout) (fields : MomentumFields3)
    (shapes : MomentumCapture.FieldShapes grid.layout fields) (quota face : Std.Usize)
    (cancelled : Bool) (remaining next limit : Std.U64) (rows : List Row)
    (sum output : RowSquares) (history : RowSquares.Reachable limit rows sum)
    (eligible : next_face sum quota = ok (.Ok (some face)))
    (error : NavierArithmeticSource.reference.squares.Error) :
    step_row grid fields face cancelled remaining sum ≠ ok (.Err (.Accumulation error), next, output) := by
  intro actual
  obtain ⟨_, row, captured, pushed, push_outcome, _⟩ :=
    step_row_returned grid admitted fields shapes face cancelled remaining sum
      (.Err (.Accumulation error), next, output) actual
  cases error with
  | RowLimit =>
    exact Nat.not_le_of_gt (next_face_success sum quota face eligible).2.1 push_outcome.1
  | Capacity =>
    exact RowSquares.reachable_capacity_excluded limit rows sum output row history
      (captured_row_valid grid fields face row captured) pushed

end Navier.Grid3.MomentumStep

/-- info: 'Navier.Grid3.MomentumStep.NextFaceOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.NextFaceOutcome
/-- info: 'Navier.Grid3.MomentumStep.DebitOutcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.DebitOutcome
/-- info: 'Navier.Grid3.MomentumStep.Charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Charged
/-- info: 'Navier.Grid3.MomentumStep.CapturedTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.CapturedTerms
/-- info: 'Navier.Grid3.MomentumStep.CapturedRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.CapturedRow
/-- info: 'Navier.Grid3.MomentumStep.StepOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.StepOutcome
/-- info: 'Navier.Grid3.MomentumStep.next_face_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.next_face_actual
/-- info: 'Navier.Grid3.MomentumStep.next_face_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.next_face_returned
/-- info: 'Navier.Grid3.MomentumStep.next_face_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.next_face_success
/-- info: 'Navier.Grid3.MomentumStep.next_face_readouts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.next_face_readouts
/-- info: 'Navier.Grid3.MomentumStep.debit_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.debit_actual
/-- info: 'Navier.Grid3.MomentumStep.debit_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.debit_returned
/-- info: 'Navier.Grid3.MomentumStep.debit_cancelled' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.debit_cancelled
/-- info: 'Navier.Grid3.MomentumStep.debit_conversion_refusal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.debit_conversion_refusal
/-- info: 'Navier.Grid3.MomentumStep.debit_one_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.debit_one_returned
/-- info: 'Navier.Grid3.MomentumStep.next_face_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.next_face_noop
/-- info: 'Navier.Grid3.MomentumStep.next_face_conversion_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.next_face_conversion_refusal
/-- info: 'Navier.Grid3.MomentumStep.debit_no_funds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.debit_no_funds
/-- info: 'Navier.Grid3.MomentumStep.debit_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.debit_available
/-- info: 'Navier.Grid3.MomentumStep.grid_stencil_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.grid_stencil_shared
/-- info: 'Navier.Grid3.MomentumStep.captured_row_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.captured_row_valid
/-- info: 'Navier.Grid3.MomentumStep.step_row_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.step_row_actual
/-- info: 'Navier.Grid3.MomentumStep.step_row_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.step_row_returned
/-- info: 'Navier.Grid3.MomentumStep.step_row_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.step_row_success
/-- info: 'Navier.Grid3.MomentumStep.canonical_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.canonical_success
/-- info: 'Navier.Grid3.MomentumStep.step_row_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.step_row_refusal
/-- info: 'Navier.Grid3.MomentumStep.step_row_success_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.step_row_success_reachable
/-- info: 'Navier.Grid3.MomentumStep.reachable_accumulation_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.reachable_accumulation_excluded
