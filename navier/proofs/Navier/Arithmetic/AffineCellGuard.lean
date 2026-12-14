import Navier.Arithmetic.GuardBudgets
import Navier.Arithmetic.AffineFiniteGuard
import Navier.Arithmetic.HistoryDelay
import Navier.Arithmetic.AffineGuard

/-! The paid cell caller preserves refusal order, borrowed values, and exact report arithmetic. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open reference.transport.periodic.audit reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.AffineCellGuard

set_option exponentiation.threshold 16384

theorem words_spec (audit : Audit) (bounded : audit.cells.val ≤ 64) :
    ∃ words, Audit.words audit = ok words ∧
      words.source.val.length = audit.cells.val ∧
      words.derivative.val.length = audit.cells.val ∧
      words.source.val = audit.source.val.take audit.cells.val ∧
      words.derivative.val = audit.derivative.val.take audit.cells.val ∧
      words.right_rate = audit.right_rate ∧ words.left_rate = audit.left_rate := by
  obtain ⟨source, source_call, source_values, source_length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨audit.cells⟩
      audit.source.to_slice (by simpa using bounded))
  obtain ⟨derivative, derivative_call, derivative_values, derivative_length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨audit.cells⟩
      audit.derivative.to_slice (by simpa using bounded))
  refine ⟨⟨source, derivative, audit.right_rate, audit.left_rate⟩, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp only [Audit.words, Array.index_SliceIndexRangeToUsizeSlice, source_call,
      derivative_call, bind_tc_ok]
  · simpa only [Slice.length] using source_length
  · simpa only [Slice.length] using derivative_length
  · simpa only [Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero] using source_values
  · simpa only [Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero] using derivative_values

theorem exhausted (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (empty : budget.remaining = 0#usize) :
    evaluate bound cell inherited threshold budget = ok (.Err .Exhausted, budget) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, GuardBudgets.cell_charge_zero budget empty, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem bounds_refusal (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (observed : Audit.words bound.audit = ok words) (outside : cell ≥ Slice.len words.source) :
    evaluate bound cell inherited threshold budget = ok (.Err (.Cell cell (Slice.len words.source)), updated) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, charged, observed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    if_pos outside]

theorem source_refusal (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (source_word : Std.U64) (error : CellGuardError)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (observed : Audit.words bound.audit = ok words) (inside : ¬cell ≥ Slice.len words.source)
    (read_source : Slice.index_usize words.source cell = ok source_word)
    (refused : finite source_word .Source cell = ok (.Err error)) :
    evaluate bound cell inherited threshold budget = ok (.Err error, updated) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, charged, observed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    if_neg inside, read_source, refused,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem derivative_refusal (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (source_word derivative_word : Std.U64)
    (source : binary64.Finite) (error : CellGuardError)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (observed : Audit.words bound.audit = ok words) (inside : ¬cell ≥ Slice.len words.source)
    (read_source : Slice.index_usize words.source cell = ok source_word)
    (source_call : finite source_word .Source cell = ok (.Ok source))
    (read_derivative : Slice.index_usize words.derivative cell = ok derivative_word)
    (refused : finite derivative_word .Derivative cell = ok (.Err error)) :
    evaluate bound cell inherited threshold budget = ok (.Err error, updated) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, charged, observed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    if_neg inside, read_source, source_call, read_derivative, refused,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem threshold_refusal (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (source_word derivative_word : Std.U64)
    (source derivative : binary64.Finite) (error : CellGuardError)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (observed : Audit.words bound.audit = ok words) (inside : ¬cell ≥ Slice.len words.source)
    (read_source : Slice.index_usize words.source cell = ok source_word)
    (source_call : finite source_word .Source cell = ok (.Ok source))
    (read_derivative : Slice.index_usize words.derivative cell = ok derivative_word)
    (derivative_call : finite derivative_word .Derivative cell = ok (.Ok derivative))
    (refused : finite threshold.bits .Threshold cell = ok (.Err error)) :
    evaluate bound cell inherited threshold budget = ok (.Err error, updated) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, charged, observed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    if_neg inside, read_source, source_call, read_derivative, derivative_call,
    reference.observation.Threshold.to_bits, refused,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem history_refusal (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (source_word derivative_word : Std.U64)
    (source derivative decoded_threshold : binary64.Finite) (error : reference.history.HistoryError)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (observed : Audit.words bound.audit = ok words) (inside : ¬cell ≥ Slice.len words.source)
    (read_source : Slice.index_usize words.source cell = ok source_word)
    (source_call : finite source_word .Source cell = ok (.Ok source))
    (read_derivative : Slice.index_usize words.derivative cell = ok derivative_word)
    (derivative_call : finite derivative_word .Derivative cell = ok (.Ok derivative))
    (threshold_call : finite threshold.bits .Threshold cell = ok (.Ok decoded_threshold))
    (refused : reference.history.delay.AmountRadius.after_delay inherited bound.numerator = ok (.Err error)) :
    evaluate bound cell inherited threshold budget = ok (.Err (.History error), updated) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, charged, observed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    if_neg inside, read_source, source_call, read_derivative, derivative_call,
    reference.observation.Threshold.to_bits, threshold_call, refused,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    CellGuardError.Insts.CoreConvertFromHistoryError.from]

theorem comparison_refusal (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (source_word derivative_word : Std.U64)
    (source derivative decoded_threshold : binary64.Finite) (total : reference.history.AmountRadius)
    (error : reference.signed.Capacity)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (observed : Audit.words bound.audit = ok words) (inside : ¬cell ≥ Slice.len words.source)
    (read_source : Slice.index_usize words.source cell = ok source_word)
    (source_call : finite source_word .Source cell = ok (.Ok source))
    (read_derivative : Slice.index_usize words.derivative cell = ok derivative_word)
    (derivative_call : finite derivative_word .Derivative cell = ok (.Ok derivative))
    (threshold_call : finite threshold.bits .Threshold cell = ok (.Ok decoded_threshold))
    (added : reference.history.delay.AmountRadius.after_delay inherited bound.numerator = ok (.Ok total))
    (refused : below source derivative bound.duration.decoded total decoded_threshold = ok (.Err error)) :
    evaluate bound cell inherited threshold budget = ok (.Err .Capacity, updated) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, charged, observed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    if_neg inside, read_source, source_call, read_derivative, derivative_call,
    reference.observation.Threshold.to_bits, threshold_call, added,
    reference.duration.Duration.magnitude, reference.history.AmountRadius.numerator, refused,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    CellGuardError.Insts.CoreConvertFromCapacity.from]

theorem success_equation (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (source_word derivative_word : Std.U64)
    (source derivative decoded_threshold : binary64.Finite) (total : reference.history.AmountRadius)
    (decision : Bool)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (observed : Audit.words bound.audit = ok words) (inside : ¬cell ≥ Slice.len words.source)
    (read_source : Slice.index_usize words.source cell = ok source_word)
    (source_call : finite source_word .Source cell = ok (.Ok source))
    (read_derivative : Slice.index_usize words.derivative cell = ok derivative_word)
    (derivative_call : finite derivative_word .Derivative cell = ok (.Ok derivative))
    (threshold_call : finite threshold.bits .Threshold cell = ok (.Ok decoded_threshold))
    (added : reference.history.delay.AmountRadius.after_delay inherited bound.numerator = ok (.Ok total))
    (compared : below source derivative bound.duration.decoded total decoded_threshold = ok (.Ok decision)) :
    evaluate bound cell inherited threshold budget = ok (.Ok {
      audit := bound.audit, inherited, duration := bound.duration, cell, threshold,
      «local» := bound.numerator, total,
      conclusion := if decision then .StrictlyBelow else .Unresolved }, updated) := by
  simp! only [reference.transport.periodic.audit.affine.time.guard.evaluate, charged, observed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    if_neg inside, read_source, source_call, read_derivative, derivative_call,
    reference.observation.Threshold.to_bits, threshold_call, added,
    reference.duration.Duration.magnitude, reference.history.AmountRadius.numerator, compared, clone_spec]
  cases decision <;> rfl

noncomputable def wordValue (word : Std.U64) : ℝ := (Signed.signedWord word : ℝ) / 2 ^ 1074

noncomputable def Upper (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (total : reference.history.AmountRadius) : ℝ :=
  wordValue words.source.val[cell.val]! + AffineGuard.durationValue bound.duration.decoded *
    max (wordValue words.derivative.val[cell.val]!) 0 + AffineGuard.radiusValue total

def Refused (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (error : CellGuardError) : Prop :=
  (words.source.val.length ≤ cell.val ∧ error = .Cell cell (Slice.len words.source)) ∨
  (cell.val < words.source.val.length ∧
    ((Word.exponent words.source.val[cell.val]! = 2047 ∧ error = .Nonfinite .Source cell) ∨
    (Word.exponent words.source.val[cell.val]! < 2047 ∧
      ((Word.exponent words.derivative.val[cell.val]! = 2047 ∧ error = .Nonfinite .Derivative cell) ∨
      (Word.exponent words.derivative.val[cell.val]! < 2047 ∧
        ((Word.exponent threshold.bits = 2047 ∧ error = .Nonfinite .Threshold cell) ∨
        (Word.exponent threshold.bits < 2047 ∧ radix ^ 132 ≤ denote inherited + denote bound.numerator ∧
          error = .History (.Capacity .FieldAmount))))))))

structure Report (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (report : CellGuardBound) : Prop where
  audit : report.audit = bound.audit
  retained : report.inherited = inherited
  duration : report.duration = bound.duration
  index : report.cell = cell
  threshold_retained : report.threshold = threshold
  «local» : report.local = bound.numerator
  inside : cell.val < words.source.val.length
  source_finite : Word.exponent words.source.val[cell.val]! < 2047
  derivative_finite : Word.exponent words.derivative.val[cell.val]! < 2047
  threshold_finite : Word.exponent threshold.bits < 2047
  total : denote report.total = denote inherited + denote bound.numerator
  capacity : denote inherited + denote bound.numerator < radix ^ 132
  strict : report.conclusion = .StrictlyBelow ↔ Upper bound words cell report.total < wordValue threshold.bits
  unresolved : report.conclusion = .Unresolved ↔ wordValue threshold.bits ≤ Upper bound words cell report.total

def Outcome (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (returned : core.result.Result CellGuardBound CellGuardError) : Prop :=
  match returned with
  | .Ok report => Report bound words cell inherited threshold report
  | .Err error => Refused bound words cell inherited threshold error

private theorem decoded_finite (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) : Word.exponent word < 2047 := by
  simpa only [unsigned_exponent] using valid.1.1.1

private theorem decoded_value (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) : AffineGuard.finiteValue decoded = wordValue word := by
  rw [AffineGuard.finiteValue, Signed.decoded_signed word decoded valid]
  rfl

theorem evaluate_spec (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration) :
    evaluate bound cell inherited threshold budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧
        Outcome bound words cell inherited threshold returned.1 ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [exhausted bound cell inherited threshold budget empty, spec_ok, if_pos empty]
  obtain ⟨remaining, charged, debit⟩ := GuardBudgets.cell_charge_positive budget (by scalar_tac)
  by_cases outside : cell ≥ Slice.len words.source
  · rw [bounds_refusal bound words cell inherited threshold budget ⟨remaining⟩ charged observed outside]
    simp only [spec_ok, if_neg empty, Outcome, Refused]
    exact ⟨debit, Or.inl ⟨by scalar_tac, trivial⟩⟩
  have inside : cell.val < words.source.val.length := by scalar_tac
  obtain ⟨source_word, read_source, source_at⟩ := spec_imp_exists (Slice.index_usize_spec words.source cell inside)
  have source_digit : source_word = words.source.val[cell.val]! := by
    simp only [getElem!_pos words.source.val cell.val inside, source_at]
  obtain ⟨source_result, source_call, source_valid⟩ := spec_imp_exists
    (AffineFiniteGuard.finite_spec source_word .Source cell)
  cases source_result with
  | Err error =>
    rw [source_refusal bound words cell inherited threshold budget ⟨remaining⟩ source_word error
      charged observed outside read_source source_call]
    simp only [spec_ok, if_neg empty, Outcome, Refused]
    exact ⟨debit, Or.inr ⟨inside, Or.inl ⟨source_digit ▸ source_valid.1, source_valid.2⟩⟩⟩
  | Ok source =>
    have source_finite := decoded_finite source_word source source_valid
    obtain ⟨derivative_word, read_derivative, derivative_at⟩ := spec_imp_exists
      (Slice.index_usize_spec words.derivative cell (by simpa only [Slice.length, ← shape] using inside))
    have derivative_digit : derivative_word = words.derivative.val[cell.val]! := by
      simp only [getElem!_pos words.derivative.val cell.val (by omega), derivative_at]
    obtain ⟨derivative_result, derivative_call, derivative_valid⟩ := spec_imp_exists
      (AffineFiniteGuard.finite_spec derivative_word .Derivative cell)
    cases derivative_result with
    | Err error =>
      rw [derivative_refusal bound words cell inherited threshold budget ⟨remaining⟩ source_word derivative_word
        source error charged observed outside read_source source_call read_derivative derivative_call]
      simp only [spec_ok, if_neg empty, Outcome, Refused]
      exact ⟨debit, Or.inr ⟨inside, Or.inr ⟨source_digit ▸ source_finite,
        Or.inl ⟨derivative_digit ▸ derivative_valid.1, derivative_valid.2⟩⟩⟩⟩
    | Ok derivative =>
      have derivative_finite := decoded_finite derivative_word derivative derivative_valid
      obtain ⟨threshold_result, threshold_call, threshold_valid⟩ := spec_imp_exists
        (AffineFiniteGuard.finite_spec threshold.bits .Threshold cell)
      cases threshold_result with
      | Err error =>
        rw [threshold_refusal bound words cell inherited threshold budget ⟨remaining⟩ source_word derivative_word
          source derivative error charged observed outside read_source source_call read_derivative derivative_call threshold_call]
        simp only [spec_ok, if_neg empty, Outcome, Refused]
        exact ⟨debit, Or.inr ⟨inside, Or.inr ⟨source_digit ▸ source_finite, Or.inr
          ⟨derivative_digit ▸ derivative_finite, Or.inl threshold_valid⟩⟩⟩⟩
      | Ok decoded_threshold =>
        have threshold_finite := decoded_finite threshold.bits decoded_threshold threshold_valid
        obtain ⟨total_result, added, arithmetic⟩ := spec_imp_exists
          (HistoryDelay.amount_after_delay_spec inherited bound.numerator)
        cases total_result with
        | Err error =>
          rw [history_refusal bound words cell inherited threshold budget ⟨remaining⟩ source_word derivative_word
            source derivative decoded_threshold error charged observed outside read_source source_call
            read_derivative derivative_call threshold_call added]
          simp only [spec_ok, if_neg empty, Outcome, Refused]
          exact ⟨debit, Or.inr ⟨inside, Or.inr ⟨source_digit ▸ source_finite, Or.inr
            ⟨derivative_digit ▸ derivative_finite, Or.inr ⟨threshold_finite, arithmetic.2, congrArg CellGuardError.History arithmetic.1⟩⟩⟩⟩⟩
        | Ok total =>
          obtain ⟨decision, compared, sound⟩ := AffineGuard.below_scalar source derivative decoded_threshold
            bound.duration.decoded total (decoded_valid _ _ source_valid) (decoded_valid _ _ derivative_valid)
            (decoded_valid _ _ threshold_valid) duration_valid.2.2
          rw [success_equation bound words cell inherited threshold budget ⟨remaining⟩ source_word derivative_word
            source derivative decoded_threshold total decision charged observed outside read_source source_call
            read_derivative derivative_call threshold_call added compared]
          simp only [spec_ok, if_neg empty, Outcome]
          have separated : decision = true ↔ Upper bound words cell total < wordValue threshold.bits := by
            simpa only [Upper, decoded_value _ _ source_valid, decoded_value _ _ derivative_valid,
              decoded_value _ _ threshold_valid, source_digit, derivative_digit] using sound
          refine ⟨debit, ⟨rfl, rfl, rfl, rfl, rfl, rfl, inside,
            source_digit ▸ source_finite, derivative_digit ▸ derivative_finite, threshold_finite,
            arithmetic.1, arithmetic.2, ?_, ?_⟩⟩
          · cases decision <;> simpa only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, true_iff, false_iff] using separated
          · cases decision <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, true_iff, false_iff] at separated ⊢
            · exact le_of_not_gt separated
            · exact not_le_of_gt separated

theorem evaluate_admitted (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    ∃ words returned, Audit.words bound.audit = ok words ∧
      words.source.val.length = bound.audit.cells.val ∧
      words.derivative.val.length = bound.audit.cells.val ∧
      evaluate bound cell inherited threshold budget = ok returned ∧
      (if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧
        Outcome bound words cell inherited threshold returned.1) := by
  obtain ⟨words, observed, source_length, derivative_length, _⟩ := words_spec bound.audit bounded
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (evaluate_spec bound words cell inherited threshold budget
    observed (source_length.trans derivative_length.symm) duration_valid)
  exact ⟨words, returned, observed, source_length, derivative_length, called, checked⟩

theorem evaluate_total (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    ∃ returned, evaluate bound cell inherited threshold budget = ok returned := by
  obtain ⟨_, returned, _, _, _, called, _⟩ := evaluate_admitted bound cell inherited threshold budget bounded duration_valid
  exact ⟨returned, called⟩

theorem no_runtime_failure (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) (error : Aeneas.Std.Error) :
    evaluate bound cell inherited threshold budget ≠ .fail error := by
  obtain ⟨returned, called⟩ := evaluate_total bound cell inherited threshold budget bounded duration_valid
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem no_divergence (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    evaluate bound cell inherited threshold budget ≠ .div := by
  obtain ⟨returned, called⟩ := evaluate_total bound cell inherited threshold budget bounded duration_valid
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem comparison_admitted_no_capacity (source_word derivative_word threshold_word : Std.U64)
    (source derivative decoded_threshold : binary64.Finite) (duration : reference.duration.Duration)
    (total : reference.history.AmountRadius)
    (source_valid : FiniteDecoded source_word source)
    (derivative_valid : FiniteDecoded derivative_word derivative)
    (threshold_valid : FiniteDecoded threshold_word decoded_threshold)
    (duration_valid : Duration.Valid duration) (error : reference.signed.Capacity) :
    below source derivative duration.decoded total decoded_threshold ≠ ok (.Err error) :=
  AffineGuard.admitted_no_capacity source derivative decoded_threshold duration.decoded total
    (decoded_valid _ _ source_valid) (decoded_valid _ _ derivative_valid)
    (decoded_valid _ _ threshold_valid) duration_valid.2.2 error

theorem success_report (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration) (available : 0 < budget.remaining.val)
    (inside : cell.val < words.source.val.length)
    (source_finite : Word.exponent words.source.val[cell.val]! < 2047)
    (derivative_finite : Word.exponent words.derivative.val[cell.val]! < 2047)
    (threshold_finite : Word.exponent threshold.bits < 2047)
    (fits : denote inherited + denote bound.numerator < radix ^ 132) :
    ∃ report updated, evaluate bound cell inherited threshold budget = ok (.Ok report, updated) ∧
      updated.remaining.val + 1 = budget.remaining.val ∧ Report bound words cell inherited threshold report := by
  have nonempty : budget.remaining ≠ 0#usize := by scalar_tac
  obtain ⟨⟨result, updated⟩, called, checked⟩ := spec_imp_exists
    (evaluate_spec bound words cell inherited threshold budget observed shape duration_valid)
  simp only [if_neg nonempty] at checked
  cases result with
  | Ok report => exact ⟨report, updated, called, checked⟩
  | Err error =>
    have refused := checked.2
    simp only [Outcome, Refused] at refused
    omega

theorem refusal_keeps_debit (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (error : CellGuardError)
    (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration) (available : 0 < budget.remaining.val)
    (called : evaluate bound cell inherited threshold budget = ok (.Err error, updated)) :
    updated.remaining.val + 1 = budget.remaining.val ∧ Refused bound words cell inherited threshold error := by
  have nonempty : budget.remaining ≠ 0#usize := by scalar_tac
  have checked := evaluate_spec bound words cell inherited threshold budget observed shape duration_valid
  simpa only [called, spec_ok, if_neg nonempty, Outcome] using checked

theorem equality_unresolved (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (report : CellGuardBound) (checked : Report bound words cell inherited threshold report)
    (contact : Upper bound words cell report.total = wordValue threshold.bits) :
    report.conclusion = .Unresolved := checked.unresolved.mpr contact.ge

theorem admitted_no_comparison_refusal (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    evaluate bound cell inherited threshold budget ≠ ok (.Err .Capacity, updated) := by
  intro called
  obtain ⟨words, returned, _, _, _, computed, checked⟩ :=
    evaluate_admitted bound cell inherited threshold budget bounded duration_valid
  rw [called] at computed
  have same : returned = (.Err .Capacity, updated) := Result.ok.inj computed.symm
  rw [same] at checked
  by_cases empty : budget.remaining = 0#usize
  · simp only [if_pos empty, Prod.mk.injEq, core.result.Result.Err.injEq, reduceCtorEq, false_and] at checked
  · simp only [if_neg empty, Outcome, Refused, reduceCtorEq, and_false, or_false] at checked

end Navier.SourceProofs.Arithmetic.AffineCellGuard

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.words_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.exhausted

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.bounds_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.bounds_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.source_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.source_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.derivative_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.derivative_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.threshold_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.threshold_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.history_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.history_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.comparison_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.comparison_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.success_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.success_equation

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.wordValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.wordValue

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.Upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.Upper

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.Refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.Refused

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.Report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.Report

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.Outcome

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.evaluate_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.evaluate_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.evaluate_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.evaluate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.evaluate_total

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.no_divergence

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.comparison_admitted_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.comparison_admitted_no_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.success_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.success_report

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.refusal_keeps_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.refusal_keeps_debit

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.equality_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.equality_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuard.admitted_no_comparison_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuard.admitted_no_comparison_refusal
