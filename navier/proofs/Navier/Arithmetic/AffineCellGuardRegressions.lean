import Navier.Arithmetic.AffineCellGuard
import Navier.Arithmetic.AffineFiniteGuardRegressions

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.AffineCellGuard
open reference.transport.periodic.audit reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions

set_option exponentiation.threshold 16384
set_option maxRecDepth 2048

private def zero : reference.Register 132#usize := ⟨Array.repeat 132#usize 0#u64⟩

private def zeroDuration : reference.duration.Duration := ⟨0#u64, ⟨0#u64, 0#usize⟩⟩
private def oneDuration : reference.duration.Duration := ⟨4607182418800017408#u64, one⟩

private def audit (source derivative : Std.U64) : Audit :=
  ⟨Array.repeat 64#usize source, Array.repeat 64#usize derivative, 3#usize,
    0#u64, 0#u64, ⟨Array.repeat 66#usize 0#u64⟩⟩

private def bound (source derivative : Std.U64) (charge : reference.Register 132#usize)
    (duration : reference.duration.Duration := zeroDuration) : AffineBound :=
  ⟨audit source derivative, duration, charge⟩

private def words (source derivative : Std.U64) : reference.rhs.Words :=
  ⟨⟨List.replicate 3 source, by scalar_tac⟩,
    ⟨List.replicate 3 derivative, by scalar_tac⟩, 0#u64, 0#u64⟩

private def threshold (word : Std.U64) : reference.observation.Threshold := ⟨word, binary64.Finite.ZERO⟩

private theorem threshold_bits (word : Std.U64) : (threshold word).bits = word := rfl

private theorem observed (source derivative : Std.U64) (charge : reference.Register 132#usize)
    (duration : reference.duration.Duration) :
    Audit.words (bound source derivative charge duration).audit = ok (words source derivative) := by
  rfl

private theorem read_source (source derivative : Std.U64) :
    Slice.index_usize (words source derivative).source 0#usize = ok source := rfl

private theorem read_derivative (source derivative : Std.U64) :
    Slice.index_usize (words source derivative).derivative 0#usize = ok derivative := rfl

private theorem charged : CellGuardBudget.charge ⟨1#usize⟩ = ok (.Ok (), ⟨0#usize⟩) :=
  (GuardBudgets.cell_charge_success_iff _ _).mpr (by decide)

private theorem inside (source derivative : Std.U64) : ¬0#usize ≥ Slice.len (words source derivative).source := by
  change ¬0#usize ≥ 3#usize
  decide

private theorem finite_zero (field : CellGuardField) :
    finite 0#u64 field 0#usize = ok (.Ok binary64.Finite.ZERO) :=
  (AffineFiniteGuardRegressions.signed_zeros field 0#usize).1

theorem exhausted_before_invalid_inputs (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold) :
    evaluate bound cell inherited threshold ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) :=
  exhausted bound cell inherited threshold _ rfl

theorem bounds_before_nonfinite (inherited charge : reference.history.AmountRadius) :
    evaluate (bound 9221120237041090560#u64 9218868437227405312#u64 charge)
      3#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Cell 3#usize 3#usize), ⟨0#usize⟩) :=
  bounds_refusal _ _ _ _ _ _ _ charged (observed _ _ _ _) (by decide)

theorem source_before_derivative_threshold_history (inherited charge : reference.history.AmountRadius) :
    evaluate (bound 9221120237041090560#u64 9218868437227405312#u64 charge)
      0#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Nonfinite .Source 0#usize), ⟨0#usize⟩) :=
  source_refusal _ _ _ _ _ _ _ _ _ charged (observed _ _ _ _) (inside _ _) (read_source _ _)
    (AffineFiniteGuard.finite_refused _ _ _ (by decide))

theorem derivative_before_threshold_history (inherited charge : reference.history.AmountRadius) :
    evaluate (bound 0#u64 9218868437227405312#u64 charge)
      0#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Nonfinite .Derivative 0#usize), ⟨0#usize⟩) :=
  derivative_refusal _ _ _ _ _ _ _ _ _ _ _ charged (observed _ _ _ _) (inside _ _)
    (read_source _ _) (finite_zero .Source) (read_derivative _ _)
    (AffineFiniteGuard.finite_refused _ _ _ (by decide))

theorem threshold_before_history (inherited charge : reference.history.AmountRadius) :
    evaluate (bound 0#u64 0#u64 charge)
      0#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Nonfinite .Threshold 0#usize), ⟨0#usize⟩) :=
  threshold_refusal _ _ _ _ _ _ _ _ _ _ _ _ charged (observed _ _ _ _) (inside _ _)
    (read_source _ _) (finite_zero .Source) (read_derivative _ _) (finite_zero .Derivative)
    (AffineFiniteGuard.finite_refused _ _ _ (by decide))

theorem history_capacity_keeps_debit (inherited charge : reference.history.AmountRadius)
    (capacity : radix ^ 132 ≤ denote inherited + denote charge) :
    evaluate (bound 0#u64 0#u64 charge)
      0#usize inherited (threshold 0#u64) ⟨1#usize⟩ =
      ok (.Err (.History (.Capacity .FieldAmount)), ⟨0#usize⟩) :=
  history_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ charged (observed _ _ _ _) (inside _ _)
    (read_source _ _) (finite_zero .Source) (read_derivative _ _) (finite_zero .Derivative)
    (finite_zero .Threshold) (HistoryDelay.amount_after_delay_refusal inherited charge capacity)

theorem paid_refusal_then_exhaustion (inherited charge : reference.history.AmountRadius) :
    evaluate (bound 0#u64 0#u64 charge) 3#usize inherited (threshold 0#u64) ⟨1#usize⟩ =
        ok (.Err (.Cell 3#usize 3#usize), ⟨0#usize⟩) ∧
      evaluate (bound 0#u64 0#u64 charge) 0#usize inherited (threshold 0#u64) ⟨0#usize⟩ =
        ok (.Err .Exhausted, ⟨0#usize⟩) :=
  ⟨bounds_refusal _ _ _ _ _ _ _ charged (observed _ _ _ _) (by decide),
    exhausted_before_invalid_inputs _ _ _ _⟩

theorem refusal_conversions (error : reference.history.HistoryError) (capacity : reference.signed.Capacity) :
    CellGuardError.Insts.CoreConvertFromHistoryError.from error = ok (.History error) ∧
      CellGuardError.Insts.CoreConvertFromCapacity.from capacity = ok .Capacity := ⟨rfl, rfl⟩

private theorem zero_value : denote zero = 0 := by
  apply (value_zero_iff _ _).mpr
  intro index inside
  change (List.replicate 132 0#u64)[index]!.val = 0
  rw [getElem!_pos _ _ (by simpa using inside)]
  simp only [List.getElem_replicate]
  rfl

private def small (word : Std.U64) : reference.Register 132#usize :=
  ⟨⟨word :: List.replicate 131 0#u64, by simp⟩⟩

private theorem head_only_value (digits : List Std.U64)
    (zero : ∀ index, 0 < index → digits[index]!.val = 0) (count : Nat) :
    value digits (count + 1) = digits[0]!.val := by
  induction count with
  | zero => simp only [value_succ, value_zero, pow_zero, mul_one, zero_add]
  | succ count ih =>
    rw [value_succ, zero (count + 1) (by omega), zero_mul, Nat.add_zero]
    exact ih

private theorem small_value (word : Std.U64) : denote (small word) = word.val := by
  have rest : ∀ index, 0 < index → (word :: List.replicate 131 0#u64)[index]!.val = 0 := by
    intro index positive
    cases index with
    | zero => omega
    | succ index =>
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl
  simpa only [small, denote, List.getElem!_cons_zero, show (132#usize).val = 132 from rfl, show 131 + 1 = 132 from rfl] using
    head_only_value (word :: List.replicate 131 0#u64) rest 131

private def full : reference.Register 132#usize := ⟨Array.repeat 132#usize 18446744073709551615#u64⟩

private theorem maximum_prefix_value (digits : List Std.U64) (count : Nat) :
    (∀ index < count, digits[index]!.val + 1 = radix) → value digits count + 1 = radix ^ count := by
  induction count with
  | zero => intro _; simp only [value_zero, pow_zero, Nat.zero_add]
  | succ count ih =>
    intro digits_max
    have before := ih (fun index inside => digits_max index (by omega))
    have last := digits_max count (Nat.lt_succ_self count)
    rw [value_succ]
    calc
      value digits count + digits[count]!.val * radix ^ count + 1 =
          (value digits count + 1) + digits[count]!.val * radix ^ count := by omega
      _ = radix ^ count + digits[count]!.val * radix ^ count := by rw [before]
      _ = (digits[count]!.val + 1) * radix ^ count := by rw [Nat.add_mul, one_mul, Nat.add_comm]
      _ = radix * radix ^ count := by rw [last]
      _ = radix ^ count * radix := Nat.mul_comm _ _
      _ = radix ^ (count + 1) := (pow_succ radix count).symm

private theorem full_value : denote full + 1 = radix ^ 132 := by
  apply maximum_prefix_value
  intro index inside
  change (List.replicate 132 18446744073709551615#u64)[index]!.val + 1 = radix
  rw [getElem!_pos _ _ (by simpa using inside)]
  simp only [List.getElem_replicate]
  rfl

private theorem zero_duration_valid : Duration.Valid zeroDuration := by
  norm_num [Duration.Valid, Word.Decoded, Word.Admitted, Word.magnitude, Word.exponent, Word.fraction, zeroDuration]

private theorem one_duration_valid : Duration.Valid oneDuration := by
  refine ⟨⟨by decide, Or.inl (by decide)⟩, ?_, by decide, by decide⟩
  change 2 ^ 52 * 2 ^ 1022 = Word.magnitude 4607182418800017408#u64
  have exponent : Word.exponent 4607182418800017408#u64 = 1023 := by decide
  have fraction : Word.fraction 4607182418800017408#u64 = 0 := by decide
  simp only [Word.magnitude, exponent, show 1023 ≠ 0 from by decide, ↓reduceIte, fraction, Nat.add_zero]

private theorem fixture_report (source derivative threshold_word : Std.U64)
    (charge inherited : reference.history.AmountRadius) (duration : reference.duration.Duration)
    (source_finite : Word.exponent source < 2047) (derivative_finite : Word.exponent derivative < 2047)
    (threshold_finite : Word.exponent threshold_word < 2047) (valid : Duration.Valid duration)
    (fits : denote inherited + denote charge < radix ^ 132) :
    ∃ report, evaluate (bound source derivative charge duration) 0#usize inherited (threshold threshold_word) ⟨1#usize⟩ =
        ok (.Ok report, ⟨0#usize⟩) ∧
      Report (bound source derivative charge duration) (words source derivative) 0#usize inherited (threshold threshold_word) report := by
  obtain ⟨report, updated, called, debit, checked⟩ := success_report (bound source derivative charge duration) (words source derivative) 0#usize
    inherited (threshold threshold_word) ⟨1#usize⟩ (observed source derivative charge duration) rfl valid
    (by decide) (by simp [words]) (by simpa [words] using source_finite) (by simpa [words] using derivative_finite)
    threshold_finite fits
  have same : updated = (⟨0#usize⟩ : CellGuardBudget) := by
    cases updated
    simp only [CellGuardBudget.mk.injEq]
    scalar_tac
  exact ⟨report, same ▸ called, checked⟩

private theorem word_zero : wordValue 0#u64 = 0 := by
  norm_num [wordValue, Signed.signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem unit_magnitude (word : Std.U64) (exponent : Word.exponent word = 1023)
    (fraction : Word.fraction word = 0) : Word.magnitude word = 2 ^ 1074 := by
  simp only [Word.magnitude, exponent, show 1023 ≠ 0 from by decide, ↓reduceIte, fraction, Nat.add_zero]
  rw [← pow_add]

private theorem word_one : wordValue 4607182418800017408#u64 = 1 := by
  simp only [wordValue, Signed.signedWord,
    show (4607182418800017408#u64).val / 2 ^ 63 = 0 from rfl, ↓reduceIte,
    unit_magnitude 4607182418800017408#u64 (by decide) (by decide), Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat]
  exact div_self (by positivity : (2 : ℝ) ^ 1074 ≠ 0)

private theorem word_negative_one : wordValue 13830554455654793216#u64 = -1 := by
  simp only [wordValue, Signed.signedWord,
    show (13830554455654793216#u64).val / 2 ^ 63 ≠ 0 from by decide, ↓reduceIte,
    unit_magnitude 13830554455654793216#u64 (by decide) (by decide), Int.cast_neg, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat,
    neg_div, div_self (by positivity : (2 : ℝ) ^ 1074 ≠ 0)]

private theorem zero_duration_value : AffineGuard.durationValue zeroDuration.decoded = 0 := by
  norm_num [AffineGuard.durationValue, scaledMagnitude, zeroDuration]

private theorem one_duration_value : AffineGuard.durationValue oneDuration.decoded = 1 := by
  change (((2 : Nat) ^ 52 * 2 ^ 1022 : Nat) : ℝ) / 2 ^ 1074 = 1
  rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity : (2 : ℝ) ^ 1074 ≠ 0)

private theorem fixture_upper (source derivative : Std.U64) (charge total : reference.history.AmountRadius)
    (duration : reference.duration.Duration) :
    Upper (bound source derivative charge duration) (words source derivative) 0#usize total =
      wordValue source + AffineGuard.durationValue duration.decoded * max (wordValue derivative) 0 + AffineGuard.radiusValue total := by
  simp [Upper, bound, words]

private theorem zero_total_radius (report : CellGuardBound)
    (checked : denote report.total = denote zero + denote zero) : AffineGuard.radiusValue report.total = 0 := by
  simp only [zero_value, Nat.add_zero] at checked
  simp only [AffineGuard.radiusValue, checked, Nat.cast_zero, zero_div]

private theorem zero_fits : denote zero + denote zero < radix ^ 132 := by
  rw [zero_value]
  exact Nat.pow_pos (by decide)

theorem exact_amount_capacity_refusal :
    denote full + denote (small 1#u64) = radix ^ 132 ∧
      evaluate (bound 0#u64 0#u64 (small 1#u64)) 0#usize full (threshold 0#u64) ⟨1#usize⟩ =
        ok (.Err (.History (.Capacity .FieldAmount)), ⟨0#usize⟩) := by
  have boundary : denote full + denote (small 1#u64) = radix ^ 132 := by
    simpa only [small_value, show (1#u64).val = 1 from rfl] using full_value
  exact ⟨boundary, history_capacity_keeps_debit _ _ boundary.ge⟩

theorem immediately_below_capacity_report :
    ∃ report, evaluate (bound 0#u64 0#u64 zero) 0#usize full (threshold 0#u64) ⟨1#usize⟩ =
        ok (.Ok report, ⟨0#usize⟩) ∧ denote report.total + 1 = radix ^ 132 ∧
      report.conclusion = .Unresolved := by
  obtain ⟨report, called, checked⟩ := fixture_report 0#u64 0#u64 0#u64 zero full zeroDuration
    (by decide) (by decide) (by decide) zero_duration_valid (by
      rw [zero_value, Nat.add_zero]
      exact denote_bound full)
  refine ⟨report, called, ?_, checked.unresolved.mpr ?_⟩
  · simpa only [checked.total, bound, zero_value, Nat.add_zero] using full_value
  · rw [threshold_bits, fixture_upper, word_zero, zero_duration_value]
    simp only [zero_mul, zero_add]
    unfold AffineGuard.radiusValue
    positivity

theorem positive_derivative_contact :
    ∃ report, evaluate (bound 0#u64 4607182418800017408#u64 zero oneDuration) 0#usize zero
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      report.conclusion = .Unresolved := by
  obtain ⟨report, called, checked⟩ := fixture_report 0#u64 4607182418800017408#u64 4607182418800017408#u64
    zero zero oneDuration (by decide) (by decide) (by decide) one_duration_valid zero_fits
  refine ⟨report, called, equality_unresolved _ _ _ _ _ _ checked ?_⟩
  rw [threshold_bits, fixture_upper, word_zero, word_one, one_duration_value, zero_total_radius report checked.total]
  norm_num

theorem negative_derivative_separates :
    ∃ report, evaluate (bound 0#u64 13830554455654793216#u64 zero oneDuration) 0#usize zero
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      report.conclusion = .StrictlyBelow := by
  obtain ⟨report, called, checked⟩ := fixture_report 0#u64 13830554455654793216#u64 4607182418800017408#u64
    zero zero oneDuration (by decide) (by decide) (by decide) one_duration_valid zero_fits
  refine ⟨report, called, checked.strict.mpr ?_⟩
  rw [threshold_bits, fixture_upper, word_zero, word_negative_one, word_one, one_duration_value, zero_total_radius report checked.total]
  norm_num

theorem zero_derivative_separates :
    ∃ report, evaluate (bound 0#u64 0#u64 zero oneDuration) 0#usize zero
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      report.conclusion = .StrictlyBelow := by
  obtain ⟨report, called, checked⟩ := fixture_report 0#u64 0#u64 4607182418800017408#u64 zero zero oneDuration
    (by decide) (by decide) (by decide) one_duration_valid zero_fits
  refine ⟨report, called, checked.strict.mpr ?_⟩
  rw [threshold_bits, fixture_upper, word_zero, word_one, one_duration_value, zero_total_radius report checked.total]
  norm_num

theorem zero_duration_ignores_positive_slope :
    ∃ report, evaluate (bound 0#u64 4607182418800017408#u64 zero) 0#usize zero
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      report.duration = zeroDuration ∧ report.conclusion = .StrictlyBelow := by
  obtain ⟨report, called, checked⟩ := fixture_report 0#u64 4607182418800017408#u64 4607182418800017408#u64
    zero zero zeroDuration (by decide) (by decide) (by decide) zero_duration_valid zero_fits
  refine ⟨report, called, checked.duration, checked.strict.mpr ?_⟩
  rw [threshold_bits, fixture_upper, word_zero, word_one, zero_duration_value, zero_total_radius report checked.total]
  norm_num

theorem inherited_local_and_report_custody :
    ∃ report, evaluate (bound 0#u64 0#u64 (small 11#u64)) 0#usize (small 7#u64)
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      report.audit = audit 0#u64 0#u64 ∧ report.inherited = small 7#u64 ∧
      report.duration = zeroDuration ∧ report.cell = 0#usize ∧
      report.threshold = threshold 4607182418800017408#u64 ∧ report.local = small 11#u64 ∧
      denote report.total = 18 ∧ report.conclusion = .StrictlyBelow := by
  have fits : denote (small 7#u64) + denote (small 11#u64) < radix ^ 132 := by
    simp only [small_value, show (7#u64).val = 7 from rfl, show (11#u64).val = 11 from rfl]
    exact Nat.lt_of_lt_of_le (by decide : 18 < radix)
      (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ radix) (by decide : 1 ≤ 132))
  obtain ⟨report, called, checked⟩ := fixture_report 0#u64 0#u64 4607182418800017408#u64
    (small 11#u64) (small 7#u64) zeroDuration (by decide) (by decide) (by decide) zero_duration_valid fits
  have total : denote report.total = 18 := by
    simpa only [bound, small_value, show (7#u64).val = 7 from rfl, show (11#u64).val = 11 from rfl] using checked.total
  refine ⟨report, called, checked.audit, checked.retained, checked.duration, checked.index,
    checked.threshold_retained, checked.local, total, checked.strict.mpr ?_⟩
  rw [threshold_bits, fixture_upper, word_zero, word_one, zero_duration_value]
  simp only [zero_mul, zero_add, AffineGuard.radiusValue, total]
  rw [div_lt_one (by positivity)]
  exact_mod_cast (by decide : 18 < 2 ^ 4297)

end Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.exhausted_before_invalid_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.exhausted_before_invalid_inputs

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.bounds_before_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.bounds_before_nonfinite

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.source_before_derivative_threshold_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.source_before_derivative_threshold_history

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.derivative_before_threshold_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.derivative_before_threshold_history

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.threshold_before_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.threshold_before_history

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.history_capacity_keeps_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.history_capacity_keeps_debit

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.paid_refusal_then_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.paid_refusal_then_exhaustion

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.refusal_conversions' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.refusal_conversions

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.exact_amount_capacity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.exact_amount_capacity_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.immediately_below_capacity_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.immediately_below_capacity_report

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.positive_derivative_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.positive_derivative_contact

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.negative_derivative_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.negative_derivative_separates

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.zero_derivative_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.zero_derivative_separates

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.zero_duration_ignores_positive_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.zero_duration_ignores_positive_slope

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.inherited_local_and_report_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardRegressions.inherited_local_and_report_custody
