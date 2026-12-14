import Navier.Arithmetic.AffineFiniteGuard

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic.AffineFiniteGuard

namespace Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions

private theorem cast_shift (word : Std.U64) (shift : Std.Usize)
    (same : word.val = shift.val) (_small : word.val ≤ 2045) :
    UScalar.cast .Usize word = shift := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .Usize word (by scalar_tac)]
  exact same

theorem signed_zeros (field : CellGuardField) (cell : Std.Usize) :
    finite 0#u64 field cell = ok (.Ok binary64.Finite.ZERO) ∧
      finite 9223372036854775808#u64 field cell = ok (.Ok binary64.Finite.ZERO) := by
  constructor <;> with_unfolding_all rfl

theorem signed_subnormals (field : CellGuardField) (cell : Std.Usize) :
    finite 1#u64 field cell = ok (.Ok ⟨⟨1#u64, 0#usize⟩, false⟩) ∧
      finite 9223372036854775809#u64 field cell = ok (.Ok ⟨⟨1#u64, 0#usize⟩, true⟩) := by
  constructor <;> with_unfolding_all rfl

theorem smallest_normal (field : CellGuardField) (cell : Std.Usize) :
    finite 4503599627370496#u64 field cell = ok (.Ok ⟨⟨4503599627370496#u64, 0#usize⟩, false⟩) := by
  with_unfolding_all change (ok (core.result.Result.Ok (⟨⟨4503599627370496#u64, UScalar.cast .Usize 0#u64⟩, false⟩ : binary64.Finite)) = _)
  rw [cast_shift 0#u64 0#usize rfl (by decide)]

theorem signed_normal_one (field : CellGuardField) (cell : Std.Usize) :
    finite 4607182418800017408#u64 field cell = ok (.Ok ⟨⟨4503599627370496#u64, 1022#usize⟩, false⟩) ∧
      finite 13830554455654793216#u64 field cell = ok (.Ok ⟨⟨4503599627370496#u64, 1022#usize⟩, true⟩) := by
  constructor
  · with_unfolding_all change (ok (core.result.Result.Ok (⟨⟨4503599627370496#u64, UScalar.cast .Usize 1022#u64⟩, false⟩ : binary64.Finite)) = _)
    rw [cast_shift 1022#u64 1022#usize rfl (by decide)]
  · with_unfolding_all change (ok (core.result.Result.Ok (⟨⟨4503599627370496#u64, UScalar.cast .Usize 1022#u64⟩, true⟩ : binary64.Finite)) = _)
    rw [cast_shift 1022#u64 1022#usize rfl (by decide)]

theorem signed_largest_finite (field : CellGuardField) (cell : Std.Usize) :
    finite 9218868437227405311#u64 field cell = ok (.Ok ⟨⟨9007199254740991#u64, 2045#usize⟩, false⟩) ∧
      finite 18442240474082181119#u64 field cell = ok (.Ok ⟨⟨9007199254740991#u64, 2045#usize⟩, true⟩) := by
  constructor
  · with_unfolding_all change (ok (core.result.Result.Ok (⟨⟨9007199254740991#u64, UScalar.cast .Usize 2045#u64⟩, false⟩ : binary64.Finite)) = _)
    rw [cast_shift 2045#u64 2045#usize rfl (by decide)]
  · with_unfolding_all change (ok (core.result.Result.Ok (⟨⟨9007199254740991#u64, UScalar.cast .Usize 2045#u64⟩, true⟩ : binary64.Finite)) = _)
    rw [cast_shift 2045#u64 2045#usize rfl (by decide)]

theorem positive_infinity (field : CellGuardField) (cell : Std.Usize) :
    finite 9218868437227405312#u64 field cell = ok (.Err (.Nonfinite field cell)) :=
  finite_refused _ _ _ (by norm_num [Navier.SourceProofs.Word.exponent])

theorem negative_infinity (field : CellGuardField) (cell : Std.Usize) :
    finite 18442240474082181120#u64 field cell = ok (.Err (.Nonfinite field cell)) :=
  finite_refused _ _ _ (by norm_num [Navier.SourceProofs.Word.exponent])

theorem signed_quiet_nan (field : CellGuardField) (cell : Std.Usize) :
    finite 9221120237041090560#u64 field cell = ok (.Err (.Nonfinite field cell)) ∧
      finite 18444492273895866368#u64 field cell = ok (.Err (.Nonfinite field cell)) := by
  constructor <;> exact finite_refused _ _ _ (by norm_num [Navier.SourceProofs.Word.exponent])

theorem signaling_nan (field : CellGuardField) (cell : Std.Usize) :
    finite 9218868437227405313#u64 field cell = ok (.Err (.Nonfinite field cell)) :=
  finite_refused _ _ _ (by norm_num [Navier.SourceProofs.Word.exponent])

theorem field_custody :
    finite 9218868437227405312#u64 .Source 0#usize = ok (.Err (.Nonfinite .Source 0#usize)) ∧
      finite 18442240474082181120#u64 .Derivative 64#usize =
        ok (.Err (.Nonfinite .Derivative 64#usize)) ∧
      finite 9221120237041090560#u64 .Threshold 129#usize =
        ok (.Err (.Nonfinite .Threshold 129#usize)) := by
  exact ⟨positive_infinity _ _, negative_infinity _ _, (signed_quiet_nan _ _).1⟩

theorem cell_beyond_64 :
    finite 1#u64 .Threshold 129#usize = ok (.Ok ⟨⟨1#u64, 0#usize⟩, false⟩) ∧
      finite 9218868437227405313#u64 .Derivative 129#usize =
        ok (.Err (.Nonfinite .Derivative 129#usize)) := by
  exact ⟨(signed_subnormals _ _).1, signaling_nan _ _⟩

end Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_zeros

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_subnormals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_subnormals

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.smallest_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.smallest_normal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_normal_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_normal_one

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_largest_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_largest_finite

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.positive_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.positive_infinity

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.negative_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.negative_infinity

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_quiet_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signed_quiet_nan

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signaling_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.signaling_nan

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.field_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.field_custody

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.cell_beyond_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuardRegressions.cell_beyond_64
