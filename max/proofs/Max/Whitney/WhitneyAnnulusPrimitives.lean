import Aeneas

/-! Standard-library operations used by the annulus capture. The extraction
adapter checks the pinned Rust bodies and the concrete denominator niche. -/

namespace Max.WhitneyAnnulusPrimitives

open Aeneas.Std

set_option autoImplicit false

abbrev NonzeroWord := {word : U64 // word ≠ 0#u64}

/-- The zero word represents `None` in `Option<NonZeroU64>`. -/
def nonzeroWord (word : U64) : Option NonzeroWord :=
  if h : word = 0#u64 then none else some ⟨word, h⟩

@[simp] theorem nonzeroWord_none (word : U64) : nonzeroWord word = none ↔ word = 0#u64 := by
  by_cases h : word = 0#u64 <;> simp [nonzeroWord, h]

theorem nonzeroWord_some {word : U64} {result : NonzeroWord}
    (success : nonzeroWord word = some result) : result.val = word := by
  by_cases h : word = 0#u64
  · simp [nonzeroWord, h] at success
  · have agrees : some (⟨word, h⟩ : NonzeroWord) = some result := by
      simpa only [nonzeroWord, dif_neg h] using success
    exact congrArg (fun nz : NonzeroWord => nz.val) (Option.some.inj agrees).symm

/-- `Rational::to_word` sends either integer conversion error to `None` via `Result::ok`. -/
def narrowI64 (x : I128) : core.result.Result I64 Unit :=
  if fits : IScalar.cMin .I64 ≤ x.val ∧ x.val ≤ IScalar.cMax .I64 then
    .Ok (I64.ofInt x.val fits)
  else .Err ()

def narrowU64 (x : I128) : core.result.Result U64 Unit :=
  if fits : 0 ≤ x.val ∧ x.val ≤ (UScalar.cMax .U64 : Int) then
    .Ok (U64.ofNat x.val.toNat (by omega))
  else .Err ()

private theorem signed_min : IScalar.cMin .I64 = I64.min := by rw [I64.min_eq]; rfl
private theorem signed_max : IScalar.cMax .I64 = I64.max := by rw [I64.max_eq]; rfl
private theorem unsigned_max : UScalar.cMax .U64 = U64.max := by rw [U64.max_eq]; rfl

theorem narrowI64_err (x : I128) : narrowI64 x = .Err () ↔ x.val < I64.min ∨ I64.max < x.val := by
  unfold narrowI64
  split <;> rename_i fits
  · rw [signed_min, signed_max] at fits
    simp [not_or_intro (not_lt.mpr fits.1) (not_lt.mpr fits.2)]
  · rw [signed_min, signed_max] at fits
    have overflow : x.val < I64.min ∨ I64.max < x.val := by omega
    simp [overflow]

theorem narrowU64_err (x : I128) : narrowU64 x = .Err () ↔ x.val < 0 ∨ (U64.max : Int) < x.val := by
  unfold narrowU64
  split <;> rename_i fits
  · rw [unsigned_max] at fits
    simp [not_or_intro (not_lt.mpr fits.1) (not_lt.mpr fits.2)]
  · rw [unsigned_max] at fits
    have overflow : x.val < 0 ∨ (U64.max : Int) < x.val := by omega
    simp [overflow]

theorem narrowI64_value {x : I128} {y : I64} (success : narrowI64 x = .Ok y) : y.val = x.val := by
  unfold narrowI64 at success
  split at success
  · cases success
    simp
  · cases success

theorem narrowU64_value {x : I128} {y : U64} (success : narrowU64 x = .Ok y) : (y.val : Int) = x.val := by
  unfold narrowU64 at success
  split at success
  · rename_i fits
    cases success
    simp [Int.toNat_of_nonneg fits.1]
  · cases success

/-- Closed evaluation accepts the last unsigned word and rejects its successor. -/
theorem narrowU64_boundary_replay :
    narrowU64 18446744073709551615#i128 = .Ok 18446744073709551615#u64 ∧
      narrowU64 18446744073709551616#i128 = .Err () := by
  constructor <;> cbv

/-- The system reservation result at the element type and exact requested capacity.
The captured caller reserves a freshly created empty vector. Its contents do not change. -/
abbrev ReservationOutcome := (element : Type) → (capacity : Usize) → core.result.Result Unit Unit

def successfulReservations : ReservationOutcome := fun _ _ => .Ok ()

end Max.WhitneyAnnulusPrimitives
