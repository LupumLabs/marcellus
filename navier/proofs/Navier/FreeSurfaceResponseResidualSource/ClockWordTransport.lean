import Navier.FreeSurfaceResponseResidualSource.PreparationStages
import Navier.Arithmetic.TripleRow

/-! Explicit value transport between the immutable residual v6 word types and
the existing reference arithmetic types. The generated declarations remain
distinct; every reused decoder is linked to its actual emitted call. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ClockWordTransport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def mapResult {A B : Type} (f : A → B) (result : Result A) : Result B := do
  let value ← result
  ok (f value)

theorem map_bind {A B C : Type} (f : B → C) (input : Result A) (next : A → Result B) :
    mapResult f (input >>= next) = (do
      let value ← input
      mapResult f (next value)) := by
  simp only [mapResult, bind_assoc_eq]

def mapArray {A B : Type} {N : Usize} (f : A → B) (values : Array A N) : Array B N :=
  ⟨values.val.map f, by simp only [List.length_map, values.property]⟩

def mapSlice {A B : Type} (f : A → B) (values : Slice A) : Slice B :=
  ⟨values.val.map f, by simpa only [List.length_map] using values.property⟩

def readAt {A : Type} {N : Usize} (values : Array A N) (index : Fin N.val) : A :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

theorem read_call {A : Type} {N : Usize} (values : Array A N) (index : Usize)
    (inside : index.val < N.val) :
    Array.index_usize values index = ok (readAt values ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa using inside))
  have equal : read = readAt values ⟨index.val, inside⟩ := same
  simpa only [equal] using called

theorem map_read {A B : Type} {N : Usize} (f : A → B) (values : Array A N)
    (index : Fin N.val) : readAt (mapArray f values) index = f (readAt values index) := by
  simp only [readAt, mapArray, List.getElem_map]

theorem map_set {A B : Type} {N : Usize} (f : A → B) (values : Array A N)
    (index : Usize) (value : A) :
    mapArray f (values.set index value) = (mapArray f values).set index (f value) := by
  apply Subtype.ext
  change (values.val.set index.val value).map f = (values.val.map f).set index.val (f value)
  exact List.map_set

def toMagnitude (value : binary64.Nonnegative) : NavierArithmeticSource.binary64.Nonnegative :=
  ⟨value.significand, value.shift⟩

def fromMagnitude (value : NavierArithmeticSource.binary64.Nonnegative) : binary64.Nonnegative :=
  ⟨value.significand, value.shift⟩

def toFinite (value : binary64.Finite) : NavierArithmeticSource.binary64.Finite :=
  ⟨toMagnitude value.magnitude, value.negative⟩

def fromFinite (value : NavierArithmeticSource.binary64.Finite) : binary64.Finite :=
  ⟨fromMagnitude value.magnitude, value.negative⟩

theorem magnitude_roundtrip (value : binary64.Nonnegative) :
    fromMagnitude (toMagnitude value) = value := by cases value; rfl

theorem magnitude_roundtrip_old (value : NavierArithmeticSource.binary64.Nonnegative) :
    toMagnitude (fromMagnitude value) = value := by cases value; rfl

theorem finite_roundtrip (value : binary64.Finite) : fromFinite (toFinite value) = value := by
  cases value with
  | mk magnitude negative => cases magnitude; rfl

theorem finite_roundtrip_old (value : NavierArithmeticSource.binary64.Finite) :
    toFinite (fromFinite value) = value := by
  cases value with
  | mk magnitude negative => cases magnitude; rfl

def fromInvalid (value : NavierArithmeticSource.binary64.InvalidWord) : binary64.InvalidWord :=
  match value with | .Nonfinite => .Nonfinite | .Negative => .Negative

def fromMagnitudeResult
    (value : core.result.Result NavierArithmeticSource.binary64.Nonnegative
      NavierArithmeticSource.binary64.InvalidWord) :
    core.result.Result binary64.Nonnegative binary64.InvalidWord :=
  match value with | .Ok magnitude => .Ok (fromMagnitude magnitude) | .Err error => .Err (fromInvalid error)

/-- All partial-result branches, including failures before decoding, commute
with the explicit value transport. -/
theorem magnitude_call (word : U64) :
    binary64.Nonnegative.from_bits word = mapResult fromMagnitudeResult
      (NavierArithmeticSource.binary64.Nonnegative.from_bits word) := by
  unfold binary64.Nonnegative.from_bits NavierArithmeticSource.binary64.Nonnegative.from_bits
    mapResult
  simp only [bind_assoc_eq, lift, bind_tc_ok,
    Navier.SourceProofs.Word.hidden_bit, Navier.SourceProofs.Word.fraction_mask]
  cases shifted_call : (word >>> 52#i32 : Result U64) with
  | fail _ => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]
  | ok shifted =>
    simp only [bind_tc_ok]
    by_cases nonfinite : shifted &&& 2047#u64 = 2047#u64
    · simp only [if_pos nonfinite, bind_tc_ok, fromMagnitudeResult, fromInvalid]
    simp only [if_neg nonfinite]
    cases sign_call : (word >>> 63#i32 : Result U64) with
    | fail _ => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
    | ok sign =>
      simp only [bind_tc_ok]
      cases subtraction : ((shifted &&& 2047#u64) - 1#u64 : Result U64) <;>
        split_ifs <;> simp_all only [bind_tc_ok, bind_tc_fail, bind_tc_div,
          fromMagnitudeResult, fromMagnitude, fromInvalid]

set_option backward.isDefEq.respectTransparency false in
/-- The actual residual finite-word decoder is the reference decoder transported
back to its distinct captured type. -/
theorem finite_call (word : U64) :
    binary64.Finite.from_bits word = mapResult (Option.map fromFinite)
      (NavierArithmeticSource.binary64.Finite.from_bits word) := by
  have high : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl
  have mask : (~~~9223372036854775808#u64 : U64) = 9223372036854775807#u64 := rfl
  let unsigned := word &&& 9223372036854775807#u64
  obtain ⟨decoded, decoded_call, _⟩ := spec_imp_exists
    (Navier.SourceProofs.Word.from_bits_spec unsigned)
  have decoded_old : NavierArithmeticSource.binary64.Nonnegative.from_bits unsigned = ok decoded :=
    decoded_call
  obtain ⟨sign, sign_call, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  unfold binary64.Finite.from_bits NavierArithmeticSource.binary64.Finite.from_bits
  simp only [high, mask, lift, bind_tc_ok, magnitude_call, mapResult, bind_assoc_eq]
  rw [decoded_old, bind_tc_ok]
  cases decoded with
  | Err error =>
    cases error <;> simp only [fromMagnitudeResult, fromInvalid, bind_tc_ok, Option.map_none]
  | Ok magnitude =>
    simp only [fromMagnitudeResult, bind_tc_ok, sign_call]
    split <;> rfl

theorem product_call (first second third : binary64.Nonnegative) :
    reference.triple.product first second third =
      NavierArithmeticSource.reference.triple.product
        (toMagnitude first) (toMagnitude second) (toMagnitude third) := rfl

theorem subtract_call {N : Usize} (left right : reference.Register N) :
    reference.Register.subtract left right =
      NavierArithmeticSource.reference.Register.subtract left right := rfl

theorem compare_call {N : Usize} (left right : reference.Register N) :
    reference.Register.compare left right =
      NavierArithmeticSource.reference.Register.compare left right := rfl

end
end Navier.FreeSurfaceResponseResidualSource.ClockWordTransport
