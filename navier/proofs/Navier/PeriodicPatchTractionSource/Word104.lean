import Navier.PeriodicPatchTractionSource.Natural104
import Navier.PeriodicPatchTractionSource.Multiply104
import Navier.PeriodicPatchTractionSource.CheckedShift104
import Navier.PeriodicPatchTractionSource.SuccessfulCall
import Mathlib.Data.Real.Basic

/-! Exact finite stored-word meaning in minimum-subnormal units. These
definitions do not interpret a native floating stencil or recomputed gauge. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.Word104

open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open SharedArithmetic (signed natDenote intDenote)
open SuccessfulCall (rustThen)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def units (word : U64) : ℤ :=
  signed (decide (word.val / 2 ^ 63 ≠ 0)) (Word.magnitude word)

noncomputable def decoded (word : U64) : ℝ := (units word : ℝ) / 2 ^ 1074

def FiniteWord (word : U64) : Prop := Word.exponent word < 2047

theorem finite_value (word : U64) (value : binary64.Finite) (valid : FiniteDecoded word value) :
    FiniteWord word ∧
      signed value.negative (value.magnitude.significand.val * 2 ^ value.magnitude.shift.val) = units word := by
  constructor
  · simpa only [FiniteWord,unsigned_exponent] using valid.1.1.1
  · have magnitude : value.magnitude.significand.val * 2 ^ value.magnitude.shift.val =
        Word.magnitude word := by
      simpa only [unsigned_magnitude] using valid.1.2.1
    by_cases zero : value.magnitude.significand.val = 0
    · have empty : Word.magnitude word = 0 := by simpa only [zero,zero_mul] using magnitude.symm
      simp [zero,empty,units,signed]
    · have sign : value.negative = decide (word.val / 2 ^ 63 ≠ 0) := by
        rw [valid.2]
        rw [decide_eq_decide]
        constructor
        · exact And.left
        · intro nonzero
          exact ⟨nonzero,zero⟩
      rw [sign,magnitude]
      rfl

theorem widened_value (word : U64) :
    (core.convert.num.FromU128U64.from word).val = word.val := U64.cast_U128_val_eq word

def fromFinite (value : binary64.Finite) :
    Result (core.result.Result Integer SharedArithmetic.Error) := do
  let initial ← Integer.natural (core.convert.num.FromU128U64.from value.magnitude.significand)
  rustThen (Integer.shift initial value.magnitude.shift) fun shifted =>
    ok (.Ok { shifted with negative := value.negative })

theorem word_call (word : U64) : Integer.word word = (do
    let returned ← binary64.Finite.from_bits word
    match returned with
    | none => ok (.Err .Nonfinite)
    | some value => fromFinite value) := by
  unfold Integer.word
  generalize actual : binary64.Finite.from_bits word = computation
  cases computation with
  | fail error => rfl
  | div => rfl
  | ok returned =>
    cases returned with
    | none => rfl
    | some value =>
      cases value with
      | mk magnitude negative =>
        cases magnitude with
        | mk significand shift =>
          with_unfolding_all
          unfold fromFinite rustThen binary64.Finite.impl.magnitude
            binary64.Nonnegative.parts binary64.Finite.is_negative
          simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok,lift,uncurry_apply_pair]
          apply (Aeneas.Std.bind_eq_iff _ _ _).2
          intro initial _
          apply (Aeneas.Std.bind_eq_iff _ _ _).2
          intro shifted _
          cases shifted <;> rfl

theorem word_successful (word : U64) (output : Integer)
    (actual : Integer.word word = ok (.Ok output)) :
    FiniteWord word ∧ intDenote output = units word := by
  obtain ⟨returned,called,valid⟩ := spec_imp_exists (finite_from_bits_spec word)
  rw [word_call,SharedArithmetic.finite_call,called,bind_tc_ok] at actual
  cases returned with
  | none => cases actual
  | some value =>
    change fromFinite value = ok (.Ok output) at actual
    obtain ⟨initial,initialized,initial_value⟩ := spec_imp_exists
      (Natural104.natural_spec (core.convert.num.FromU128U64.from value.magnitude.significand))
    unfold fromFinite at actual
    rw [initialized,bind_tc_ok] at actual
    obtain ⟨shifted,shifted_call,rest⟩ := SuccessfulCall.successful _ _ _ actual
    have same := core.result.Result.Ok.inj (Result.ok.inj rest)
    subst output
    have shifted_value := CheckedShift104.successful initial shifted value.magnitude.shift shifted_call
    have finite := finite_value word value valid
    refine ⟨finite.1,?_⟩
    rw [SharedArithmetic.intDenote_eq,shifted_value.1,initial_value.2.1,widened_value]
    exact finite.2

def factorFinite (input : Integer) (value : binary64.Finite) :
    Result (core.result.Result Integer SharedArithmetic.Error) :=
  rustThen (Integer.multiply input value.magnitude.significand value.negative)
    fun multiplied => Integer.shift multiplied value.magnitude.shift

theorem factor_call (input : Integer) (word : U64) : Integer.factor input word = (do
    let returned ← binary64.Finite.from_bits word
    match returned with
    | none => ok (.Err .Nonfinite)
    | some value => factorFinite input value) := by
  unfold Integer.factor
  generalize actual : binary64.Finite.from_bits word = computation
  cases computation with
  | fail error => rfl
  | div => rfl
  | ok returned =>
    cases returned with
    | none => rfl
    | some value =>
      cases value with
      | mk magnitude negative =>
        cases magnitude with
        | mk significand shift =>
          with_unfolding_all
          unfold factorFinite rustThen binary64.Finite.impl.magnitude
            binary64.Nonnegative.parts binary64.Finite.is_negative
          simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok,uncurry_apply_pair]
          apply (Aeneas.Std.bind_eq_iff _ _ _).2
          intro multiplied _
          cases multiplied <;> rfl

theorem factor_successful (input output : Integer) (word : U64)
    (actual : Integer.factor input word = ok (.Ok output)) :
    FiniteWord word ∧ intDenote output = intDenote input * units word := by
  obtain ⟨returned,called,valid⟩ := spec_imp_exists (finite_from_bits_spec word)
  rw [factor_call,SharedArithmetic.finite_call,called,bind_tc_ok] at actual
  cases returned with
  | none => cases actual
  | some value =>
    change factorFinite input value = ok (.Ok output) at actual
    unfold factorFinite at actual
    obtain ⟨multiplied,multiply_call,shift_call⟩ := SuccessfulCall.successful _ _ _ actual
    have multiply_value := Signed104.multiply_successful input multiplied
      value.magnitude.significand value.negative multiply_call
    have shift_value := CheckedShift104.signed_successful multiplied output value.magnitude.shift shift_call
    have finite := finite_value word value valid
    refine ⟨finite.1,?_⟩
    rw [shift_value,multiply_value.1,←finite.2]
    cases value.negative <;> simp [signed,mul_assoc]

theorem product_call (words : Array U64 3#usize) : Integer.product words = (do
    let initial ← Integer.natural 1#u128
    let first ← Array.index_usize words 0#usize
    rustThen (Integer.factor initial first) fun first_product => do
      let second ← Array.index_usize words 1#usize
      rustThen (Integer.factor first_product second) fun second_product => do
        let third ← Array.index_usize words 2#usize
        Integer.factor second_product third) := by
  with_unfolding_all
  unfold Integer.product rustThen
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro initial _
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro first _
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro returned _
  cases returned with
  | Err error => rfl
  | Ok first_product =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    apply (Aeneas.Std.bind_eq_iff _ _ _).2
    intro second _
    apply (Aeneas.Std.bind_eq_iff _ _ _).2
    intro returned _
    cases returned with
    | Err error => rfl
    | Ok second_product =>
      simp only [bind_tc_ok]

theorem product_successful (words : Array U64 3#usize) (output : Integer)
    (actual : Integer.product words = ok (.Ok output)) :
    FiniteWord words.val[0]! ∧ FiniteWord words.val[1]! ∧ FiniteWord words.val[2]! ∧
      intDenote output = units words.val[0]! * units words.val[1]! * units words.val[2]! := by
  obtain ⟨initial,initialized,initial_value⟩ := spec_imp_exists (Natural104.natural_spec 1#u128)
  obtain ⟨first,first_read,first_value⟩ := spec_imp_exists
    (Array.index_usize_spec words 0#usize (by change 0 < words.val.length; rw [words.property]; decide))
  obtain ⟨second,second_read,second_value⟩ := spec_imp_exists
    (Array.index_usize_spec words 1#usize (by change 1 < words.val.length; rw [words.property]; decide))
  obtain ⟨third,third_read,third_value⟩ := spec_imp_exists
    (Array.index_usize_spec words 2#usize (by change 2 < words.val.length; rw [words.property]; decide))
  have first_exact : first = words.val[0]! := by
    rw [getElem!_pos words.val 0 (by rw [words.property]; decide)]
    exact first_value
  have second_exact : second = words.val[1]! := by
    rw [getElem!_pos words.val 1 (by rw [words.property]; decide)]
    exact second_value
  have third_exact : third = words.val[2]! := by
    rw [getElem!_pos words.val 2 (by rw [words.property]; decide)]
    exact third_value
  rw [product_call,initialized,bind_tc_ok,first_read,bind_tc_ok] at actual
  obtain ⟨first_product,first_call,rest⟩ := SuccessfulCall.successful _ _ _ actual
  rw [second_read,bind_tc_ok] at rest
  obtain ⟨second_product,second_call,rest⟩ := SuccessfulCall.successful _ _ _ rest
  rw [third_read,bind_tc_ok] at rest
  have first_factor := factor_successful initial first_product first first_call
  have second_factor := factor_successful first_product second_product second second_call
  have third_factor := factor_successful second_product output third rest
  rw [←first_exact,←second_exact,←third_exact]
  refine ⟨first_factor.1,second_factor.1,third_factor.1,?_⟩
  rw [third_factor.2,second_factor.2,first_factor.2,initial_value.1]
  simp only [show (1#u128).val = 1 by rfl,Int.natCast_one,one_mul]

end Navier.PeriodicPatchTractionSource.Word104
