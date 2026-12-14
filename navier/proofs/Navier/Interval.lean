import Navier.Word
import ResultModel.Dependent

/-! Admission of the retained target and computed duration words.
Native subtraction and binary64 representation remain external boundaries.
-/

namespace Navier.SourceProofs.Interval

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid
open MinervaExtract
open Classical

def Finite (value : F64) : Prop := Word.exponent value.bits < 2047

def PositiveFinite (value : F64) : Prop :=
  0 < value.bits.val ∧ value.bits.val < 9218868437227405312

def Valid (interval : interval.DelayInterval) : Prop :=
  Finite interval.target_time ∧ PositiveFinite interval.duration

abbrev AdmittedInterval := { interval : interval.DelayInterval // Valid interval }

theorem exponent_mask_value (word : Std.U64) :
    (word &&& 9218868437227405312#u64).val = Word.exponent word * 2 ^ 52 := by
  simp only [UScalar.val_and]
  change word.val &&& 9218868437227405312 = Word.exponent word * 2 ^ 52
  have quotient : (word.val &&& 9218868437227405312) / 2 ^ 52 = Word.exponent word := by
    rw [Nat.and_div_two_pow]
    change word.val / 2 ^ 52 &&& (2 ^ 11 - 1) = Word.exponent word
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have remainder : (word.val &&& 9218868437227405312) % 2 ^ 52 = 0 := by
    rw [Nat.and_mod_two_pow]
    change word.val % 2 ^ 52 &&& 0 = 0
    exact Nat.and_zero _
  have split := Nat.mod_add_div (word.val &&& 9218868437227405312) (2 ^ 52)
  omega

theorem positive_finite (value : F64) (positive : PositiveFinite value) : Finite value := by
  have remainder := Nat.mod_le (value.bits.val / 2 ^ 52) (2 ^ 11)
  unfold Finite Word.exponent
  unfold PositiveFinite at positive
  omega

theorem horizon_new (target : F64) :
    horizon.Horizon.new target = ok (if Finite target then some target else none) := by
  have mask := exponent_mask_value target.bits
  have bound := Word.exponent_bound target.bits
  have nonfinite : target.bits &&& 9218868437227405312#u64 = 9218868437227405312#u64 ↔
      ¬Finite target := by
    unfold Finite
    scalar_tac
  simp only [horizon.Horizon.new, core.f64.F64.to_bits, bind_tc_ok,
    horizon.INFINITY_BITS, lift, nonfinite]
  split_ifs <;> simp_all

theorem horizon_success (target returned : F64) :
    horizon.Horizon.new target = ok (some returned) ↔ Finite returned ∧ returned = target := by
  rw [horizon_new]
  split_ifs with finite
  · simp only [Result.ok.injEq, Option.some.injEq]
    constructor
    · intro same; subst returned; exact ⟨finite, rfl⟩
    · rintro ⟨_, same⟩; exact same.symm
  · constructor
    · intro impossible; cases impossible
    · rintro ⟨valid, rfl⟩; exact False.elim (finite valid)

theorem horizon_value (target : horizon.Horizon) : horizon.Horizon.value target = ok target := rfl

theorem admit_spec (target duration : F64) :
    interval.DelayInterval.admit target duration =
      ok (if Finite target ∧ PositiveFinite duration
          then .Ok ⟨target, duration⟩ else .Err HybridError.Time) := by
  have zero : duration.bits = 0#u64 ↔ duration.bits.val = 0 := by scalar_tac
  simp only [interval.DelayInterval.admit, horizon_new]
  by_cases finite : Finite target
  · simp only [if_pos finite, bind_tc_ok, core.f64.F64.to_bits, horizon.INFINITY_BITS, zero, horizon_value]
    split_ifs <;> simp_all [PositiveFinite]
    omega
  · simp only [bind_tc_ok, false_and, finite, if_false]

theorem admit_success (target duration : F64) (returned : interval.DelayInterval) :
    interval.DelayInterval.admit target duration = ok (.Ok returned) ↔
      Valid returned ∧ returned.target_time = target ∧ returned.duration = duration := by
  rw [admit_spec]
  split_ifs with admitted
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq]
    constructor
    · intro actual
      subst returned
      exact ⟨admitted, rfl, rfl⟩
    · rintro ⟨_, target_eq, duration_eq⟩
      cases returned
      simp_all
  · constructor
    · simp
    · rintro ⟨valid, target_eq, duration_eq⟩
      exact False.elim (admitted (by simpa [Valid, target_eq, duration_eq] using valid))

theorem admit_refusal (target duration : F64) (error : HybridError) :
    interval.DelayInterval.admit target duration = ok (.Err error) ↔
      ¬(Finite target ∧ PositiveFinite duration) ∧ error = .Time := by
  rw [admit_spec]
  split_ifs <;> simp_all [eq_comm]

noncomputable def construct (target duration : F64) :
    ResultModel.Dependent.Computation AdmittedInterval HybridError :=
  ResultModel.Dependent.certify Valid (interval.DelayInterval.admit target duration)
    (fun returned actual => ((admit_success target duration returned).mp actual).1)

theorem construct_erases (target duration : F64) :
    ResultModel.Dependent.chain (construct target duration) (fun value => ok (.Ok value.val)) =
      interval.DelayInterval.admit target duration :=
  ResultModel.Dependent.certify_erases _ _ _

theorem target_time_spec (value : AdmittedInterval) :
    interval.DelayInterval.impl.target_time value.val = ok value.val.target_time := rfl

theorem duration_spec (value : AdmittedInterval) :
    interval.DelayInterval.impl.duration value.val = ok value.val.duration := rfl

end Navier.SourceProofs.Interval

/-- info: 'Navier.SourceProofs.Interval.exponent_mask_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.exponent_mask_value

/-- info: 'Navier.SourceProofs.Interval.positive_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.positive_finite

/-- info: 'Navier.SourceProofs.Interval.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.admit_spec

/-- info: 'Navier.SourceProofs.Interval.admit_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.admit_success

/-- info: 'Navier.SourceProofs.Interval.admit_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.admit_refusal

/-- info: 'Navier.SourceProofs.Interval.construct_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.construct_erases

/-- info: 'Navier.SourceProofs.Interval.target_time_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.target_time_spec

/-- info: 'Navier.SourceProofs.Interval.duration_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.duration_spec

/-- info: 'Navier.SourceProofs.Interval.horizon_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.horizon_new

/-- info: 'Navier.SourceProofs.Interval.horizon_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.horizon_success

/-- info: 'Navier.SourceProofs.Interval.horizon_value' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Interval.horizon_value
