import Navier.Arithmetic.WordDivision
import Navier.Tolerance

/-! The generated division returns the Euclidean quotient and remainder. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Accumulation (value_set_weight)
open Navier.SourceProofs.Tolerance (value_repeat_zero)

namespace Navier.SourceProofs.Arithmetic

theorem div_rem_loop_spec {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor) :
    reference.Register.div_rem_loop numerator divisor (Array.repeat N 0#u64)
      ⟨Array.repeat N 0#u64⟩ N ⦃ returned =>
      denote numerator = value returned.1.val N.val * denote divisor + denote returned.2 ∧
      denote returned.2 < denote divisor ⦄ := by
  unfold reference.Register.div_rem_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, word) => word.val)
    (inv := fun (quotient, remainder, word) => word.val ≤ N.val ∧
      denote remainder < denote divisor ∧ value quotient.val word.val = 0 ∧
      denote numerator = value quotient.val N.val * denote divisor +
        denote remainder * radix ^ word.val + value numerator.limbs.val word.val)
    (post := fun returned =>
      denote numerator = value returned.1.val N.val * denote divisor + denote returned.2 ∧
      denote returned.2 < denote divisor)
    (body := fun (quotient, remainder, word) =>
      reference.Register.div_rem_loop.body numerator divisor quotient remainder word)
    (x := (Array.repeat N 0#u64, ⟨Array.repeat N 0#u64⟩, N))
  · rintro ⟨quotient, remainder, word⟩ ⟨bound, remainder_bound, clear, arithmetic⟩
    dsimp only
    by_cases empty : word = 0#usize
    · subst word
      unfold reference.Register.div_rem_loop.body
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · change denote numerator = value quotient.val N.val * denote divisor +
          denote remainder * radix ^ 0 + value numerator.limbs.val 0 at arithmetic
        simpa only [pow_zero, Nat.mul_one, value_zero, Nat.add_zero] using arithmetic
      · exact remainder_bound
    · have remaining : 0 < word.val := by scalar_tac
      obtain ⟨previous, decremented, previous_value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := word) (y := 1#usize) (by scalar_tac))
      have successor : word.val = previous.val + 1 := by scalar_tac
      have inside : previous.val < N.val := by omega
      obtain ⟨input, read, input_value⟩ := spec_imp_exists
        (Array.index_usize_spec numerator.limbs previous (by simpa using inside))
      have digit : numerator.limbs.val[previous.val]!.val = input.val := by
        have within : previous.val < numerator.limbs.val.length := by simpa using inside
        simp only [getElem!_pos numerator.limbs.val previous.val within, input_value]
      obtain ⟨⟨output, next_remainder⟩, divided, equation, reduced⟩ := spec_imp_exists
        (divide_word_spec remainder input divisor remainder_bound)
      dsimp only at equation reduced
      obtain ⟨next_quotient, updated, exact_update⟩ := spec_imp_exists
        (Array.update_spec quotient previous output (by simpa using inside))
      subst next_quotient
      have flag : (word != 0#usize) = true := by simp [empty]
      have body : reference.Register.div_rem_loop.body numerator divisor quotient remainder word =
          ok (.cont (quotient.set previous output, next_remainder, previous)) := by
        unfold reference.Register.div_rem_loop.body
        rw [flag, if_pos rfl, decremented, bind_tc_ok, read, bind_tc_ok, divided, bind_tc_ok]
        simp! only [updated, bind_tc_ok]
      rw [body]
      simp only [spec_ok]
      have clear_before := (value_zero_iff quotient.val word.val).mp clear
      have old_digit : quotient.val[previous.val]!.val = 0 := clear_before previous.val (by omega)
      have next_clear : value quotient.val previous.val = 0 :=
        (value_zero_iff _ _).mpr (fun index earlier => clear_before index (by omega))
      refine ⟨⟨by omega, reduced, ?_, ?_⟩, by omega⟩
      · rw [value_set_prefix _ _ _ _ (Nat.le_refl _)]
        exact next_clear
      · have weight := value_set_weight quotient previous output N.val inside (Nat.le_refl _)
        rw [old_digit, zero_mul, Nat.add_zero] at weight
        rw [weight]
        rw [successor, value_succ, digit, pow_succ] at arithmetic
        have scaled := congrArg (fun n => n * radix ^ previous.val) equation
        nlinarith only [arithmetic, scaled]
  · have zero := value_repeat_zero (N := N) N.val (Nat.le_refl _)
    simp only [denote, zero, Nat.zero_mul, Nat.zero_add, le_refl, and_true]
    exact ⟨trivial, positive⟩

theorem div_rem_spec {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor) :
    reference.Register.div_rem numerator divisor ⦃ returned =>
      denote numerator = denote returned.quotient * denote divisor + denote returned.remainder ∧
      denote returned.remainder < denote divisor ⦄ := by
  obtain ⟨⟨quotient, remainder⟩, called, equation, reduced⟩ := spec_imp_exists
    (div_rem_loop_spec numerator divisor positive)
  unfold reference.Register.div_rem
  simp! only [called, bind_tc_ok, spec_ok]
  exact ⟨equation, reduced⟩

theorem div_rem_ordinary {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor) :
    ∃ returned, reference.Register.div_rem numerator divisor = ok returned ∧
      denote numerator = denote returned.quotient * denote divisor + denote returned.remainder ∧
      denote returned.remainder < denote divisor :=
  spec_imp_exists (div_rem_spec numerator divisor positive)

theorem division_parts {N : Std.Usize} (division : reference.Division N) :
    reference.Division.into_parts division = ok (division.quotient, division.remainder) := rfl

theorem division_quotient {N : Std.Usize} (division : reference.Division N) :
    reference.Division.impl.quotient division = ok division.quotient := rfl

theorem division_remainder {N : Std.Usize} (division : reference.Division N) :
    reference.Division.impl.remainder division = ok division.remainder := rfl

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.div_rem_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.div_rem_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.div_rem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.div_rem_spec

/-- info: 'Navier.SourceProofs.Arithmetic.div_rem_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.div_rem_ordinary

/-- info: 'Navier.SourceProofs.Arithmetic.division_parts' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.division_parts

/-- info: 'Navier.SourceProofs.Arithmetic.division_quotient' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.division_quotient

/-- info: 'Navier.SourceProofs.Arithmetic.division_remainder' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.division_remainder
