import Navier.RadauClockDiscrepancyCapture.Funs
import Navier.RadauClockDiscrepancyCapture.Arithmetic
import Navier.PeriodicPatchTractionSource.SharedArithmetic

/-! Trace the original three native words through the decoded signed row and
the explicitly modeled diagnostic read. -/

namespace Navier.RadauClockDiscrepancyCapture

open Aeneas Aeneas.Std Result
open NavierRadauClockDiscrepancyCapture (DiscrepancyOperations F64)
open NavierRadauClockDiscrepancyCapture.cartesian.clock
  (ClockError Discrepancy ONE_BINARY64 difference term)
open NavierArithmeticSource.reference.triple (Term Row evaluate)
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.MomentumAssembly (tripleTerm)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

noncomputable section

abbrev FiniteWord (word : F64) : Prop := Word.exponent word.bits < 2047

/-- Word-level meaning for the three opaque native operations used in
admission. The diagnostic read stays an observed result of its native call. -/
structure WordLaws (operations : DiscrepancyOperations) : Prop where
  isFinite : ∀ word, operations.isFinite word = ok (decide (FiniteWord word))
  divisorWord : ∀ d, ValidDivisor d → operations.divisorWord d = ok (factorWord d)
  negativeLimit : ∀ word, FiniteWord word →
    operations.negativeLimit word = ok (decide (rationalWord word.bits < 0))

abbrev InputsAdmitted (timestamp source dt : F64) (d : U64) : Prop :=
  FiniteWord timestamp ∧ FiniteWord source ∧ FiniteWord dt ∧ ValidDivisor d

theorem one_bits : ONE_BINARY64 = oneWord := by
  change ONE_BINARY64 = NavierArithmeticSource.reference.momentum.ONE
  rw [ONE_BINARY64, Navier.SourceProofs.Arithmetic.MomentumAssembly.one_bits]

theorem term_call (value : F64) (factor : U64) (subtract : Bool) :
    term value factor subtract = ok (tripleTerm subtract value.bits factor oneWord) := by
  unfold term
  rw [one_bits]
  rfl

/-- The actual signed row, zero check and diagnostic call, with the original
typed refusal if either arithmetic or the read fails. -/
def finishDifference (operations : DiscrepancyOperations) (terms : Array Term 3#usize) (d : U64) :
    Result (core.result.Result Discrepancy ClockError) := do
  let result ← evaluate terms.to_slice
  match result with
  | .Err error => ok (.Err (.Exact error))
  | .Ok row => do
    let zero ← NavierArithmeticSource.reference.Register.is_zero row.numerator
    let reading ← operations.read row.negative row.numerator d
    match reading with
    | .Err error => ok (.Err error)
    | .Ok reading => ok (.Ok ⟨terms, d, row.negative, !zero, reading⟩)

/-- The actual native guards admit exactly the three finite input words and
the two supported divisors. -/
theorem difference_call (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) :
    difference operations timestamp source dt d =
      if InputsAdmitted timestamp source dt d then
        finishDifference operations (differenceTerms timestamp.bits source.bits dt.bits d) d
      else ok (.Err .Arithmetic) := by
  by_cases admitted : InputsAdmitted timestamp source dt d
  · rw [if_pos admitted]
    obtain ⟨finiteT, finiteS, finiteDt, valid⟩ := admitted
    have factor := words.divisorWord d valid
    rcases valid with one | three <;> subst d <;>
      simp [difference, words.isFinite, finiteT, finiteS, finiteDt, factor,
        show ((3#u64 : U64) != 1#u64) = true from rfl, term_call, one_bits, lift, differenceTerms]
    all_goals
      unfold finishDifference
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro result _
      cases result with
      | Err error => rfl
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          NavierRadauClockDiscrepancyCapture.reference.triple.Row.impl.negative,
          NavierRadauClockDiscrepancyCapture.reference.triple.Row.impl.numerator]
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro zero _
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro reading _
        cases zero <;> cases reading <;> rfl
  · rw [if_neg admitted]
    by_cases finiteT : FiniteWord timestamp <;>
      by_cases finiteS : FiniteWord source <;>
      by_cases finiteDt : FiniteWord dt
    all_goals first
      | solve
          | simp [difference, words.isFinite, finiteT, finiteS, finiteDt]
      | have invalid : ¬ValidDivisor d := fun h => admitted ⟨finiteT, finiteS, finiteDt, h⟩
        have notOne : d ≠ 1#u64 := fun h => invalid (.inl h)
        have notThree : d ≠ 3#u64 := fun h => invalid (.inr h)
        simp [difference, words.isFinite, finiteT, finiteS, finiteDt, notOne, notThree]

/-- A successful stored discrepancy retains the exact selected row and
the readout from its original magnitude, independently of its rounded bits. -/
structure DifferenceReturned (operations : DiscrepancyOperations)
    (timestamp source dt : F64) (d : U64) (returned : Discrepancy) : Prop where
  admitted : InputsAdmitted timestamp source dt d
  terms : returned.terms = differenceTerms timestamp.bits source.bits dt.bits d
  divisor : returned.divisor = d
  negative : returned.negative = decide (seconds timestamp.bits source.bits dt.bits d < 0)
  nonzero : returned.nonzero = decide (seconds timestamp.bits source.bits dt.bits d ≠ 0)
  readout : ∃ row, evaluate returned.terms.to_slice = ok (.Ok row) ∧
    operations.read row.negative row.numerator d = ok (.Ok returned.reading)

theorem difference_successful (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) (returned : Discrepancy)
    (actual : difference operations timestamp source dt d = ok (.Ok returned)) :
    DifferenceReturned operations timestamp source dt d returned := by
  rw [difference_call operations words] at actual
  by_cases admitted : InputsAdmitted timestamp source dt d
  · rw [if_pos admitted] at actual
    unfold finishDifference at actual
    obtain ⟨status, called, rest⟩ := bind_success (evaluate _) _ _ actual
    cases status with
    | Err error => cases rest
    | Ok row =>
      obtain ⟨zero, tested, rest⟩ := bind_success (NavierArithmeticSource.reference.Register.is_zero row.numerator) _ _ rest
      obtain ⟨read, readout, rest⟩ := bind_success (operations.read row.negative row.numerator d) _ _ rest
      cases read with
      | Err error => cases rest
      | Ok value =>
        cases rest
        have flags := row_flags _ row called
        have scale := difference_term_sum timestamp.bits source.bits dt.bits d admitted.2.2.2
        rw [scale] at flags
        have positive := divisor_positive d admitted.2.2.2
        have sign : (d.val : ℚ) * seconds timestamp.bits source.bits dt.bits d < 0 ↔
            seconds timestamp.bits source.bits dt.bits d < 0 := by
          simpa only [mul_zero] using
            (mul_lt_mul_iff_of_pos_left positive : (d.val : ℚ) * seconds timestamp.bits source.bits dt.bits d <
              (d.val : ℚ) * 0 ↔ seconds timestamp.bits source.bits dt.bits d < 0)
        have nonzeroTest : zero = decide (seconds timestamp.bits source.bits dt.bits d = 0) := by
          rw [tested] at flags
          simpa only [Result.ok.injEq, mul_eq_zero, positive.ne', false_or] using flags.2
        refine ⟨admitted, rfl, rfl, flags.1.trans ?_, ?_, row, called, readout⟩
        · exact Bool.decide_congr sign
        · rw [nonzeroTest]
          by_cases zero : seconds timestamp.bits source.bits dt.bits d = 0 <;> simp [zero]
  · rw [if_neg admitted] at actual
    cases actual

/-- An ordinary refusal of the diagnostic read is propagated before a clock
discrepancy is returned. -/
theorem diagnostic_read_refused (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) (admitted : InputsAdmitted timestamp source dt d)
    (row : Row) (called : evaluate (differenceTerms timestamp.bits source.bits dt.bits d).to_slice = ok (.Ok row))
    (error : ClockError) (refused : operations.read row.negative row.numerator d = ok (.Err error)) :
    difference operations timestamp source dt d = ok (.Err error) := by
  rw [difference_call operations words, if_pos admitted, finishDifference, called, bind_tc_ok]
  have zero := (row_flags _ row called).2
  simp only [zero, bind_tc_ok, refused]

end
end Navier.RadauClockDiscrepancyCapture

/-- info: 'Navier.RadauClockDiscrepancyCapture.difference_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.difference_call

/-- info: 'Navier.RadauClockDiscrepancyCapture.difference_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.difference_successful

/-- info: 'Navier.RadauClockDiscrepancyCapture.diagnostic_read_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.diagnostic_read_refused
