import Navier.RadauClockDiscrepancyCapture.Difference

/-! The exact native magnitude comparison uses the retained row sign and
the original limit word. -/

namespace Navier.RadauClockDiscrepancyCapture

open Aeneas Aeneas.Std Result
open NavierRadauClockDiscrepancyCapture (DiscrepancyOperations F64)
open NavierRadauClockDiscrepancyCapture.cartesian.clock
  (ClockError Discrepancy orient_term term)
open NavierRadauClockDiscrepancyCapture.cartesian.clock.Discrepancy (exceeds)
open NavierArithmeticSource.reference.triple (Term evaluate)
open Navier.SourceProofs.Arithmetic.MomentumAssembly (tripleTerm)
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.TripleAdmission (InputAdmitted rawAt)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev LimitAdmitted (limit : F64) : Prop :=
  FiniteWord limit ∧ 0 ≤ rationalWord limit.bits

private theorem first_slot (t s dt : U64) (d : U64) :
    Array.index_usize (differenceTerms t s dt d) 0#usize =
      ok (tripleTerm false t (factorWord d) oneWord) := rfl

private theorem second_slot (t s dt : U64) (d : U64) :
    Array.index_usize (differenceTerms t s dt d) 1#usize =
      ok (tripleTerm true s (factorWord d) oneWord) := rfl

private theorem last_slot (t s dt : U64) (d : U64) :
    Array.index_usize (differenceTerms t s dt d) 2#usize =
      ok (tripleTerm true dt oneWord oneWord) := rfl

private theorem orient_positive (value factor : U64) (negative : Bool) :
    orient_term (tripleTerm false value factor oneWord) negative =
      ok (tripleTerm negative value factor oneWord) := by cases negative <;> rfl

private theorem orient_negative (value factor : U64) (negative : Bool) :
    orient_term (tripleTerm true value factor oneWord) negative =
      ok (tripleTerm (!negative) value factor oneWord) := by cases negative <;> rfl

def finishLimit (terms : Array Term 4#usize) : Result (core.result.Result Bool ClockError) := do
  let result ← evaluate terms.to_slice
  match result with
  | .Err error => ok (.Err (.Exact error))
  | .Ok row =>
    if row.negative then ok (.Ok false)
    else do
      let zero ← NavierArithmeticSource.reference.Register.is_zero row.numerator
      ok (.Ok (!zero))

/-- The emitted source uses exactly the retained triple slots in order,
orients each original sign, and appends the original limit word. -/
theorem exceeds_call (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) (exactClock : Discrepancy)
    (built : DifferenceReturned operations timestamp source dt d exactClock) (limit : F64) :
    exceeds operations exactClock limit =
      if LimitAdmitted limit then
        finishLimit (limitTerms timestamp.bits source.bits dt.bits d limit.bits exactClock.negative)
      else ok (.Err .Arithmetic) := by
  by_cases finite : FiniteWord limit
  · by_cases below : rationalWord limit.bits < 0
    · simp [exceeds, words.isFinite, finite, words.negativeLimit limit finite,
        below, not_le_of_gt below]
    · have passed : LimitAdmitted limit := ⟨finite, le_of_not_gt below⟩
      rw [if_pos passed]
      have factor := words.divisorWord d built.admitted.2.2.2
      simp [exceeds, words.isFinite, finite, words.negativeLimit limit finite, below,
        built.terms, built.divisor, first_slot, second_slot, last_slot, orient_positive, orient_negative,
        factor, term_call, lift, limitTerms]
      unfold finishLimit
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro returned _
      cases returned with
      | Err error => rfl
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          NavierRadauClockDiscrepancyCapture.reference.triple.Row.impl.negative,
          NavierRadauClockDiscrepancyCapture.reference.triple.Row.impl.numerator]
  · simp [exceeds, words.isFinite, finite]

theorem reading_irrelevant (operations : DiscrepancyOperations)
    (exactClock : Discrepancy) (reading limit : F64) :
    exceeds operations {exactClock with reading := reading} limit = exceeds operations exactClock limit := rfl

private theorem limit_positive (terms : Array Term 4#usize) (passed : Bool)
    (actual : finishLimit terms = ok (.Ok passed)) :
    passed = decide (0 < termSum terms.to_slice) := by
  unfold finishLimit at actual
  obtain ⟨status, called, rest⟩ := bind_success (evaluate terms.to_slice) _ _ actual
  cases status with
  | Err error => cases rest
  | Ok row =>
    have flags := row_flags _ row called
    have viewed :
        (if row.negative then ok (.Ok false) else do
          let zero ← NavierArithmeticSource.reference.Register.is_zero row.numerator
          ok (.Ok (!zero)) : Result (core.result.Result Bool ClockError)) =
          (ok (.Ok (!row.negative && !decide (termSum terms.to_slice = 0))) :
            Result (core.result.Result Bool ClockError)) := by
      rw [flags.2]
      cases row.negative <;> rfl
    change (if row.negative then ok (.Ok false) else do
      let zero ← NavierArithmeticSource.reference.Register.is_zero row.numerator
      ok (.Ok (!zero)) : Result (core.result.Result Bool ClockError)) = ok (.Ok passed) at rest
    rw [viewed] at rest
    have bits := core.result.Result.Ok.inj (Result.ok.inj rest)
    exact bits.symm.trans (by rw [flags.1]; exact flags_strictly_positive _)

/-- A completed native comparison gives the exact inclusive admissible
magnitude, even when the diagnostic readout rounded to signed zero. -/
theorem exceeds_successful (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) (exactClock : Discrepancy)
    (built : DifferenceReturned operations timestamp source dt d exactClock)
    (limit : F64) (passed : Bool) (actual : exceeds operations exactClock limit = ok (.Ok passed)) :
    LimitAdmitted limit ∧
      (passed = true ↔ rationalWord limit.bits < |seconds timestamp.bits source.bits dt.bits d|) ∧
      (passed = false ↔ |seconds timestamp.bits source.bits dt.bits d| ≤ rationalWord limit.bits) := by
  rw [exceeds_call operations words timestamp source dt d exactClock built limit] at actual
  by_cases admitted : LimitAdmitted limit
  · rw [if_pos admitted] at actual
    have flag := limit_positive _ passed actual
    have scaled := limit_term_sum timestamp.bits source.bits dt.bits d limit.bits
      built.admitted.2.2.2 exactClock.negative built.negative
    rw [scaled] at flag
    have positive := divisor_positive d built.admitted.2.2.2
    rw [Bool.decide_congr ((mul_pos_iff_of_pos_left positive).trans sub_pos)] at flag
    exact ⟨admitted, by simp [flag], by simp [flag, not_lt]⟩
  · rw [if_neg admitted] at actual
    cases actual

private theorem factor_finite (d : U64) (valid : ValidDivisor d) : Word.exponent (factorWord d) < 2047 := by
  rcases valid with rfl | rfl
  · simpa [factorWord] using Navier.SourceProofs.Arithmetic.MomentumAssembly.one_finite
  · exact (by decide : Word.exponent threeWord < 2047)

private theorem limit_terms_admitted (timestamp source dt : F64) (d : U64)
    (clock : InputsAdmitted timestamp source dt d) (limit : F64) (admitted : LimitAdmitted limit)
    (negative : Bool) :
    InputAdmitted (limitTerms timestamp.bits source.bits dt.bits d limit.bits negative).to_slice := by
  let terms := (limitTerms timestamp.bits source.bits dt.bits d limit.bits negative).to_slice
  refine ⟨by simp [limitTerms, Std.Array.make, Std.Array.to_slice], ?_⟩
  intro index _
  let current := rawAt terms index
  change Navier.SourceProofs.Arithmetic.TripleAdmission.RawFinite current
  have member : current ∈ terms.val := List.getElem_mem (l := terms.val) index.isLt
  simp only [terms, limitTerms, Std.Array.to_slice, Std.Array.make, List.mem_cons, List.not_mem_nil,
    or_false] at member
  have one := Navier.SourceProofs.Arithmetic.MomentumAssembly.one_finite
  have factor := factor_finite d clock.2.2.2
  rcases member with slot | slot | slot | slot <;> rw [slot]
  · exact ⟨clock.1, factor, one⟩
  · exact ⟨clock.2.1, factor, one⟩
  · exact ⟨clock.2.2.1, one, one⟩
  · exact ⟨admitted.1, factor, one⟩

/-- Once an actual discrepancy exists, a finite nonnegative limit completes
the exact four-term evaluation and its Boolean decision. -/
theorem exceeds_total (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) (exactClock : Discrepancy)
    (built : DifferenceReturned operations timestamp source dt d exactClock)
    (limit : F64) (admitted : LimitAdmitted limit) :
    ∃ passed, exceeds operations exactClock limit = ok (.Ok passed) := by
  rw [exceeds_call operations words timestamp source dt d exactClock built limit, if_pos admitted]
  obtain ⟨row, called, _⟩ := Navier.SourceProofs.Arithmetic.TripleRow.evaluate_admitted _
    (limit_terms_admitted timestamp source dt d built.admitted limit admitted exactClock.negative)
  rw [finishLimit, called, bind_tc_ok]
  have zero := (row_flags _ row called).2
  cases negative : row.negative
  · refine ⟨!decide (termSum
      (limitTerms timestamp.bits source.bits dt.bits d limit.bits exactClock.negative).to_slice = 0), ?_⟩
    simp [negative, zero]
  · exact ⟨false, by simp [negative]⟩

end
end Navier.RadauClockDiscrepancyCapture

/-- info: 'Navier.RadauClockDiscrepancyCapture.exceeds_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.exceeds_call

/-- info: 'Navier.RadauClockDiscrepancyCapture.reading_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.reading_irrelevant

/-- info: 'Navier.RadauClockDiscrepancyCapture.exceeds_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.exceeds_successful

/-- info: 'Navier.RadauClockDiscrepancyCapture.exceeds_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.exceeds_total
