import Navier.Arithmetic.EndpointMeaning
import Navier.Tolerance

/-! Exact absolute limits for the stored endpoint certificate. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.transport.periodic.audit.affine reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.SourceProofs.Arithmetic.EndpointLimits

set_option exponentiation.threshold 16384

def Valid (limit : EndpointLimit) : Prop := Word.Decoded limit.bits limit.decoded

noncomputable def realLimit (limit : EndpointLimit) : ℝ := (Word.magnitude limit.bits : ℝ) / 2 ^ 1074

theorem from_bits_spec (word : Std.U64) :
    EndpointLimit.from_bits word ⦃ returned =>
      match returned with
      | .Ok limit => limit.bits = word ∧ Valid limit
      | .Err .Nonfinite => Word.exponent word = 2047
      | .Err .Negative => Word.exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
          (Word.exponent word ≠ 0 ∨ Word.fraction word ≠ 0) ⦄ := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← FiniteDecoding.decoder_shared] at called
  unfold EndpointLimit.from_bits
  rw [called, bind_tc_ok]
  cases result with
  | Ok value => exact ⟨rfl, classified⟩
  | Err error => cases error <;> exact classified

theorem threshold_spec (limit : EndpointLimit) (valid : Valid limit) :
    EndpointLimit.threshold limit ⦃ threshold =>
      denote threshold = Word.magnitude limit.bits * 2 ^ 3223 ⦄ := by
  have shift_bound := valid.2.2.2
  obtain ⟨shift, shifted, shift_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := limit.decoded.shift) (y := 3223#usize) (by scalar_tac))
  have shift_nat : shift.val = limit.decoded.shift.val + 3223 := by scalar_tac
  obtain ⟨first, divided, first_value⟩ := spec_imp_exists
    (Std.Usize.div_spec shift (y := 64#usize) (by decide))
  obtain ⟨offset, remainder, offset_value⟩ := spec_imp_exists
    (Std.Usize.rem_spec shift (y := 64#usize) (by decide))
  have first_nat : first.val = shift.val / 64 := by simpa using first_value
  have offset_nat : offset.val = shift.val % 64 := by simpa using offset_value
  have offset_bound : offset.val < 64 := by omega
  have decomposed : 64 * first.val + offset.val = shift.val := by omega
  obtain ⟨high, high_call, high_nat⟩ : ∃ high : Std.U64,
      (if offset = 0#usize then ok 0#u64 else do
        let inverse ← 64#usize - offset
        limit.decoded.significand >>> inverse) = ok high ∧
      high.val = limit.decoded.significand.val / 2 ^ (64 - offset.val) := by
    by_cases zero : offset = 0#usize
    · refine ⟨0#u64, by simp [zero], ?_⟩
      rw [zero]
      change 0 = limit.decoded.significand.val / 2 ^ 64
      exact (Nat.div_eq_of_lt limit.decoded.significand.bv.isLt).symm
    · have positive : 0 < offset.val := by scalar_tac
      obtain ⟨inverse, inverse_call, inverse_value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := 64#usize) (y := offset) (by scalar_tac))
      have inverse_nat : inverse.val = 64 - offset.val := by scalar_tac
      obtain ⟨high, high_call, high_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftRight_spec limit.decoded.significand inverse (by omega))
      refine ⟨high, by simp only [if_neg zero, inverse_call, bind_tc_ok, high_call], ?_⟩
      simpa [Nat.shiftRight_eq_div_pow, inverse_nat] using high_value
  obtain ⟨low, low_call, low_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftLeft_spec limit.decoded.significand offset offset_bound)
  have low_nat : low.val = (limit.decoded.significand.val * 2 ^ offset.val) % radix := by
    simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
  have first_bound : first.val < (132#usize : Std.Usize).val := by scalar_tac
  obtain ⟨lower, lower_call, lower_eq⟩ := spec_imp_exists
    (Array.update_spec (Array.repeat 132#usize 0#u64) first low first_bound)
  subst lower
  obtain ⟨second, advanced, second_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
  have second_nat : second.val = first.val + 1 := by scalar_tac
  have second_bound : second.val < (132#usize : Std.Usize).val := by scalar_tac
  obtain ⟨upper, upper_call, upper_eq⟩ := spec_imp_exists
    (Array.update_spec ((Array.repeat 132#usize 0#u64).set first low) second high (by simpa using second_bound))
  subst upper
  unfold EndpointLimit.threshold
  simp! only [binary64.Nonnegative.parts, bind_tc_ok, shifted, divided, remainder,
    high_call, low_call, lower_call, advanced, upper_call, spec_ok]
  change value _ 132 = _
  have assembled := Tolerance.two_limb_value first second low high first_bound second_bound (by omega)
  have exact_value : low.val * radix ^ first.val + high.val * radix ^ second.val =
      Word.magnitude limit.bits * 2 ^ 3223 := by
    rw [low_nat, high_nat, second_nat, Word.scaled_limb_split _ _ _ (by omega), decomposed,
      shift_nat, pow_add, ← Nat.mul_assoc, valid.2.1]
  exact assembled.trans exact_value

theorem assess_spec (bound : EndpointBound) (limit : EndpointLimit) (valid : Valid limit) :
    EndpointBound.assess bound limit ⦃ assessment =>
      assessment.bound = bound ∧ assessment.limit = limit ∧
      (assessment.conclusion = .WithinLimit ↔
        denote bound.numerator ≤ Word.magnitude limit.bits * 2 ^ 3223) ∧
      (assessment.conclusion = .Inconclusive ↔
        Word.magnitude limit.bits * 2 ^ 3223 < denote bound.numerator) ⦄ := by
  obtain ⟨threshold, built, exact_value⟩ := spec_imp_exists (threshold_spec limit valid)
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (Arithmetic.compare_spec bound.numerator threshold)
  change Ordered (denote bound.numerator) (denote threshold) order at ordered
  rw [exact_value] at ordered
  unfold EndpointBound.assess reference.transport.periodic.audit.affine.time.endpoint.limit.assess
  rw [built, bind_tc_ok, compared, bind_tc_ok]
  cases order <;> simp_all [Ordered]
  omega

theorem accessors (limit : EndpointLimit) (assessment : EndpointAssessment) :
    EndpointLimit.to_bits limit = ok limit.bits ∧
    EndpointAssessment.impl.bound assessment = ok assessment.bound ∧
    EndpointAssessment.impl.limit assessment = ok assessment.limit ∧
    EndpointAssessment.impl.conclusion assessment = ok assessment.conclusion := ⟨rfl, rfl, rfl, rfl⟩

theorem within_real (bound : EndpointBound) (limit : EndpointLimit) (valid : Valid limit)
    (assessment : EndpointAssessment) (called : EndpointBound.assess bound limit = ok assessment)
    (within : assessment.conclusion = .WithinLimit) :
    (denote bound.numerator : ℝ) / 2 ^ 4297 ≤ realLimit limit := by
  have assessed := assess_spec bound limit valid
  simp only [called, spec_ok] at assessed
  have natural := assessed.2.2.1.mp within
  have real_bound : (denote bound.numerator : ℝ) ≤
      (Word.magnitude limit.bits : ℝ) * 2 ^ 3223 := by exact_mod_cast natural
  have scale : (2 : ℝ) ^ 4297 = (2 : ℝ) ^ 3223 * (2 : ℝ) ^ 1074 := by rw [← pow_add]
  unfold realLimit
  rw [scale, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr real_bound) (by positivity)

theorem successful_error (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model)
    (initialBudget budget next : reference.rhs.AuditBudget)
    (rounded : reference.transport.periodic.audit.AuditedDerivative) (residual : AffineResidual)
    (word : Std.U64) (duration : reference.duration.Duration) (bound : AffineBound)
    (candidate : Slice Std.U64) (endpointBudget endpointNext : EndpointBudget) (report : EndpointBound)
    (limitWord : Std.U64) (limit : EndpointLimit) (assessment : EndpointAssessment)
    (assembled : reference.transport.periodic.Periodic.evaluate_audited model initialBudget = ok (.Ok rounded, budget))
    (audited : reference.transport.periodic.audit.Audit.affine rounded.audit budget = ok (.Ok residual, next))
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (scaled : AffineResidual.bound residual duration = ok bound)
    (endpoint : AffineBound.audit_endpoint bound candidate endpointBudget = ok (.Ok report, endpointNext))
    (admitted_limit : EndpointLimit.from_bits limitWord = ok (.Ok limit))
    (assessed : EndpointBound.assess report limit = ok assessment)
    (within : assessment.conclusion = .WithinLimit) :
    let words := PeriodicAudit.inputWords model rounded.values
    ∃ admitted : RhsAudit.InputAdmitted words,
      assessment.bound = report ∧ assessment.limit.bits = limitWord ∧
      assessment.bound.audit = rounded.audit ∧ assessment.bound.duration.bits = word ∧
      assessment.bound.candidate = candidate ∧
      next.remaining.val + 2 = initialBudget.remaining.val ∧
      endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
      EndpointAudit.Report bound words candidate report ∧
      Navier.Endpoint.distance (RhsAudit.storedField candidate words.source.val.length)
        ((RhsAudit.inputRing words admitted).endpoint (AffineTime.elapsed duration)
          (RhsAudit.storedField words.source words.source.val.length)) ≤ realLimit assessment.limit := by
  have checked_limit := from_bits_spec limitWord
  simp only [admitted_limit, spec_ok] at checked_limit
  have checked := assess_spec report limit checked_limit.2
  simp only [assessed, spec_ok] at checked
  obtain ⟨admitted, audit, time, retained, debit, endpoint_debit, report_checked, error⟩ :=
    EndpointAudit.successful_error model valid initialBudget budget next rounded residual word duration bound
      candidate endpointBudget endpointNext report assembled audited admitted_time scaled endpoint
  refine ⟨admitted, checked.1, checked.2.1 ▸ checked_limit.1, checked.1 ▸ audit,
    checked.1 ▸ time, checked.1 ▸ retained, debit, endpoint_debit, report_checked, ?_⟩
  rw [checked.2.1]
  exact error.trans (within_real report limit checked_limit.2 assessment assessed within)

end Navier.SourceProofs.Arithmetic.EndpointLimits

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.Valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.Valid

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.realLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.realLimit

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.from_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.threshold_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.threshold_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.assess_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.assess_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.accessors

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.within_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.within_real

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointLimits.successful_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointLimits.successful_error
