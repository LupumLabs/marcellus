import Navier.Handoff.Field

/-! Checked fields retain a finite caller allowance and an exact integer comparison. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff.collection

namespace Navier.SourceProofs.Handoff.Encoding

def ValidLimit (limit : EncodingLimit) : Prop :=
  binary64.Nonnegative.from_bits limit.bits = ok (.Ok limit.decoded)

theorem limit_spec (word : Std.U64) :
    EncodingLimit.from_bits word ⦃ returned =>
      match returned with
      | .Ok limit => limit.bits = word ∧ ValidLimit limit
      | .Err .Nonfinite => Word.exponent word = 2047
      | .Err .Negative => Word.exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
          (Word.exponent word ≠ 0 ∨ Word.fraction word ≠ 0) ⦄ := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← ReleaseAudit.decoder_shared] at called
  unfold EncodingLimit.from_bits
  rw [called, bind_tc_ok]
  cases result with
  | Ok value => exact ⟨rfl, called⟩
  | Err error => cases error <;> exact classified

theorem check_spec (field : UniformField) (limit : EncodingLimit) (valid : ValidLimit limit) :
    UniformField.check field limit ⦃ returned =>
      match returned with
      | .Ok checked => checked.field = field ∧ checked.limit = limit ∧
          denote field.bound.numerator ≤ Word.magnitude limit.bits
      | .Err error => error = .Inconclusive ∧ Word.magnitude limit.bits < denote field.bound.numerator ⦄ := by
  obtain ⟨threshold, built, exact_value⟩ := spec_imp_exists
    (ReleaseAudit.register_spec limit.bits limit.decoded valid)
  obtain ⟨wide, widened, same⟩ := spec_imp_exists (extend_spec threshold)
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec field.bound.numerator wide)
  change Ordered (denote field.bound.numerator) (denote wide) order at ordered
  rw [same, exact_value] at ordered
  unfold UniformField.check
  rw [built, bind_tc_ok, widened, bind_tc_ok, compared, bind_tc_ok]
  cases order <;> simp_all [Ordered]
  omega

theorem check_within (field : UniformField) (limit : EncodingLimit) (valid : ValidLimit limit)
    (within : denote field.bound.numerator ≤ Word.magnitude limit.bits) :
    UniformField.check field limit = ok (.Ok ⟨field, limit⟩) := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (check_spec field limit valid)
  cases result with
  | Err error => exact False.elim (Nat.not_lt_of_ge within classified.2)
  | Ok checked =>
    have same : checked = ⟨field, limit⟩ := by
      cases checked
      obtain ⟨rfl, rfl, _⟩ := classified
      rfl
    simpa only [same] using called

theorem limit_views (limit : EncodingLimit) (checked : CheckedUniformField) :
    EncodingLimit.to_bits limit = ok limit.bits ∧
      CheckedUniformField.impl.field checked = ok checked.field ∧
      CheckedUniformField.impl.limit checked = ok checked.limit := ⟨rfl, rfl, rfl⟩

end Navier.SourceProofs.Handoff.Encoding

/-- info: 'Navier.SourceProofs.Handoff.Encoding.limit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.limit_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.check_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.check_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.check_within

/-- info: 'Navier.SourceProofs.Handoff.Encoding.limit_views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.limit_views
