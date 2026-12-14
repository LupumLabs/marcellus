import Navier.Release.AuditLattice
import Navier.Release.Word

/-! Admitted audit slices and scalar words determine one release subject. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

structure InputAdmitted (words : Words) : Prop where
  minimum : 3 ≤ words.source.val.length
  maximum : words.source.val.length ≤ 64
  shape : words.source.val.length = words.candidate.val.length
  length : Word.Admitted words.length
  length_positive : 0 < Word.magnitude words.length
  position : Word.Admitted words.position
  position_inside : Word.magnitude words.position < Word.magnitude words.length
  stock : Word.Admitted words.stock
  stock_positive : 0 < Word.magnitude words.stock
  fields : Cells.PrefixAdmitted words.source words.candidate words.source.val.length

def wordSubject (words : Words) (valid : InputAdmitted words) : Navier.Release.WordSubject where
  cells := words.source.val.length
  minimum := valid.minimum
  maximum := valid.maximum
  length := ⟨words.length, valid.length⟩
  length_positive := valid.length_positive
  position := ⟨words.position, valid.position⟩
  position_inside := valid.position_inside
  stock := ⟨words.stock, valid.stock⟩
  stock_positive := valid.stock_positive
  source := fun cell => ⟨words.source.val[cell.val]!, (valid.fields cell.val cell.isLt).1⟩
  candidate := fun cell => ⟨words.candidate.val[cell.val]!, (valid.fields cell.val cell.isLt).2⟩

theorem admit_decoder (word : Std.U64) (component : Component) (decoded : binary64.Nonnegative)
    (actual : admit word component = ok (.Ok decoded)) :
    binary64.Nonnegative.from_bits word = ok (.Ok decoded) := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← decoder_shared] at called
  cases returned with
  | Ok value =>
    simp only [admit, called, bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at actual
    subst value
    exact called
  | Err error =>
    cases error <;> simp only [admit, called, bind_tc_ok, Result.ok.injEq, reduceCtorEq] at actual

theorem positive_spec (word : Std.U64) (component : Component) :
    positive word component ⦃ returned => match returned with
      | .Ok decoded => binary64.Nonnegative.from_bits word = ok (.Ok decoded) ∧
          Word.Decoded word decoded ∧ 0 < Word.magnitude word
      | .Err error => Rejects word component error ∨
          (Word.Admitted word ∧ Word.magnitude word = 0 ∧ error = .Zero component) ⦄ := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (admit_spec word component)
  unfold positive
  rw [called, bind_tc_ok]
  cases returned with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl checked
  | Ok decoded =>
    have exact_word := checked.2.1
    by_cases zero : decoded.significand = 0#u64
    · have magnitude_zero : Word.magnitude word = 0 := by
        rw [zero] at exact_word
        change 0 * 2 ^ decoded.shift.val = Word.magnitude word at exact_word
        simpa only [Nat.zero_mul] using exact_word.symm
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        binary64.Nonnegative.parts, if_pos zero, spec_ok]
      exact Or.inr ⟨checked.1, magnitude_zero, trivial⟩
    · have positive_value : 0 < decoded.significand.val := by scalar_tac
      have magnitude_positive : 0 < Word.magnitude word := by
        rw [← exact_word]
        exact Nat.mul_pos positive_value (Nat.two_pow_pos _)
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        binary64.Nonnegative.parts, if_neg zero, spec_ok]
      exact ⟨admit_decoder word component decoded called, checked, magnitude_positive⟩

theorem positive_admitted (word : Std.U64) (component : Component)
    (valid : Word.Admitted word) (nonzero : 0 < Word.magnitude word) :
    ∃ decoded, binary64.Nonnegative.from_bits word = ok (.Ok decoded) ∧
      positive word component = ok (.Ok decoded) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (positive_spec word component)
  cases returned with
  | Ok decoded => exact ⟨decoded, checked.1, called⟩
  | Err error =>
    rcases checked with rejected | ⟨_, zero, _⟩
    · exact False.elim (rejection_not_admitted _ _ _ rejected valid)
    · omega

theorem subject_fields (words : Words) (valid : InputAdmitted words) :
    (wordSubject words valid).sourceAmounts = wordField words.source words.source.val.length ∧
    (wordSubject words valid).candidateAmounts = wordField words.candidate words.source.val.length := by
  exact ⟨rfl, rfl⟩

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.InputAdmitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.InputAdmitted
/-- info: 'Navier.SourceProofs.ReleaseAudit.wordSubject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.wordSubject
/-- info: 'Navier.SourceProofs.ReleaseAudit.admit_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.admit_decoder
/-- info: 'Navier.SourceProofs.ReleaseAudit.positive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.positive_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.positive_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.positive_admitted
/-- info: 'Navier.SourceProofs.ReleaseAudit.subject_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.subject_fields
