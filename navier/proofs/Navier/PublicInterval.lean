import Navier.Interval

/-! The generated constructor admits the actual duration operation's return.
Native subtraction and binary64 representation remain external boundaries.
-/

namespace Navier.SourceProofs.PublicInterval

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid
open MinervaExtract
open Classical

variable [PublicTypes] [PublicOperations]

theorem source_eq (source target : F64) :
    interval.DelayInterval.new source target = (do
      let duration ← interval.duration_between source target
      interval.DelayInterval.admit target duration) := rfl

theorem success_iff (source target : F64) (retained : interval.DelayInterval) :
    interval.DelayInterval.new source target = ok (.Ok retained) ↔
      interval.duration_between source target = ok retained.duration ∧
        Interval.Valid retained ∧ retained.target_time = target := by
  cases actual : interval.duration_between source target with
  | ok duration =>
    rw [source_eq, actual, bind_tc_ok, Interval.admit_success]
    constructor
    · rintro ⟨valid, sameTarget, sameDuration⟩
      exact ⟨congrArg ok sameDuration.symm, valid, sameTarget⟩
    · rintro ⟨sameDuration, valid, sameTarget⟩
      exact ⟨valid, sameTarget, (Result.ok.inj sameDuration).symm⟩
  | fail error => simp [interval.DelayInterval.new, actual]
  | div => simp [interval.DelayInterval.new, actual]

theorem refusal_iff (source target : F64) (error : HybridError) :
    interval.DelayInterval.new source target = ok (.Err error) ↔
      ∃ duration, interval.duration_between source target = ok duration ∧
        ¬(Interval.Finite target ∧ Interval.PositiveFinite duration) ∧ error = .Time := by
  cases actual : interval.duration_between source target <;>
    simp [interval.DelayInterval.new, actual, Interval.admit_refusal]

theorem outer_failure_iff (source target : F64) (error : Error) :
    interval.DelayInterval.new source target = fail error ↔
      interval.duration_between source target = fail error := by
  cases actual : interval.duration_between source target <;>
    simp [interval.DelayInterval.new, actual, Interval.admit_spec]

theorem divergence_iff (source target : F64) :
    interval.DelayInterval.new source target = div ↔
      interval.duration_between source target = div := by
  cases actual : interval.duration_between source target <;>
    simp [interval.DelayInterval.new, actual, Interval.admit_spec]

noncomputable def construct (source target : F64) :
    ResultModel.Dependent.Computation Interval.AdmittedInterval HybridError :=
  ResultModel.Dependent.certify Interval.Valid (interval.DelayInterval.new source target)
    (fun retained actual => ((success_iff source target retained).mp actual).2.1)

theorem construct_erases (source target : F64) :
    ResultModel.Dependent.chain (construct source target) (fun value => ok (.Ok value.val)) =
      interval.DelayInterval.new source target :=
  ResultModel.Dependent.certify_erases _ _ _

end Navier.SourceProofs.PublicInterval

/-- info: 'Navier.SourceProofs.PublicInterval.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicInterval.source_eq

/-- info: 'Navier.SourceProofs.PublicInterval.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicInterval.success_iff

/-- info: 'Navier.SourceProofs.PublicInterval.refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicInterval.refusal_iff

/-- info: 'Navier.SourceProofs.PublicInterval.outer_failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicInterval.outer_failure_iff

/-- info: 'Navier.SourceProofs.PublicInterval.divergence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicInterval.divergence_iff

/-- info: 'Navier.SourceProofs.PublicInterval.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicInterval.construct

/-- info: 'Navier.SourceProofs.PublicInterval.construct_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicInterval.construct_erases
