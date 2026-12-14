import Navier.Handoff.Collection

/-! Complete-field construction is total on admitted inputs and consumes one attempt. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.handoff reference.handoff.collection

namespace Navier.SourceProofs.Handoff.Encoding

theorem charge_spec (budget : ReconstructionBudget) :
    ReconstructionBudget.charge budget ⦃ returned =>
      match returned.1 with
      | .Ok _ => returned.2.remaining.val + 1 = budget.remaining.val
      | .Err error => error = .Exhausted ∧ budget.remaining.val = 0 ∧ returned.2 = budget ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [ReconstructionBudget.charge, if_pos empty, spec_ok]
    exact ⟨trivial, by rw [empty]; rfl, trivial⟩
  · have positive : 0 < budget.remaining.val := by scalar_tac
    obtain ⟨remaining, charged, debit⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
    simp only [ReconstructionBudget.charge, if_neg empty, charged, bind_tc_ok, spec_ok]
    scalar_tac

theorem reconstruct_spec (accepted : Liftable) (budget : ReconstructionBudget) (valid : Admitted accepted.words) :
    Liftable.reconstruct_uniform accepted budget ⦃ returned =>
      match returned.1 with
      | .Ok field => field.words = accepted.words ∧ Report field.words field.amounts field.bound ∧
          returned.2.remaining.val + 1 = budget.remaining.val
      | .Err error => error = .Exhausted ∧ budget.remaining.val = 0 ∧ returned.2 = budget ⦄ := by
  obtain ⟨⟨charged, next⟩, charge_call, debit⟩ := spec_imp_exists (charge_spec budget)
  cases charged with
  | Err error =>
    simp! only [Liftable.reconstruct_uniform, charge_call, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact debit
  | Ok credit =>
    obtain ⟨⟨returned, amounts⟩, collected, bound, returned_eq, report⟩ :=
      spec_imp_exists (collect_spec accepted.words (Array.repeat 4096#usize 0#u64) valid)
    dsimp only at returned_eq report
    subst returned
    simp! only [Liftable.reconstruct_uniform, charge_call, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch, collected, spec_ok]
    exact ⟨trivial, report, debit⟩

theorem accepted_field (words : Words) (accepted : Liftable) (budget next : ReconstructionBudget)
    (field : UniformField) (admission : admit_lift words = ok (.Ok accepted))
    (actual : Liftable.reconstruct_uniform accepted budget = ok (.Ok field, next)) :
    field.words = words ∧ Admitted words ∧ Report words field.amounts field.bound ∧
      next.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨retained, valid⟩ := accepted_words words accepted admission
  have checked := reconstruct_spec accepted budget (by simpa only [retained] using valid)
  simp only [actual, spec_ok] at checked
  have same := checked.1.trans retained
  exact ⟨same, valid, by simpa only [same] using checked.2.1, checked.2.2⟩

theorem amounts_spec (field : UniformField) (bounded : field.words.capacities.val.length ≤ 4096) :
    UniformField.impl.amounts field ⦃ returned =>
      returned.val = field.amounts.val.take field.words.capacities.val.length ∧
        returned.val.length = field.words.capacities.val.length ⦄ := by
  unfold UniformField.impl.amounts
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨result, actual, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨Slice.len field.words.capacities⟩ field.amounts.to_slice (by simpa using bounded))
  rw [actual, spec_ok]
  constructor
  · simpa only [Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero, Slice.len_val] using values
  · simpa only [Slice.length, Slice.len_val] using length

theorem field_views (field : UniformField) (bound : EncodingBound) (budget : ReconstructionBudget)
    (remaining : Std.Usize) :
    UniformField.impl.words field = ok field.words ∧
      UniformField.encoding_bound field = ok field.bound ∧
      EncodingBound.impl.numerator bound = ok bound.numerator ∧
      ReconstructionBudget.impl.remaining budget = ok budget.remaining ∧
      ReconstructionBudget.new remaining = ok ⟨remaining⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Navier.SourceProofs.Handoff.Encoding

/-- info: 'Navier.SourceProofs.Handoff.Encoding.charge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.charge_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.reconstruct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.reconstruct_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.accepted_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.accepted_field

/-- info: 'Navier.SourceProofs.Handoff.Encoding.amounts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.amounts_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.field_views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.field_views
