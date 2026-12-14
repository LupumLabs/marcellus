import Navier.Handoff.Layout

/-! Accepted native lift admissions retain their inputs and exact group capacities. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff

namespace Navier.SourceProofs.Handoff

def GroupAdmitted (words : Words) (group : Nat) : Prop :=
  Word.Admitted words.amounts.val[group]! ∧
    GroupPositive words.owners words.capacities group words.capacities.val.length ∧
    0 < groupSum words.owners words.capacities group words.capacities.val.length ∧
    Word.magnitude words.amounts.val[group]! ≤
      groupSum words.owners words.capacities group words.capacities.val.length

def Admitted (words : Words) : Prop :=
  Layout words ∧ ∀ group, group < words.amounts.val.length → GroupAdmitted words group

theorem groups_spec (words : Words) (layout : Layout words) :
    check_groups words ⦃ returned =>
      match returned with
      | .Ok _ => ∀ group, group < words.amounts.val.length → GroupAdmitted words group
      | .Err _ => ¬∀ group, group < words.amounts.val.length → GroupAdmitted words group ⦄ := by
  unfold check_groups check_groups_loop
  apply loop.spec_decr_nat
    (measure := fun group : Std.Usize => words.amounts.val.length - group.val)
    (inv := fun group : Std.Usize => group.val ≤ words.amounts.val.length ∧
      ∀ i, i < group.val → GroupAdmitted words i)
    (post := fun returned => match returned with
      | .Ok _ => ∀ group, group < words.amounts.val.length → GroupAdmitted words group
      | .Err _ => ¬∀ group, group < words.amounts.val.length → GroupAdmitted words group)
    (body := fun group => check_groups_loop.body words.owners words.capacities words.amounts group)
    (x := 0#usize)
  · intro group invariant
    obtain ⟨count, prior⟩ := invariant
    by_cases inside : group.val < words.amounts.val.length
    · have condition : group < Slice.len words.amounts := by simpa using inside
      obtain ⟨word, read_word, word_at⟩ := spec_imp_exists
        (Slice.index_usize_spec words.amounts group (by simpa using inside))
      have digit : words.amounts.val[group.val]! = word := by
        simpa [getElem!_pos words.amounts.val group.val inside] using word_at.symm
      obtain ⟨result, admitted, classified⟩ := spec_imp_exists (admit_spec word (.Amount group))
      cases result with
      | Err error =>
        simp! only [check_groups_loop.body, if_pos condition, read_word, admitted, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        intro valid
        exact classified (digit ▸ (valid group.val inside).1)
      | Ok decoded =>
        have decoded_word := ReleaseAudit.decoded_return word decoded classified
        obtain ⟨capacity_result, capacity_call, capacity_value⟩ := spec_imp_exists
          (capacity_spec words.owners words.capacities group layout.shape layout.fine_bounded)
        cases capacity_result with
        | Err error =>
          simp! only [check_groups_loop.body, if_pos condition, read_word, admitted, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch, capacity_call,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok]
          intro valid
          exact capacity_value (valid group.val inside).2.1
        | Ok available =>
          obtain ⟨positive_inputs, exact_capacity⟩ := capacity_value
          obtain ⟨zero, zero_call, zero_value⟩ := spec_imp_exists (is_zero_spec available)
          cases zero with
          | true =>
            simp! only [check_groups_loop.body, if_pos condition, read_word, admitted, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch, capacity_call, zero_call, ↓reduceIte, spec_ok]
            intro valid
            have empty := zero_value.mp rfl
            have positive := (valid group.val inside).2.2.1
            rw [← exact_capacity, empty] at positive
            omega
          | false =>
            have positive : 0 < groupSum words.owners words.capacities group.val words.capacities.val.length := by
              rw [← exact_capacity]
              by_contra empty
              have := zero_value.mpr (by omega)
              cases this
            obtain ⟨amount, amount_call, exact_amount⟩ := spec_imp_exists
              (ReleaseAudit.register_spec word decoded classified)
            obtain ⟨order, compare_call, compared⟩ := spec_imp_exists (compare_spec amount available)
            change Ordered (denote amount) (denote available) order at compared
            rw [exact_amount, exact_capacity] at compared
            obtain ⟨next, advance, next_value⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := group) (y := 1#usize) (by have := layout.coarse_bounded; scalar_tac))
            have next_count : next.val = group.val + 1 := by scalar_tac
            have advanced_group (within : Word.magnitude word ≤
                groupSum words.owners words.capacities group.val words.capacities.val.length) :
                next.val ≤ words.amounts.val.length ∧
                  (∀ i, i < next.val → GroupAdmitted words i) := by
              refine ⟨by omega, ?_⟩
              intro i visited
              by_cases before : i < group.val
              · exact prior i before
              · have last : i = group.val := by omega
                subst i
                exact ⟨digit ▸ decoded_word.1, positive_inputs, positive, digit ▸ within⟩
            cases order with
            | lt =>
              simp! only [check_groups_loop.body, if_pos condition, read_word, admitted, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, capacity_call, zero_call, ↓reduceIte,
                amount_call, compare_call, advance, spec_ok]
              exact ⟨advanced_group (Nat.le_of_lt compared), by omega⟩
            | eq =>
              simp! only [check_groups_loop.body, if_pos condition, read_word, admitted, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, capacity_call, zero_call, ↓reduceIte,
                amount_call, compare_call, advance, spec_ok]
              exact ⟨advanced_group (Nat.le_of_eq compared), by omega⟩
            | gt =>
              simp! only [check_groups_loop.body, if_pos condition, read_word, admitted, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, capacity_call, zero_call, ↓reduceIte,
                amount_call, compare_call, spec_ok]
              intro valid
              have within := (valid group.val inside).2.2.2
              rw [digit] at within
              exact Nat.not_lt_of_ge within compared
    · have condition : ¬group < Slice.len words.amounts := by simpa using inside
      have last : group.val = words.amounts.val.length := by omega
      simp only [check_groups_loop.body, if_neg condition, spec_ok]
      simpa only [last] using prior
  · simp

theorem admit_lift_spec (words : Words) :
    admit_lift words ⦃ returned =>
      match returned with
      | .Ok accepted => accepted.words = words ∧ Admitted words
      | .Err _ => ¬Admitted words ⦄ := by
  obtain ⟨layout_result, layout_call, layout_value⟩ := spec_imp_exists (layout_spec words)
  unfold admit_lift
  rw [layout_call, bind_tc_ok]
  cases layout_result with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact fun valid => layout_value valid.1
  | Ok value =>
    obtain ⟨result, groups_call, groups_value⟩ := spec_imp_exists (groups_spec words layout_value)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, groups_call]
    cases result with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok]
      exact fun valid => groups_value valid.2
    | Ok value =>
      simp only [bind_tc_ok, spec_ok, true_and]
      exact ⟨layout_value, groups_value⟩

theorem admit_lift_iff (words : Words) :
    (∃ accepted, admit_lift words = ok (.Ok accepted)) ↔ Admitted words := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (admit_lift_spec words)
  cases result with
  | Err error => simp [called, classified]
  | Ok accepted => simp [called, classified.2]

theorem accepted_words (words : Words) (accepted : Liftable)
    (actual : admit_lift words = ok (.Ok accepted)) :
    accepted.words = words ∧ Admitted words := by
  have result := admit_lift_spec words
  simpa only [actual, spec_ok] using result

theorem words_return (accepted : Liftable) : Liftable.impl.words accepted = ok accepted.words := rfl

end Navier.SourceProofs.Handoff

/-- info: 'Navier.SourceProofs.Handoff.groups_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.groups_spec

/-- info: 'Navier.SourceProofs.Handoff.admit_lift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.admit_lift_spec

/-- info: 'Navier.SourceProofs.Handoff.admit_lift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.admit_lift_iff

/-- info: 'Navier.SourceProofs.Handoff.accepted_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.accepted_words

/-- info: 'Navier.SourceProofs.Handoff.words_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.words_return
