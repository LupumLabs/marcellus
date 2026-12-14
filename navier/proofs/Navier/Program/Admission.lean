import Navier.Program.Step

/-! Successful admission retains the complete source and checks every outgoing edge. -/

namespace Navier.SourceProofs.Program

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid
open hybrid.program

def ValidTarget (length index : Nat) : Target → Prop
  | .Stop => True
  | .Instruction target => index < target.val ∧ target.val < length

def ValidNext (length index : Nat) : Next → Prop
  | .Always target => ValidTarget length index target
  | .Observe _ yes no => ValidTarget length index yes ∧ ValidTarget length index no

def ValidSource (source : List Instruction) : Prop :=
  source.length ≤ 256 ∧ ∀ (index : Nat) (inside : index < source.length),
    ValidNext source.length index source[index].next

theorem validate_accepted (source : Slice Instruction) (index : Usize) (target : Target) :
    hybrid.program.Program.new.closure.Insts.CoreOpsFunctionFnTupleTargetResultTupleAdmissionError.call
        (index, source) target = ok (.Ok ()) ↔ ValidTarget source.val.length index.val target := by
  cases target with
  | Stop => simp [hybrid.program.Program.new.closure.Insts.CoreOpsFunctionFnTupleTargetResultTupleAdmissionError.call,
      ValidTarget]
  | Instruction target =>
    simp! only [hybrid.program.Program.new.closure.Insts.CoreOpsFunctionFnTupleTargetResultTupleAdmissionError.call,
      ValidTarget]
    split <;> rename_i first
    · simp; scalar_tac
    · split <;> rename_i second
      · simp; scalar_tac
      · simp; scalar_tac

theorem selected_valid [PublicTypes] (length index : Nat) (next : Next)
    (receipt : InventoryAcceptance) (owner : Simulation) (checks : NavierSource.inventory.InventoryBudget)
    (valid : ValidNext length index next) :
    ValidTarget length index (select next receipt owner checks).1 := by
  cases next with
  | Always target => exact valid
  | Observe observation yes no =>
    simp only [select]
    split
    · exact valid.1
    · exact valid.2

private theorem validate_total (source : Slice Instruction) (index : Usize) (target : Target) :
    ∃ decision, hybrid.program.Program.new.closure.Insts.CoreOpsFunctionFnTupleTargetResultTupleAdmissionError.call
      (index, source) target = ok decision := by
  cases target with
  | Stop => exact ⟨.Ok (), rfl⟩
  | Instruction target =>
    simp! only [hybrid.program.Program.new.closure.Insts.CoreOpsFunctionFnTupleTargetResultTupleAdmissionError.call]
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

private theorem copy_source (source : Slice Instruction) :
    alloc.vec.Vec.extend_from_slice Instruction.Insts.CoreCloneClone
      (alloc.vec.Vec.new Instruction) source = ok ⟨source.val, source.property⟩ := by
  have clone := WP.spec_imp_exists (@Slice.clone_spec Instruction
    Instruction.Insts.CoreCloneClone.clone source (by intro value member; rfl))
  obtain ⟨copied, cloned, same⟩ := clone
  subst copied
  simp! [alloc.vec.Vec.extend_from_slice, alloc.vec.Vec.new, alloc.vec.Vec.length, Slice.length, cloned, source.property]
  rw [cloned]
  simp [alloc.vec.Vec.length, Slice.length, source.property]

private theorem loop_admitted [ProgramOperations] (source : Slice Instruction)
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Instruction))
    (program : hybrid.program.Program)
    (slice : iter.iter.slice = source) (index : iter.iter.i = iter.count.val)
    (bounded : iter.count.val ≤ source.val.length)
    (prior : ∀ (i : Nat) (h : i < source.val.length), i < iter.count.val →
      ValidNext source.val.length i source[i].next)
    (actual : hybrid.program.Program.new_loop iter source = ok (.Ok program)) :
    program.instructions.val = source.val ∧
      ∀ (i : Nat) (h : i < source.val.length), ValidNext source.val.length i source[i].next := by
  generalize amount : source.val.length - iter.count.val = n
  induction n using Nat.strong_induction_on generalizing iter with
  | h n ih =>
    rw [hybrid.program.Program.new_loop, loop] at actual
    by_cases inside : iter.count.val < source.val.length
    · obtain ⟨⟨option, next⟩, advanced, some_eq, next_iter, next_count⟩ := WP.spec_imp_exists
        (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
          (core.iter.traits.iterator.IteratorSliceIter Instruction) iter source[iter.count.val]
          ⟨source, iter.count.val + 1⟩
          (by simp! [core.slice.iter.IteratorSliceIter.next, slice, index, inside])
          (by have := source.property; omega))
      subst option
      have recurse (valid : ValidNext source.val.length iter.count.val source[iter.count.val].next)
          (rest : hybrid.program.Program.new_loop next source = ok (.Ok program)) :=
        ih (source.val.length - next.count.val) (by omega) next
          (by rw [next_iter]) (by rw [next_iter]; exact next_count.symm) (by omega)
          (by
            intro i h earlier
            by_cases before : i < iter.count.val
            · exact prior i h before
            · have : i = iter.count.val := by omega
              subst i
              exact valid) rest rfl
      cases outgoing : source[iter.count.val].next with
      | Always target =>
        obtain ⟨decision, checked⟩ := validate_total source iter.count target
        cases decision with
        | Err error =>
          simp! [hybrid.program.Program.new_loop.body, advanced, outgoing, checked,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame] at actual
        | Ok trivial =>
          cases trivial
          apply recurse
          · simpa only [outgoing, ValidNext] using (validate_accepted source iter.count target).mp checked
          · simpa! [hybrid.program.Program.new_loop.body, advanced, outgoing, checked,
              core.result.Result.Insts.CoreOpsTry.branch, hybrid.program.Program.new_loop] using actual
      | Observe observation yes no =>
        obtain ⟨left, checked_left⟩ := validate_total source iter.count yes
        obtain ⟨right, checked_right⟩ := validate_total source iter.count no
        cases left <;> cases right <;>
          simp! [hybrid.program.Program.new_loop.body, advanced, outgoing, checked_left, checked_right,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, hybrid.program.Program.new_loop] at actual
        apply recurse
        · rw [outgoing]
          exact ⟨(validate_accepted source iter.count yes).mp checked_left,
            (validate_accepted source iter.count no).mp checked_right⟩
        · exact actual
    · have finished : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter Instruction) iter = ok (none, iter) := by
        cases iter with
        | mk inner count =>
          cases inner
          simp_all! [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.slice.iter.IteratorSliceIter.next]
          split <;> simp_all; omega
      cases reserved : ProgramOperations.reserve (alloc.vec.Vec.new Instruction) (Slice.len source) <;>
        simp! [hybrid.program.Program.new_loop.body, finished,
          NavierSource.alloc.vec.Vec.try_reserve_exact, reserved] at actual
      rename_i decision
      cases decision <;> simp! [copy_source] at actual
      subst program
      exact ⟨rfl, fun i h => prior i h (by omega)⟩

theorem admitted [ProgramOperations] (source : Slice Instruction) (program : hybrid.program.Program)
    (actual : hybrid.program.Program.new source = ok (.Ok program)) :
    program.instructions.val = source.val ∧ ValidSource program.instructions.val := by
  simp! only [hybrid.program.Program.new] at actual
  split at actual
  · simp_all
  · rename_i size
    have bound : source.val.length ≤ 256 := by
      simp only [hybrid.program.MAX_INSTRUCTIONS] at size
      scalar_tac
    simp! only [core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok] at actual
    obtain ⟨same, valid⟩ := loop_admitted source ⟨⟨source, 0⟩, 0#usize⟩ program
      rfl rfl (by simp) (by simp) actual
    exact ⟨same, by rw [ValidSource, same]; exact ⟨bound, valid⟩⟩

theorem Committed.forward [PublicTypes] [PublicOperations]
    {source : alloc.vec.Vec Instruction} {policy : NavierSource.inventory.InventoryPolicy}
    {before after : Cursor C} (committed : Committed source policy before after)
    (valid : ValidSource source.val) : ValidTarget source.val.length committed.index.val after.1 := by
  have indexed := committed.indexed
  rw [alloc.vec.Vec.index_slice_index] at indexed
  simp! only [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq] at indexed
  cases found : source.val[committed.index.val]? with
  | none => simp only [found] at indexed; contradiction
  | some instruction =>
    simp only [found, Result.ok.injEq] at indexed
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
    rw [committed.target]
    apply selected_valid
    rw [← indexed, ← same]
    exact valid.2 committed.index.val inside

theorem body_forward [PublicTypes] [PublicOperations]
    (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Instruction)
    (policy : NavierSource.inventory.InventoryPolicy) (before after : Cursor C)
    (valid : ValidSource source.val)
    (actual : body cancel source policy before = ok (.cont after)) :
    ∃ index, before.1 = .Instruction index ∧ ValidTarget source.val.length index.val after.1 := by
  obtain ⟨committed⟩ := body_commit cancel source policy before after actual
  exact ⟨committed.index, committed.selected, committed.forward valid⟩

end Navier.SourceProofs.Program

/-- info: 'Navier.SourceProofs.Program.ValidTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.ValidTarget

/-- info: 'Navier.SourceProofs.Program.ValidNext' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.ValidNext

/-- info: 'Navier.SourceProofs.Program.ValidSource' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.ValidSource

/-- info: 'Navier.SourceProofs.Program.validate_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.validate_accepted

/-- info: 'Navier.SourceProofs.Program.selected_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.selected_valid

/-- info: 'Navier.SourceProofs.Program.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.admitted

/-- info: 'Navier.SourceProofs.Program.Committed.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Committed.forward

/-- info: 'Navier.SourceProofs.Program.body_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.body_forward
