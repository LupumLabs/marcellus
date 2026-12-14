import Minerva.Affect.DependentSequencing
import Navier.Verification.OperationalReturn

/-!
Interpret the admitted ordinary calls in a fixed singleton-world profile.
Support retains the complete input and actual return. Dependent continuations
transport along equality of that return, never through a coarse observation.
-/

namespace Navier.Verification.SupportedReturn

open CategoryTheory MinervaOrder.RestrictedEvidence
open Aeneas
open MinervaOrder.RestrictedEvidence.Worlds
open Navier.Semantics.OperationalOutcome
open Navier.Verification.OperationalReturn
open NavierSource.hybrid

namespace Ordinary

variable {Input Output : Type}

abbrev Context (Input : Type) : Finset Unit ⥤ Type := (Functor.const _).obj Input
abbrev Returns (Input Output : Type) : (Context Input).Elements ⥤ Type :=
  (Functor.const _).obj Output

variable (call : Input → Aeneas.Std.Result Output)
  (normal : ∀ input, ∃ output, call input = .ok output)

noncomputable def value (input : Input) : Output := Classical.choose (normal input)

theorem value_spec (input : Input) : call input = .ok (value call normal input) :=
  Classical.choose_spec (normal input)

theorem value_eq (input : Input) (output : Output) :
    value call normal input = output ↔ call input = .ok output := by
  rw [value_spec call normal input]
  simp only [Aeneas.Std.Result.ok.injEq]

noncomputable def generated : Generated (finite_constant Input) (Returns Input Output) :=
  Generated.ofSeed _ (fun _ input => {value call normal input})

theorem mem_generated (world : Finset Unit) (input : Input) (output : Output) :
    output ∈ (generated call normal).computation.app ⟨world, input⟩ ↔
      world.Nonempty ∧ call input = .ok output := by
  classical
  change output ∈ aggregate (finite_constant Input) (Returns Input Output)
    (fun _ input => {value call normal input}) world input ↔ _
  rw [aggregate_constant]
  change (output ∈ world.biUnion (fun _ => {value call normal input})) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, eq⟩
    exact ⟨⟨a, ha⟩, (value_eq call normal input output).mp eq.symm⟩
  · rintro ⟨⟨a, ha⟩, eq⟩
    exact ⟨a, ha, ((value_eq call normal input output).mpr eq).symm⟩

theorem support_call {world : Finset Unit}
    (returned : (generated call normal).support.obj world) :
    call returned.1 = .ok returned.2.val :=
  ((mem_generated call normal world returned.1 returned.2.val).mp returned.2.property).2

variable (Next : Output → Type)

private def dependentConstant : (Context Output).Elements ⥤ Type where
  obj returned := Next returned.2
  map f := ↾fun next => cast (congrArg Next f.property) next
  map_id _ := by apply ConcreteCategory.hom_ext; intro next; rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro next
    change cast _ next = cast _ (cast _ next)
    rw [cast_cast]

noncomputable def supportReturn : (generated call normal).support ⟶ Context Output where
  app _ := ↾fun returned => returned.2.val
  naturality _ _ _ := rfl

noncomputable def Family : (generated call normal).support.Elements ⥤ Type :=
  reindex (supportReturn call normal) (dependentConstant Next)

noncomputable def continuation (next : ∀ output, Next output) :
    Generated (generated call normal).finite_support (Family call normal Next) :=
  Generated.ofSeed _ (fun _ returned => {next returned.2.val})

theorem continuation_singleton (next : ∀ output, Next output)
    (returned : (generated call normal).support.obj {()}) :
    (continuation call normal Next next).computation.app ⟨{()}, returned⟩ =
      {next returned.2.val} := by
  change aggregate (generated call normal).finite_support (Family call normal Next)
    (fun _ returned => {next returned.2.val}) {()} returned = _
  exact aggregate_singleton _ _ _ () returned

noncomputable def bind (next : ∀ output, Next output) :=
  (generated call normal).bind (continuation call normal Next next)

theorem mem_bind (next : ∀ output, Next output) (input : Input)
    (first : {output // output ∈ (generated call normal).computation.app ⟨{()}, input⟩})
    (tail : Next first.val) :
    ⟨first, tail⟩ ∈ (bind call normal Next next).computation.app ⟨{()}, input⟩ ↔
      tail = next first.val := by
  change ⟨first, tail⟩ ∈ ((generated call normal).computation.app ⟨{()}, input⟩).attach.sigma
    (fun first => (continuation call normal Next next).computation.app
      ⟨{()}, ⟨input, first⟩⟩) ↔ _
  rw [Finset.mem_sigma]
  rw [continuation_singleton]
  simp only [Finset.mem_attach, true_and]
  exact Finset.mem_singleton

noncomputable def bindSupport (next : ∀ output, Next output) :
    (bind call normal Next next).support ≅ (continuation call normal Next next).support :=
  (generated call normal).bindSupportIso (continuation call normal Next next)

noncomputable def outputs {Result : Type} (next : ∀ output, Next output)
    (decode : ∀ output, Next output → Result) (input : Input) : Set Result :=
  fun result => ∃ run ∈ (bind call normal Next next).computation.app ⟨{()}, input⟩,
    decode run.1.val run.2 = result

theorem outputs_singleton {Result : Type} (next : ∀ output, Next output)
    (decode : ∀ output, Next output → Result) (input : Input) :
    outputs call normal Next next decode input =
      {decode (value call normal input) (next (value call normal input))} := by
  ext result
  constructor
  · rintro ⟨⟨first, tail⟩, member, rfl⟩
    have tail_eq := (mem_bind call normal Next next input first tail).mp member
    subst tail
    have first_eq : first.val = value call normal input := by
      apply Aeneas.Std.Result.ok.inj
      exact (support_call call normal ⟨input, first⟩).symm.trans (value_spec call normal input)
    exact congrArg (fun output => decode output (next output)) first_eq
  · intro member
    have first_member := (mem_generated call normal {()} input (value call normal input)).mpr
      ⟨Finset.singleton_nonempty (), value_spec call normal input⟩
    let first : {output // output ∈ (generated call normal).computation.app ⟨{()}, input⟩} :=
      ⟨value call normal input, first_member⟩
    refine ⟨⟨first, next first.val⟩,
      (mem_bind call normal Next next input first _).mpr rfl, ?_⟩
    exact (Set.mem_singleton_iff.mp member).symm

end Ordinary

abbrev BudgetSequence := Sequence BudgetState (fun _ => Unit) (fun _ => Unit)
  (fun _ => DelayRefusal)

/-- Refusal has a terminal tail; only success admits another source call. -/
def BudgetTail : BudgetOutcome → Type
  | .refused _ => Unit
  | .returned _ => BudgetOutcome

noncomputable def nextBudget : ∀ outcome, BudgetTail outcome
  | .refused _ => ()
  | .returned returned => Ordinary.value charge charge_has_ordinary_outcome returned.state.val

def decodeBudget : ∀ outcome, BudgetTail outcome → BudgetSequence
  | .refused refusal, _ => .refused refusal
  | .returned returned, outcome => .continued returned outcome

noncomputable def budgetThen :=
  Ordinary.bind charge charge_has_ordinary_outcome BudgetTail nextBudget

noncomputable def budgetRuns :=
  Ordinary.outputs charge charge_has_ordinary_outcome BudgetTail nextBudget decodeBudget

private theorem attempt_singleton (index : BudgetIndex) (state : BudgetState index) :
    attemptStep index () state =
      {Ordinary.value charge charge_has_ordinary_outcome state.val} := by
  ext outcome
  change charge state.val = .ok outcome ↔ _
  rw [Ordinary.value_spec charge charge_has_ordinary_outcome state.val]
  simp only [Aeneas.Std.Result.ok.injEq, Set.mem_singleton_iff, eq_comm]

/-- Supported sequencing has exactly the source-backed ordinary histories. -/
theorem budgetRuns_eq (budget : DelayBudget) :
    budgetRuns budget =
      andThen (attemptStep (budgetIndex budget) () ⟨budget, rfl⟩) nextAttempt := by
  rw [budgetRuns, Ordinary.outputs_singleton, attempt_singleton]
  cases first : Ordinary.value charge charge_has_ordinary_outcome budget with
  | refused refusal => exact (andThen_refusal refusal nextAttempt).symm
  | returned returned =>
    rw [andThen_return]
    change {Sequence.continued returned
      (Ordinary.value charge charge_has_ordinary_outcome returned.state.val)} =
      Sequence.continued returned '' attemptStep returned.index () returned.state
    rw [attempt_singleton, Set.image_singleton]

theorem budget_refusal (budget : DelayBudget) (empty : budget.accepted = 0#u64) :
    budgetRuns budget = {Sequence.refused ⟨budgetIndex budget, .Delays, ⟨budget, rfl⟩⟩} := by
  rw [budgetRuns_eq, refusal_skips_continuation budget empty]

theorem budget_one_attempt (budget : DelayBudget) (accepted : 0 < budget.accepted.val)
    (attempts : budget.attempts = 1#u64) :
    let spent := {budget with attempts := 0#u64}
    let returned : Return BudgetState (fun _ => Unit) :=
      ⟨budgetIndex spent, (), ⟨spent, rfl⟩⟩
    budgetRuns budget =
      {Sequence.continued returned (.refused ⟨budgetIndex spent, .Attempts, returned.state⟩)} := by
  rw [budgetRuns_eq, one_attempt_retains_its_debit budget accepted attempts]

section Commit

variable {X Report : Type}

abbrev CommitInput (X Report : Type) :=
  {prepared : PreparedDelay X Report // 0 < prepared.remaining.val}

def admittedCommit (input : CommitInput X Report) := commit input.val

theorem admittedCommit_normal (input : CommitInput X Report) :
    ∃ outcome, admittedCommit input = .ok outcome := by
  obtain ⟨_, _, result⟩ := commit_returns_installed_candidate input.val input.property
  exact ⟨_, result⟩

variable (Request : CommitOutcome X Report → Type)
  (select : ∀ returned, Request returned)

noncomputable def commitThen :=
  Ordinary.bind admittedCommit admittedCommit_normal Request select

noncomputable def commitSelections :=
  Ordinary.outputs admittedCommit admittedCommit_normal Request select Sigma.mk

/-- Selection preserves the actual owner return and receipt beside its dependent request. -/
theorem commitSelections_eq (input : CommitInput X Report) :
    ∃ remaining : Aeneas.Std.U64, remaining.val + 1 = input.val.remaining.val ∧
      let returned := commitOutcome ((input.val.state, input.val.acceptance),
        {input.val with state := input.val.candidate, remaining := remaining})
      commitSelections Request select input = {⟨returned, select returned⟩} := by
  obtain ⟨remaining, count, source⟩ :=
    commit_returns_installed_candidate input.val input.property
  refine ⟨remaining, count, ?_⟩
  rw [commitSelections, Ordinary.outputs_singleton]
  have actual := (Ordinary.value_eq admittedCommit admittedCommit_normal input _).mpr source
  exact congrArg (fun returned => ({⟨returned, select returned⟩} : Set (Sigma Request))) actual

/-- This is a bounded selection value, not a renewed native commit capability. -/
abbrev Allowance (returned : CommitOutcome X Report) :=
  Fin ((loweredCommit returned).2.remaining.val + 1)

noncomputable def receiptAllowance (returned : CommitOutcome Unit Bool) : Allowance returned :=
  if (loweredCommit returned).1.2 then
    ⟨(loweredCommit returned).2.remaining.val, Nat.lt_succ_self _⟩
  else ⟨0, Nat.zero_lt_succ _⟩

private def receiptInput (receipt : Bool) : CommitInput Unit Bool :=
  ⟨⟨(), 2#u64, (), receipt⟩, by change 0 < (2 : Nat); decide⟩

/-- Equal installed fields and credits do not determine the receipt-dependent selection. -/
theorem same_field_different_selection :
    ∃ cold ∈ commitSelections Allowance receiptAllowance (receiptInput false),
    ∃ warm ∈ commitSelections Allowance receiptAllowance (receiptInput true),
      (loweredCommit cold.1).2.state = (loweredCommit warm.1).2.state ∧
      (loweredCommit cold.1).2.remaining = (loweredCommit warm.1).2.remaining ∧
      cold.2.val = 0 ∧ warm.2.val = 1 := by
  obtain ⟨coldRemaining, coldCount, coldEq⟩ :=
    commitSelections_eq Allowance receiptAllowance (receiptInput false)
  obtain ⟨warmRemaining, warmCount, warmEq⟩ :=
    commitSelections_eq Allowance receiptAllowance (receiptInput true)
  have coldOne : coldRemaining = 1#u64 := by
    change coldRemaining.val + 1 = 2 at coldCount
    scalar_tac
  have warmOne : warmRemaining = 1#u64 := by
    change warmRemaining.val + 1 = 2 at warmCount
    scalar_tac
  subst coldRemaining
  subst warmRemaining
  rw [coldEq, warmEq]
  refine ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, rfl, rfl, ?_, ?_⟩ <;> rfl

end Commit

end Navier.Verification.SupportedReturn

/-- info: 'Navier.Verification.SupportedReturn.Ordinary.value_spec' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.value_spec
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.value_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.value_eq
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.mem_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.mem_generated
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.support_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.support_call
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.Family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.Family
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.continuation_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.continuation_singleton
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.mem_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.mem_bind
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.bindSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.bindSupport
/-- info: 'Navier.Verification.SupportedReturn.Ordinary.outputs_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.Ordinary.outputs_singleton
/-- info: 'Navier.Verification.SupportedReturn.budgetRuns_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.budgetRuns_eq
/-- info: 'Navier.Verification.SupportedReturn.budget_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.budget_refusal
/-- info: 'Navier.Verification.SupportedReturn.budget_one_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.budget_one_attempt
/-- info: 'Navier.Verification.SupportedReturn.admittedCommit_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.admittedCommit_normal
/-- info: 'Navier.Verification.SupportedReturn.commitSelections_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.commitSelections_eq
/-- info: 'Navier.Verification.SupportedReturn.same_field_different_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SupportedReturn.same_field_different_selection
