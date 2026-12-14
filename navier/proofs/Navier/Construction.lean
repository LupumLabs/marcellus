import Navier.Adapter

/-! The private checker contact preserves the owned candidate and measured receipt. -/

namespace Navier.SourceProofs.Construction

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs.Policy

def buffer (state : State) : Slice NavierSource.F64 := alloc.vec.Vec.deref state.dissolved

def attach (candidate : State) (measured : Acceptance)
    (result : core.result.Result InventoryReport InventoryError) :
    core.result.Result (State × InventoryAcceptance) InventoryError :=
  match result with
  | .Ok report => .Ok (candidate, ⟨measured, report⟩)
  | .Err error => .Err error

theorem check_eq (source candidate : State) (measured : Acceptance)
    (policy : InventoryPolicy) (budget : InventoryBudget) :
    delay.check_candidate source candidate measured policy budget = (do
      let (result, returned) ← InventoryPolicy.check policy (buffer source) (buffer candidate) budget
      ok (attach candidate measured result, returned)) := by
  unfold delay.check_candidate
  cases actual : InventoryPolicy.check policy (buffer source) (buffer candidate) budget with
  | ok pair =>
    rcases pair with ⟨result, returned⟩
    dsimp only [buffer] at actual
    cases result <;> simp! only [buffer, actual, attach, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
  | fail error => simp [buffer] at actual; simp [actual]
  | div => simp [buffer] at actual; simp [actual]

def Checked (policy : InventoryPolicy) (source candidate : State) (measured : Acceptance)
    (budget : InventoryBudget)
    (returned : core.result.Result (State × InventoryAcceptance) InventoryError × InventoryBudget) : Prop :=
  match returned.1 with
  | .Ok (state, receipt) => state = candidate ∧ receipt.measured = measured ∧
      Adapter.Checked policy (buffer source) (buffer candidate) budget (.Ok receipt.inventory, returned.2)
  | .Err error =>
      Adapter.Checked policy (buffer source) (buffer candidate) budget (.Err error, returned.2)

theorem check_ordinary (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget : InventoryBudget) :
    ∃ returned, delay.check_candidate source candidate measured policy.val budget = ok returned ∧
      Checked policy.val source candidate measured budget returned := by
  obtain ⟨⟨result, returned⟩, actual, checked⟩ :=
    Adapter.check_ordinary policy (buffer source) (buffer candidate) budget
  refine ⟨(attach candidate measured result, returned), ?_, ?_⟩
  · simp! only [check_eq, actual, bind_tc_ok]
  · cases result <;> simpa [Checked, attach] using checked

theorem check_returns_checked (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget : InventoryBudget)
    (returned : core.result.Result (State × InventoryAcceptance) InventoryError × InventoryBudget)
    (actual : delay.check_candidate source candidate measured policy.val budget = ok returned) :
    Checked policy.val source candidate measured budget returned := by
  obtain ⟨result, equation, checked⟩ := check_ordinary policy source candidate measured budget
  rw [actual] at equation
  cases equation
  exact checked

theorem check_exhausted (source candidate : State) (measured : Acceptance)
    (policy : InventoryPolicy) (budget : InventoryBudget) (empty : budget.remaining = 0#u64) :
    delay.check_candidate source candidate measured policy budget = ok (.Err .Work, budget) := by
  simp! only [check_eq, Adapter.check_exhausted policy (buffer source) (buffer candidate) budget empty,
    bind_tc_ok, attach]

theorem Checked.success (policy : AdmittedPolicy) (source candidate state : State)
    (measured : Acceptance) (budget returned : InventoryBudget) (receipt : InventoryAcceptance)
    (checked : Checked policy.val source candidate measured budget (.Ok (state, receipt), returned)) :
    state = candidate ∧ receipt.measured = measured ∧
      returned.remaining.val + 1 = budget.remaining.val ∧
      Accepted policy.val (Adapter.words (buffer source)) (Adapter.words (buffer state)) receipt.inventory := by
  obtain ⟨same, preserved, checked⟩ := checked
  refine ⟨same, preserved, ?_⟩
  by_cases empty : budget.remaining = 0#u64
  · simp [Adapter.Checked, empty] at checked
  · simpa [Adapter.Checked, Policy.Checked, empty, same] using checked

theorem check_returns_success (policy : AdmittedPolicy) (source candidate state : State)
    (measured : Acceptance) (budget returned : InventoryBudget) (receipt : InventoryAcceptance)
    (actual : delay.check_candidate source candidate measured policy.val budget = ok (.Ok (state, receipt), returned)) :
    state = candidate ∧ receipt.measured = measured ∧
      returned.remaining.val + 1 = budget.remaining.val ∧
      Accepted policy.val (Adapter.words (buffer source)) (Adapter.words (buffer state)) receipt.inventory :=
  Checked.success policy source candidate state measured budget returned receipt
    (check_returns_checked policy source candidate measured budget _ actual)

theorem Checked.refusal (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget returned : InventoryBudget) (error : InventoryError)
    (checked : Checked policy.val source candidate measured budget (.Err error, returned)) :
    (budget.remaining = 0#u64 ∧ error = .Work ∧ returned = budget) ∨
    (returned.remaining.val + 1 = budget.remaining.val ∧
      Refused policy.val (Adapter.words (buffer source)) (Adapter.words (buffer candidate)) error) := by
  change Adapter.Checked _ _ _ _ _ at checked
  by_cases empty : budget.remaining = 0#u64
  · simp only [Adapter.Checked, if_pos empty, Prod.mk.injEq, core.result.Result.Err.injEq] at checked
    exact Or.inl ⟨empty, checked⟩
  · exact Or.inr (by simpa [Adapter.Checked, Policy.Checked, empty] using checked)

theorem check_returns_refusal (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget returned : InventoryBudget) (error : InventoryError)
    (actual : delay.check_candidate source candidate measured policy.val budget = ok (.Err error, returned)) :
    (budget.remaining = 0#u64 ∧ error = .Work ∧ returned = budget) ∨
    (returned.remaining.val + 1 = budget.remaining.val ∧
      Refused policy.val (Adapter.words (buffer source)) (Adapter.words (buffer candidate)) error) :=
  Checked.refusal policy source candidate measured budget returned error
    (check_returns_checked policy source candidate measured budget _ actual)

theorem check_success_iff (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget : InventoryBudget) :
    (∃ state receipt returned,
      delay.check_candidate source candidate measured policy.val budget = ok (.Ok (state, receipt), returned)) ↔
      0 < budget.remaining.val ∧
        Invariant policy.val (Adapter.words (buffer source)) (Adapter.words (buffer candidate)) := by
  constructor
  · rintro ⟨state, receipt, returned, actual⟩
    obtain ⟨same, _, debit, accepted⟩ :=
      check_returns_success policy source candidate state measured budget returned receipt actual
    exact ⟨by omega, by simpa [same] using accepted.1⟩
  · intro accepted
    obtain ⟨report, returned, actual⟩ :=
      (Adapter.check_success_iff policy (buffer source) (buffer candidate) budget).mpr accepted
    exact ⟨candidate, ⟨measured, report⟩, returned, by simp! only [check_eq, actual, bind_tc_ok, attach]⟩

abbrev CertifiedOutcome (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget : InventoryBudget) :=
  { returned // Checked policy.val source candidate measured budget returned }

noncomputable def certifiedCheck (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget : InventoryBudget) :
    Result (CertifiedOutcome policy source candidate measured budget) :=
  match actual : delay.check_candidate source candidate measured policy.val budget with
  | .ok returned => ok ⟨returned, check_returns_checked policy source candidate measured budget returned actual⟩
  | .fail error => .fail error
  | .div => .div

theorem certifiedCheck_erases (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget : InventoryBudget) :
    (do
      let returned ← certifiedCheck policy source candidate measured budget
      ok returned.val) = delay.check_candidate source candidate measured policy.val budget := by
  unfold certifiedCheck
  split <;> simp_all

theorem certifiedCheck_ordinary (policy : AdmittedPolicy) (source candidate : State)
    (measured : Acceptance) (budget : InventoryBudget) :
    ∃ returned, certifiedCheck policy source candidate measured budget = ok returned := by
  obtain ⟨returned, actual, _⟩ := check_ordinary policy source candidate measured budget
  unfold certifiedCheck
  split <;> simp_all

end Navier.SourceProofs.Construction

/-- info: 'Navier.SourceProofs.Construction.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.check_eq

/-- info: 'Navier.SourceProofs.Construction.check_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.check_ordinary

/-- info: 'Navier.SourceProofs.Construction.check_returns_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.check_returns_checked

/-- info: 'Navier.SourceProofs.Construction.check_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.check_exhausted

/-- info: 'Navier.SourceProofs.Construction.check_returns_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.check_returns_success

/-- info: 'Navier.SourceProofs.Construction.check_returns_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.check_returns_refusal

/-- info: 'Navier.SourceProofs.Construction.check_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.check_success_iff

/-- info: 'Navier.SourceProofs.Construction.certifiedCheck_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.certifiedCheck_erases

/-- info: 'Navier.SourceProofs.Construction.certifiedCheck_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.certifiedCheck_ordinary

/-- info: 'Navier.SourceProofs.Construction.Checked.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.Checked.success

/-- info: 'Navier.SourceProofs.Construction.Checked.refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Construction.Checked.refusal
