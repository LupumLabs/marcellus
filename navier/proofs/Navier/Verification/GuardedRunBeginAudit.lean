import Navier.Verification.GuardedRunBeginRegressions
import Navier.GuardedRunBeginSource.Types
import Kripke.Funs

/-! Axiom guards for actual public begin, run/cancel composition and edge cases.
The imported gate is the concrete source-derived Minerva owner. Its marking
and remaining fields correspond to the frozen execution.rs with SHA-256
ff1303f14868274bc426d458d6adaf52583797c24b6e8361be1298f79a728c29.
The source/artifact binding is recorded by the focused check receipt; native
extraction correspondence remains a separate assurance boundary. -/
namespace Navier.Verification.GuardedRunBegin.Provider

open Aeneas Aeneas.Std Result

set_option autoImplicit false

theorem gate_owner_fields {X : Type}
    (gate : _root_.minerva.metis.petri.execution.PetriExecution X) :
    _root_.minerva.metis.petri.execution.PetriExecution.mk gate.net
      ⟨gate.state.marking, gate.state.candidate, gate.state.«local», gate.state.remaining⟩ = gate := rfl

theorem gate_marking {X : Type}
    (gate : _root_.minerva.metis.petri.execution.PetriExecution X) :
    _root_.minerva.metis.petri.execution.PetriExecution.marking gate =
      ok (alloc.vec.Vec.deref gate.state.marking) := rfl

theorem gate_remaining {X : Type}
    (gate : _root_.minerva.metis.petri.execution.PetriExecution X) :
    _root_.minerva.metis.petri.execution.PetriExecution.remaining gate = ok gate.state.remaining := rfl

end Navier.Verification.GuardedRunBegin.Provider

/-- info: 'Navier.Verification.GuardedRunBegin.Provider.gate_owner_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Provider.gate_owner_fields
/-- info: 'Navier.Verification.GuardedRunBegin.Provider.gate_marking' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Provider.gate_marking
/-- info: 'Navier.Verification.GuardedRunBegin.Provider.gate_remaining' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Provider.gate_remaining

/-- info: 'Navier.Verification.GuardedRunBegin.remaining_actions_projection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.remaining_actions_projection

/-- info: 'Navier.Verification.GuardedRunBegin.marking_projection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.marking_projection

/-- info: 'Navier.Verification.GuardedRunBegin.manifest_clone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.manifest_clone

/-- info: 'Navier.Verification.GuardedRunBegin.stage_delay_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.stage_delay_ordinal

/-- info: 'Navier.Verification.GuardedRunBegin.stage_delay_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.stage_delay_returned

/-- info: 'Navier.Verification.GuardedRunBegin.begin_zero_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.begin_zero_fuel

/-- info: 'Navier.Verification.GuardedRunBegin.guarded_begin_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.guarded_begin_ordinal

/-- info: 'Navier.Verification.GuardedRunBegin.begin_ordinal_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.begin_ordinal_refusal

/-- info: 'Navier.Verification.GuardedRunBegin.begin_success_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.begin_success_wrapper

/-- info: 'Navier.Verification.GuardedRunBegin.guarded_success_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.guarded_success_wrapper

/-- info: 'Navier.Verification.GuardedRunBegin.begin_refused_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.begin_refused_wrapper

/-- info: 'Navier.Verification.GuardedRunBegin.guarded_refused_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.guarded_refused_wrapper

/-- info: 'Navier.Verification.GuardedRunBegin.begin_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.begin_success

/-- info: 'Navier.Verification.GuardedRunBegin.begin_refusal_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.begin_refusal_cases

/-- info: 'Navier.Verification.GuardedRunBegin.Refused.fuel_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Refused.fuel_retained

/-- info: 'Navier.Verification.GuardedRunBegin.Refused.begin_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Refused.begin_debit

/-- info: 'Navier.Verification.GuardedRunBegin.Refused.debit_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Refused.debit_cases

/-- info: 'Navier.Verification.GuardedRunBegin.Refused.state_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Refused.state_retained

/-- info: 'Navier.Verification.GuardedRunBegin.Refused.accepted_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Refused.accepted_retained

/-- info: 'Navier.Verification.GuardedRunBegin.Success.fuel_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.fuel_retained

/-- info: 'Navier.Verification.GuardedRunBegin.Success.pending_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.pending_custody

/-- info: 'Navier.Verification.GuardedRunBegin.Success.initial_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.initial_history

/-- info: 'Navier.Verification.GuardedRunBegin.Success.initial_charged_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.initial_charged_history

/-- info: 'Navier.Verification.GuardedRunBegin.Success.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.invariant

/-- info: 'Navier.Verification.GuardedRunBegin.Success.begin_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.begin_debit

/-- info: 'Navier.Verification.GuardedRunBegin.Success.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.cancel

/-- info: 'Navier.Verification.GuardedRunBegin.Success.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.run_total

/-- info: 'Navier.Verification.GuardedRunBegin.Success.run_oversized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.run_oversized

/-- info: 'Navier.Verification.GuardedRunBegin.Success.cancel_after_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.Success.cancel_after_history

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.zero_fuel_precedes_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.zero_fuel_precedes_ordinal

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.ordinal_refusal_charges_only_begin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.ordinal_refusal_charges_only_begin

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.success_copies_manifest_request_and_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.success_copies_manifest_request_and_phase

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.success_starts_both_histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.success_starts_both_histories

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.one_credit_begin_leaves_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.one_credit_begin_leaves_zero

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.one_credit_begin_cannot_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.one_credit_begin_cannot_dispatch

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.one_credit_begin_stops_before_first_helper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.one_credit_begin_stops_before_first_helper

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.cancellation_keeps_begin_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.cancellation_keeps_begin_charge

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.manifest_bound_is_not_inferred_from_begin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.manifest_bound_is_not_inferred_from_begin

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.free_stage_refusal_still_charges_begin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.free_stage_refusal_still_charges_begin

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.charged_stage_refusal_keeps_both_debits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.charged_stage_refusal_keeps_both_debits

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.supplied_success_cannot_install_after_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.supplied_success_cannot_install_after_refusal

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.projection_requires_first_marking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.projection_requires_first_marking

/-- info: 'Navier.Verification.GuardedRunBeginRegressions.empty_gate_marking_excludes_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginRegressions.empty_gate_marking_excludes_projection

/-- info: 'Navier.Verification.GuardedRunBegin.branch_inline_inverse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.branch_inline_inverse

/-- info: 'Navier.Verification.GuardedRunBegin.inline_inverse_branch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBegin.inline_inverse_branch
