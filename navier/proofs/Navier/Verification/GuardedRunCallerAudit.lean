import Navier.Verification.GuardedRunCallerRegressions
import Navier.Verification.GuardedRunCallerWorkAccountingAudit
import Navier.Verification.GuardedRunTotalityAudit

/-! Exact axiom guards for the actual caller, both returned owners and the sole
Option.map substitution witness. Admitted totality separately exposes stored owner
inputs and reached native leaves; source/runtime provider correspondence remains explicit. -/

/-- info: 'Navier.Verification.GuardedRunCaller.settle_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.settle_ready

/-- info: 'Navier.Verification.GuardedRunCaller.settle_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.settle_pending

/-- info: 'Navier.Verification.GuardedRunCaller.settle_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.settle_refused

/-- info: 'Navier.Verification.GuardedRunCaller.first_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_ready

/-- info: 'Navier.Verification.GuardedRunCaller.first_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_refused

/-- info: 'Navier.Verification.GuardedRunCaller.first_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_pending

/-- info: 'Navier.Verification.GuardedRunCaller.first_ready_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_ready_settled

/-- info: 'Navier.Verification.GuardedRunCaller.first_refused_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_refused_settled

/-- info: 'Navier.Verification.GuardedRunCaller.copy_run_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.copy_run_put

/-- info: 'Navier.Verification.GuardedRunCaller.copy_run_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.copy_run_self

/-- info: 'Navier.Verification.GuardedRunCaller.settlement_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.settlement_total

/-- info: 'Navier.Verification.GuardedRunCaller.first_session_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_session_total

/-- info: 'Navier.Verification.GuardedRunCaller.begin_refusal_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.begin_refusal_balance

/-- info: 'Navier.Verification.GuardedRunCaller.first_session_begin_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_session_begin_refused

/-- info: 'Navier.Verification.GuardedRunCaller.session_then_begin_canceled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.session_then_begin_canceled

/-- info: 'Navier.Verification.GuardedRunCaller.session_then_begin_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.session_then_begin_refused

/-- info: 'Navier.Verification.GuardedRunCaller.first_session_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.first_session_complete

/-- info: 'Navier.Verification.GuardedRunCaller.session_then_begin_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCaller.session_then_begin_complete

/-- info: 'Navier.Verification.GuardedContinuationInvariant.History.retained_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.History.retained_context

/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.run_oversized_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.run_oversized_transport

/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.run_public_total_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.run_public_total_transport

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.admission_boundary_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.admission_boundary_256

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.admission_boundary_257' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.admission_boundary_257

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.begin_refusal_completes_without_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.begin_refusal_completes_without_admission

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.oversized_first_batch_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.oversized_first_batch_refuses

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.oversized_first_batch_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.oversized_first_batch_completes

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.one_credit_oversized_first_is_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.one_credit_oversized_first_is_size

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.oversized_second_keeps_first_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.oversized_second_keeps_first_history

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.oversized_first_rebegin_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.oversized_first_rebegin_refused

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.zero_fuel_skips_both_batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.zero_fuel_skips_both_batches

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.ordinal_refusal_skips_both_batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.ordinal_refusal_skips_both_batches

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.ready_first_batch_skips_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.ready_first_batch_skips_second

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.ready_first_batch_completes_without_second_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.ready_first_batch_completes_without_second_admission

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.ready_installs_all_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.ready_installs_all_six

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.pending_cancellation_restores_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.pending_cancellation_restores_source

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.refused_cancellation_restores_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.refused_cancellation_restores_source

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.returned_work_and_capture_are_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.returned_work_and_capture_are_exact

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.rebegin_keeps_all_work_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.rebegin_keeps_all_work_budgets

/-- info: 'Navier.Verification.GuardedRunCallerRegressions.rebegin_keeps_first_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerRegressions.rebegin_keeps_first_report

/-- info: 'Navier.GuardedRunCallerSource.OptionMapBridge.expected_map_eq_canonical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.GuardedRunCallerSource.OptionMapBridge.expected_map_eq_canonical

/-- info: 'Navier.GuardedRunCallerSource.OptionMapBridge.unit_map_eq_expected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.GuardedRunCallerSource.OptionMapBridge.unit_map_eq_expected

/-- info: 'Navier.GuardedRunCallerSource.OptionMapBridge.unit_map_eq_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.GuardedRunCallerSource.OptionMapBridge.unit_map_eq_canonical

/-- info: 'Navier.GuardedRunCallerSource.OptionMapWitness.substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.GuardedRunCallerSource.OptionMapWitness.substitution

/-- info: 'Navier.GuardedRunCallerSource.ElaborationRegression.tuple_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.GuardedRunCallerSource.ElaborationRegression.tuple_match
