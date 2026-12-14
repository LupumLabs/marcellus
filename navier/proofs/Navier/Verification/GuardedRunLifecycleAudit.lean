import Navier.Verification.GuardedRunLifecycleRegressions

/-! Exact axiom audit for variant-preserving callback transport and public commit
restoration. Native arithmetic, translation adequacy and runtime/provider source
correspondence retain the accepted boundary; they are not new Lean axioms. -/

/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.loans_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.loans_put
/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.put_loans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.put_loans
/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.step_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.step_transport
/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.loop_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.loop_transport
/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.admitted_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.admitted_transport
/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.public_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.public_transport
/-- info: 'Navier.Verification.GuardedRunExecution.LoanTransport.run_total_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.LoanTransport.run_total_transport
/-- info: 'Navier.Verification.GuardedRunLifecycle.begin_wrapper_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycle.begin_wrapper_transport
/-- info: 'Navier.Verification.GuardedRunLifecycle.guarded_wrapper_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycle.guarded_wrapper_transport
/-- info: 'Navier.Verification.GuardedRunLifecycle.begin_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycle.begin_transport
/-- info: 'Navier.Verification.GuardedRunLifecycle.owner_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycle.owner_transport
/-- info: 'Navier.Verification.GuardedRunLifecycle.run_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycle.run_transport
/-- info: 'Navier.Verification.GuardedRunLifecycle.ready_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycle.ready_completion
/-- info: 'Navier.Verification.GuardedRunLifecycle.completion_semantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycle.completion_semantics
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.changed_loans_reach_public_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.changed_loans_reach_public_owner
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.changed_loans_preserve_public_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.changed_loans_preserve_public_context
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.actual_ready_needs_no_assumed_commit_or_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.actual_ready_needs_no_assumed_commit_or_callback
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.commit_installs_candidate_and_all_ledgers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.commit_installs_candidate_and_all_ledgers
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.commit_keeps_manifest_gate_and_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.commit_keeps_manifest_gate_and_operator
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.commit_receipt_keeps_interval_and_original_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.commit_receipt_keeps_interval_and_original_source
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.commit_keeps_all_three_distinct_resource_debits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.commit_keeps_all_three_distinct_resource_debits
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.commit_keeps_reached_budget_balances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.commit_keeps_reached_budget_balances
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.pending_batch_cancellation_keeps_source_and_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.pending_batch_cancellation_keeps_source_and_fuel
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.refused_batch_cancellation_keeps_source_and_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.refused_batch_cancellation_keeps_source_and_fuel
/-- info: 'Navier.Verification.GuardedRunLifecycleRegressions.refused_begin_ignores_changed_success_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunLifecycleRegressions.refused_begin_ignores_changed_success_payload
