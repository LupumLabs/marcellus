import Navier.Verification.GuardedRunExecution.LoopRegressions

/-! Exact axiom guards for the complete conditional loop/wrapper proof and its
named behavior corollaries. Cached upstream remains an explicit trust input. -/

/-- info: 'Navier.Verification.GuardedRunExecution.Step.continue_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.Step.continue_debit
/-- info: 'Navier.Verification.GuardedRunExecution.runLoop_flattened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.runLoop_flattened
/-- info: 'Navier.Verification.GuardedRunExecution.runLoop_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.runLoop_done
/-- info: 'Navier.Verification.GuardedRunExecution.runLoop_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.runLoop_cont
/-- info: 'Navier.Verification.GuardedRunExecution.Step.work_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.Step.work_balance
/-- info: 'Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_ended
/-- info: 'Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_zero
/-- info: 'Navier.Verification.GuardedRunExecution.reached_inputs_of_fuel_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.reached_inputs_of_fuel_reachable
/-- info: 'Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_of_actual_constructors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_of_actual_constructors
/-- info: 'Navier.Verification.GuardedRunExecution.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_spec
/-- info: 'Navier.Verification.GuardedRunExecution.loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_total
/-- info: 'Navier.Verification.GuardedRunExecution.run_admitted_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_admitted_loop_total
/-- info: 'Navier.Verification.GuardedRunExecution.run_admitted_from_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_admitted_from_loop
/-- info: 'Navier.Verification.GuardedRunExecution.run_admitted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_admitted_total
/-- info: 'Navier.Verification.GuardedRunExecution.loop_empty_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_empty_batch
/-- info: 'Navier.Verification.GuardedRunExecution.loop_zero_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_zero_fuel
/-- info: 'Navier.Verification.GuardedRunExecution.loop_early_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_early_ready
/-- info: 'Navier.Verification.GuardedRunExecution.loop_early_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_early_refusal
/-- info: 'Navier.Verification.GuardedRunExecution.loop_resume_pending_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_resume_pending_last
/-- info: 'Navier.Verification.GuardedRunExecution.loop_last_valid_index_255' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_last_valid_index_255
/-- info: 'Navier.Verification.GuardedRunExecution.loop_paid_stutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.loop_paid_stutter
/-- info: 'Navier.Verification.GuardedRunExecution.run_admitted_empty_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_admitted_empty_batch
/-- info: 'Navier.Verification.GuardedRunExecution.run_admitted_zero_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_admitted_zero_fuel

#check Navier.Verification.GuardedRunExecution.run_admitted_loop_total
#check Navier.Verification.GuardedRunExecution.run_admitted_total
