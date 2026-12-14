import Navier.Verification.GuardedRunExecution.Step

/-! Strict diagnostic axiom audit. The theorem has the existing public-operation
and stored-word source/model premises. This is not native/source qualification. -/

/-- info: 'Navier.Verification.GuardedRunExecution.body_flattened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.body_flattened
/-- info: 'Navier.Verification.GuardedRunExecution.batch_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.batch_ended
/-- info: 'Navier.Verification.GuardedRunExecution.fuel_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.fuel_exhausted
/-- info: 'Navier.Verification.GuardedRunExecution.replace_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.replace_success
/-- info: 'Navier.Verification.GuardedRunExecution.replace_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.replace_refusal
/-- info: 'Navier.Verification.GuardedRunExecution.resume_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.resume_pending
/-- info: 'Navier.Verification.GuardedRunExecution.resume_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.resume_ready
/-- info: 'Navier.Verification.GuardedRunExecution.Step.ledger_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.Step.ledger_extension
/-- info: 'Navier.Verification.GuardedRunExecution.Step.successor_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.Step.successor_index
/-- info: 'Navier.Verification.GuardedRunExecution.step_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.step_total
/-- info: 'Navier.Verification.GuardedRunExecution.ledger_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.ledger_accounting
/-- info: 'Navier.Verification.GuardedRunExecution.one_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.one_step

#check Navier.Verification.GuardedRunExecution.one_step
