import Navier.Verification.GuardedRunExecution.Custody

/-! Actual-return callback custody under the existing conditional source/model
profile. No arbitrary callback-payload or native/source adequacy claim. -/

/-- info: 'Navier.Verification.GuardedRunExecution.Step.callback_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.Step.callback_custody
/-- info: 'Navier.Verification.GuardedRunExecution.one_step_with_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.one_step_with_callback

#check Navier.Verification.GuardedRunExecution.Step.callback_custody
#check Navier.Verification.GuardedRunExecution.one_step_with_callback
