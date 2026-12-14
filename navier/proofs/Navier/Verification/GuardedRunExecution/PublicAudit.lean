import Navier.Verification.GuardedRunExecution.PublicRegressions

/-! Axiom guards for the exact public slice entry and copy helper.
Cached upstream and native/source correspondence remain explicit trust boundaries. -/

/-- info: 'Navier.Verification.GuardedRunExecution.copy_instructions_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copy_instructions_total
/-- info: 'Navier.Verification.GuardedRunExecution.copy_instructions_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copy_instructions_contents
/-- info: 'Navier.Verification.GuardedRunExecution.copied_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copied_prefix
/-- info: 'Navier.Verification.GuardedRunExecution.copied_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copied_suffix
/-- info: 'Navier.Verification.GuardedRunExecution.copied_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copied_index
/-- info: 'Navier.Verification.GuardedRunExecution.copied_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copied_length
/-- info: 'Navier.Verification.GuardedRunExecution.copy_instructions_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copy_instructions_mismatch
/-- info: 'Navier.Verification.GuardedRunExecution.copy_instructions_range_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copy_instructions_range_failure
/-- info: 'Navier.Verification.GuardedRunExecution.slice_inputs_zero_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.slice_inputs_zero_fuel
/-- info: 'Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.fuel_reachable_inputs_of_slice
/-- info: 'Navier.Verification.GuardedRunExecution.run_from_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_from_admitted
/-- info: 'Navier.Verification.GuardedRunExecution.run_from_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_from_loop
/-- info: 'Navier.Verification.GuardedRunExecution.run_oversized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_oversized
/-- info: 'Navier.Verification.GuardedRunExecution.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_total
/-- info: 'Navier.Verification.GuardedRunExecution.copy_boundary_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copy_boundary_0
/-- info: 'Navier.Verification.GuardedRunExecution.copy_boundary_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copy_boundary_256
/-- info: 'Navier.Verification.GuardedRunExecution.copied_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copied_resume
/-- info: 'Navier.Verification.GuardedRunExecution.copied_borrowed_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copied_borrowed_slabs
/-- info: 'Navier.Verification.GuardedRunExecution.run_empty_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_empty_batch
/-- info: 'Navier.Verification.GuardedRunExecution.run_zero_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_zero_fuel
/-- info: 'Navier.Verification.GuardedRunExecution.run_boundary_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_boundary_256
/-- info: 'Navier.Verification.GuardedRunExecution.run_boundary_257' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_boundary_257
/-- info: 'Navier.Verification.GuardedRunExecution.run_early_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_early_ready
/-- info: 'Navier.Verification.GuardedRunExecution.run_early_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_early_refusal
/-- info: 'Navier.Verification.GuardedRunExecution.run_resume_then_early_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_resume_then_early_ready
/-- info: 'Navier.Verification.GuardedRunExecution.run_paid_stutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.run_paid_stutter
/-- info: 'Navier.Verification.GuardedRunExecution.copied_last_valid_index_255' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunExecution.copied_last_valid_index_255

#check Navier.Verification.GuardedRunExecution.copy_instructions_total
#check Navier.Verification.GuardedRunExecution.run_total
#check Navier.Verification.GuardedRunExecution.run_oversized
