import Navier.FreeSurface.BoundaryRegressions

/-! Trusted assumptions of the emitted boundary contracts and regressions. -/

/-- info: 'Navier.FreeSurface.Boundary.charge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.charge_zero
/-- info: 'Navier.FreeSurface.Boundary.charge_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.charge_positive
/-- info: 'Navier.FreeSurface.Boundary.charge_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.charge_total
/-- info: 'Navier.FreeSurface.Boundary.prepare_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.prepare_returned
/-- info: 'Navier.FreeSurface.Boundary.prepare_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.prepare_work
/-- info: 'Navier.FreeSurface.Boundary.prepare_positive_spent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.prepare_positive_spent
/-- info: 'Navier.FreeSurface.Boundary.prepare_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.prepare_no_work
/-- info: 'Navier.FreeSurface.Boundary.prepare_of_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.prepare_of_calls
/-- info: 'Navier.FreeSurface.Boundary.cancel_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.cancel_exact
/-- info: 'Navier.FreeSurface.Boundary.cancel_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.cancel_restores
/-- info: 'Navier.FreeSurface.Boundary.refusal_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.refusal_restores
/-- info: 'Navier.FreeSurface.Boundary.sequence_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.sequence_total
/-- info: 'Navier.FreeSurface.Boundary.commit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.commit_total
/-- info: 'Navier.FreeSurface.Boundary.advance_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Boundary.advance_prepared
/-- info: 'Navier.FreeSurface.BoundaryRegressions.no_work_skips_malformed_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.no_work_skips_malformed_packet
/-- info: 'Navier.FreeSurface.BoundaryRegressions.malformed_packet_spends_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.malformed_packet_spends_one
/-- info: 'Navier.FreeSurface.BoundaryRegressions.repeated_refusal_cannot_refund' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.repeated_refusal_cannot_refund
/-- info: 'Navier.FreeSurface.BoundaryRegressions.cancellation_preserves_spent_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.cancellation_preserves_spent_credit
/-- info: 'Navier.FreeSurface.BoundaryRegressions.successful_callback_error_restores_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.successful_callback_error_restores_owner
/-- info: 'Navier.FreeSurface.BoundaryRegressions.maximal_credit_debits_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.maximal_credit_debits_once
/-- info: 'Navier.FreeSurface.BoundaryRegressions.commit_wraps_both_counters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.commit_wraps_both_counters
/-- info: 'Navier.FreeSurface.BoundaryRegressions.commit_advances_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.BoundaryRegressions.commit_advances_from_zero
