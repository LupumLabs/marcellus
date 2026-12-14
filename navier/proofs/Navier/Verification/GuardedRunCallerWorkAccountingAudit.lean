import Navier.Verification.GuardedRunCallerWorkAccountingRegressions

/-! Exact axiom guards for source-derived work debits and observed caller returns.
Native normal return and compiler/runtime correspondence remain outer boundaries. -/

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.derivative_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.derivative_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.affine_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.affine_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.endpoint_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.endpoint_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.assessment_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.assessment_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.public_assessment_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.public_assessment_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.prepared_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.prepared_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.audited_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.audited_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.stage_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.stage_work

/-- info: 'Navier.Verification.GuardedRunBeginWorkAccounting.begin_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunBeginWorkAccounting.begin_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccounting.first_session_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccounting.first_session_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccounting.session_then_begin_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccounting.session_then_begin_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccounting.FirstWork.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccounting.FirstWork.bounds

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccounting.FirstWork.begun_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccounting.FirstWork.begun_paid

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccounting.PairWork.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccounting.PairWork.total

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccounting.PairWork.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccounting.PairWork.bounds

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccounting.PairWork.both_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccounting.PairWork.both_paid

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.derivative_exhaustion_has_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.derivative_exhaustion_has_no_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.affine_exhaustion_retains_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.affine_exhaustion_retains_derivative

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.endpoint_exhaustion_retains_two_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.endpoint_exhaustion_retains_two_rhs

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.endpoint_refusal_retains_full_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.endpoint_refusal_retains_full_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.zero_fuel_has_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.zero_fuel_has_no_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.ordinal_refusal_has_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.ordinal_refusal_has_no_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.begin_cannot_spend_endpoint_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.begin_cannot_spend_endpoint_alone

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.begin_cannot_spend_three_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.begin_cannot_spend_three_rhs

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.canceled_first_session_keeps_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.canceled_first_session_keeps_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.refused_first_session_keeps_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.refused_first_session_keeps_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.two_canceled_sessions_keep_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.two_canceled_sessions_keep_work

/-- info: 'Navier.Verification.GuardedRunCallerWorkAccountingRegressions.pair_cannot_refund_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunCallerWorkAccountingRegressions.pair_cannot_refund_work
