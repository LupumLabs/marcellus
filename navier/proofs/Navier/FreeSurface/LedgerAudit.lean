import Navier.FreeSurface.LedgerRegressions

/-! Trusted assumptions of the emitted ledger contracts and regressions. -/

/-- info: 'Navier.FreeSurface.Ledger.replace_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.replace_exact
/-- info: 'Navier.FreeSurface.Ledger.replace_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.replace_total
/-- info: 'Navier.FreeSurface.Ledger.chart_charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.chart_charge_bound
/-- info: 'Navier.FreeSurface.Ledger.uniform_template_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.uniform_template_caps
/-- info: 'Navier.FreeSurface.Ledger.install_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.install_total
/-- info: 'Navier.FreeSurface.Ledger.map_sum_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.map_sum_set
/-- info: 'Navier.FreeSurface.Ledger.ring_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.ring_caps
/-- info: 'Navier.FreeSurface.Ledger.next_ring_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.next_ring_caps
/-- info: 'Navier.FreeSurface.Ledger.prospective_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.prospective_total
/-- info: 'Navier.FreeSurface.Ledger.new_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.new_bounded
/-- info: 'Navier.FreeSurface.Ledger.install_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.install_bounded
/-- info: 'Navier.FreeSurface.Ledger.prospective_install' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.prospective_install
/-- info: 'Navier.FreeSurface.Ledger.prospective_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Ledger.prospective_returns
/-- info: 'Navier.FreeSurface.LedgerRegressions.fourth_event_exact_totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.fourth_event_exact_totals
/-- info: 'Navier.FreeSurface.LedgerRegressions.fourth_event_install_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.fourth_event_install_consistent
/-- info: 'Navier.FreeSurface.LedgerRegressions.fifth_event_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.fifth_event_refuses
/-- info: 'Navier.FreeSurface.LedgerRegressions.eviction_permits_four_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.eviction_permits_four_events
/-- info: 'Navier.FreeSurface.LedgerRegressions.eviction_install_exact_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.eviction_install_exact_ring
/-- info: 'Navier.FreeSurface.LedgerRegressions.last_slot_zero_install_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.last_slot_zero_install_wraps
/-- info: 'Navier.FreeSurface.LedgerRegressions.new_ledger_has_513_zero_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.new_ledger_has_513_zero_slots
/-- info: 'Navier.FreeSurface.LedgerRegressions.replace_underflow_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.replace_underflow_refuses
/-- info: 'Navier.FreeSurface.LedgerRegressions.replace_overflow_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.replace_overflow_refuses
/-- info: 'Navier.FreeSurface.LedgerRegressions.full_width_replacement_subtracts_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.full_width_replacement_subtracts_first
/-- info: 'Navier.FreeSurface.LedgerRegressions.inconsistent_event_total_refuses_normally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.LedgerRegressions.inconsistent_event_total_refuses_normally
