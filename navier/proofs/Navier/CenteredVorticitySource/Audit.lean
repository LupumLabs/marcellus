import Navier.CenteredVorticitySource.Meaning

/-! Kernel axiom checks for the captured operand map and signed rates. -/

/-- info: 'Navier.CenteredVorticitySource.phase_operands_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CenteredVorticitySource.phase_operands_refusal_iff

/-- info: 'Navier.CenteredVorticitySource.captured_ledger_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CenteredVorticitySource.captured_ledger_balance

/-- info: 'Navier.Grid3.CenteredVorticityPhaseLedger.curl_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CenteredVorticityPhaseLedger.curl_residual

/-- info: 'Navier.Grid3.CenteredVorticityPhaseLedger.phase_defect_convection_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CenteredVorticityPhaseLedger.phase_defect_convection_gap

/-- info: 'Navier.Grid3.CenteredVorticityPhaseLedger.losses_nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CenteredVorticityPhaseLedger.losses_nonpositive
