import Navier.MomentumVorticitySource.Meaning

/-! Axiom guards for the completed phase source bridge and exact rate ledger. -/

/-- info: 'Navier.MomentumVorticitySource.coefficientWords_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.MomentumVorticitySource.coefficientWords_at

/-- info: 'Navier.MomentumVorticitySource.phase_operands_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.MomentumVorticitySource.phase_operands_source

/-- info: 'Navier.MomentumVorticitySource.phase_operands_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.MomentumVorticitySource.phase_operands_refusal_iff

/-- info: 'Navier.MomentumVorticitySource.captured_ledger_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.MomentumVorticitySource.captured_ledger_balance

/-- info: 'Navier.MomentumVorticitySource.captured_pressure_annihilation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.MomentumVorticitySource.captured_pressure_annihilation

/-- info: 'Navier.Grid3.VorticityPhaseLedger.curlField_diffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VorticityPhaseLedger.curlField_diffusion

/-- info: 'Navier.Grid3.VorticityPhaseLedger.diffusion_rate_jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VorticityPhaseLedger.diffusion_rate_jumps

/-- info: 'Navier.Grid3.VorticityPhaseLedger.forward_euler_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VorticityPhaseLedger.forward_euler_change

/-- info: 'Navier.Grid3.VorticityPhaseLedger.backward_euler_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VorticityPhaseLedger.backward_euler_balance

/-- info: 'Navier.Grid3.VorticityPhaseLedger.phase_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VorticityPhaseLedger.phase_change
