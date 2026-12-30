import Mhd.Bridges.CoupledBinder
import Mhd.Hall.CoupledStep

/-! Audit of the extracted decisions, exact scalar interpretation and midpoint model. -/

/-- info: 'Mhd.CoupledArithmetic.motion_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledArithmetic.motion_match

/-- info: 'Mhd.CoupledArithmetic.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledArithmetic.inverse_spec

/-- info: 'Mhd.CoupledArithmetic.dispersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledArithmetic.dispersion

/-- info: 'Mhd.CoupledArithmetic.circular_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledArithmetic.circular_mode

/-- info: 'Mhd.CoupledArithmetic.phase_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledArithmetic.phase_angle

/-- info: 'Mhd.CoupledArithmetic.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledArithmetic.phase

/-- info: 'Mhd.CoupledArithmetic.modal_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledArithmetic.modal_step

/-- info: 'Mhd.CoupledBinder.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledBinder.check_iff

/-- info: 'Mhd.CoupledBinder.keep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledBinder.keep_iff

/-- info: 'Mhd.CoupledBinder.nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledBinder.nearest

/-- info: 'Mhd.CoupledStep.divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledStep.divergence

/-- info: 'Mhd.CoupledStep.flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledStep.flux

/-- info: 'Mhd.CoupledStep.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledStep.exchange

/-- info: 'Mhd.CoupledStep.midpoint_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledStep.midpoint_delta

/-- info: 'Mhd.CoupledStep.midpoint_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledStep.midpoint_balance
