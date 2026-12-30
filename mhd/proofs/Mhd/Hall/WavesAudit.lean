import Mhd.Hall.Waves

/-! Axiom audit of the signed Hall wave reference. -/

/-- info: 'Mhd.Waves.signed_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Waves.signed_modes

/-- info: 'Mhd.Waves.damped_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Waves.damped_inverse

/-- info: 'Mhd.Waves.midpoint_equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Waves.midpoint_equations

/-- info: 'Mhd.Waves.gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Waves.gain

/-- info: 'Mhd.Waves.midpoint_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Waves.midpoint_loss

/-- info: 'Mhd.Waves.signed_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Waves.signed_phase

/-- info: 'Mhd.Waves.helicity_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Waves.helicity_layer
