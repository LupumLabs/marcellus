import Mhd.Eddy.Pulse

/-! Axiom audit for a driven winding and subsequent free decay. -/

/-- info: 'Mhd.Eddy.Pulse.factor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Pulse.factor_bounds

/-- info: 'Mhd.Eddy.Pulse.next_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Pulse.next_current

/-- info: 'Mhd.Eddy.Pulse.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Pulse.phase

/-- info: 'Mhd.Eddy.Pulse.pulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Pulse.pulse

/-- info: 'Mhd.Eddy.Pulse.stiff_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Pulse.stiff_reversal
