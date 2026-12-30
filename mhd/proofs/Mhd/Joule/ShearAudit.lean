import Mhd.Joule.ShearMode

/-! Axiom audit for the two periodic shear response laws. -/

/-- info: 'Mhd.ResolvedShear.captured_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.captured_row

/-- info: 'Mhd.ResolvedShear.projected_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.projected_current

/-- info: 'Mhd.ResolvedShear.current_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.current_unique

/-- info: 'Mhd.ResolvedShear.projected_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.projected_heat

/-- info: 'Mhd.ResolvedShear.mid_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.mid_gain

/-- info: 'Mhd.ResolvedShear.quadratic_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.quadratic_gain

/-- info: 'Mhd.ResolvedShear.mode_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.mode_force

/-- info: 'Mhd.ResolvedShear.transfer_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.ResolvedShear.transfer_response
