import Mhd.Helicity.Axial

/-! Axiom audit for the axial projection and helicity scan. -/

/-- info: 'Mhd.Axial.fluctuation_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.fluctuation_spec

/-- info: 'Mhd.Axial.mean_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.mean_difference

/-- info: 'Mhd.Axial.guide_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.guide_invariant

/-- info: 'Mhd.Axial.centered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.centered

/-- info: 'Mhd.Axial.kuhn_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.kuhn_cube

/-- info: 'Mhd.Axial.accumulate_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.accumulate_spec

/-- info: 'Mhd.Axial.scan_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.scan_spec

/-- info: 'Mhd.Axial.shift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.shift

/-- info: 'Mhd.Axial.projected_helicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.projected_helicity

/-- info: 'Mhd.Axial.physical_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Axial.physical_scale
