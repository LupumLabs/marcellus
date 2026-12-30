import Mhd.Helicity.Primitive

/-! Axiom audit of periodic reconstruction and Kuhn Whitney helicity. -/

/-- info: 'Mhd.PeriodicHelicity.advance_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.advance_spec

/-- info: 'Mhd.PeriodicHelicity.curl_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.curl_spec

/-- info: 'Mhd.PeriodicHelicity.interior' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.interior

/-- info: 'Mhd.PeriodicHelicity.pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.pair_spec

/-- info: 'Mhd.PeriodicHelicity.omit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.omit_zero

/-- info: 'Mhd.PeriodicHelicity.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.evaluate_spec

/-- info: 'Mhd.PeriodicHelicity.closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.closed

/-- info: 'Mhd.PeriodicHelicity.seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.seam

/-- info: 'Mhd.PeriodicHelicity.reduction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.reduction

/-- info: 'Mhd.PeriodicHelicity.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.jump

/-- info: 'Mhd.PeriodicHelicity.telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.telescope

/-- info: 'Mhd.PeriodicHelicity.plane_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.plane_zero

/-- info: 'Mhd.PeriodicHelicity.transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.transverse

/-- info: 'Mhd.PeriodicHelicity.Solenoidal.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.Solenoidal.turn

/-- info: 'Mhd.PeriodicHelicity.Centered.turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.Centered.turn

/-- info: 'Mhd.PeriodicHelicity.boundary_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.boundary_jump

/-- info: 'Mhd.PeriodicHelicity.recovered_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.recovered_transverse

/-- info: 'Mhd.PeriodicHelicity.recovered_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.recovered_longitudinal

/-- info: 'Mhd.PeriodicHelicity.centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.centered

/-- info: 'Mhd.PeriodicHelicity.centered_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.centered_closed

/-- info: 'Mhd.PeriodicHelicity.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.total

/-- info: 'Mhd.PeriodicHelicity.reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.PeriodicHelicity.reconstruction
