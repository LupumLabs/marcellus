import Mhd.Helicity.Oblique

/-! Axiom audit of the oblique wave reference. -/

/-- info: 'Mhd.Oblique.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.measured

/-- info: 'Mhd.Oblique.stencil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.stencil

/-- info: 'Mhd.Oblique.eigenmode' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.eigenmode

/-- info: 'Mhd.Oblique.plane' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.plane

/-- info: 'Mhd.Oblique.energy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.energy

/-- info: 'Mhd.Oblique.represented' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.represented

/-- info: 'Mhd.Oblique.signed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.signed_total

/-- info: 'Mhd.Oblique.units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.units

/-- info: 'Mhd.Oblique.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.step_iff

/-- info: 'Mhd.Oblique.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.free

/-- info: 'Mhd.Oblique.held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.held

/-- info: 'Mhd.Oblique.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Oblique.work
