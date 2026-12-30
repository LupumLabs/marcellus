import Mhd.Restart.Checkpoint

/-! Axiom audit of the checkpoint word decisions. -/

/-- info: 'Mhd.Checkpoint.fits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.fits_spec

/-- info: 'Mhd.Checkpoint.finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.finite_spec

/-- info: 'Mhd.Checkpoint.gauge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.gauge_spec

/-- info: 'Mhd.Checkpoint.within_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.within_spec

/-- info: 'Mhd.Checkpoint.units_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.units_strict

/-- info: 'Mhd.Checkpoint.within_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.within_units

/-- info: 'Mhd.Checkpoint.limit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.limit_spec

/-- info: 'Mhd.Checkpoint.block_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Checkpoint.block_fits
