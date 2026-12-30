import Mhd.Case.Laws

/-! Axiom audit of the physical scaling identities and reference problems. -/

/-- info: 'Mhd.Case.shear_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Case.shear_eval

/-- info: 'Mhd.Case.wave_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Case.wave_eval

/-- info: 'Mhd.Case.shear_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Case.shear_groups

/-- info: 'Mhd.Case.wave_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Case.wave_groups

/-- info: 'Mhd.Case.ring_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Case.ring_groups

/-- info: 'Mhd.Case.uniform_damping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Case.uniform_damping

/-- info: 'Mhd.Case.ring_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Case.ring_refinement
