import Mhd.Restart.WordSum

/-! Axiom checks for signed fixed-width summation. -/

/-- info: 'Mhd.WordSum.combine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.combine_spec

/-- info: 'Mhd.WordSum.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.loop_spec

/-- info: 'Mhd.WordSum.deposit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.deposit_spec

/-- info: 'Mhd.WordSum.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.add_spec

/-- info: 'Mhd.WordSum.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.zero

/-- info: 'Mhd.WordSum.exact_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.exact_sum

/-- info: 'Mhd.WordSum.real_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.real_sum

/-- info: 'Mhd.WordSum.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.WordSum.pressure
