import Mhd.Eddy.Fixture
import Mhd.Eddy.Uniqueness

/-! Axiom audit of the exact eddy-current interval. -/

/-- info: 'Mhd.Eddy.assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.assembly

/-- info: 'Mhd.Eddy.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.advance

/-- info: 'Mhd.Eddy.faraday_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.faraday_iff

/-- info: 'Mhd.Eddy.restored_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.restored_iff

/-- info: 'Mhd.Eddy.heat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.heat_spec

/-- info: 'Mhd.Eddy.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.balanced_iff

/-- info: 'Mhd.Eddy.loop_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.loop_law

/-- info: 'Mhd.Eddy.Winding.continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Winding.continuity

/-- info: 'Mhd.Eddy.Winding.midpoint_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Winding.midpoint_energy

/-- info: 'Mhd.Eddy.Winding.magnetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Winding.magnetic

/-- info: 'Mhd.Eddy.Winding.electrical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Winding.electrical

/-- info: 'Mhd.Eddy.Winding.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Winding.balance

/-- info: 'Mhd.Eddy.Winding.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Winding.rest

/-- info: 'Mhd.Eddy.Winding.unique_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Winding.unique_link

/-- info: 'Mhd.Eddy.Fixture.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Fixture.forward

/-- info: 'Mhd.Eddy.Fixture.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Fixture.reverse

/-- info: 'Mhd.Eddy.Fixture.open_winding_at_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Fixture.open_winding_at_rest

/-- info: 'Mhd.Eddy.Fixture.refuse_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Eddy.Fixture.refuse_inconsistent
