import Mhd.Bridges.RankOneKypMomentLayout
import Mhd.Bridges.RankOneKypMomentMixtureChecks
import Mhd.Bridges.RankOneKypMomentPilot
import Mhd.Bridges.RankOneKypMomentPilotCover
import Mhd.Bridges.RankOneKypMomentResults

/-! Rank-one moment layout, pilot replay and separator bounds. -/

/-- info: 'Mhd.RankOneKypMomentLayout.factor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypMomentLayout.factor_spec

/-- info: 'Mhd.RankOneKypMomentLayout.coordinate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypMomentLayout.coordinate_spec

/-- info: 'Mhd.RankOneKypMomentCover.Pilot.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypMomentCover.Pilot.covered

/-- info: 'Mhd.RankOneKypMomentCover.Separator.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypMomentCover.Separator.bound
