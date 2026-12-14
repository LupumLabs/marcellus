import Mhd.Bridges.HallCorrectionExclusion
import Mhd.Bridges.HallLayered
import Mhd.Bridges.HallSplitResidual
import Mhd.Hall.HallLayerCounterexample
import Mhd.Hall.HallRadical

/-! Nonlinear midpoint enclosures, residual splitting and exact two-root obstructions. -/

/-- info: 'Mhd.HallMidpoint.quadratic_correction_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.quadratic_correction_exists

/-- info: 'Mhd.HallMidpoint.CorrectionBounds.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.CorrectionBounds.transfer

/-- info: 'Mhd.HallMidpoint.correction_enclosure_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.correction_enclosure_root

/-- info: 'Mhd.HallMidpoint.correction_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.correction_enclosure

/-- info: 'Mhd.HallMidpoint.gathered_pairing_zero_of_gathered_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.gathered_pairing_zero_of_gathered_current

/-- info: 'Mhd.HallMidpoint.exists_hall_residual_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.exists_hall_residual_split

/-- info: 'Mhd.HallMidpoint.guide_radical_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.guide_radical_control

/-- info: 'Mhd.HallMidpoint.transverseCheckerboard_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.transverseCheckerboard_radical

/-- info: 'Mhd.HallPlanarPair.two_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallPlanarPair.two_roots

/-- info: 'Mhd.HallPlanarPair.trial_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallPlanarPair.trial_residual_bound

/-- info: 'Mhd.HallPlanarPair.no_uniform_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallPlanarPair.no_uniform_threshold

/-- info: 'Mhd.HallPlanarPair.nonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallPlanarPair.nonvanishing

/-- info: 'Mhd.HallCorrection.check_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCorrection.check_exact

/-- info: 'Mhd.HallCorrection.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCorrection.accepted

/-- info: 'Mhd.HallCorrection.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCorrection.endpoint

/-- info: 'Mhd.HallCorrection.planar_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallCorrection.planar_exclusion

/-- info: 'Mhd.HallDirectional.ResidualRuns.split_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallDirectional.ResidualRuns.split_endpoint

/-- info: 'Mhd.HallMidpoint.TransverseLayers.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.TransverseLayers.root

/-- info: 'Mhd.InterfaceReduction.Native.layered_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.layered_trace

/-- info: 'Mhd.HallMidpoint.LayerCounterexample.transverse_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.LayerCounterexample.transverse_jump

/-- info: 'Mhd.InterfaceReduction.Native.checked_layered_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.checked_layered_endpoint

/-- info: 'Mhd.HallMidpoint.LayerCounterexample.normal_fluctuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallMidpoint.LayerCounterexample.normal_fluctuation
