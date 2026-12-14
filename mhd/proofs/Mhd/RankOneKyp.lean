import Mhd.Bridges.RankOneKypEqualSpeedBridge
import Mhd.Bridges.RankOneKypGlobalBridge
import Mhd.Bridges.RankOneKypGramGrowthBridge
import Mhd.Bridges.RankOneKypLocalCover
import Mhd.Bridges.RankOneKypRotationCellExample
import Mhd.Bridges.RankOneKypRotationExample
import Mhd.Bridges.RankOneKypSparseAsymptotic
import Mhd.Bridges.RankOneKypStrictPrice
import Mhd.Bridges.RankOneKypSupportExample
import Mhd.Bridges.RankOneKypWideWitnessBridge
import Mhd.Bridges.RankOneKypWitnessAeneasBridge
import Mhd.Certificates.CongruenceTests
import Mhd.Certificates.FractionFreeTests
import Mhd.Certificates.PositiveDefiniteTests
import Mhd.Frontiers.RankOneKypCollisionGrowth
import Mhd.Frontiers.RankOneKypCompetitor
import Mhd.Frontiers.RankOneKypFiniteRecovery
import Mhd.Frontiers.RankOneKypFiniteSearch
import Mhd.Frontiers.RankOneKypFixedRotations
import Mhd.Frontiers.RankOneKypGrowthObstructions
import Mhd.Frontiers.RankOneKypInteriorObstructions
import Mhd.Frontiers.RankOneKypJointDual
import Mhd.Frontiers.RankOneKypLocalGrowth
import Mhd.Frontiers.RankOneKypLowerCertificates
import Mhd.Frontiers.RankOneKypMomentCeilingCut
import Mhd.Frontiers.RankOneKypMomentIndependence
import Mhd.Frontiers.RankOneKypMomentTrace
import Mhd.Frontiers.RankOneKypMomentWindow
import Mhd.Frontiers.RankOneKypPerspective
import Mhd.Frontiers.RankOneKypRecoveryObstructions
import Mhd.Frontiers.RankOneKypStrictTangentRecovery
import Mhd.Frontiers.RankOneKypTaggedControls
import Mhd.Frontiers.RankOneKypTailObstructions
import Mhd.Frontiers.RankOneKypTerminalStorage
import Mhd.Frontiers.RankOneKypThreshold
import Mhd.Frontiers.RankOneKypTraceGap
import Mhd.Frontiers.RankOneKypZeroFaceControls
import Mhd.Kyp.RankOne.Moments.Audit
import Mhd.Kyp.RankOne.Storage.Audit

/-! Rank-one KYP verification target. Domain proofs import their direct dependencies. -/

-- Keep the sharp price and the normalized margin within the standard Lean axioms.

/-- info: 'Mhd.RankOneKypSharpPrice.price_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.price_bounds

/-- info: 'Mhd.RankOneKypSharpPrice.terminal_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.terminal_range

/-- info: 'Mhd.RankOneKypSharpPrice.strict_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.strict_range

/-- info: 'Mhd.RankOneKypSharpPrice.terminal_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.terminal_minimum

/-- info: 'Mhd.RankOneKypSharpPrice.strict_infimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.strict_infimum

/-- info: 'Mhd.RankOneKypSharpPrice.terminal_minimizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.terminal_minimizers

/-- info: 'Mhd.RankOneKypSharpPrice.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.distinct

/-- info: 'Mhd.RankOneKypSharpPrice.grid_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.grid_cost

/-- info: 'Mhd.RankOneKypSharpPrice.wide_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSharpPrice.wide_cost

/-- info: 'Mhd.RankOneKypStrictProfile.no_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictProfile.no_minimum

/-- info: 'Mhd.RankOneKypStrictProfile.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictProfile.grid

/-- info: 'Mhd.RankOneKypStrictProfile.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictProfile.wide

/-- info: 'Mhd.RankOneKypStrictTangent.price_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.price_eq_iff

/-- info: 'Mhd.RankOneKypStrictTangent.attain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.attain

/-- info: 'Mhd.RankOneKypStrictTangent.premium_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.premium_lower

/-- info: 'Mhd.RankOneKypStrictTangent.nuclear_premium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.nuclear_premium

/-- info: 'Mhd.RankOneKypStrictTangent.mixed_premium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.mixed_premium

/-- info: 'Mhd.RankOneKypStrictTangent.full_arc_glb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.full_arc_glb

/-- info: 'Mhd.RankOneKypStrictTangent.sparse_arc_glb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.sparse_arc_glb

/-- info: 'Mhd.RankOneKypStrictTangent.h1_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.h1_upper

/-- info: 'Mhd.RankOneKypStrictTangent.h1_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.h1_sparse

/-- info: 'Mhd.RankOneKypStrictTangent.h1_sparse_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictTangent.h1_sparse_obstruction

/-- info: 'Mhd.RankOneKypSparseLocalization.tendsto_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSparseLocalization.tendsto_chart

/-- info: 'Mhd.RankOneKypStrictSignFold.fold_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypStrictSignFold.fold_strict

/-- info: 'Mhd.RankOneKypSparseAsymptotic.uniform_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSparseAsymptotic.uniform_lower

/-- info: 'Mhd.RankOneKypSparseAsymptotic.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSparseAsymptotic.slope

/-- info: 'Mhd.RankOneKypSparseAsymptotic.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.RankOneKypSparseAsymptotic.separation
