import Navier.Grid3.VortexStretching

/-! Axiom checks for the selected integer correspondence and exact-real model. -/

/-- info: 'Navier.StretchingSource.stretching_sites_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.StretchingSource.stretching_sites_source

/-- info: 'Navier.StretchingSource.stretching_sites_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.StretchingSource.stretching_sites_refusal_iff

/-- info: 'Navier.StretchingSource.sites_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.StretchingSource.sites_bounds

/-- info: 'Navier.StretchingSource.normal_pairs_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.StretchingSource.normal_pairs_source

/-- info: 'Navier.StretchingSource.pair_edge_pairs_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.StretchingSource.pair_edge_pairs_source

/-- info: 'Navier.Grid3.VortexStretching.trace_eq_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VortexStretching.trace_eq_divergence

/-- info: 'Navier.Grid3.VortexStretching.centeredCurl_eq_edgeAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VortexStretching.centeredCurl_eq_edgeAverage

/-- info: 'Navier.Grid3.VortexStretching.contraction_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VortexStretching.contraction_symmetric

/-- info: 'Navier.Grid3.VortexStretching.contraction_eq_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VortexStretching.contraction_eq_paired

/-- info: 'Navier.Grid3.VortexStretching.planar_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.VortexStretching.planar_mean_zero
