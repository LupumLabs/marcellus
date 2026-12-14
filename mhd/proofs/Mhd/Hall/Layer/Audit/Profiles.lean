import Mhd.Bridges.HallLayer.Construction
import Mhd.Bridges.HallLayer.Width

/-! Reciprocal profile construction, material scans and fractional rounding. -/

/-- info: 'Mhd.LayerCertificate.Primitive.average_unwrapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.average_unwrapped

/-- info: 'Mhd.LayerCertificate.Primitive.physical_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.physical_link

/-- info: 'Mhd.LayerCertificate.reciprocal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.reciprocal_spec

/-- info: 'Mhd.LayerCertificate.reciprocalWord_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.reciprocalWord_spec

/-- info: 'Mhd.LayerCertificate.Primitive.table_of_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.table_of_extend

/-- info: 'Mhd.LayerCertificate.Primitive.primitive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.primitive_spec

/-- info: 'Mhd.LayerCertificate.Primitive.integral_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.integral_spec

/-- info: 'Mhd.LayerCertificate.Primitive.window_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.window_spec

/-- info: 'Mhd.LayerCertificate.Primitive.outward_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.outward_spec

/-- info: 'Mhd.LayerCertificate.Primitive.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.evaluate_spec

/-- info: 'Mhd.LayerCertificate.Primitive.push_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.push_total

/-- info: 'Mhd.LayerCertificate.Primitive.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.push_spec

/-- info: 'Mhd.LayerCertificate.Primitive.physical_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.physical_prefix

/-- info: 'Mhd.LayerCertificate.Primitive.prepared_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.prepared_pairing

/-- info: 'Mhd.LayerCertificate.rounded_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.rounded_harmonic

/-- info: 'Mhd.LayerCertificate.Primitive.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.build_spec

/-- info: 'Mhd.LayerCertificate.Primitive.profile_of_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.profile_of_build

/-- info: 'Mhd.LayerCertificate.Walk.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Walk.spec

/-- info: 'Mhd.LayerCertificate.Primitive.copies_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.copies_spec

/-- info: 'Mhd.LayerCertificate.Primitive.copies_cartesian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.copies_cartesian

/-- info: 'Mhd.LayerCertificate.Primitive.Scanned.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.Scanned.trace

/-- info: 'Mhd.LayerCertificate.Primitive.traversed_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.traversed_pairing

/-- info: 'Mhd.LayerCertificate.ratio_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.ratio_spec

/-- info: 'Mhd.LayerCertificate.ratioWord_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.ratioWord_spec

/-- info: 'Mhd.LayerCertificate.ReciprocalRatio.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.ReciprocalRatio.inside

/-- info: 'Mhd.LayerCertificate.Primitive.integrals_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.integrals_spec

/-- info: 'Mhd.LayerCertificate.Primitive.refine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.refine_spec

/-- info: 'Mhd.LayerCertificate.Primitive.Fine.live_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.Fine.live_spec

/-- info: 'Mhd.LayerCertificate.Primitive.Fine.reference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.Fine.reference_spec

/-- info: 'Mhd.LayerCertificate.Rounding.floor_difference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Rounding.floor_difference_spec

/-- info: 'Mhd.LayerCertificate.Rounding.push_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Rounding.push_total

/-- info: 'Mhd.LayerCertificate.Rounding.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Rounding.push_spec

/-- info: 'Mhd.LayerCertificate.Rounding.push_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Rounding.push_cancel

/-- info: 'Mhd.LayerCertificate.Rounding.trace_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Rounding.trace_dominated

/-- info: 'Mhd.LayerCertificate.Primitive.Fine.dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.Fine.dominates

/-- info: 'Mhd.LayerCertificate.Primitive.Fine.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.Fine.width

/-- info: 'Mhd.LayerCertificate.Primitive.Fine.physical_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.Fine.physical_prefix

/-- info: 'Mhd.LayerCertificate.Primitive.Fine.prepared_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Primitive.Fine.prepared_pairing
