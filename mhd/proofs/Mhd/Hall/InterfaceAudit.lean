import Mhd.Bridges.HallInterfaceResidual
import Mhd.Bridges.HallSlab
import Mhd.Hall.InterfaceObstruction

/-! Physical reconstruction, singular output masking, and the extracted slab layout. -/

/-- info: 'Mhd.InterfaceReduction.Native.halo_finrank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.halo_finrank_le

/-- info: 'Mhd.InterfaceReduction.Native.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.solve

/-- info: 'Mhd.InterfaceReduction.Native.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.residual

/-- info: 'Mhd.InterfaceReduction.Native.residual_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.residual_norm

/-- info: 'Mhd.InterfaceReduction.Native.physical_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.physical_error

/-- info: 'Mhd.InterfaceReduction.RowSupported.trace_bijective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.RowSupported.trace_bijective_iff

/-- info: 'Mhd.HallInterfaceObstruction.signed_slab_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallInterfaceObstruction.signed_slab_obstruction

/-- info: 'Mhd.HallInterfaceObstruction.dyadic_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallInterfaceObstruction.dyadic_amplification

/-- info: 'Mhd.HallSlab.permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSlab.permutation

/-- info: 'Mhd.HallSlab.folded_slot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSlab.folded_slot_spec

/-- info: 'Mhd.HallSlab.guide_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSlab.guide_band

/-- info: 'Mhd.InterfaceReduction.Native.checked_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.InterfaceReduction.Native.checked_residual
