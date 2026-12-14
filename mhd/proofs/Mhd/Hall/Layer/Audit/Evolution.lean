import Mhd.Bridges.HallLayer.CircuitMass
import Mhd.Bridges.HallLayer.FluxReadout
import Mhd.Bridges.HallLayer.InexactEvolution
import Mhd.Bridges.HallLayer.InexactSharpness
import Mhd.Bridges.HallLayer.PairCollision
import Mhd.Bridges.HallLayer.PencilCollision
import Mhd.Bridges.HallLayer.Primitive
import Mhd.Bridges.HallLayer.ResonantPencil
import Mhd.Bridges.HallLayer.SpatialOrder
import Mhd.Hall.Layer.FluxEvolution
import Mhd.Hall.Layer.LinkRestart
import Mhd.Hall.Layer.ReflectedTransfer
import Mhd.Hall.Layer.ScatteringRisk
import Mhd.Hall.Layer.ScatteringSchur

/-! Measured resistances, affine flux and physical evolution. -/

/-- info: 'Mhd.LayerCertificate.Resistance.compare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resistance.compare_spec

/-- info: 'Mhd.LayerCertificate.Resistance.inverse_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resistance.inverse_pairing

/-- info: 'Mhd.LayerCertificate.Resistance.native_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resistance.native_pairing

/-- info: 'Mhd.LayerCertificate.Resistance.exact_links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resistance.exact_links

/-- info: 'Mhd.LayerCertificate.Moments.hat_moments_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.hat_moments_spec

/-- info: 'Mhd.LayerCertificate.Moments.corrected_links_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.corrected_links_spec

/-- info: 'Mhd.LayerCertificate.Moments.compare_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.compare_assembled

/-- info: 'Mhd.LayerCertificate.Moments.corrected_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.corrected_report

/-- info: 'Mhd.LayerCertificate.Moments.Assembled.decode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Assembled.decode_eq

/-- info: 'Mhd.LayerCertificate.Moments.corrected_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.corrected_pairing

/-- info: 'Mhd.LayerCertificate.Moments.raw_quadratic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.raw_quadratic_bounds

/-- info: 'Mhd.LayerCertificate.Moments.massFrame_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.massFrame_surjective

/-- info: 'Mhd.LayerCertificate.Moments.DensityFrame.graph_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.DensityFrame.graph_eq

/-- info: 'Mhd.LayerCertificate.Moments.DensityFrame.affine_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.DensityFrame.affine_eq

/-- info: 'Mhd.LayerCertificate.Moments.DensityFrame.affine_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.DensityFrame.affine_positive

/-- info: 'Mhd.LayerCertificate.Moments.DensityFrame.corrected_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.DensityFrame.corrected_energy

/-- info: 'Mhd.LayerCertificate.Moments.scan_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.scan_comparison

/-- info: 'Mhd.LayerCertificate.Moments.chain_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.chain_evolution

/-- info: 'Mhd.LayerCertificate.Moments.ChainEvolution.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.ChainEvolution.flow

/-- info: 'Mhd.LayerCertificate.Moments.ChainEvolution.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.ChainEvolution.midpoint

/-- info: 'Mhd.LayerCertificate.Moments.flux_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.flux_compression

/-- info: 'Mhd.LayerCertificate.Moments.split_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.split_samples

/-- info: 'Mhd.LayerCertificate.Moments.values_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.values_mass

/-- info: 'Mhd.LayerCertificate.Moments.Readout.edge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.edge_eq

/-- info: 'Mhd.LayerCertificate.Moments.Readout.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.projection

/-- info: 'Mhd.LayerCertificate.Moments.Readout.compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.compression

/-- info: 'Mhd.LayerCertificate.Moments.Readout.register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.register

/-- info: 'Mhd.LayerCertificate.Moments.corrected_spatial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.corrected_spatial

/-- info: 'Mhd.LayerCertificate.Moments.registered_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.registered_chain

/-- info: 'Mhd.LayerCertificate.Moments.Readout.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.flow

/-- info: 'Mhd.LayerCertificate.Moments.Readout.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.midpoint

/-- info: 'Mhd.LayerCertificate.Moments.physical_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.physical_flow

/-- info: 'Mhd.LayerCertificate.Moments.physical_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.physical_midpoint

/-- info: 'Mhd.LayerCertificate.Moments.Readout.midpoint_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.midpoint_schedule

/-- info: 'Mhd.LayerCertificate.Moments.graph_stencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.graph_stencil

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.stencil_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.stencil_defect

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.defect_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.defect_sq

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.prefix_le

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.circuit_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.circuit_mass

/-- info: 'Mhd.LayerCertificate.Moments.Readout.inexact_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.inexact_restart

/-- info: 'Mhd.LayerCertificate.Moments.Readout.inexact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.inexact

/-- info: 'Mhd.LayerCertificate.Moments.physical_spatial_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.physical_spatial_budget

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.coherent

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.rotating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.rotating

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.lost_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.lost_mean

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.hidden_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.hidden_restart

/-- info: 'Mhd.LayerCertificate.Moments.Inexact.observation_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Inexact.observation_only

/-- info: 'Mhd.LayerCertificate.Moments.physical_midpoint_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.physical_midpoint_schedule

/-- info: 'Mhd.LayerCertificate.Moments.physical_inexact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.physical_inexact

/-- info: 'Mhd.LayerCertificate.Moments.Readout.inexact_arrays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.inexact_arrays

/-- info: 'Mhd.HallLayer.FluxFactor.hasEnergy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.FluxFactor.hasEnergy_iff

/-- info: 'Mhd.HallLayer.FluxFactor.existsUnique_minimal_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.FluxFactor.existsUnique_minimal_flux

/-- info: 'Mhd.HallLayer.FluxFactor.adjoint_mem_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.FluxFactor.adjoint_mem_range_iff

/-- info: 'Mhd.HallLayer.FluxFactor.dualEnergy_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.FluxFactor.dualEnergy_adjoint

/-- info: 'Mhd.HallLayer.FluxFactor.dualEnergy_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.FluxFactor.dualEnergy_eq_top_iff

/-- info: 'Mhd.HallLayer.CellLift.WeakFlow.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakFlow.unique

/-- info: 'Mhd.HallLayer.CellLift.WeakFlow.nonunique_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakFlow.nonunique_of_kernel

/-- info: 'Mhd.HallLayer.CellLift.WeakSteps.nonunique_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakSteps.nonunique_of_kernel

/-- info: 'Mhd.HallLayer.CellLift.weakCayley_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.weakCayley_reverse

/-- info: 'Mhd.HallLayer.CellLift.WeakSchedule.existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakSchedule.existsUnique

/-- info: 'Mhd.HallLayer.CellLift.WeakSchedule.norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakSchedule.norm_eq

/-- info: 'Mhd.HallLayer.CellLift.WeakFlow.dualEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakFlow.dualEnergy_eq

/-- info: 'Mhd.HallLayer.CellLift.WeakSchedule.dualEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakSchedule.dualEnergy_eq

/-- info: 'Mhd.LayerCertificate.Moments.Readout.midpoint_from_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Moments.Readout.midpoint_from_flux

/-- info: 'Mhd.HallLayer.LinkOrientation.bubble_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkOrientation.bubble_dirichlet

/-- info: 'Mhd.HallLayer.LinkOrientation.linearBubble_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkOrientation.linearBubble_dirichlet

/-- info: 'Mhd.HallLayer.LinkOrientation.oriented_from_bubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkOrientation.oriented_from_bubble

/-- info: 'Mhd.HallLayer.LinkOrientation.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkOrientation.collision

/-- info: 'Mhd.HallLayer.LinkOrientation.admissible_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkOrientation.admissible_amplitude

/-- info: 'Mhd.HallLayer.LinkOrientation.periodic_noncancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkOrientation.periodic_noncancellation

/-- info: 'Mhd.HallLayer.LinkOrientation.mixedForm_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkOrientation.mixedForm_carrier

/-- info: 'Mhd.HallLayer.LinkPencil.constant_completion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkPencil.constant_completion_iff

/-- info: 'Mhd.HallLayer.LinkPencil.mass_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkPencil.mass_squares

/-- info: 'Mhd.HallLayer.LinkPencil.stiffness_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkPencil.stiffness_min

/-- info: 'Mhd.HallLayer.LinkPencil.condensed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkPencil.condensed_rows

/-- info: 'Mhd.HallLayer.LinkPencil.no_endpoint_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.LinkPencil.no_endpoint_restart

/-- info: 'Mhd.LayerCertificate.Pencil.complete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pencil.complete_spec

/-- info: 'Mhd.LayerCertificate.Pencil.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pencil.certified

/-- info: 'Mhd.LayerCertificate.Pencil.positive_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pencil.positive_ratio

/-- info: 'Mhd.LayerCertificate.Pencil.complex_mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pencil.complex_mass_pos

/-- info: 'Mhd.LayerCertificate.Pencil.cubic_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pencil.cubic_pair

/-- info: 'Mhd.HallLayer.PairMass.mass_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.mass_squares

/-- info: 'Mhd.HallLayer.PairMass.sharp_margin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.sharp_margin_iff

/-- info: 'Mhd.HallLayer.PairMass.completion_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.completion_unique

/-- info: 'Mhd.HallLayer.PairMass.pivots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.pivots_iff

/-- info: 'Mhd.HallLayer.PairMass.strict_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.strict_bound_iff

/-- info: 'Mhd.HallLayer.PairMass.complexStiffness_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.complexStiffness_min

/-- info: 'Mhd.HallLayer.PairMass.constant_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.constant_completion

/-- info: 'Mhd.HallLayer.PairMass.omitted_mixed_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairMass.omitted_mixed_counterexample

/-- info: 'Mhd.HallLayer.PairResponse.pole_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairResponse.pole_iff

/-- info: 'Mhd.HallLayer.PairResponse.expanded_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairResponse.expanded_rows

/-- info: 'Mhd.HallLayer.PairResponse.remainder_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairResponse.remainder_continuous

/-- info: 'Mhd.HallLayer.PairResponse.one_state_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairResponse.one_state_obstruction

/-- info: 'Mhd.HallLayer.PairResponse.ordered_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairResponse.ordered_bubbles

/-- info: 'Mhd.HallLayer.PairResponse.second_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairResponse.second_row

/-- info: 'Mhd.HallLayer.PairResponse.normalized_margin_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.PairResponse.normalized_margin_completion

/-- info: 'Mhd.HallLayer.QuinticOrientation.bubble_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.bubble_dirichlet

/-- info: 'Mhd.HallLayer.QuinticOrientation.linearBubble_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.linearBubble_dirichlet

/-- info: 'Mhd.HallLayer.QuinticOrientation.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.collision

/-- info: 'Mhd.HallLayer.QuinticOrientation.z01_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.z01_strictMono

/-- info: 'Mhd.HallLayer.QuinticOrientation.minimax_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.minimax_error

/-- info: 'Mhd.HallLayer.QuinticOrientation.admissible_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.admissible_amplitude

/-- info: 'Mhd.HallLayer.QuinticOrientation.material_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.material_bounds

/-- info: 'Mhd.HallLayer.QuinticOrientation.physical_resistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.physical_resistance

/-- info: 'Mhd.HallLayer.QuinticOrientation.physical_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.physical_test

/-- info: 'Mhd.LayerCertificate.Pencil.determinant_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pencil.determinant_spec

/-- info: 'Mhd.LayerCertificate.Pencil.adjugate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pencil.adjugate_spec

/-- info: 'Mhd.LayerCertificate.Pair.complete_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pair.complete_pair_spec

/-- info: 'Mhd.LayerCertificate.Pair.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pair.certified

/-- info: 'Mhd.LayerCertificate.Pair.complex_mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pair.complex_mass_pos

/-- info: 'Mhd.LayerCertificate.Pair.quintic_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pair.quintic_pair

/-- info: 'Mhd.LayerCertificate.Pair.local_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Pair.local_response

/-- info: 'Mhd.HallLayer.QuinticOrientation.repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.repeated

/-- info: 'Mhd.HallLayer.QuinticOrientation.carrier_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.carrier_obstruction

/-- info: 'Mhd.HallLayer.QuinticOrientation.same_sign_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.QuinticOrientation.same_sign_counterexample

/-- info: 'Mhd.HallLayer.Overlap.pairM_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Overlap.pairM_quad

/-- info: 'Mhd.HallLayer.Overlap.stationary_with_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Overlap.stationary_with_tails

/-- info: 'Mhd.HallLayer.Overlap.cubicData_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Overlap.cubicData_eq

/-- info: 'Mhd.HallLayer.Overlap.quinticData_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Overlap.quinticData_eq

/-- info: 'Mhd.HallLayer.Overlap.cubic_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Overlap.cubic_mixed

/-- info: 'Mhd.HallLayer.Overlap.quintic_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Overlap.quintic_mixed

/-- info: 'Mhd.HallLayer.Overlap.mixed_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Overlap.mixed_counterexample

/-- info: 'Mhd.HallLayer.ResonantReports.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantReports.collision

/-- info: 'Mhd.HallLayer.ResonantReports.mixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantReports.mixed_iff

/-- info: 'Mhd.HallLayer.ResonantReports.kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantReports.kernel_iff

/-- info: 'Mhd.HallLayer.ResonantReports.odd_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantReports.odd_injective

/-- info: 'Mhd.HallLayer.ResonantReports.even_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantReports.even_collision

/-- info: 'Mhd.HallLayer.ResonantReports.alternating_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantReports.alternating_only

/-- info: 'Mhd.HallLayer.ResonantReports.distinguished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantReports.distinguished

/-- info: 'Mhd.HallLayer.ReflectedTransfer.reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ReflectedTransfer.reflect

/-- info: 'Mhd.HallLayer.ReflectedTransfer.mixed_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ReflectedTransfer.mixed_entry

/-- info: 'Mhd.HallLayer.ReflectedTransfer.match_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ReflectedTransfer.match_iff

/-- info: 'Mhd.HallLayer.ReflectedTransfer.seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ReflectedTransfer.seam

/-- info: 'Mhd.HallLayer.ReflectedTransfer.states_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ReflectedTransfer.states_iff

/-- info: 'Mhd.HallLayer.ReflectedTransfer.no_lost_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ReflectedTransfer.no_lost_modes

/-- info: 'Mhd.HallLayer.ReflectedTransfer.zero_b_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ReflectedTransfer.zero_b_counterexample

/-- info: 'Mhd.HallLayer.ResonantWord.change_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantWord.change_count

/-- info: 'Mhd.HallLayer.ResonantWord.sum_sign_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantWord.sum_sign_sub_sq

/-- info: 'Mhd.HallLayer.ResonantWord.carrier_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantWord.carrier_coupling

/-- info: 'Mhd.HallLayer.ResonantCarrier.sign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantCarrier.sign_eq

/-- info: 'Mhd.HallLayer.ResonantCarrier.entry_eq_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantCarrier.entry_eq_jump

/-- info: 'Mhd.HallLayer.ResonantCarrier.cosine_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantCarrier.cosine_lower

/-- info: 'Mhd.HallLayer.ResonantCarrier.sine_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantCarrier.sine_entry

/-- info: 'Mhd.HallLayer.ResonantCarrier.tie_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantCarrier.tie_count

/-- info: 'Mhd.HallLayer.ResonantCarrier.mixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantCarrier.mixed_exact

/-- info: 'Mhd.HallLayer.ResonantCarrier.mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ResonantCarrier.mixed_bound

/-- info: 'Mhd.HallLayer.ScatteringLoss.aligned_of_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringLoss.aligned_of_raw

/-- info: 'Mhd.HallLayer.ScatteringLoss.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringLoss.separation

/-- info: 'Mhd.HallLayer.ScatteringLoss.predictor_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringLoss.predictor_lower

/-- info: 'Mhd.HallLayer.ScatteringLoss.observationTime_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringLoss.observationTime_spec

/-- info: 'Mhd.HallLayer.ScatteringLoss.eventual_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringLoss.eventual_margin

/-- info: 'Mhd.HallLayer.ScatteringLoss.phase_only_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringLoss.phase_only_counterexample

/-- info: 'Mhd.HallLayer.ScatteringRisk.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringRisk.admissible

/-- info: 'Mhd.HallLayer.ScatteringRisk.instruments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringRisk.instruments

/-- info: 'Mhd.HallLayer.ScatteringRisk.eventual_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringRisk.eventual_loss

/-- info: 'Mhd.LayerCertificate.Resonance.orientation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resonance.orientation_spec

/-- info: 'Mhd.LayerCertificate.Resonance.opposite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resonance.opposite_spec

/-- info: 'Mhd.LayerCertificate.Resonance.sine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resonance.sine_spec

/-- info: 'Mhd.LayerCertificate.Resonance.quintic_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resonance.quintic_link

/-- info: 'Mhd.LayerCertificate.Resonance.stack_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.LayerCertificate.Resonance.stack_witness

/-- info: 'Mhd.HallLayer.ScatteringSchur.kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.kernel_iff

/-- info: 'Mhd.HallLayer.ScatteringSchur.invertible_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.invertible_of_gap

/-- info: 'Mhd.HallLayer.ScatteringSchur.leakage_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.leakage_bound

/-- info: 'Mhd.HallLayer.ScatteringSchur.feedback_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.feedback_bound

/-- info: 'Mhd.HallLayer.ScatteringSchur.window_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.window_gap

/-- info: 'Mhd.HallLayer.ScatteringSchur.localized_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.localized_coupling

/-- info: 'Mhd.HallLayer.ScatteringSchur.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.sharp

/-- info: 'Mhd.HallLayer.ScatteringSchur.schur_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.schur_deriv

/-- info: 'Mhd.HallLayer.ScatteringSchur.schur_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.ScatteringSchur.schur_strictAntiOn
