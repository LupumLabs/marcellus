import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Controls
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.SourceReceipt
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.SpectrumColumn
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.ProjectionPower
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.FootprintControls
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Report

set_option warningAsError true

open Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.impulse_eq_originalSeconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms impulse_eq_originalSeconds

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.wetDepthLower_le_originalSeconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wetDepthLower_le_originalSeconds

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.euler_dense_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_dense_nodes

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.radau_dense_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radau_dense_nodes

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.impulse_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms impulse_mean_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.impulse_eq_neg_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms impulse_eq_neg_divergence

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.value_sampleRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_sampleRate

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.weight_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_numerator

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.rateTime_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rateTime_degree

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.physical_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_spectrum

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.spectrum_dc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectrum_dc_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.phaseVector_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseVector_projection

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.meanSquare_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms meanSquare_partition

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.power_eq_positivePairSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power_eq_positivePairSum

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.flat_graph_spectrum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flat_graph_spectrum_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.temporal_cancellation_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporal_cancellation_counterexample

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal.UnitStep.reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Modal.UnitStep.reuse

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal.UnitStep.physical_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Modal.UnitStep.physical_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal.UnitStep.energy_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Modal.UnitStep.energy_account

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.RetainedWake.difference_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedWake.difference_coefficients

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.JoinedStep.generated_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedStep.generated_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.JoinedStep.following_mean_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedStep.following_mean_square

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.JoinedStep.retainedEndpointEnergy_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedStep.retainedEndpointEnergy_eq_sum

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.JoinedStep.generatedEndpointEnergy_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedStep.generatedEndpointEnergy_eq_sum

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Run.successful_commit_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.successful_commit_height

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.spectrum_eq_integratedColumnDivergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectrum_eq_integratedColumnDivergence

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.sampleRate_eq_sampleColumnRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleRate_eq_sampleColumnRate

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal.UnitStep.physical_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Modal.UnitStep.physical_test

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal.scalarEnergy_unitInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Modal.scalarEnergy_unitInitial

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.RetainedWake.original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedWake.original_rows

/-- info: 'NavierHeightFootprintSource.axis_weight_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierHeightFootprintSource.axis_weight_spec

/-- info: 'NavierHeightFootprintSource.pi_lower_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierHeightFootprintSource.pi_lower_lt

/-- info: 'NavierHeightFootprintSource.pi_lt_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierHeightFootprintSource.pi_lt_upper

/-- info: 'NavierHeightFootprintSource.footprintWords_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierHeightFootprintSource.footprintWords_encloses

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.quarterFootprintMetres_bandHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarterFootprintMetres_bandHeight

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.footprintWords_enclose_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms footprintWords_enclose_band

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.quarterFootprint_blind_1_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarterFootprint_blind_1_4

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.quarterFootprint_blind_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarterFootprint_blind_2_4

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Run.successful_height_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.successful_height_report

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Run.successful_wet_height_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.successful_wet_height_report
