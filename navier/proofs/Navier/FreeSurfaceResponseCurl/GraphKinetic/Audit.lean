import Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Report
import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumCoefficients

set_option warningAsError true

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.movingInterval_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.movingInterval_hasDerivAt

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.normalizedMean_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.normalizedMean_hasDerivAt

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.columnMean_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.columnMean_divergence

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.storedVelocity_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.storedVelocity_derivative

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.storedGraph_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.storedGraph_derivative

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.columnSpectrum_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.columnSpectrum_value

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.constantCoefficient_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.constantCoefficient_mean

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.Operands.spectra_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.Operands.spectra_mean

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.kineticEnergy_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.kineticEnergy_hasDerivAt

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.kineticEnergy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.kineticEnergy_nonneg

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.dissipation_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.dissipation_nonneg

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.columnMean_velocity_dot_gradient_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.columnMean_velocity_dot_gradient_eq_top

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.pressureWork_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.pressureWork_gauge

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.advectiveBulk_eq_top_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.advectiveBulk_eq_top_flux

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.physical_ledger_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.physical_ledger_balance

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.sourceOperands_of_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.sourceOperands_of_commit

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.sourceOperands_noSlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.sourceOperands_noSlip

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.source_kineticEnergy_endLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.source_kineticEnergy_endLeft

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.source_advection_eq_top_energy_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.source_advection_eq_top_energy_flux

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.source_ledger_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.source_ledger_balance

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.source_spectra_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.source_spectra_balance

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.coeff_modeDerivative_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.coeff_modeDerivative_vertical

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.coeff_modeDerivative_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.coeff_modeDerivative_horizontal

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.mean_zero_defect_has_kinetic_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.mean_zero_defect_has_kinetic_power

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.oppositeMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.oppositeMean_eq

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.accumulatePairs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.accumulatePairs_eq

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.signedWords_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.signedWords_encloses

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.nativeAccumulation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.nativeAccumulation_eq

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.source_report_q96_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.source_report_q96_encloses

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.shear_linear_bulk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.shear_linear_bulk

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.shear_dissipation_beyond_top_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.shear_dissipation_beyond_top_work

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.successful_commit_q96_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.successful_commit_q96_enclosures

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.mean_zero_defect_energy_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls.mean_zero_defect_energy_derivative

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphKinetic.linearBulk_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphKinetic.linearBulk_gauge
