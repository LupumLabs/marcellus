import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.WellPosedReport
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.ControlsReceipt

set_option warningAsError true

open Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.rowCap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowCap_nonneg

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.rowError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowError_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.rowError_physicalSeconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowError_physicalSeconds

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.physical_rowError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_rowError_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.checkedInverseOfGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedInverseOfGram

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.massBlockReal_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms massBlockReal_posDef

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.CheckedInverse.solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedInverse.solves

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.impulse_mass_eq_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms impulse_mass_eq_inverse

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.impulse_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms impulse_mass_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.real_forced_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_forced_sub

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.realForced_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realForced_original_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.realMode_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realMode_account

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.RealWake.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RealWake.take

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.realWake_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realWake_error_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.coefficientSurface_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficientSurface_sq_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.upperErrorWord_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperErrorWord_denotes

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.enclosedSign_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enclosedSign_sound

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.originReport_at_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originReport_at_source

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.originReport_no_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originReport_no_clearance

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.originReport_preserves_cubic_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originReport_preserves_cubic_sign

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.trueSource_weak_jump_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trueSource_weak_jump_original

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.source_wake_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_wake_error_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.successful_source_true_area_wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_source_true_area_wake

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.source_wake_report_same_wind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_wake_report_same_wind

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.successful_commit_true_area_wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_commit_true_area_wake

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.homogeneous_active_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms homogeneous_active_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.realForced_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realForced_exists

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.realForced_active_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realForced_active_unique

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.realWake_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realWake_exists

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.realForcedWake_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realForcedWake_exists

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.successful_source_true_area_wake_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_source_true_area_wake_exists

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.successful_source_true_area_same_wind_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_source_true_area_same_wind_exists

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.successful_commit_true_area_wake_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_commit_true_area_wake_exists

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls.flat_rowError_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.flat_rowError_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls.stationary_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.stationary_original_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls.stationary_scalar_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.stationary_scalar_counterexample
