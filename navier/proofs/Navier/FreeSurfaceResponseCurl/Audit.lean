import Navier.FreeSurfaceResponseCurl.Controls
import Navier.FreeSurfaceResponseCurl.Qualified
import Navier.FreeSurfaceResponseCurl.StressControl
import Navier.FreeSurfaceResponseCurl.MatchedPoint
import Navier.FreeSurfaceResponseCurl.TimePeak
import Navier.FreeSurfaceResponseCurl.VolumeControl
import Navier.FreeSurfaceResponseCurl.VolumeMean
import Navier.FreeSurfaceResponseCurl.Stretching.Audit
import Navier.FreeSurfaceResponseCurl.Transport.Audit
import Navier.FreeSurfaceResponseCurl.Projection.Audit
import Navier.FreeSurfaceResponseCurl.Continuation.Audit
import Navier.FreeSurfaceResponseCurl.GraphFlux.Audit
import Navier.FreeSurfaceResponseCurl.GraphStress.Audit
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Audit
import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Audit
import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.ForceAudit
import Navier.FreeSurfaceResponseCurl.GraphMechanical.Audit
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Audit
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Audit
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Audit
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Audit
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Audit
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Audit
import Navier.FreeSurfaceResponseCurl.VelocityMemory.Audit
import Navier.FreeSurfaceResponseCurl.WetVolume.Audit
import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Audit
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Audit
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Audit
import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Audit
import Navier.FreeSurfaceResponseCurl.ObserverControls.Audit
import Navier.FreeSurfaceResponseCurl.WetRampTail.Audit

set_option warningAsError true

/-- info: 'Navier.FreeSurfaceResponseCurl.cartesianCurl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.cartesianCurl_eq

/-- info: 'Navier.FreeSurfaceResponseCurl.Controls.equal_vertical_enstrophy_distinct_horizontal_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Controls.equal_vertical_enstrophy_distinct_horizontal_curl

/-- info: 'Navier.FreeSurfaceResponseCurl.Controls.Stress.surface_shear_and_curl_can_vanish_independently' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Controls.Stress.surface_shear_and_curl_can_vanish_independently

/-- info: 'Navier.FreeSurfaceResponseCurl.Source.capture_words_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Source.capture_words_original

/-- info: 'Navier.FreeSurfaceResponseCurl.successful_source_vorticity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.successful_source_vorticity

/-- info: 'Navier.FreeSurfaceResponseCurl.successful_source_point_vorticity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.successful_source_point_vorticity

/-- info: 'Navier.FreeSurfaceResponseCurl.ReceiptCurlMeaning.matched_point_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.ReceiptCurlMeaning.matched_point_enclosure

/-- info: 'Navier.FreeSurfaceResponseCurl.TimePeak.successful_source_matched_cell_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.TimePeak.successful_source_matched_cell_enclosure

/-- info: 'Navier.FreeSurfaceResponseCurl.TimePeak.Encloses.peak_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.TimePeak.Encloses.peak_bounds

/-- info: 'Navier.FreeSurfaceResponseCurl.TimePeak.upper_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.TimePeak.upper_attained

/-- info: 'Navier.FreeSurfaceResponseCurl.TimePeak.Quadratic.sampled_within_can_hide_excursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.TimePeak.Quadratic.sampled_within_can_hide_excursion

/-- info: 'Navier.FreeSurfaceResponseCurl.VolumeMean.successful_source_matched_cell_mean_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VolumeMean.successful_source_matched_cell_mean_square

/-- info: 'Navier.FreeSurfaceResponseCurl.VolumeMean.successful_source_matched_cell_total_mean_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VolumeMean.successful_source_matched_cell_total_mean_square

/-- info: 'Navier.FreeSurfaceResponseCurl.VolumeControl.mid_depth_curl_blind_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VolumeControl.mid_depth_curl_blind_plane
