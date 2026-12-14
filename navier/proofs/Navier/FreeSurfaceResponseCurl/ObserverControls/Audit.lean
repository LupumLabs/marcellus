import Navier.FreeSurfaceResponseCurl.ObserverControls.NormalDirection

open Navier.FreeSurfaceResponseCurl.ObserverControls

set_option warningAsError true

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.sine_height_observers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sine_height_observers

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.flat_flux_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flat_flux_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.flat_height_positive_volume_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flat_height_positive_volume_curl

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.quarter_depth_horizontal_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_depth_horizontal_velocity

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.quarter_depth_positive_horizontal_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_depth_positive_horizontal_curl

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.no_height_plane_curl_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_height_plane_curl_bound

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.opposite_wet_sine_normals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms opposite_wet_sine_normals

/-- info: 'Navier.FreeSurfaceResponseCurl.ObserverControls.opposite_wet_sine_camera_mean_nz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms opposite_wet_sine_camera_mean_nz
