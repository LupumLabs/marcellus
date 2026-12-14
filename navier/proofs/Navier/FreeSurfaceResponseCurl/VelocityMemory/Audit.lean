import Navier.FreeSurfaceResponseCurl.VelocityMemory.Prediction
import Navier.FreeSurfaceResponseCurl.VelocityMemory.Receipt
import Navier.FreeSurfaceResponseCurl.VelocityMemory.Retirement

set_option warningAsError true

/-- info: 'NavierVelocityMemorySource.added_wave_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierVelocityMemorySource.added_wave_call

/-- info: 'NavierVelocityMemorySource.keep_velocity_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierVelocityMemorySource.keep_velocity_call

/-- info: 'NavierVelocityMemorySource.initial_factor_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierVelocityMemorySource.initial_factor_call

/-- info: 'NavierVelocityMemorySource.initial_factor_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierVelocityMemorySource.initial_factor_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.Blocks.embedded_raw_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.Blocks.embedded_raw_residual

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.Blocks.entire_paths_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.Blocks.entire_paths_agree_iff

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.Blocks.signed_omission_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.Blocks.signed_omission_remainder

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.source_pressure_zero_stage_return_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.source_pressure_zero_stage_return_nonzero

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.omitted_pressure_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.omitted_pressure_physical

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.omitted_source_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.omitted_source_error

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.b4_retirement_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.b4_retirement_interval

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.committed_initial_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.committed_initial_factor

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.original_velocity_memory_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.original_velocity_memory_clocks

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.short_wave_square_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.short_wave_square_null

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.b5_wet_graph_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.b5_wet_graph_contact

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.source_words_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.source_words_contact

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.selector_delta_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.selector_delta_words

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.source_selector_response_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.source_selector_response_add

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.b5_weak_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.b5_weak_difference

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.initial_velocity_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.initial_velocity_square

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.weak_transpose_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.weak_transpose_pair

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.native_dual_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.native_dual_budget

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.height_readout_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.height_readout_add

/-- info: 'Navier.FreeSurfaceResponseCurl.VelocityMemory.b5_prediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.VelocityMemory.b5_prediction
