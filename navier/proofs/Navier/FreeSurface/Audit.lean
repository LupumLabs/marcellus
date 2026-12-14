import Navier.FreeSurface.WordAudit
import Navier.FreeSurface.MeaningAudit
import Navier.FreeSurface.AdmissionAudit
import Navier.FreeSurface.BoundaryAudit
import Navier.FreeSurface.LedgerAudit
import Navier.FreeSurface.Success
import Navier.FreeSurface.SuccessRegressions

/-! Exact source and public proof axiom inventory. -/

/-- info: 'NavierFreeSurfaceSource.free_surface.InitialCore.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.InitialCore.new

/-- info: 'NavierFreeSurfaceSource.free_surface.Q44Phase.from_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.Q44Phase.from_words

/-- info: 'NavierFreeSurfaceSource.free_surface.Q44Phase.impl.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.Q44Phase.impl.words

/-- info: 'NavierFreeSurfaceSource.free_surface.UpdateBudget.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.UpdateBudget.charge

/-- info: 'NavierFreeSurfaceSource.free_surface.UpdateBudget.new' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.UpdateBudget.new

/-- info: 'NavierFreeSurfaceSource.free_surface.commit.PreparedCell.cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.commit.PreparedCell.cancel

/-- info: 'NavierFreeSurfaceSource.free_surface.commit.PreparedCell.commit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.commit.PreparedCell.commit

/-- info: 'NavierFreeSurfaceSource.free_surface.commit.Producer.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.commit.Producer.advance

/-- info: 'NavierFreeSurfaceSource.free_surface.commit.Producer.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.commit.Producer.prepare

/-- info: 'NavierFreeSurfaceSource.free_surface.evolution.Producer.candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.evolution.Producer.candidate

/-- info: 'NavierFreeSurfaceSource.free_surface.evolution.Producer.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.evolution.Producer.new

/-- info: 'NavierFreeSurfaceSource.free_surface.evolution.chart_after' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.evolution.chart_after

/-- info: 'NavierFreeSurfaceSource.free_surface.evolution.height_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.evolution.height_range

/-- info: 'NavierFreeSurfaceSource.free_surface.evolution.q_numerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.evolution.q_numerators

/-- info: 'NavierFreeSurfaceSource.free_surface.ledger.Ledger.install' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.ledger.Ledger.install

/-- info: 'NavierFreeSurfaceSource.free_surface.ledger.Ledger.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.ledger.Ledger.new

/-- info: 'NavierFreeSurfaceSource.free_surface.ledger.Ledger.prospective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.ledger.Ledger.prospective

/-- info: 'NavierFreeSurfaceSource.free_surface.ledger.replace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.ledger.replace

/-- info: 'NavierFreeSurfaceSource.free_surface.packet.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.packet.admit

/-- info: 'NavierFreeSurfaceSource.free_surface.packet.amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.packet.amplitude

/-- info: 'NavierFreeSurfaceSource.free_surface.packet.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.packet.difference

/-- info: 'NavierFreeSurfaceSource.free_surface.packet.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.packet.header

/-- info: 'NavierFreeSurfaceSource.free_surface.packet.reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.packet.reserved

/-- info: 'NavierFreeSurfaceSource.free_surface.packet.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.packet.word

/-- info: 'NavierFreeSurfaceSource.free_surface.profile.Chart.beta_q48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.profile.Chart.beta_q48

/-- info: 'NavierFreeSurfaceSource.free_surface.profile.Chart.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.profile.Chart.charge

/-- info: 'NavierFreeSurfaceSource.free_surface.profile.Chart.coefficients_q48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.profile.Chart.coefficients_q48

/-- info: 'NavierFreeSurfaceSource.free_surface.profile.Chart.swapped' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.profile.Chart.swapped

/-- info: 'NavierFreeSurfaceSource.free_surface.profile.Parameters24.kappa_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.profile.Parameters24.kappa_ratio

/-- info: 'NavierFreeSurfaceSource.free_surface.profile.Parameters24.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.profile.Parameters24.new

/-- info: 'NavierFreeSurfaceSource.free_surface.profile.Parameters24.ratios' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.free_surface.profile.Parameters24.ratios

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.add

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.advance

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.decode

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.encode

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.increment

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.multiply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.multiply

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.negate

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.norm_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.norm_squared

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.q_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.q_numerator

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.square

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.wide

/-- info: 'NavierFreeSurfaceSource.reference.free_surface.within_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceSource.reference.free_surface.within_q

/-- info: 'Navier.FreeSurface.Admission.parameters_new_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_new_exact

/-- info: 'Navier.FreeSurface.Admission.parameters_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_of_success

/-- info: 'Navier.FreeSurface.Admission.parameters_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_total

/-- info: 'Navier.FreeSurface.Admission.parameters_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_refuses

/-- info: 'Navier.FreeSurface.Admission.parameters_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_success_iff

/-- info: 'Navier.FreeSurface.Admission.ratios_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.ratios_of_success

/-- info: 'Navier.FreeSurface.Admission.kappa_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.kappa_of_success

/-- info: 'Navier.FreeSurface.Admission.kappa_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.kappa_bounds

/-- info: 'Navier.FreeSurface.Admission.parameters_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_bounds

/-- info: 'Navier.FreeSurface.Admission.ratio_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.ratio_bounds

/-- info: 'Navier.FreeSurface.Admission.kappa_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.kappa_rational

/-- info: 'Navier.FreeSurface.Admission.parameters_kappa_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_kappa_rational

/-- info: 'Navier.FreeSurface.Admission.kappa_comparison_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.kappa_comparison_bounds

/-- info: 'Navier.FreeSurface.Admission.header_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.header_exact

/-- info: 'Navier.FreeSurface.Admission.reserved_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.reserved_exact

/-- info: 'Navier.FreeSurface.Admission.littleEndian_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.littleEndian_succ

/-- info: 'Navier.FreeSurface.Admission.littleEndian_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.littleEndian_bound

/-- info: 'Navier.FreeSurface.Admission.wordLE_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.wordLE_value

/-- info: 'Navier.FreeSurface.Admission.word_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.word_exact

/-- info: 'Navier.FreeSurface.Admission.amplitude_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.amplitude_exact

/-- info: 'Navier.FreeSurface.Admission.difference_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.difference_exact

/-- info: 'Navier.FreeSurface.Admission.amplitude_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.amplitude_components

/-- info: 'Navier.FreeSurface.Admission.difference_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.difference_norm

/-- info: 'Navier.FreeSurface.Admission.difference_norm_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.difference_norm_small

/-- info: 'Navier.FreeSurface.Admission.admit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.admit_exact

/-- info: 'Navier.FreeSurface.Admission.admit_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.admit_of_success

/-- info: 'Navier.FreeSurface.Admission.admit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.admit_total

/-- info: 'Navier.FreeSurface.Admission.admit_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.admit_success_iff

/-- info: 'Navier.FreeSurface.Admission.admit_of_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.admit_of_refusal

/-- info: 'Navier.FreeSurface.Admission.admit_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.admit_refuses

/-- info: 'Navier.FreeSurface.Admission.admit_never_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.admit_never_arithmetic

/-- info: 'Navier.FreeSurface.Admission.parameters_comparison_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Admission.parameters_comparison_bounds

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_lower_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_lower_face

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_upper_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_upper_face

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_unreduced_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_unreduced_preserved

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_largest_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_largest_words

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_zero_numerator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_zero_numerator

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_zero_denominator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_zero_denominator

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_below_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_below_box

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_above_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_above_box

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_24_bit_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_24_bit_excess

/-- info: 'Navier.FreeSurface.AdmissionRegressions.ratios_full_width_refuses_normally' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.ratios_full_width_refuses_normally

/-- info: 'Navier.FreeSurface.AdmissionRegressions.zero_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.zero_packet

/-- info: 'Navier.FreeSurface.AdmissionRegressions.swapped_zero_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.swapped_zero_packet

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_slew_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_slew_boundary

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_slew_one_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_slew_one_excess

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_joint_slew_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_joint_slew_refuses

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_joint_amplitude_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_joint_amplitude_refuses

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_amplitude_one_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_amplitude_one_excess

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_empty_size_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_empty_size_refusal

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_oversize_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_oversize_refusal

/-- info: 'Navier.FreeSurface.AdmissionRegressions.header_before_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.header_before_sequence

/-- info: 'Navier.FreeSurface.AdmissionRegressions.sequence_before_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.sequence_before_event

/-- info: 'Navier.FreeSurface.AdmissionRegressions.event_before_reserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.event_before_reserved

/-- info: 'Navier.FreeSurface.AdmissionRegressions.reserved_before_continuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.reserved_before_continuity

/-- info: 'Navier.FreeSurface.AdmissionRegressions.continuity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.continuity_refusal

/-- info: 'Navier.FreeSurface.AdmissionRegressions.amplitude_limit_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.amplitude_limit_returns

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_negative_limit_refuses_normally' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_negative_limit_refuses_normally

/-- info: 'Navier.FreeSurface.AdmissionRegressions.packet_negative_one_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.AdmissionRegressions.packet_negative_one_returns

/-- info: 'Navier.FreeSurface.Boundary.charge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.charge_zero

/-- info: 'Navier.FreeSurface.Boundary.charge_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.charge_positive

/-- info: 'Navier.FreeSurface.Boundary.charge_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.charge_total

/-- info: 'Navier.FreeSurface.Boundary.prepare_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.prepare_returned

/-- info: 'Navier.FreeSurface.Boundary.prepare_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.prepare_work

/-- info: 'Navier.FreeSurface.Boundary.prepare_positive_spent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.prepare_positive_spent

/-- info: 'Navier.FreeSurface.Boundary.prepare_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.prepare_no_work

/-- info: 'Navier.FreeSurface.Boundary.prepare_of_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.prepare_of_calls

/-- info: 'Navier.FreeSurface.Boundary.cancel_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.cancel_exact

/-- info: 'Navier.FreeSurface.Boundary.cancel_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.cancel_restores

/-- info: 'Navier.FreeSurface.Boundary.refusal_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.refusal_restores

/-- info: 'Navier.FreeSurface.Boundary.sequence_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.sequence_total

/-- info: 'Navier.FreeSurface.Boundary.commit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.commit_total

/-- info: 'Navier.FreeSurface.Boundary.advance_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Boundary.advance_prepared

/-- info: 'Navier.FreeSurface.BoundaryRegressions.no_work_skips_malformed_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.no_work_skips_malformed_packet

/-- info: 'Navier.FreeSurface.BoundaryRegressions.malformed_packet_spends_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.malformed_packet_spends_one

/-- info: 'Navier.FreeSurface.BoundaryRegressions.repeated_refusal_cannot_refund' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.repeated_refusal_cannot_refund

/-- info: 'Navier.FreeSurface.BoundaryRegressions.cancellation_preserves_spent_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.cancellation_preserves_spent_credit

/-- info: 'Navier.FreeSurface.BoundaryRegressions.successful_callback_error_restores_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.successful_callback_error_restores_owner

/-- info: 'Navier.FreeSurface.BoundaryRegressions.maximal_credit_debits_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.maximal_credit_debits_once

/-- info: 'Navier.FreeSurface.BoundaryRegressions.commit_wraps_both_counters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.commit_wraps_both_counters

/-- info: 'Navier.FreeSurface.BoundaryRegressions.commit_advances_from_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.BoundaryRegressions.commit_advances_from_zero

/-- info: 'Navier.FreeSurface.Evolution.phaseWord_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.phaseWord_read

/-- info: 'Navier.FreeSurface.Evolution.height_range_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.height_range_exact

/-- info: 'Navier.FreeSurface.Evolution.height_range_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.height_range_admitted

/-- info: 'Navier.FreeSurface.Evolution.q_numerators_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.q_numerators_returns

/-- info: 'Navier.FreeSurface.Evolution.chart_after_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.chart_after_total

/-- info: 'Navier.FreeSurface.Evolution.beta_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.beta_total

/-- info: 'Navier.FreeSurface.Evolution.candidate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.candidate_returns

/-- info: 'Navier.FreeSurface.Evolution.q_numerators_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.q_numerators_admitted

/-- info: 'Navier.FreeSurface.Evolution.q_numerators_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.q_numerators_of_success

/-- info: 'Navier.FreeSurface.Evolution.qVector_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.qVector_relation

/-- info: 'Navier.FreeSurface.Evolution.q_ball_iff_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.q_ball_iff_norm

/-- info: 'Navier.FreeSurface.Evolution.height_bound_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.height_bound_of_ball

/-- info: 'Navier.FreeSurface.Evolution.phaseVector_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.phaseVector_apply

/-- info: 'Navier.FreeSurface.Evolution.qVector_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.qVector_apply

/-- info: 'Navier.FreeSurface.Evolution.rounding_error_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.rounding_error_norm

/-- info: 'Navier.FreeSurface.Evolution.qVector_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.qVector_step

/-- info: 'Navier.FreeSurface.Evolution.q_ball_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.q_ball_preserved

/-- info: 'Navier.FreeSurface.Evolution.height_bound_of_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.height_bound_of_amplitude

/-- info: 'Navier.FreeSurface.Evolution.beta_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.beta_bounds

/-- info: 'Navier.FreeSurface.Evolution.q_component_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.q_component_bound

/-- info: 'Navier.FreeSurface.Evolution.candidate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Evolution.candidate_total

/-- info: 'Navier.FreeSurface.EvolutionBounds.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.norm_sq

/-- info: 'Navier.FreeSurface.EvolutionBounds.rounding_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.rounding_norm

/-- info: 'Navier.FreeSurface.EvolutionBounds.rounding_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.rounding_component

/-- info: 'Navier.FreeSurface.EvolutionBounds.step_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.step_ball

/-- info: 'Navier.FreeSurface.EvolutionBounds.integer_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.integer_ball

/-- info: 'Navier.FreeSurface.EvolutionBounds.scaled_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.scaled_ball

/-- info: 'Navier.FreeSurface.EvolutionBounds.coefficient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.coefficient_bounds

/-- info: 'Navier.FreeSurface.EvolutionBounds.height_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.EvolutionBounds.height_components

/-- info: 'Navier.FreeSurface.Ledger.replace_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.replace_exact

/-- info: 'Navier.FreeSurface.Ledger.replace_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.replace_total

/-- info: 'Navier.FreeSurface.Ledger.chart_charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.chart_charge_bound

/-- info: 'Navier.FreeSurface.Ledger.uniform_template_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.uniform_template_caps

/-- info: 'Navier.FreeSurface.Ledger.install_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.install_total

/-- info: 'Navier.FreeSurface.Ledger.map_sum_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.map_sum_set

/-- info: 'Navier.FreeSurface.Ledger.ring_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.ring_caps

/-- info: 'Navier.FreeSurface.Ledger.next_ring_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.next_ring_caps

/-- info: 'Navier.FreeSurface.Ledger.prospective_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.prospective_total

/-- info: 'Navier.FreeSurface.Ledger.new_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.new_bounded

/-- info: 'Navier.FreeSurface.Ledger.install_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.install_bounded

/-- info: 'Navier.FreeSurface.Ledger.prospective_install' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.prospective_install

/-- info: 'Navier.FreeSurface.Ledger.prospective_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Ledger.prospective_returns

/-- info: 'Navier.FreeSurface.LedgerRegressions.fourth_event_exact_totals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.fourth_event_exact_totals

/-- info: 'Navier.FreeSurface.LedgerRegressions.fourth_event_install_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.fourth_event_install_consistent

/-- info: 'Navier.FreeSurface.LedgerRegressions.fifth_event_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.fifth_event_refuses

/-- info: 'Navier.FreeSurface.LedgerRegressions.eviction_permits_four_events' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.eviction_permits_four_events

/-- info: 'Navier.FreeSurface.LedgerRegressions.eviction_install_exact_ring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.eviction_install_exact_ring

/-- info: 'Navier.FreeSurface.LedgerRegressions.last_slot_zero_install_wraps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.last_slot_zero_install_wraps

/-- info: 'Navier.FreeSurface.LedgerRegressions.new_ledger_has_513_zero_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.new_ledger_has_513_zero_slots

/-- info: 'Navier.FreeSurface.LedgerRegressions.replace_underflow_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.replace_underflow_refuses

/-- info: 'Navier.FreeSurface.LedgerRegressions.replace_overflow_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.replace_overflow_refuses

/-- info: 'Navier.FreeSurface.LedgerRegressions.full_width_replacement_subtracts_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.full_width_replacement_subtracts_first

/-- info: 'Navier.FreeSurface.LedgerRegressions.inconsistent_event_total_refuses_normally' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.LedgerRegressions.inconsistent_event_total_refuses_normally

/-- info: 'Navier.FreeSurface.Meaning.coefficients_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.coefficients_success

/-- info: 'Navier.FreeSurface.Meaning.coefficient_words_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.coefficient_words_of_success

/-- info: 'Navier.FreeSurface.Meaning.sourceWords_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.sourceWords_exact

/-- info: 'Navier.FreeSurface.Meaning.beta_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.beta_success

/-- info: 'Navier.FreeSurface.Meaning.beta_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.beta_sum

/-- info: 'Navier.FreeSurface.Meaning.beta_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.beta_denotes

/-- info: 'Navier.FreeSurface.Meaning.charge_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.charge_success

/-- info: 'Navier.FreeSurface.Meaning.charge_words_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.charge_words_of_success

/-- info: 'Navier.FreeSurface.Meaning.static_residual_of_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.static_residual_of_coefficients

/-- info: 'Navier.FreeSurface.Meaning.accessor_static_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.accessor_static_residual

/-- info: 'Navier.FreeSurface.Meaning.cubic_accessor_static_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.cubic_accessor_static_residual

/-- info: 'Navier.FreeSurface.Meaning.quintic_accessor_static_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Meaning.quintic_accessor_static_residual

/-- info: 'Navier.FreeSurface.MeaningRegressions.actual_chart_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.MeaningRegressions.actual_chart_data

/-- info: 'Navier.FreeSurface.MeaningRegressions.cubic_charge_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.MeaningRegressions.cubic_charge_words

/-- info: 'Navier.FreeSurface.MeaningRegressions.quintic_charge_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.MeaningRegressions.quintic_charge_words

/-- info: 'Navier.FreeSurface.MeaningRegressions.cubic_original_static_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.MeaningRegressions.cubic_original_static_cap

/-- info: 'Navier.FreeSurface.MeaningRegressions.quintic_original_static_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.MeaningRegressions.quintic_original_static_cap

/-- info: 'Navier.FreeSurface.Success.parameters_of_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.parameters_of_constructor

/-- info: 'Navier.FreeSurface.Success.parameter_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.parameter_bounds

/-- info: 'Navier.FreeSurface.Success.phaseWord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.phaseWord_eq

/-- info: 'Navier.FreeSurface.Success.amplitude_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.amplitude_norm

/-- info: 'Navier.FreeSurface.Success.slew_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.slew_norm

/-- info: 'Navier.FreeSurface.Success.phase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.phase_eq

/-- info: 'Navier.FreeSurface.Success.continuous_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.continuous_eq

/-- info: 'Navier.FreeSurface.Success.prepare_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.prepare_returns

/-- info: 'Navier.FreeSurface.Success.advance_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.advance_returns

/-- info: 'Navier.FreeSurface.Success.constructor_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.constructor_returns

/-- info: 'Navier.FreeSurface.Success.constructor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.constructor_total

/-- info: 'Navier.FreeSurface.Success.charge_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.charge_events

/-- info: 'Navier.FreeSurface.Success.receipt_nearest_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.receipt_nearest_even

/-- info: 'Navier.FreeSurface.Success.receipt_half_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.receipt_half_unit

/-- info: 'Navier.FreeSurface.Success.step_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.step_total

/-- info: 'Navier.FreeSurface.Success.nextSequence_value' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.nextSequence_value

/-- info: 'Navier.FreeSurface.Success.prefix_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.prefix_total

/-- info: 'Navier.FreeSurface.Success.constructor_prefix_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.constructor_prefix_total

/-- info: 'Navier.FreeSurface.Success.packet_refusal_spends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.packet_refusal_spends

/-- info: 'Navier.FreeSurface.SuccessWindow.events_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessWindow.events_length

/-- info: 'Navier.FreeSurface.SuccessWindow.chronological_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessWindow.chronological_sum

/-- info: 'Navier.FreeSurface.SuccessWindow.updated_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessWindow.updated_events

/-- info: 'Navier.FreeSurface.SuccessWindow.install_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessWindow.install_events

/-- info: 'Navier.FreeSurface.SuccessWindow.next_events_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessWindow.next_events_sum

/-- info: 'Navier.FreeSurface.SuccessWindow.new_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessWindow.new_events

/-- info: 'Navier.FreeSurface.Word.signedValue_abs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.signedValue_abs

/-- info: 'Navier.FreeSurface.Word.signedValue_sq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.signedValue_sq

/-- info: 'Navier.FreeSurface.Word.negate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.negate_exact

/-- info: 'Navier.FreeSurface.Word.decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.decode_exact

/-- info: 'Navier.FreeSurface.Word.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.add_exact

/-- info: 'Navier.FreeSurface.Word.add_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.add_of_success

/-- info: 'Navier.FreeSurface.Word.add_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.add_total

/-- info: 'Navier.FreeSurface.Word.multiply_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.multiply_exact

/-- info: 'Navier.FreeSurface.Word.multiply_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.multiply_of_success

/-- info: 'Navier.FreeSurface.Word.multiply_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.multiply_total

/-- info: 'Navier.FreeSurface.Word.component_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.component_read

/-- info: 'Navier.FreeSurface.Word.norm_squared_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.norm_squared_exact

/-- info: 'Navier.FreeSurface.Word.norm_squared_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.norm_squared_of_success

/-- info: 'Navier.FreeSurface.Word.norm_squared_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.norm_squared_total

/-- info: 'Navier.FreeSurface.Word.normSquared_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.normSquared_integer

/-- info: 'Navier.FreeSurface.Word.q_numerator_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.q_numerator_of_success

/-- info: 'Navier.FreeSurface.Word.q_numerator_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.q_numerator_total

/-- info: 'Navier.FreeSurface.Word.q_numerator_admitted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.q_numerator_admitted_total

/-- info: 'Navier.FreeSurface.Word.wordValue_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.wordValue_bounds

/-- info: 'Navier.FreeSurface.Word.encode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.encode_exact

/-- info: 'Navier.FreeSurface.Word.encode_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.encode_of_success

/-- info: 'Navier.FreeSurface.Word.encode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.encode_total

/-- info: 'Navier.FreeSurface.Word.wide_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.wide_expansion

/-- info: 'Navier.FreeSurface.Word.limb_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.limb_read

/-- info: 'Navier.FreeSurface.Word.upper_limbs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.upper_limbs_zero

/-- info: 'Navier.FreeSurface.Word.wide_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.wide_exact

/-- info: 'Navier.FreeSurface.Word.wide_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.wide_of_success

/-- info: 'Navier.FreeSurface.Word.square_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.square_exact

/-- info: 'Navier.FreeSurface.Word.square_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.square_of_success

/-- info: 'Navier.FreeSurface.Word.within_q_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.within_q_exact

/-- info: 'Navier.FreeSurface.Word.within_q_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.within_q_of_success

/-- info: 'Navier.FreeSurface.Word.within_q_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.within_q_total

/-- info: 'Navier.FreeSurface.Word.within_q_admitted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.within_q_admitted_bounds

/-- info: 'Navier.FreeSurface.Word.increment_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.increment_exact

/-- info: 'Navier.FreeSurface.Word.increment_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.increment_of_success

/-- info: 'Navier.FreeSurface.Word.increment_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.increment_total

/-- info: 'Navier.FreeSurface.Word.increment_admitted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.increment_admitted_bounds

/-- info: 'Navier.FreeSurface.Word.increment_half_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.increment_half_unit

/-- info: 'Navier.FreeSurface.Word.within_q_component_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.within_q_component_bound

/-- info: 'Navier.FreeSurface.Word.wordValue_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.wordValue_injective

/-- info: 'Navier.FreeSurface.Word.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.decode_encode

/-- info: 'Navier.FreeSurface.Word.advance_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.advance_returns

/-- info: 'Navier.FreeSurface.Word.advance_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.advance_of_success

/-- info: 'Navier.FreeSurface.Word.advance_half_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.advance_half_unit

/-- info: 'Navier.FreeSurface.Word.advance_admitted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.advance_admitted_total

/-- info: 'Navier.FreeSurface.Word.q_numerator_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.q_numerator_returns

/-- info: 'Navier.FreeSurface.Word.add_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.add_refuses

/-- info: 'Navier.FreeSurface.Word.multiply_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.multiply_refuses

/-- info: 'Navier.FreeSurface.Word.norm_squared_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.norm_squared_refuses

/-- info: 'Navier.FreeSurface.Word.encode_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.encode_refuses

/-- info: 'Navier.FreeSurface.Word.increment_zero_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Word.increment_zero_denominator

/-- info: 'Navier.FreeSurface.WordRegressions.decode_positive_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.decode_positive_limit

/-- info: 'Navier.FreeSurface.WordRegressions.decode_negative_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.decode_negative_limit

/-- info: 'Navier.FreeSurface.WordRegressions.decode_all_ones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.decode_all_ones

/-- info: 'Navier.FreeSurface.WordRegressions.all_words_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.all_words_roundtrip

/-- info: 'Navier.FreeSurface.WordRegressions.negative_zero_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.negative_zero_encode

/-- info: 'Navier.FreeSurface.WordRegressions.negative_zero_negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.negative_zero_negate

/-- info: 'Navier.FreeSurface.WordRegressions.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.cancellation

/-- info: 'Navier.FreeSurface.WordRegressions.positive_add_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.positive_add_excess

/-- info: 'Navier.FreeSurface.WordRegressions.negative_add_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.negative_add_excess

/-- info: 'Navier.FreeSurface.WordRegressions.multiply_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.multiply_excess

/-- info: 'Navier.FreeSurface.WordRegressions.q_intermediate_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.q_intermediate_excess

/-- info: 'Navier.FreeSurface.WordRegressions.norm_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.norm_excess

/-- info: 'Navier.FreeSurface.WordRegressions.negative_limit_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.negative_limit_encodes

/-- info: 'Navier.FreeSurface.WordRegressions.positive_limit_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.positive_limit_refuses

/-- info: 'Navier.FreeSurface.WordRegressions.square_full_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.square_full_width

/-- info: 'Navier.FreeSurface.WordRegressions.coupled_norm_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.coupled_norm_boundary

/-- info: 'Navier.FreeSurface.WordRegressions.coupled_norm_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.coupled_norm_excess

/-- info: 'Navier.FreeSurface.WordRegressions.positive_half_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.positive_half_to_zero

/-- info: 'Navier.FreeSurface.WordRegressions.negative_half_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.negative_half_to_zero

/-- info: 'Navier.FreeSurface.WordRegressions.positive_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.positive_three_halves

/-- info: 'Navier.FreeSurface.WordRegressions.negative_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.negative_three_halves

/-- info: 'Navier.FreeSurface.WordRegressions.zero_denominator_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.zero_denominator_refuses

/-- info: 'Navier.FreeSurface.WordRegressions.advance_negative_midpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.advance_negative_midpoint

/-- info: 'Navier.FreeSurface.WordRegressions.advance_encoding_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.WordRegressions.advance_encoding_excess

/-- info: 'Navier.FreeSurface.SuccessRegressions.zero_cell_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessRegressions.zero_cell_actual

/-- info: 'Navier.FreeSurface.SuccessRegressions.sequence_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessRegressions.sequence_wrap

/-- info: 'Navier.FreeSurface.SuccessRegressions.four_events_admitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessRegressions.four_events_admitted

/-- info: 'Navier.FreeSurface.SuccessRegressions.fifth_event_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessRegressions.fifth_event_refused

/-- info: 'Navier.FreeSurface.SuccessRegressions.oldest_event_evicted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.SuccessRegressions.oldest_event_evicted
