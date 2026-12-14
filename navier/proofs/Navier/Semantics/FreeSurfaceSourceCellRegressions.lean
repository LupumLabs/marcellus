import Navier.Semantics.FreeSurfaceSourceCell
import Navier.FreeSurface.AdmissionRegressions

/-! Signed scaling, joint geometry and actual-call source-cell regressions. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceCellRegressions

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePhysical
  FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceSourceCell

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def signedPhase : free_surface.Q44Phase :=
  ⟨Array.make 2#usize [8796093022208#u64, 18446735277616529408#u64]⟩

theorem signed_q44_scaling : decode signedPhase 0 = 1 / 2 ∧ decode signedPhase 1 = -(1 / 2) := by
  norm_num [decode_apply, signedPhase, Evolution.phaseWord, Array.make, Word.wordValue]

theorem sharp_joint_radius : ‖decode signedPhase‖ = Real.sqrt 2 / 2 := by
  have square := EvolutionBounds.norm_sq (decode signedPhase)
  rw [signed_q44_scaling.1, signed_q44_scaling.2] at square
  nlinarith [norm_nonneg (decode signedPhase), Real.sqrt_nonneg 2,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- A coordinate half-unit cap cannot replace the joint two-phase radius. -/
theorem joint_radius_exceeds_coordinate_radius : (1 : ℝ) / 2 < ‖decode signedPhase‖ := by
  rw [sharp_joint_radius]
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem affine_rate_uses_32 (start t : ℝ) :
    HasDerivAt (affine start 0 (decode signedPhase)) ((32 : ℝ) • decode signedPhase) t := by
  simpa [step] using affine_deriv start 0 (decode signedPhase) t

theorem affine_rate_both_phases :
    ((32 : ℝ) • decode signedPhase) 0 = 16 ∧ ((32 : ℝ) • decode signedPhase) 1 = -16 := by
  simp only [PiLp.smul_apply, smul_eq_mul, signed_q44_scaling.1, signed_q44_scaling.2]
  norm_num

theorem actual_q_derivative (r : free_surface.CellReconstruction) (start t : ℝ) :
    HasDerivAt (fun s => forcing r start s - kappa (physicalParameters r.parameters) • height r start s)
      (qDot r) t := q_deriv r start t

theorem cubic_actual_charge_action
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (chart : receipt.reconstruction.chart = .Cubic) (start : ℝ) (test : ℝ → PhaseTest)
    (energy : MemLp (fun t => phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters) (test t))
      2 (cellMeasure start))
    (measurable : AEStronglyMeasurable
      (fun t => representedResidual receipt.reconstruction start t (test t)) (cellMeasure start)) :
    |∫ t, representedResidual receipt.reconstruction start t (test t) ∂cellMeasure start| ^ 2 ≤
      (199424442726489 / 2 ^ 80) *
        ∫ t, phaseForm (physicalParameters receipt.reconstruction.parameters) (test t) ∂cellMeasure start := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  have charged := receipt_exact_piece_action owner bytes receipt invariant admitted meaning start test energy measurable
  simpa only [bounds.charge, chart, residualWord, Nat.cast_ofNat,
    phaseEnergyNorm_sq (parameters_inBox bounds.parameters)] using charged.2

theorem quintic_actual_charge_action
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (chart : receipt.reconstruction.chart = .Quintic) (start : ℝ) (test : ℝ → PhaseTest)
    (energy : MemLp (fun t => phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters) (test t))
      2 (cellMeasure start))
    (measurable : AEStronglyMeasurable
      (fun t => representedResidual receipt.reconstruction start t (test t)) (cellMeasure start)) :
    |∫ t, representedResidual receipt.reconstruction start t (test t) ∂cellMeasure start| ^ 2 ≤
      (138013731186640 / 2 ^ 80) *
        ∫ t, phaseForm (physicalParameters receipt.reconstruction.parameters) (test t) ∂cellMeasure start := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  have charged := receipt_exact_piece_action owner bytes receipt invariant admitted meaning start test energy measurable
  simpa only [bounds.charge, chart, residualWord, Nat.cast_ofNat,
    phaseEnergyNorm_sq (parameters_inBox bounds.parameters)] using charged.2

private theorem unit_ratios : Admission.RatiosAdmitted (AdmissionRegressions.uniformRatios 1#u32 1#u32) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

/-- Both charts have an actual constructor/advance witness with the physical
action at its emitted charge, without a successful-call entry premise. -/
theorem both_charts_actual_cell (chart : free_surface.Chart) (start : ℝ) :
    ∃ parameters owner receipt after remaining,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (AdmissionRegressions.packet AdmissionRegressions.zeroPayload)
        ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction.chart = chart ∧
      receipt.charge.residual_squared.val = residualWord chart ∧
      SquaredActionBound start (phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters))
        (representedResidual receipt.reconstruction start)
        ((receipt.charge.residual_squared.val : ℝ) / 2 ^ 80) := by
  obtain ⟨piece, parsed, pieceMeaning, noSwap⟩ := AdmissionRegressions.zero_packet
  have admitted := (Admission.admit_of_success _ _ _ piece parsed).1
  have noEvent : Success.swap (AdmissionRegressions.packet AdmissionRegressions.zeroPayload) = false :=
    pieceMeaning.2.2.symm.trans noSwap
  obtain ⟨parameters, parameterCall, _⟩ := Admission.parameters_total _ unit_ratios
  have amplitude : Admission.AmplitudeAdmitted AdmissionRegressions.zeroPhase := by
    norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  have ball : Evolution.QBall parameters AdmissionRegressions.zeroPhase AdmissionRegressions.zeroPhase := by
    simp [Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  let initial : free_surface.InitialCore := ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩
  obtain ⟨ledger, constructor, invariant, ledgerCall⟩ := Success.constructor_total parameters initial
    (Success.parameters_of_constructor _ _ parameterCall) amplitude ball
  let owner : free_surface.Producer := ⟨parameters, initial, initial, ledger, 0#u16⟩
  have history := SuccessWindow.new_events ledger ledgerCall
  have window : (SuccessWindow.events owner.ledger).tail.sum +
      (Success.swap (AdmissionRegressions.packet AdmissionRegressions.zeroPayload)).toNat ≤ 4 := by
    simp [owner, history, noEvent]
  obtain ⟨receipt, after, remaining, actual, _, _, _, _, _, _, _, meaning⟩ :=
    Success.step_total owner (AdmissionRegressions.packet AdmissionRegressions.zeroPayload)
      ⟨1#u32⟩ invariant admitted (by decide) window
  have noSwapReceipt : receipt.reconstruction.chart = chart := by
    obtain ⟨actualPiece, _, _, actualMeaning, _, _, _, _, _, _, _, chartCall, _⟩ := meaning
    have event : actualPiece.swap = false := by
      rw [actualMeaning.2.2]
      exact noEvent
    have chartSame : free_surface.evolution.chart_after chart false = ok chart := by cases chart <;> rfl
    rw [event] at chartCall
    change free_surface.evolution.chart_after chart false = ok receipt.reconstruction.chart at chartCall
    exact Result.ok.inj (chartCall.symm.trans chartSame)
  refine ⟨parameters, owner, receipt, after, remaining, parameterCall, constructor, actual,
    noSwapReceipt, ?_, receipt_exact_piece_action owner _ receipt invariant admitted meaning start⟩
  simpa only [noSwapReceipt] using (receipt_bounds owner _ receipt invariant admitted meaning).charge

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.parameters_inBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.parameters_inBox

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.kappa_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.kappa_denotes

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.decode_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.decode_apply

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.endpointQ_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.endpointQ_denotes

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.endpointQ_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.endpointQ_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.beta_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.beta_denotes

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.beta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.beta_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.half_coordinates_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.half_coordinates_norm

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.source_rounding_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.source_rounding_sharp

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_rounding

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_bounds

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.affine_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.affine_start

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.affine_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.affine_end

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.affine_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.affine_deriv

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.affine_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.affine_continuous

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.height_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.height_deriv

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.forcing_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.forcing_deriv

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.q_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.q_affine

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.q_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.q_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.q_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.q_deriv

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.affine_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.affine_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_q_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_q_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.qDot_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.qDot_decomposition

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_qDot_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_qDot_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_coefficients

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.represented_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.represented_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_time_action_with_omission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_time_action_with_omission

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_exact_piece_projected_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_exact_piece_projected_action

/-- info: 'Navier.Semantics.FreeSurfaceSourceCell.receipt_exact_piece_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCell.receipt_exact_piece_action

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.signed_q44_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.signed_q44_scaling

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.sharp_joint_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.sharp_joint_radius

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.joint_radius_exceeds_coordinate_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.joint_radius_exceeds_coordinate_radius

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.affine_rate_uses_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.affine_rate_uses_32

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.affine_rate_both_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.affine_rate_both_phases

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.actual_q_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.actual_q_derivative

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.cubic_actual_charge_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.cubic_actual_charge_action

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.quintic_actual_charge_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.quintic_actual_charge_action

/-- info: 'Navier.Semantics.FreeSurfaceSourceCellRegressions.both_charts_actual_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCellRegressions.both_charts_actual_cell

end
end Navier.Semantics.FreeSurfaceSourceCellRegressions
