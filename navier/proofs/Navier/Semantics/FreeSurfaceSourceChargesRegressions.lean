import Navier.Semantics.FreeSurfaceSourceCharges
import Navier.FreeSurface.AdmissionRegressions

/-! Actual charge accessors, cell-start swaps and signed joint source witnesses. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceChargesRegressions

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePhysical
  FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceSourceCell FreeSurfaceSourceCharges

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

theorem forcing_actual_word_action
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) (test : ℝ → PhaseTest)
    (energy : MemLp (fun t => phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters) (test t))
      2 (cellMeasure start))
    (measurable : AEStronglyMeasurable
      (fun t => forcingAction receipt.reconstruction start t (test t)) (cellMeasure start)) :
    |∫ t, forcingAction receipt.reconstruction start t (test t) ∂cellMeasure start| ^ 2 ≤
      (36877368136023967 / 2 ^ 80) *
        ∫ t, phaseForm (physicalParameters receipt.reconstruction.parameters) (test t) ∂cellMeasure start := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  have charged := receipt_forcing_action owner bytes receipt invariant admitted meaning start test energy measurable
  simpa only [(receipt_charge_words owner bytes receipt meaning).1, Nat.cast_ofNat,
    phaseEnergyNorm_sq (parameters_inBox bounds.parameters)] using charged.2

theorem cubic_kinematic_actual_word
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (chart : receipt.reconstruction.chart = .Cubic) (start : ℝ) :
    (∫ t, kinematicDensity receipt.reconstruction start t ∂cellMeasure start) ≤ 829518518227 / 2 ^ 64 := by
  have charged := (receipt_kinematic_charge owner bytes receipt invariant admitted meaning start).2
  simpa only [(receipt_charge_words owner bytes receipt meaning).2.1, chart, kinematicWord, Nat.cast_ofNat]
    using charged

theorem quintic_kinematic_actual_word
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (chart : receipt.reconstruction.chart = .Quintic) (start : ℝ) :
    (∫ t, kinematicDensity receipt.reconstruction start t ∂cellMeasure start) ≤ 830572410819 / 2 ^ 64 := by
  have charged := (receipt_kinematic_charge owner bytes receipt invariant admitted meaning start).2
  simpa only [(receipt_charge_words owner bytes receipt meaning).2.1, chart, kinematicWord, Nat.cast_ofNat]
    using charged

theorem kinematic_cell_start_rounding (r : free_surface.CellReconstruction) (start : ℝ) :
    kinematicDiscrepancy r start start = (1 / step : ℝ) • roundingError r := by
  rw [kinematic_decomposition]
  simp

theorem kinematic_cell_end_slope (r : free_surface.CellReconstruction) (start : ℝ) :
    kinematicDiscrepancy r start (start + step) = (1 / step : ℝ) • roundingError r -
      ((beta (Meaning.semanticWords r.chart) : ℝ) * step) • qDot r := by
  rw [kinematic_decomposition]
  simp

theorem jump_represents_cell_start (r : free_surface.CellReconstruction) (start : ℝ) :
    (boundaryState r r.chart).height = height r start start ∧
      (boundaryState r r.chart).forcing = forcing r start start ∧
      (boundaryState r r.chart).coefficient = q r start start := by
  simp only [boundaryState, height, forcing, affine_start, (q_endpoints r start).1, and_self]

theorem no_swap_has_zero_cell_start_jump
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (noSwap : Success.swap bytes = false) :
    receipt.reconstruction.chart = receipt.reconstruction.old_chart ∧
      receipt.charge.jump.val = 0 ∧ chartJumpNorm receipt.reconstruction = 0 := by
  have transition := receipt_chart_transition owner bytes receipt meaning
  simp only [noSwap, Bool.false_eq_true, ↓reduceIte] at transition
  exact ⟨transition, by simpa only [noSwap, Bool.false_eq_true, ↓reduceIte] using
    (receipt_charge_words owner bytes receipt meaning).2.2, chart_jump_same _ transition⟩

theorem cubic_to_quintic_cell_start_jump
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (old : receipt.reconstruction.old_chart = .Cubic) (swap : Success.swap bytes = true) :
    receipt.reconstruction.chart = .Quintic ∧ receipt.charge.jump.val = 32753539334144 ∧
      chartJumpNorm receipt.reconstruction ≤ (receipt.charge.jump.val : ℝ) / 2 ^ 64 := by
  refine ⟨?_, ?_, receipt_chart_jump_charge owner bytes receipt invariant admitted meaning⟩
  · simpa only [swap, old, ↓reduceIte, oppositeChart] using receipt_chart_transition owner bytes receipt meaning
  · simpa only [swap, ↓reduceIte] using (receipt_charge_words owner bytes receipt meaning).2.2

theorem quintic_to_cubic_cell_start_jump
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (old : receipt.reconstruction.old_chart = .Quintic) (swap : Success.swap bytes = true) :
    receipt.reconstruction.chart = .Cubic ∧ receipt.charge.jump.val = 32753539334144 ∧
      chartJumpNorm receipt.reconstruction ≤ (receipt.charge.jump.val : ℝ) / 2 ^ 64 := by
  refine ⟨?_, ?_, receipt_chart_jump_charge owner bytes receipt invariant admitted meaning⟩
  · simpa only [swap, old, ↓reduceIte, oppositeChart] using receipt_chart_transition owner bytes receipt meaning
  · simpa only [swap, ↓reduceIte] using (receipt_charge_words owner bytes receipt meaning).2.2

theorem swapped_difference_has_both_velocity_components (old : free_surface.Chart) :
    0 < differenceValueSquare old (oppositeChart old) ∧
      0 < differenceSlopeSquare old (oppositeChart old) := by
  have moments := chart_difference_moments old (oppositeChart old)
  have different : old ≠ oppositeChart old := by cases old <;> intro same <;> cases same
  simp only [if_neg different] at moments
  rw [moments.1, moments.2]
  norm_num

def signedForce : free_surface.Q44Phase :=
  ⟨Array.make 2#usize [1073741824#u64, 18446744072635809792#u64]⟩

theorem signed_force_both_phases : decode signedForce 0 = 1 / 16384 ∧ decode signedForce 1 = -(1 / 16384) := by
  norm_num [decode_apply, signedForce, Evolution.phaseWord, Array.make, Word.wordValue]

theorem signed_joint_boundary_coefficient (parameters : free_surface.Parameters24) :
    endpointQ parameters signedForce AdmissionRegressions.zeroPhase 0 = 1 / 16384 ∧
      endpointQ parameters signedForce AdmissionRegressions.zeroPhase 1 = -(1 / 16384) ∧
      ‖endpointQ parameters signedForce AdmissionRegressions.zeroPhase‖ = Real.sqrt 2 / 16384 := by
  have zero : decode AdmissionRegressions.zeroPhase = 0 := by
    ext i
    fin_cases i <;> norm_num [decode_apply, AdmissionRegressions.zeroPhase, Evolution.phaseWord, Array.make, Word.wordValue]
  simp only [endpointQ, zero, smul_zero, sub_zero]
  refine ⟨signed_force_both_phases.1, signed_force_both_phases.2, ?_⟩
  have square := EvolutionBounds.norm_sq (decode signedForce)
  rw [signed_force_both_phases.1, signed_force_both_phases.2] at square
  nlinarith [norm_nonneg (decode signedForce), Real.sqrt_nonneg 2,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

def signedPayload (index : ℕ) : Std.U8 :=
  if index = 15 ∨ index = 31 then 64#u8
  else if index = 23 ∨ index = 39 then 192#u8
  else if (24 ≤ index ∧ index < 28) ∨ (40 ≤ index ∧ index < 44) then 255#u8 else 0#u8

def signedPacket (event : Bool) : Slice Std.U8 :=
  AdmissionRegressions.packet signedPayload (if event then 1#u8 else 0#u8)

private theorem fixture_byte (event : Bool) (index : ℕ) (inside : index < 128) :
    Admission.byteWord (signedPacket event) index =
      AdmissionRegressions.frame signedPayload (if event then 1#u8 else 0#u8) index := by
  unfold Admission.byteWord signedPacket AdmissionRegressions.packet AdmissionRegressions.packetBytes
  rw [getElem!_pos _ index (by simpa using inside)]
  simp only [List.getElem_ofFn]

private theorem fixture_start (event : Bool) : Admission.startPhase (signedPacket event) = signedForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;>
    apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, signedForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      fixture_byte, AdmissionRegressions.frame, signedPayload]

private theorem fixture_end (event : Bool) : Admission.endPhase (signedPacket event) = signedForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;>
    apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.endPhase, signedForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      fixture_byte, AdmissionRegressions.frame, signedPayload]

private theorem fixture_amplitude : Admission.AmplitudeAdmitted signedForce := by
  norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
    signedForce, Array.make, Word.wordValue]

private theorem fixture_admitted (event : Bool) :
    Admission.PacketAdmitted (signedPacket event) 0#u16 signedForce := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simp [signedPacket, AdmissionRegressions.packet, AdmissionRegressions.packetBytes]
  · constructor
    · intro index inside
      rw [fixture_byte _ _ (by omega)]
      simp only [AdmissionRegressions.frame, if_pos inside]
    · norm_num [fixture_byte, AdmissionRegressions.frame]
  · norm_num [Admission.littleEndian, Finset.sum_range_succ, fixture_byte, AdmissionRegressions.frame]
  · cases event <;> norm_num [fixture_byte, AdmissionRegressions.frame]
  · intro index lower upper
    rw [fixture_byte _ _ upper]
    simp [AdmissionRegressions.frame, signedPayload, show ¬index < 8 by omega,
      show index ≠ 10 by omega, show index ≠ 11 by omega, show ¬index < 12 by omega,
      show index ≠ 15 by omega, show index ≠ 31 by omega,
      show index ≠ 23 by omega, show index ≠ 39 by omega, show ¬index < 28 by omega,
      show ¬index < 44 by omega]
  · rw [Admission.Continuous, fixture_start]
    exact ⟨rfl, rfl⟩
  · rw [fixture_start]
    exact fixture_amplitude
  · rw [fixture_end]
    exact fixture_amplitude
  · rw [fixture_start, fixture_end]
    norm_num [Admission.SlewAdmitted, Admission.differenceNormSquared, Admission.phaseWord,
      signedForce, Array.make]

private theorem fixture_swap (event : Bool) : Success.swap (signedPacket event) = event := by
  cases event <;> norm_num [Success.swap, fixture_byte, AdmissionRegressions.frame]

private theorem unit_ratios : Admission.RatiosAdmitted (AdmissionRegressions.uniformRatios 1#u32 1#u32) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

/-- Nonzero signed calls cover either old chart and either cell-start swap flag. -/
theorem both_charts_signed_actual_cell (chart : free_surface.Chart) (event : Bool) (start : ℝ) :
    ∃ parameters owner receipt after remaining,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
      receipt.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
      receipt.reconstruction.force_start = signedForce ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 0 =
        1 / 16384 ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 1 =
        -(1 / 16384) ∧
      SquaredActionBound start (phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters))
        (forcingAction receipt.reconstruction start) ((receipt.charge.forcing_squared.val : ℝ) / 2 ^ 80) ∧
      Integrable (kinematicDensity receipt.reconstruction start) (cellMeasure start) ∧
      (∫ t, kinematicDensity receipt.reconstruction start t ∂cellMeasure start) ≤
        (receipt.charge.kinematic.val : ℝ) / 2 ^ 64 ∧
      chartJumpNorm receipt.reconstruction ≤ (receipt.charge.jump.val : ℝ) / 2 ^ 64 := by
  obtain ⟨parameters, parameterCall, _⟩ := Admission.parameters_total _ unit_ratios
  have ball : Evolution.QBall parameters signedForce AdmissionRegressions.zeroPhase := by
    norm_num [Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord, signedForce,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
    nlinarith [sq_nonneg (parameters.kappa_denominator.val : ℤ)]
  let initial : free_surface.InitialCore := ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩
  obtain ⟨ledger, constructor, invariant, ledgerCall⟩ := Success.constructor_total parameters initial
    (Success.parameters_of_constructor _ _ parameterCall) fixture_amplitude ball
  let owner : free_surface.Producer := ⟨parameters, initial, initial, ledger, 0#u16⟩
  have history := SuccessWindow.new_events ledger ledgerCall
  have window : (SuccessWindow.events owner.ledger).tail.sum + (Success.swap (signedPacket event)).toNat ≤ 4 := by
    simp only [owner, history, List.tail_replicate, List.sum_replicate, fixture_swap]
    cases event <;> norm_num
  obtain ⟨receipt, after, remaining, actual, _, _, _, _, _, _, _, meaning⟩ :=
    Success.step_total owner (signedPacket event) ⟨1#u32⟩ invariant (fixture_admitted event) (by decide) window
  have fields : receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
      receipt.reconstruction.force_start = signedForce := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, etaStart, forceStart, _, oldChart, _⟩ := meaning
    exact ⟨oldChart, etaStart, forceStart.trans (pieceMeaning.1.trans (fixture_start event))⟩
  have transition := receipt_chart_transition owner _ receipt meaning
  rw [fixture_swap, fields.1] at transition
  have coefficient := signed_joint_boundary_coefficient receipt.reconstruction.parameters
  rw [← fields.2.1, ← fields.2.2] at coefficient
  exact ⟨parameters, owner, receipt, after, remaining, parameterCall, constructor, actual,
    fields.1, transition, fields.2.1, fields.2.2, coefficient.1, coefficient.2.1,
    receipt_forcing_action owner _ receipt invariant (fixture_admitted event) meaning start,
    (receipt_kinematic_charge owner _ receipt invariant (fixture_admitted event) meaning start).1,
    (receipt_kinematic_charge owner _ receipt invariant (fixture_admitted event) meaning start).2,
    receipt_chart_jump_charge owner _ receipt invariant (fixture_admitted event) meaning⟩

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.receipt_charge_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.receipt_charge_words

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.receipt_chart_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.receipt_chart_transition

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.decoded_forcing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.decoded_forcing_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.receipt_forcing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.receipt_forcing_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.physical_top_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.physical_top_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.joint_forcing_action_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.joint_forcing_action_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.forcing_scalar_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.forcing_scalar_charge

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.receipt_forcing_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.receipt_forcing_action

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.kinematic_uses_height_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.kinematic_uses_height_derivative

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.kinematic_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.kinematic_decomposition

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.receipt_kinematic_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.receipt_kinematic_density_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.kinematic_envelope_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.kinematic_envelope_integral

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.kinematic_scalar_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.kinematic_scalar_charge

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.receipt_kinematic_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.receipt_kinematic_charge

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.boundary_velocity_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.boundary_velocity_derivative

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.boundary_state_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.boundary_state_preserved

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_of_accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_of_accessors

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.difference_value_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.difference_value_integral

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.difference_slope_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.difference_slope_integral

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_mass

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_moments

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.chart_jump_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.chart_jump_identity

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.chart_difference_mass_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.jump_scalar_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.jump_scalar_charge

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.chart_jump_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.chart_jump_same

/-- info: 'Navier.Semantics.FreeSurfaceSourceCharges.receipt_chart_jump_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceCharges.receipt_chart_jump_charge

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.forcing_actual_word_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.forcing_actual_word_action

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.cubic_kinematic_actual_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.cubic_kinematic_actual_word

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.quintic_kinematic_actual_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.quintic_kinematic_actual_word

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.kinematic_cell_start_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.kinematic_cell_start_rounding

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.kinematic_cell_end_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.kinematic_cell_end_slope

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.jump_represents_cell_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.jump_represents_cell_start

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.no_swap_has_zero_cell_start_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.no_swap_has_zero_cell_start_jump

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.cubic_to_quintic_cell_start_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.cubic_to_quintic_cell_start_jump

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.quintic_to_cubic_cell_start_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.quintic_to_cubic_cell_start_jump

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.swapped_difference_has_both_velocity_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.swapped_difference_has_both_velocity_components

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.signed_force_both_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.signed_force_both_phases

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.signed_joint_boundary_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.signed_joint_boundary_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceSourceChargesRegressions.both_charts_signed_actual_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceChargesRegressions.both_charts_signed_actual_cell

end
end Navier.Semantics.FreeSurfaceSourceChargesRegressions
