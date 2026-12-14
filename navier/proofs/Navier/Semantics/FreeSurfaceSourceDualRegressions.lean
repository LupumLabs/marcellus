import Navier.Semantics.FreeSurfaceSourceDual
import Navier.Semantics.FreeSurfaceSourceChargesRegressions

/-! Actual source evaluation, admissible Riesz histories and signed call witnesses. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceDualRegressions

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePrimitive
  FreeSurfacePhysical FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceSourceCell
  FreeSurfaceHilbert FreeSurfaceSourceDual FreeSurfaceSourceChargesRegressions

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

theorem actual_force_minus_loads_evaluation (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (v : V (actualPhysicalPoint r parameters)) :
    let phi := projectProfiles (actualPhysicalPoint r parameters) v
    residualDual r parameters start t v =
      (∑ i, forcing r start t i * (phi i).top) -
        (∑ i, qDot r i * mass (physicalParameters r.parameters) (profile (Meaning.semanticWords r.chart)) (phi i)) -
        (∑ i, q r start t i * form (physicalParameters r.parameters) (profile (Meaning.semanticWords r.chart)) (phi i)) -
        kappa (physicalParameters r.parameters) * (∑ i, height r start t i * (phi i).top) :=
  residualDual_apply r parameters start t v

theorem actual_effective_load_derivative (r : free_surface.CellReconstruction) (start t : ℝ) :
    HasDerivAt (fun s => forcing r start s - kappa (physicalParameters r.parameters) • height r start s)
      (qDot r) t := q_deriv r start t

theorem riesz_norm_and_evaluation (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    ‖rieszHistory r parameters start t‖ = ‖residualDual r parameters start t‖ ∧
      residualDual r parameters start t (rieszHistory r parameters start t) =
        ‖residualDual r parameters start t‖ ^ 2 :=
  ⟨rieszHistory_norm r parameters start t, rieszHistory_evaluation r parameters start t⟩

theorem riesz_history_admissible_at_real_start (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (fun t => ‖rieszHistory r parameters start t‖) 2 (cellMeasure start) ∧
      AEStronglyMeasurable (fun t => representedResidual r start t
        (projectProfiles (actualPhysicalPoint r parameters) (rieszHistory r parameters start t)))
        (cellMeasure start) := rieszHistory_admissible r parameters start

theorem zero_history_bound (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (zero : ∀ t, residualDual r parameters start t = 0) :
    (∫ t, ‖residualDual r parameters start t‖ ^ 2 ∂cellMeasure start) = 0 ∧
      ∀ t, rieszHistory r parameters start t = 0 := by
  constructor
  · simp only [zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero]
  · intro t
    simp only [rieszHistory, zero, map_zero]

theorem cubic_actual_source_dual_bound
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (chart : receipt.reconstruction.chart = .Cubic) (start : ℝ) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    (∫ t, ‖residualDual receipt.reconstruction parameters start t‖ ^ 2 ∂cellMeasure start) ≤
      199424442726489 / 2 ^ 80 := by
  have bound := (receipt_residualDual_bound owner bytes receipt invariant admitted meaning start).2
  simpa only [(receipt_bounds owner bytes receipt invariant admitted meaning).charge,
    chart, residualWord, Nat.cast_ofNat] using bound

theorem quintic_actual_source_dual_bound
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (chart : receipt.reconstruction.chart = .Quintic) (start : ℝ) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    (∫ t, ‖residualDual receipt.reconstruction parameters start t‖ ^ 2 ∂cellMeasure start) ≤
      138013731186640 / 2 ^ 80 := by
  have bound := (receipt_residualDual_bound owner bytes receipt invariant admitted meaning start).2
  simpa only [(receipt_bounds owner bytes receipt invariant admitted meaning).charge,
    chart, residualWord, Nat.cast_ofNat] using bound

def transverseTest (p : Point) (b : Fin 2 → L2) : V p :=
  WithLp.toLp 2 (fun i => strainCoordinates p (WithLp.toLp 2 ![(0 : L2), b i]))

theorem pure_transverse_annihilation (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) (b : Fin 2 → L2) :
    residualDual r parameters start t (transverseTest (actualPhysicalPoint r parameters) b) = 0 := by
  have projected (i : Fin 2) : projectProfiles (actualPhysicalPoint r parameters)
      (transverseTest (actualPhysicalPoint r parameters) b) i = ofSecond 0 := by
    simp only [projectProfiles, transverseTest, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [residualDual_apply, represented_weak_identity]
  simp [coreResidual, phaseResidual, projected, ofSecond_top, form, mass, depthCurvature,
    ofSecond_second, ofSecond_slope, ofSecond_value]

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

theorem signed_both_charts_actual_call (chart : free_surface.Chart) (event : Bool) (start : ℝ) :
    ∃ parameters owner receipt after remaining,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.chart = (if event then FreeSurfaceSourceCharges.oppositeChart chart else chart) ∧
      receipt.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
      receipt.reconstruction.force_start = signedForce ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 0 =
        1 / 16384 ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 1 =
        -(1 / 16384) ∧
      ∃ actualParameters : Success.ParametersAdmitted receipt.reconstruction.parameters,
        MemLp (residualDual receipt.reconstruction actualParameters start) 2 (cellMeasure start) ∧
          (∫ t, ‖residualDual receipt.reconstruction actualParameters start t‖ ^ 2 ∂cellMeasure start) ≤
            (receipt.charge.residual_squared.val : ℝ) / 2 ^ 80 := by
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
  have transition := FreeSurfaceSourceCharges.receipt_chart_transition owner _ receipt meaning
  rw [fixture_swap, fields.1] at transition
  have coefficient := signed_joint_boundary_coefficient receipt.reconstruction.parameters
  rw [← fields.2.1, ← fields.2.2] at coefficient
  exact ⟨parameters, owner, receipt, after, remaining, parameterCall, constructor, actual,
    fields.1, transition, fields.2.1, fields.2.2, coefficient.1, coefficient.2.1,
    (receipt_bounds owner _ receipt invariant (fixture_admitted event) meaning).parameters,
    receipt_residualDual_bound owner _ receipt invariant (fixture_admitted event) meaning start⟩

-- Public declaration axiom guards.

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.residualDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.residualDual

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.residualDual_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.residualDual_apply

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.residualDual_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.residualDual_continuous

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.residualDual_stronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.residualDual_stronglyMeasurable

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.residualDual_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.residualDual_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.rieszHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.rieszHistory

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_norm

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_evaluation

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_stronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_stronglyMeasurable

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_action

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.rieszHistory_admissible

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.residualDual_integrable_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.residualDual_integrable_sq

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.receipt_residualDual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.receipt_residualDual_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.actual_force_minus_loads_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.actual_force_minus_loads_evaluation

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.actual_effective_load_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.actual_effective_load_derivative

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.riesz_norm_and_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.riesz_norm_and_evaluation

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.riesz_history_admissible_at_real_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.riesz_history_admissible_at_real_start

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.zero_history_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.zero_history_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.cubic_actual_source_dual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.cubic_actual_source_dual_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.quintic_actual_source_dual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.quintic_actual_source_dual_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.transverseTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.transverseTest

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.pure_transverse_annihilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.pure_transverse_annihilation

/-- info: 'Navier.Semantics.FreeSurfaceSourceDualRegressions.signed_both_charts_actual_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceDualRegressions.signed_both_charts_actual_call

end
end Navier.Semantics.FreeSurfaceSourceDualRegressions
