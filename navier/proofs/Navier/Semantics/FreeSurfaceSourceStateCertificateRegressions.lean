import Navier.Semantics.FreeSurfaceSourceStateCertificate
import Navier.Semantics.FreeSurfaceSourceChargesRegressions
import Navier.Semantics.FreeSurfaceWeakEnergyRegressions

/-! Actual signed calls, equilibrium references and receipt normalization. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfacePhysical
open FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceTimeRegularization
open FreeSurfaceSourceCell FreeSurfaceSourceCharges FreeSurfaceSourceChargesRegressions FreeSurfaceSourceDual
open FreeSurfaceSourceReconstruction FreeSurfaceSourceStateCertificate
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem half_q80_is_exact_q81 (word : ℕ) :
    (1 / 2 : ℝ) * ((word : ℝ) / 2 ^ 80) = (word : ℝ) / 2 ^ 81 := half_q80 word

theorem cubic_residual_normalization : (1 / 2 : ℝ) * (199424442726489 / 2 ^ 80) =
    199424442726489 / 2 ^ 81 := by norm_num

theorem quintic_residual_normalization : (1 / 2 : ℝ) * (138013731186640 / 2 ^ 80) =
    138013731186640 / 2 ^ 81 := by norm_num

theorem full_cell_cap_controls_both_endpoints (start : ℝ) (f : ℝ → ℝ)
    (integrable : Integrable f (cellMeasure start)) (nonnegative : ∀ t, 0 ≤ f t) :
    (∫ x in start..start, f x) ≤ ∫ x, f x ∂cellMeasure start ∧
      (∫ x in start..start + step, f x) ≤ ∫ x, f x ∂cellMeasure start := by
  have ordered : start ≤ start + step := by norm_num [step]
  exact ⟨nonnegative_prefix_le_cell start f integrable nonnegative ⟨le_rfl, ordered⟩,
    nonnegative_prefix_le_cell start f integrable nonnegative ⟨ordered, le_rfl⟩⟩

def equilibriumForm (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) : W (actualPhysicalPoint r parameters) :=
  encodeForm (actualPhysicalPoint r parameters) 0
    ((kappa (actualPhysicalPoint r parameters).1)⁻¹ • decode r.force_start)

theorem equilibrium_restoring_is_same_announced_load (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (constantForce : r.force_end = r.force_start) :
    coupledForm (actualPhysicalPoint r parameters) (equilibriumForm r parameters) =
      momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t) := by
  let p := actualPhysicalPoint r parameters
  have force : forcing r start t = decode r.force_start := by simp [forcing, affine, constantForce]
  have cancellation : heightScale p * (kappa p.1)⁻¹ * heightScale p = 1 := by
    calc
      _ = heightScale p ^ 2 * (kappa p.1)⁻¹ := by ring
      _ = 1 := by rw [heightScale_sq, mul_inv_cancel₀ (FreeSurfaceStateSpace.kappa_pos p).ne']
  apply ContinuousLinearMap.ext
  intro test
  rw [coupledForm_apply, momentumInsert_apply]
  change inner ℝ (formVelocity p (equilibriumForm r parameters)) (formVelocity p test) +
      inner ℝ (formHeightEnergy p (equilibriumForm r parameters))
        (energyNormalTrace p (inclusion p (formVelocity p test))) -
      inner ℝ (energyNormalTrace p (inclusion p (formVelocity p (equilibriumForm r parameters))))
        (formHeightEnergy p test) =
      inner ℝ (forcing r start t) (normalTrace p (inclusion p (formVelocity p test)))
  have equilibrium : equilibriumForm r parameters =
      encodeForm p 0 ((kappa p.1)⁻¹ • decode r.force_start) := rfl
  rw [equilibrium]
  simp only [encodeForm_velocity, encodeForm_heightEnergy, map_zero,
    inner_zero_left, zero_add, sub_zero, energyNormalTrace_apply, real_inner_smul_left,
    inner_smul_right, force]
  calc
    _ = (heightScale p * (kappa p.1)⁻¹ * heightScale p) *
        inner ℝ (decode r.force_start) (normalTrace p (inclusion p (formVelocity p test))) := by ring
    _ = _ := by rw [cancellation, one_mul]

theorem equilibrium_has_original_reference_equation (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (constantForce : r.force_end = r.force_start) :
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (fun _ => equilibriumForm r parameters)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (equilibriumForm r parameters) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t)) := by
  have same : (fun t => -coupledForm (actualPhysicalPoint r parameters) (equilibriumForm r parameters) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t)) =
      (fun _ => 0) := by
    funext t
    rw [equilibrium_restoring_is_same_announced_load r parameters start t constantForce, neg_add_cancel]
  rw [same]
  exact FreeSurfaceWeakEnergyRegressions.constant_weak_time_derivative _
    (lt_add_of_pos_right start (by norm_num [step])) _

private theorem decode_zero : decode AdmissionRegressions.zeroPhase = 0 := by
  ext i
  fin_cases i <;> norm_num [decode_apply, AdmissionRegressions.zeroPhase, Evolution.phaseWord,
    Array.make, Word.wordValue]

theorem signed_equilibrium_initial_error_is_nonzero (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (heightStart : r.eta_start = AdmissionRegressions.zeroPhase)
    (forceStart : r.force_start = signedForce) :
    0 < ‖stateInclusion (actualPhysicalPoint r parameters) (equilibriumForm r parameters) -
      sourceState r parameters start start‖ := by
  let p := actualPhysicalPoint r parameters
  have firstPositive : 0 < (physicalHeight p
      (stateInclusion p (equilibriumForm r parameters) - sourceState r parameters start start)) 0 := by
    rw [map_sub, equilibriumForm, stateInclusion_encodeForm, encodeState_physicalHeight,
      sourceState_encode, encodeState_physicalHeight]
    simp only [height, affine_start, heightStart, decode_zero, sub_zero, forceStart,
      PiLp.smul_apply, smul_eq_mul, signed_force_both_phases.1]
    exact mul_pos (inv_pos.mpr (FreeSurfaceStateSpace.kappa_pos p)) (by norm_num)
  apply norm_pos_iff.mpr
  intro zero
  rw [zero, map_zero] at firstPositive
  exact (lt_irrefl (0 : ℝ)) firstPositive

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

theorem both_charts_signed_receipt_state (chart : free_surface.Chart) (event : Bool) (start : ℝ) :
    ∃ parameters owner receipt after remaining,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 0 =
        1 / 16384 ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 1 =
        -(1 / 16384) ∧
      ∃ actualParameters : Success.ParametersAdmitted receipt.reconstruction.parameters,
        ∃ U : ℝ → X (actualPhysicalPoint receipt.reconstruction actualParameters),
          ContinuousOn U (Icc start (start + step)) ∧
          EqOn U (fun _ => stateInclusion (actualPhysicalPoint receipt.reconstruction actualParameters)
            (equilibriumForm receipt.reconstruction actualParameters)) (Icc start (start + step)) ∧
          0 < ‖U start - sourceState receipt.reconstruction actualParameters start start‖ ∧
          (∀ t ∈ Icc start (start + step),
            ‖U t - sourceState receipt.reconstruction actualParameters start t‖ ≤
              Real.sqrt (‖U start - sourceState receipt.reconstruction actualParameters start start‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  (receipt.charge.kinematic.val : ℝ) / 2 ^ 64) ∧
          ∀ t ∈ Icc start (start + step),
            ‖U t - sourceState receipt.reconstruction actualParameters start t‖ ≤
              Real.sqrt (‖U start - boundaryX receipt.reconstruction actualParameters
                  receipt.reconstruction.old_chart‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  ((receipt.charge.kinematic.val : ℝ) + (receipt.charge.jump.val : ℝ)) / 2 ^ 64 := by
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
      receipt.reconstruction.force_start = signedForce ∧ receipt.reconstruction.force_end = signedForce := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, etaStart, forceStart, forceEnd, oldChart, _⟩ := meaning
    exact ⟨oldChart, etaStart, forceStart.trans (pieceMeaning.1.trans (fixture_start event)),
      forceEnd.trans (pieceMeaning.2.1.trans (fixture_end event))⟩
  have transition := receipt_chart_transition owner _ receipt meaning
  rw [fixture_swap, fields.1] at transition
  have coefficient := signed_joint_boundary_coefficient receipt.reconstruction.parameters
  rw [← fields.2.1, ← fields.2.2.1] at coefficient
  let actualParameters := (receipt_bounds owner _ receipt invariant (fixture_admitted event) meaning).parameters
  have referenceWeak := equilibrium_has_original_reference_equation receipt.reconstruction actualParameters start
    (fields.2.2.2.trans fields.2.2.1.symm)
  obtain ⟨U, continuousU, _, bound, unique⟩ := receipt_exact_load_state owner _ receipt invariant
    (fixture_admitted event) meaning start (fun _ => equilibriumForm receipt.reconstruction actualParameters)
      (memLp_const _) referenceWeak
  have equals := unique (fun _ => stateInclusion (actualPhysicalPoint receipt.reconstruction actualParameters)
    (equilibriumForm receipt.reconstruction actualParameters)) continuousOn_const Filter.EventuallyEq.rfl
  have initialNonzero := signed_equilibrium_initial_error_is_nonzero receipt.reconstruction actualParameters start
    fields.2.1 fields.2.2.1
  have atStart := equals ⟨le_rfl, (by norm_num [step] : start ≤ start + step)⟩
  dsimp only at atStart
  rw [atStart] at initialNonzero
  obtain ⟨Q, continuousQ, representsQ, preBound, _⟩ := receipt_pre_remap_state owner _ receipt invariant
    (fixture_admitted event) meaning start (fun _ => equilibriumForm receipt.reconstruction actualParameters)
      (memLp_const _) referenceWeak
  have same := unique Q continuousQ representsQ
  have preBoundU : ∀ t ∈ Icc start (start + step),
      ‖U t - sourceState receipt.reconstruction actualParameters start t‖ ≤
        Real.sqrt (‖U start - boundaryX receipt.reconstruction actualParameters receipt.reconstruction.old_chart‖ ^ 2 +
          (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
            ((receipt.charge.kinematic.val : ℝ) + (receipt.charge.jump.val : ℝ)) / 2 ^ 64 := by
    intro t inside
    have atTime := same inside
    have atStartQ := same ⟨le_rfl, (by norm_num [step] : start ≤ start + step)⟩
    simpa only [atTime, atStartQ] using preBound t inside
  exact ⟨parameters, owner, receipt, after, remaining, parameterCall, constructor, actual,
    fields.1, transition, coefficient.1, coefficient.2.1, actualParameters, U, continuousU,
    equals.symm, initialNonzero, bound, preBoundU⟩

theorem no_swap_post_start_equals_pre_start
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ)
    (noSwap : Success.swap bytes = false) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    sourceState receipt.reconstruction parameters start start =
      boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart ∧
      receipt.charge.jump.val = 0 := by
  dsimp only
  have same := no_swap_has_zero_cell_start_jump owner bytes receipt meaning noSwap
  exact ⟨(sourceState_cell_start _ _ _).trans (boundaryX_no_swap _ _ same.1), same.2.1⟩

theorem same_reference_start_jump_keeps_negative_sign (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : X (actualPhysicalPoint r parameters)) :
    (reference - sourceState r parameters start start) - (reference - boundaryX r parameters r.old_chart) =
      -(sourceState r parameters start start - boundaryX r parameters r.old_chart) := by
  rw [sourceState_cell_start]
  exact (same_reference_boundary_error_jump r parameters reference).1

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (word : ℕ),
    (1 / 2 : ℝ) * ((word : ℝ) / 2 ^ 80) = (word : ℝ) / 2 ^ 81 :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificate.half_q80

example : ∀ (start : ℝ) (f : ℝ → ℝ)
    (integrable : Integrable f (cellMeasure start)) (nonnegative : ∀ t, 0 ≤ f t)
    {t : ℝ} (inside : t ∈ Icc start (start + step)),
    (∫ x in start..t, f x) ≤ ∫ x, f x ∂cellMeasure start :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificate.nonnegative_prefix_le_cell

example : ∀ {initial jump residual : ℝ}
    (jump_nonnegative : 0 ≤ jump) (residual_nonnegative : 0 ≤ residual),
    Real.sqrt ((initial + jump) ^ 2 + residual) ≤ Real.sqrt (initial ^ 2 + residual) + jump :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificate.radius_add_bound

example : ∀ (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ),
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    let p := actualPhysicalPoint receipt.reconstruction parameters
    ∀ (reference : ℝ → W p), MemLp reference 2 (cellMeasure start) →
      HasWeakTimeDerivative p start (start + step) reference
        (fun t => -coupledForm p (reference t) +
          momentumInsert p (announcedForceDual receipt.reconstruction parameters start t)) →
      ∃ U : ℝ → X p, ContinuousOn U (Icc start (start + step)) ∧
        (U =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) ∧
        (∀ t ∈ Icc start (start + step),
          ‖U t - sourceState receipt.reconstruction parameters start t‖ ≤
            Real.sqrt (‖U start - sourceState receipt.reconstruction parameters start start‖ ^ 2 +
              (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                (receipt.charge.kinematic.val : ℝ) / 2 ^ 64) ∧
        (∀ Q : ℝ → X p, ContinuousOn Q (Icc start (start + step)) →
          (Q =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) →
            EqOn Q U (Icc start (start + step))) :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificate.receipt_exact_load_state

example : ∀ (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ),
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    let p := actualPhysicalPoint receipt.reconstruction parameters
    ∀ (reference : ℝ → W p), MemLp reference 2 (cellMeasure start) →
      HasWeakTimeDerivative p start (start + step) reference
        (fun t => -coupledForm p (reference t) +
          momentumInsert p (announcedForceDual receipt.reconstruction parameters start t)) →
      ∃ U : ℝ → X p, ContinuousOn U (Icc start (start + step)) ∧
        (U =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) ∧
        (∀ t ∈ Icc start (start + step),
          ‖U t - sourceState receipt.reconstruction parameters start t‖ ≤
            Real.sqrt (‖U start - boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart‖ ^ 2 +
              (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                ((receipt.charge.kinematic.val : ℝ) + (receipt.charge.jump.val : ℝ)) / 2 ^ 64) ∧
        (∀ Q : ℝ → X p, ContinuousOn Q (Icc start (start + step)) →
          (Q =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) →
            EqOn Q U (Icc start (start + step))) :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificate.receipt_pre_remap_state

example : ∀ (word : ℕ),
    (1 / 2 : ℝ) * ((word : ℝ) / 2 ^ 80) = (word : ℝ) / 2 ^ 81 :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.half_q80_is_exact_q81

example : (1 / 2 : ℝ) * (199424442726489 / 2 ^ 80) =
    199424442726489 / 2 ^ 81 :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.cubic_residual_normalization

example : (1 / 2 : ℝ) * (138013731186640 / 2 ^ 80) =
    138013731186640 / 2 ^ 81 :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.quintic_residual_normalization

example : ∀ (start : ℝ) (f : ℝ → ℝ)
    (integrable : Integrable f (cellMeasure start)) (nonnegative : ∀ t, 0 ≤ f t),
    (∫ x in start..start, f x) ≤ ∫ x, f x ∂cellMeasure start ∧
      (∫ x in start..start + step, f x) ≤ ∫ x, f x ∂cellMeasure start :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.full_cell_cap_controls_both_endpoints

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters),
    W (actualPhysicalPoint r parameters) :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibriumForm

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (constantForce : r.force_end = r.force_start),
    coupledForm (actualPhysicalPoint r parameters) (equilibriumForm r parameters) =
      momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t) :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibrium_restoring_is_same_announced_load

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (constantForce : r.force_end = r.force_start),
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (fun _ => equilibriumForm r parameters)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (equilibriumForm r parameters) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t)) :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibrium_has_original_reference_equation

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (heightStart : r.eta_start = AdmissionRegressions.zeroPhase)
    (forceStart : r.force_start = signedForce),
    0 < ‖stateInclusion (actualPhysicalPoint r parameters) (equilibriumForm r parameters) -
      sourceState r parameters start start‖ :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.signed_equilibrium_initial_error_is_nonzero

example : ∀ (chart : free_surface.Chart) (event : Bool) (start : ℝ),
    ∃ parameters owner receipt after remaining,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 0 =
        1 / 16384 ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 1 =
        -(1 / 16384) ∧
      ∃ actualParameters : Success.ParametersAdmitted receipt.reconstruction.parameters,
        ∃ U : ℝ → X (actualPhysicalPoint receipt.reconstruction actualParameters),
          ContinuousOn U (Icc start (start + step)) ∧
          EqOn U (fun _ => stateInclusion (actualPhysicalPoint receipt.reconstruction actualParameters)
            (equilibriumForm receipt.reconstruction actualParameters)) (Icc start (start + step)) ∧
          0 < ‖U start - sourceState receipt.reconstruction actualParameters start start‖ ∧
          (∀ t ∈ Icc start (start + step),
            ‖U t - sourceState receipt.reconstruction actualParameters start t‖ ≤
              Real.sqrt (‖U start - sourceState receipt.reconstruction actualParameters start start‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  (receipt.charge.kinematic.val : ℝ) / 2 ^ 64) ∧
          ∀ t ∈ Icc start (start + step),
            ‖U t - sourceState receipt.reconstruction actualParameters start t‖ ≤
              Real.sqrt (‖U start - boundaryX receipt.reconstruction actualParameters
                  receipt.reconstruction.old_chart‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  ((receipt.charge.kinematic.val : ℝ) + (receipt.charge.jump.val : ℝ)) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.both_charts_signed_receipt_state

example : ∀ (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ)
    (noSwap : Success.swap bytes = false),
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    sourceState receipt.reconstruction parameters start start =
      boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart ∧
      receipt.charge.jump.val = 0 :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.no_swap_post_start_equals_pre_start

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : X (actualPhysicalPoint r parameters)),
    (reference - sourceState r parameters start start) - (reference - boundaryX r parameters r.old_chart) =
      -(sourceState r parameters start start - boundaryX r parameters r.old_chart) :=
  @Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.same_reference_start_jump_keeps_negative_sign

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificate.half_q80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificate.half_q80

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificate.nonnegative_prefix_le_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificate.nonnegative_prefix_le_cell

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificate.radius_add_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificate.radius_add_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificate.receipt_exact_load_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificate.receipt_exact_load_state

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificate.receipt_pre_remap_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificate.receipt_pre_remap_state

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.half_q80_is_exact_q81' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.half_q80_is_exact_q81

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.cubic_residual_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.cubic_residual_normalization

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.quintic_residual_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.quintic_residual_normalization

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.full_cell_cap_controls_both_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.full_cell_cap_controls_both_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibriumForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibriumForm

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibrium_restoring_is_same_announced_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibrium_restoring_is_same_announced_load

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibrium_has_original_reference_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.equilibrium_has_original_reference_equation

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.signed_equilibrium_initial_error_is_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.signed_equilibrium_initial_error_is_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.both_charts_signed_receipt_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.both_charts_signed_receipt_state

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.no_swap_post_start_equals_pre_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.no_swap_post_start_equals_pre_start

/-- info: 'Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.same_reference_start_jump_keeps_negative_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions.same_reference_start_jump_keeps_negative_sign
