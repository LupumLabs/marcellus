import Navier.Semantics.FreeSurfaceSourceTwoCellCertificate
import Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions

/-! Linked signed calls with a concrete common equilibrium reference. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfacePhysical
  FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceTimeRegularization
  FreeSurfaceSourceCell FreeSurfaceSourceCharges FreeSurfaceSourceChargesRegressions FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourceStateCertificateRegressions
  FreeSurfaceSourceTwoCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def linkedSignedPacket (later event : Bool) : Slice Std.U8 :=
  AdmissionRegressions.packetBytes (fun index => if index = 8 then (if later then 1#u8 else 0#u8)
    else AdmissionRegressions.frame signedPayload (if event then 1#u8 else 0#u8) index)

private theorem linked_byte (later event : Bool) (index : ℕ) (inside : index < 128) :
    Admission.byteWord (linkedSignedPacket later event) index =
      (if index = 8 then (if later then 1#u8 else 0#u8)
        else AdmissionRegressions.frame signedPayload (if event then 1#u8 else 0#u8) index) := by
  unfold Admission.byteWord linkedSignedPacket AdmissionRegressions.packetBytes
  rw [getElem!_pos _ index (by simpa using inside)]
  simp only [List.getElem_ofFn]

private theorem linked_start (later event : Bool) : Admission.startPhase (linkedSignedPacket later event) = signedForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, signedForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      linked_byte, AdmissionRegressions.frame, signedPayload]

private theorem linked_end (later event : Bool) : Admission.endPhase (linkedSignedPacket later event) = signedForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.endPhase, signedForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      linked_byte, AdmissionRegressions.frame, signedPayload]

private theorem signed_amplitude : Admission.AmplitudeAdmitted signedForce := by
  norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
    signedForce, Array.make, Word.wordValue]

private theorem linked_admitted (later event : Bool) :
    Admission.PacketAdmitted (linkedSignedPacket later event) (if later then 1#u16 else 0#u16) signedForce := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simp [linkedSignedPacket, AdmissionRegressions.packetBytes]
  · constructor
    · intro index inside
      rw [linked_byte _ _ _ (by omega)]
      simp [show index ≠ 8 by omega, AdmissionRegressions.frame, inside]
    · norm_num [linked_byte, AdmissionRegressions.frame]
  · cases later <;> norm_num [Admission.littleEndian, Finset.sum_range_succ, linked_byte, AdmissionRegressions.frame]
  · cases event <;> norm_num [linked_byte, AdmissionRegressions.frame]
  · intro index lower upper
    rw [linked_byte _ _ _ upper]
    simp [show index ≠ 8 by omega, AdmissionRegressions.frame, signedPayload,
      show ¬index < 8 by omega, show index ≠ 10 by omega, show index ≠ 11 by omega,
      show ¬index < 12 by omega, show index ≠ 15 by omega, show index ≠ 31 by omega,
      show index ≠ 23 by omega, show index ≠ 39 by omega,
      show ¬index < 28 by omega, show ¬index < 44 by omega]
  · rw [Admission.Continuous, linked_start]
    exact ⟨rfl, rfl⟩
  · rw [linked_start]
    exact signed_amplitude
  · rw [linked_end]
    exact signed_amplitude
  · rw [linked_start, linked_end]
    norm_num [Admission.SlewAdmitted, Admission.differenceNormSquared, Admission.phaseWord,
      signedForce, Array.make]

private theorem linked_swap (later event : Bool) : Success.swap (linkedSignedPacket later event) = event := by
  cases event <;> norm_num [Success.swap, linked_byte, AdmissionRegressions.frame]

private theorem unit_ratios : Admission.RatiosAdmitted (AdmissionRegressions.uniformRatios 1#u32 1#u32) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

theorem nonzero_residual_sum_normalization :
    (199424442726489 : ℝ) / 2 ^ 81 + 138013731186640 / 2 ^ 81 = 337438173913129 / 2 ^ 81 := by norm_num

theorem first_jump_is_counted_once :
    (829518518227 + 830572410819 + 32753539334144 : ℝ) / 2 ^ 64 = 34413630263190 / 2 ^ 64 ∧
    (829518518227 + 830572410819 + 32753539334144 + 32753539334144 : ℝ) / 2 ^ 64 =
      67167169597334 / 2 ^ 64 ∧
    (34413630263190 : ℝ) / 2 ^ 64 < 67167169597334 / 2 ^ 64 := by norm_num

theorem nonzero_radius_accounting :
    Real.sqrt ((Real.sqrt ((1 : ℝ) ^ 2 + 3) + 2) ^ 2 + 5) ≤
      Real.sqrt ((1 : ℝ) ^ 2 + 3 + 5) + 2 :=
  two_cell_radius 1 3 5 2 (by norm_num) (by norm_num) (by norm_num)

theorem actual_signed_two_cell_equilibrium (chart : free_surface.Chart)
    (firstEvent secondEvent : Bool) (start : ℝ) :
    ∃ parameters owner middle after first second firstDebited secondDebited,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (linkedSignedPacket false firstEvent) ⟨2#u32⟩ =
        ok (.Ok first, middle, firstDebited) ∧
      free_surface.commit.Producer.advance middle (linkedSignedPacket true secondEvent) firstDebited =
        ok (.Ok second, after, secondDebited) ∧
      first.reconstruction.chart = (if firstEvent then oppositeChart chart else chart) ∧
      second.reconstruction.chart = (if secondEvent then oppositeChart first.reconstruction.chart
        else first.reconstruction.chart) ∧
      first.charge.jump.val = (if firstEvent then 32753539334144 else 0) ∧
      second.charge.jump.val = (if secondEvent then 32753539334144 else 0) ∧
      ∃ firstParameters : Success.ParametersAdmitted first.reconstruction.parameters,
        ∃ secondParameters : Success.ParametersAdmitted second.reconstruction.parameters,
          ∃ same : actualPhysicalPoint first.reconstruction firstParameters =
              actualPhysicalPoint second.reconstruction secondParameters,
            ∃ U : ℝ → X (actualPhysicalPoint second.reconstruction secondParameters),
              ContinuousOn U (Icc start (start + step + step)) ∧
              0 < ‖U start - stateTransport same (sourceState first.reconstruction firstParameters start start)‖ ∧
              (∀ t ∈ Icc (start + step) (start + step + step),
                ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
                  Real.sqrt (‖U start - stateTransport same (sourceState first.reconstruction firstParameters start start)‖ ^ 2 +
                    ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                      ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                        (second.charge.jump.val : ℝ)) / 2 ^ 64) ∧
              (∀ t ∈ Icc (start + step) (start + step + step),
                ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
                  Real.sqrt (‖U start - stateTransport same
                      (boundaryX first.reconstruction firstParameters first.reconstruction.old_chart)‖ ^ 2 +
                    ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                      ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                        (first.charge.jump.val : ℝ) + (second.charge.jump.val : ℝ)) / 2 ^ 64) ∧
              (secondEvent = false → sourceState second.reconstruction secondParameters (start + step) (start + step) =
                stateTransport same (sourceState first.reconstruction firstParameters start (start + step))) := by
  obtain ⟨parameters, parameterCall, _⟩ := Admission.parameters_total _ unit_ratios
  have ball : Evolution.QBall parameters signedForce AdmissionRegressions.zeroPhase := by
    norm_num [Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord, signedForce,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
    nlinarith [sq_nonneg (parameters.kappa_denominator.val : ℤ)]
  let initial : free_surface.InitialCore := ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩
  obtain ⟨ledger, constructor, invariant, ledgerCall⟩ := Success.constructor_total parameters initial
    (Success.parameters_of_constructor _ _ parameterCall) signed_amplitude ball
  let owner : free_surface.Producer := ⟨parameters, initial, initial, ledger, 0#u16⟩
  have history := SuccessWindow.new_events ledger ledgerCall
  have firstWindow : (SuccessWindow.events owner.ledger).tail.sum +
      (Success.swap (linkedSignedPacket false firstEvent)).toNat ≤ 4 := by
    simp only [owner, history, List.tail_replicate, List.sum_replicate, linked_swap]
    cases firstEvent <;> norm_num
  obtain ⟨first, middle, firstDebited, firstCall, middleInvariant, _, _, forceAfter, sequenceAfter,
      historyAfter, spent, firstMeaning⟩ := Success.step_total owner (linkedSignedPacket false firstEvent) ⟨2#u32⟩
    invariant (linked_admitted false firstEvent) (by decide) firstWindow
  have middleSequence : middle.sequence = 1#u16 := UScalar.eq_of_val_eq (by simpa [owner] using sequenceAfter)
  have middleForce : middle.current.force = signedForce := forceAfter.trans (linked_end false firstEvent)
  have secondAdmitted : Admission.PacketAdmitted (linkedSignedPacket true secondEvent) middle.sequence middle.current.force := by
    rw [middleSequence, middleForce]
    exact linked_admitted true secondEvent
  have secondWindow : (SuccessWindow.events middle.ledger).tail.sum +
      (Success.swap (linkedSignedPacket true secondEvent)).toNat ≤ 4 := by
    rw [historyAfter]
    simp only [owner, history, linked_swap, List.tail_replicate]
    cases firstEvent <;> cases secondEvent <;> norm_num
  have available : 0 < firstDebited.remaining.val := by norm_num at spent; omega
  obtain ⟨second, after, secondDebited, secondCall, _, _, _, _, _, _, _, secondMeaning⟩ :=
    Success.step_total middle (linkedSignedPacket true secondEvent) firstDebited middleInvariant secondAdmitted available secondWindow
  have firstFields : first.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
      first.reconstruction.force_start = signedForce ∧ first.reconstruction.force_end = signedForce ∧
      first.reconstruction.old_chart = chart := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, heightStart, forceStart, forceEnd, oldChart, _⟩ := firstMeaning
    exact ⟨heightStart, forceStart.trans (pieceMeaning.1.trans (linked_start false firstEvent)),
      forceEnd.trans (pieceMeaning.2.1.trans (linked_end false firstEvent)), oldChart⟩
  have secondFields : second.reconstruction.force_start = signedForce ∧
      second.reconstruction.force_end = signedForce := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, _, forceStart, forceEnd, _⟩ := secondMeaning
    exact ⟨forceStart.trans (pieceMeaning.1.trans (linked_start true secondEvent)),
      forceEnd.trans (pieceMeaning.2.1.trans (linked_end true secondEvent))⟩
  have firstChart := receipt_chart_transition owner _ first firstMeaning
  rw [linked_swap, firstFields.2.2.2] at firstChart
  have raw := consecutive_raw_fields owner middle after _ _ ⟨2#u32⟩ firstDebited firstDebited secondDebited first second
    invariant.2.2.2.1 firstCall secondCall secondAdmitted firstMeaning secondMeaning
  have secondChart := receipt_chart_transition middle _ second secondMeaning
  rw [linked_swap, raw.2.2.2.1] at secondChart
  have firstJump := (receipt_charge_words owner _ first firstMeaning).2.2
  rw [linked_swap] at firstJump
  have secondJump := (receipt_charge_words middle _ second secondMeaning).2.2
  rw [linked_swap] at secondJump
  let firstParameters := (receipt_bounds owner _ first invariant (linked_admitted false firstEvent) firstMeaning).parameters
  let secondParameters := (receipt_bounds middle _ second middleInvariant secondAdmitted secondMeaning).parameters
  let p₁ := actualPhysicalPoint first.reconstruction firstParameters
  let p₂ := actualPhysicalPoint second.reconstruction secondParameters
  obtain ⟨same, certificate⟩ := receipt_two_cell_state owner middle after _ _ ⟨2#u32⟩ firstDebited firstDebited secondDebited
    first second invariant middleInvariant (linked_admitted false firstEvent) secondAdmitted firstCall secondCall
      firstMeaning secondMeaning start
  let family : (p : Point) → X p := fun p => stateInclusion p (encodeForm p 0 ((kappa p.1)⁻¹ • decode signedForce))
  let U : ℝ → X p₂ := fun _ => family p₂
  have firstEquilibrium : stateInclusion p₁ (equilibriumForm first.reconstruction firstParameters) = family p₁ := by
    change stateInclusion p₁ (encodeForm p₁ 0 ((kappa p₁.1)⁻¹ • decode first.reconstruction.force_start)) = family p₁
    rw [firstFields.2.1]
  have secondEquilibrium : stateInclusion p₂ (equilibriumForm second.reconstruction secondParameters) = family p₂ := by
    change stateInclusion p₂ (encodeForm p₂ 0 ((kappa p₂.1)⁻¹ • decode second.reconstruction.force_start)) = family p₂
    rw [secondFields.1]
  have transportedEquilibrium : stateTransport same (stateInclusion p₁ (equilibriumForm first.reconstruction firstParameters)) =
      stateInclusion p₂ (equilibriumForm second.reconstruction secondParameters) := by
    rw [firstEquilibrium, secondEquilibrium]
    exact stateTransport_apply same family
  have firstAE : U =ᵐ[cellMeasure start] fun _ =>
      stateTransport same (stateInclusion p₁ (equilibriumForm first.reconstruction firstParameters)) := by
    apply Filter.Eventually.of_forall
    intro t
    change family p₂ = _
    rw [transportedEquilibrium, secondEquilibrium]
  have secondAE : U =ᵐ[cellMeasure (start + step)] fun _ =>
      stateInclusion p₂ (equilibriumForm second.reconstruction secondParameters) := by
    apply Filter.Eventually.of_forall
    intro t
    exact secondEquilibrium.symm
  have firstWeak := equilibrium_has_original_reference_equation first.reconstruction firstParameters start
    (firstFields.2.2.1.trans firstFields.2.1.symm)
  have secondWeak := equilibrium_has_original_reference_equation second.reconstruction secondParameters (start + step)
    (secondFields.2.trans secondFields.1.symm)
  have postBound := certificate (fun _ => equilibriumForm first.reconstruction firstParameters)
    (fun _ => equilibriumForm second.reconstruction secondParameters) U (memLp_const _) (memLp_const _)
      firstWeak secondWeak continuousOn_const firstAE secondAE
  obtain ⟨_, preCertificate⟩ := receipt_two_cell_pre_first_remap owner middle after _ _ ⟨2#u32⟩ firstDebited firstDebited secondDebited
    first second invariant middleInvariant (linked_admitted false firstEvent) secondAdmitted firstCall secondCall
      firstMeaning secondMeaning start
  have preBound := preCertificate (fun _ => equilibriumForm first.reconstruction firstParameters)
    (fun _ => equilibriumForm second.reconstruction secondParameters) U (memLp_const _) (memLp_const _)
      firstWeak secondWeak continuousOn_const firstAE secondAE
  have initialNonzero : 0 < ‖U start - stateTransport same (sourceState first.reconstruction firstParameters start start)‖ := by
    change 0 < ‖family p₂ - stateTransport same (sourceState first.reconstruction firstParameters start start)‖
    rw [← secondEquilibrium, ← transportedEquilibrium, ← map_sub, (stateTransport same).norm_map]
    exact signed_equilibrium_initial_error_is_nonzero first.reconstruction firstParameters start firstFields.1 firstFields.2.1
  obtain ⟨_, _, _, _, _, noSwap⟩ := consecutive_source_join owner middle after _ _ ⟨2#u32⟩ firstDebited firstDebited secondDebited
    first second invariant middleInvariant (linked_admitted false firstEvent) secondAdmitted firstCall secondCall
      firstMeaning secondMeaning start
  refine ⟨parameters, owner, middle, after, first, second, firstDebited, secondDebited, parameterCall, constructor,
    firstCall, secondCall, firstChart, secondChart, firstJump, secondJump,
    firstParameters, secondParameters, same, U, continuousOn_const,
      initialNonzero, postBound, preBound, ?_⟩
  intro event
  exact noSwap (by rw [linked_swap, event])

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ {first second : Point} (same : first = second)
    (reference : X second) (source : X first),
    ‖(stateTransport same).symm reference - source‖ = ‖reference - stateTransport same source‖ :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.transported_error_norm

example : ∀ (initial firstResidual secondResidual firstKinematic : ℝ)
    (firstNonnegative : 0 ≤ firstResidual) (secondNonnegative : 0 ≤ secondResidual)
    (kinematicNonnegative : 0 ≤ firstKinematic),
    Real.sqrt ((Real.sqrt (initial ^ 2 + firstResidual) + firstKinematic) ^ 2 + secondResidual) ≤
      Real.sqrt (initial ^ 2 + firstResidual + secondResidual) + firstKinematic :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.two_cell_radius

example : ∀ (owner middle after : free_surface.Producer)
    (firstBytes secondBytes : Slice Std.U8)
    (firstBudget secondBudget firstDebited secondDebited : free_surface.UpdateBudget)
    (first second : free_surface.CellReceipt)
    (firstInvariant : Success.OwnerInvariant owner) (secondInvariant : Success.OwnerInvariant middle)
    (firstAdmitted : Admission.PacketAdmitted firstBytes owner.sequence owner.current.force)
    (secondAdmitted : Admission.PacketAdmitted secondBytes middle.sequence middle.current.force)
    (firstCall : free_surface.commit.Producer.advance owner firstBytes firstBudget =
      ok (.Ok first, middle, firstDebited))
    (secondCall : free_surface.commit.Producer.advance middle secondBytes secondBudget =
      ok (.Ok second, after, secondDebited))
    (firstMeaning : Success.ReceiptMeaning owner firstBytes first)
    (secondMeaning : Success.ReceiptMeaning middle secondBytes second) (start : ℝ),
    let firstParameters := (receipt_bounds owner firstBytes first firstInvariant firstAdmitted firstMeaning).parameters
    let secondParameters := (receipt_bounds middle secondBytes second secondInvariant secondAdmitted secondMeaning).parameters
    let p₁ := actualPhysicalPoint first.reconstruction firstParameters
    let p₂ := actualPhysicalPoint second.reconstruction secondParameters
    ∃ same : p₁ = p₂,
      ∀ (reference₁ : ℝ → W p₁) (reference₂ : ℝ → W p₂) (U : ℝ → X p₂),
        MemLp reference₁ 2 (cellMeasure start) → MemLp reference₂ 2 (cellMeasure (start + step)) →
        HasWeakTimeDerivative p₁ start (start + step) reference₁
          (fun t => -coupledForm p₁ (reference₁ t) +
            momentumInsert p₁ (announcedForceDual first.reconstruction firstParameters start t)) →
        HasWeakTimeDerivative p₂ (start + step) (start + step + step) reference₂
          (fun t => -coupledForm p₂ (reference₂ t) +
            momentumInsert p₂ (announcedForceDual second.reconstruction secondParameters (start + step) t)) →
        ContinuousOn U (Icc start (start + step + step)) →
        (U =ᵐ[cellMeasure start] fun t => stateTransport same (stateInclusion p₁ (reference₁ t))) →
        (U =ᵐ[cellMeasure (start + step)] fun t => stateInclusion p₂ (reference₂ t)) →
        ∀ t ∈ Icc (start + step) (start + step + step),
          ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
            Real.sqrt (‖U start - stateTransport same (sourceState first.reconstruction firstParameters start start)‖ ^ 2 +
              ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                  (second.charge.jump.val : ℝ)) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.receipt_two_cell_state

example : ∀ (owner middle after : free_surface.Producer)
    (firstBytes secondBytes : Slice Std.U8)
    (firstBudget secondBudget firstDebited secondDebited : free_surface.UpdateBudget)
    (first second : free_surface.CellReceipt)
    (firstInvariant : Success.OwnerInvariant owner) (secondInvariant : Success.OwnerInvariant middle)
    (firstAdmitted : Admission.PacketAdmitted firstBytes owner.sequence owner.current.force)
    (secondAdmitted : Admission.PacketAdmitted secondBytes middle.sequence middle.current.force)
    (firstCall : free_surface.commit.Producer.advance owner firstBytes firstBudget =
      ok (.Ok first, middle, firstDebited))
    (secondCall : free_surface.commit.Producer.advance middle secondBytes secondBudget =
      ok (.Ok second, after, secondDebited))
    (firstMeaning : Success.ReceiptMeaning owner firstBytes first)
    (secondMeaning : Success.ReceiptMeaning middle secondBytes second) (start : ℝ),
    let firstParameters := (receipt_bounds owner firstBytes first firstInvariant firstAdmitted firstMeaning).parameters
    let secondParameters := (receipt_bounds middle secondBytes second secondInvariant secondAdmitted secondMeaning).parameters
    let p₁ := actualPhysicalPoint first.reconstruction firstParameters
    let p₂ := actualPhysicalPoint second.reconstruction secondParameters
    ∃ same : p₁ = p₂,
      ∀ (reference₁ : ℝ → W p₁) (reference₂ : ℝ → W p₂) (U : ℝ → X p₂),
        MemLp reference₁ 2 (cellMeasure start) → MemLp reference₂ 2 (cellMeasure (start + step)) →
        HasWeakTimeDerivative p₁ start (start + step) reference₁
          (fun t => -coupledForm p₁ (reference₁ t) +
            momentumInsert p₁ (announcedForceDual first.reconstruction firstParameters start t)) →
        HasWeakTimeDerivative p₂ (start + step) (start + step + step) reference₂
          (fun t => -coupledForm p₂ (reference₂ t) +
            momentumInsert p₂ (announcedForceDual second.reconstruction secondParameters (start + step) t)) →
        ContinuousOn U (Icc start (start + step + step)) →
        (U =ᵐ[cellMeasure start] fun t => stateTransport same (stateInclusion p₁ (reference₁ t))) →
        (U =ᵐ[cellMeasure (start + step)] fun t => stateInclusion p₂ (reference₂ t)) →
        ∀ t ∈ Icc (start + step) (start + step + step),
          ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
            Real.sqrt (‖U start - stateTransport same
                (boundaryX first.reconstruction firstParameters first.reconstruction.old_chart)‖ ^ 2 +
              ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                  (first.charge.jump.val : ℝ) + (second.charge.jump.val : ℝ)) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.receipt_two_cell_pre_first_remap

example : ∀ (later event : Bool),
    Slice Std.U8 :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.linkedSignedPacket

example : (199424442726489 : ℝ) / 2 ^ 81 + 138013731186640 / 2 ^ 81 = 337438173913129 / 2 ^ 81 :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.nonzero_residual_sum_normalization

example : (829518518227 + 830572410819 + 32753539334144 : ℝ) / 2 ^ 64 = 34413630263190 / 2 ^ 64 ∧
    (829518518227 + 830572410819 + 32753539334144 + 32753539334144 : ℝ) / 2 ^ 64 =
      67167169597334 / 2 ^ 64 ∧
    (34413630263190 : ℝ) / 2 ^ 64 < 67167169597334 / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.first_jump_is_counted_once

example : Real.sqrt ((Real.sqrt ((1 : ℝ) ^ 2 + 3) + 2) ^ 2 + 5) ≤
      Real.sqrt ((1 : ℝ) ^ 2 + 3 + 5) + 2 :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.nonzero_radius_accounting

example : ∀ (chart : free_surface.Chart)
    (firstEvent secondEvent : Bool) (start : ℝ),
    ∃ parameters owner middle after first second firstDebited secondDebited,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (linkedSignedPacket false firstEvent) ⟨2#u32⟩ =
        ok (.Ok first, middle, firstDebited) ∧
      free_surface.commit.Producer.advance middle (linkedSignedPacket true secondEvent) firstDebited =
        ok (.Ok second, after, secondDebited) ∧
      first.reconstruction.chart = (if firstEvent then oppositeChart chart else chart) ∧
      second.reconstruction.chart = (if secondEvent then oppositeChart first.reconstruction.chart
        else first.reconstruction.chart) ∧
      first.charge.jump.val = (if firstEvent then 32753539334144 else 0) ∧
      second.charge.jump.val = (if secondEvent then 32753539334144 else 0) ∧
      ∃ firstParameters : Success.ParametersAdmitted first.reconstruction.parameters,
        ∃ secondParameters : Success.ParametersAdmitted second.reconstruction.parameters,
          ∃ same : actualPhysicalPoint first.reconstruction firstParameters =
              actualPhysicalPoint second.reconstruction secondParameters,
            ∃ U : ℝ → X (actualPhysicalPoint second.reconstruction secondParameters),
              ContinuousOn U (Icc start (start + step + step)) ∧
              0 < ‖U start - stateTransport same (sourceState first.reconstruction firstParameters start start)‖ ∧
              (∀ t ∈ Icc (start + step) (start + step + step),
                ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
                  Real.sqrt (‖U start - stateTransport same (sourceState first.reconstruction firstParameters start start)‖ ^ 2 +
                    ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                      ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                        (second.charge.jump.val : ℝ)) / 2 ^ 64) ∧
              (∀ t ∈ Icc (start + step) (start + step + step),
                ‖U t - sourceState second.reconstruction secondParameters (start + step) t‖ ≤
                  Real.sqrt (‖U start - stateTransport same
                      (boundaryX first.reconstruction firstParameters first.reconstruction.old_chart)‖ ^ 2 +
                    ((first.charge.residual_squared.val : ℝ) + (second.charge.residual_squared.val : ℝ)) / 2 ^ 81) +
                      ((first.charge.kinematic.val : ℝ) + (second.charge.kinematic.val : ℝ) +
                        (first.charge.jump.val : ℝ) + (second.charge.jump.val : ℝ)) / 2 ^ 64) ∧
              (secondEvent = false → sourceState second.reconstruction secondParameters (start + step) (start + step) =
                stateTransport same (sourceState first.reconstruction firstParameters start (start + step))) :=
  @Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.actual_signed_two_cell_equilibrium

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.transported_error_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.transported_error_norm

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.two_cell_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.two_cell_radius

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.receipt_two_cell_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.receipt_two_cell_state

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.receipt_two_cell_pre_first_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificate.receipt_two_cell_pre_first_remap

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.linkedSignedPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.linkedSignedPacket

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.nonzero_residual_sum_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.nonzero_residual_sum_normalization

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.first_jump_is_counted_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.first_jump_is_counted_once

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.nonzero_radius_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.nonzero_radius_accounting

/-- info: 'Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.actual_signed_two_cell_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceTwoCellCertificateRegressions.actual_signed_two_cell_equilibrium
