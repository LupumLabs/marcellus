import Navier.Semantics.FreeSurfaceSourceJoin
import Navier.FreeSurface.AdmissionRegressions

/-! Concrete consecutive ramps, chart events and the required owner linkage. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceJoinRegressions

open Set FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceSourceCell FreeSurfaceSourceCharges
  FreeSurfaceSourceDual FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def tinyForce : free_surface.Q44Phase := ⟨Array.make 2#usize [1#u64, 18446744073709551615#u64]⟩

def rampPayload (later : Bool) (index : ℕ) : Std.U8 :=
  if later then
    if index = 12 then 1#u8 else if 20 ≤ index ∧ index < 28 then 255#u8 else 0#u8
  else if index = 28 then 1#u8 else if 36 ≤ index ∧ index < 44 then 255#u8 else 0#u8

def rampPacket (later event : Bool) : Slice Std.U8 :=
  AdmissionRegressions.packetBytes (fun index => if index = 8 then (if later then 1#u8 else 0#u8)
    else AdmissionRegressions.frame (rampPayload later) (if event then 1#u8 else 0#u8) index)

private theorem ramp_byte (later event : Bool) (index : ℕ) (inside : index < 128) :
    Admission.byteWord (rampPacket later event) index =
      (if index = 8 then (if later then 1#u8 else 0#u8)
        else AdmissionRegressions.frame (rampPayload later) (if event then 1#u8 else 0#u8) index) := by
  unfold Admission.byteWord rampPacket AdmissionRegressions.packetBytes
  rw [getElem!_pos _ index (by simpa using inside)]
  simp only [List.getElem_ofFn]

private theorem ramp_start (later event : Bool) :
    Admission.startPhase (rampPacket later event) = if later then tinyForce else AdmissionRegressions.zeroPhase := by
  cases later <;> apply Success.phase_eq <;> intro i <;> fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, tinyForce, AdmissionRegressions.zeroPhase, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      ramp_byte, AdmissionRegressions.frame, rampPayload]

private theorem ramp_end (later event : Bool) :
    Admission.endPhase (rampPacket later event) = if later then AdmissionRegressions.zeroPhase else tinyForce := by
  cases later <;> apply Success.phase_eq <;> intro i <;> fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.endPhase, tinyForce, AdmissionRegressions.zeroPhase, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      ramp_byte, AdmissionRegressions.frame, rampPayload]

private theorem ramp_admitted (later event : Bool) :
    Admission.PacketAdmitted (rampPacket later event) (if later then 1#u16 else 0#u16)
      (if later then tinyForce else AdmissionRegressions.zeroPhase) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simp [rampPacket, AdmissionRegressions.packetBytes]
  · constructor
    · intro index inside
      rw [ramp_byte _ _ _ (by omega)]
      simp [show index ≠ 8 by omega, AdmissionRegressions.frame, inside]
    · norm_num [ramp_byte, AdmissionRegressions.frame]
  · cases later <;> norm_num [Admission.littleEndian, Finset.sum_range_succ, ramp_byte, AdmissionRegressions.frame]
  · cases event <;> norm_num [ramp_byte, AdmissionRegressions.frame]
  · intro index lower upper
    rw [ramp_byte _ _ _ upper]
    simp [show index ≠ 8 by omega, AdmissionRegressions.frame, show ¬index < 8 by omega,
      show index ≠ 10 by omega, show index ≠ 11 by omega, show ¬index < 12 by omega,
      rampPayload, show index ≠ 12 by omega, show index ≠ 28 by omega,
      show ¬index < 28 by omega, show ¬index < 44 by omega]
  · rw [Admission.Continuous, ramp_start]
    cases later <;> exact ⟨rfl, rfl⟩
  · rw [ramp_start]
    cases later <;> norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · rw [ramp_end]
    cases later <;> norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · rw [ramp_start, ramp_end]
    cases later <;> norm_num [Admission.SlewAdmitted, Admission.differenceNormSquared, Admission.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]

private theorem ramp_swap (later event : Bool) : Success.swap (rampPacket later event) = event := by
  cases event <;> norm_num [Success.swap, ramp_byte, AdmissionRegressions.frame]

private theorem unit_ratios : Admission.RatiosAdmitted (AdmissionRegressions.uniformRatios 1#u32 1#u32) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

theorem signed_ramp_changes_force : tinyForce ≠ AdmissionRegressions.zeroPhase ∧
    decode tinyForce 0 = 1 / 2 ^ 44 ∧ decode tinyForce 1 = -(1 / 2 ^ 44) := by
  refine ⟨?_, ?_, ?_⟩
  · intro same
    have value := congrArg (fun p => (Evolution.phaseWord p 0).val) same
    norm_num [Evolution.phaseWord, tinyForce, AdmissionRegressions.zeroPhase, Array.make] at value
  · norm_num [decode_apply, Evolution.phaseWord, tinyForce, Array.make, Word.wordValue]
  · norm_num [decode_apply, Evolution.phaseWord, tinyForce, Array.make, Word.wordValue]

theorem physical_point_proofs_do_not_change_norm (r : free_surface.CellReconstruction)
    (first second : Success.ParametersAdmitted r.parameters) (x : X (actualPhysicalPoint r first)) :
    ‖stateTransport (physical_point_eq r r first second rfl) x‖ = ‖x‖ :=
  stateTransport_norm _ x

theorem actual_two_cell_ramps (chart : free_surface.Chart) (firstEvent secondEvent : Bool) (start : ℝ) :
    ∃ parameters owner middle after first second firstDebited secondDebited,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (rampPacket false firstEvent) ⟨2#u32⟩ =
        ok (.Ok first, middle, firstDebited) ∧
      free_surface.commit.Producer.advance middle (rampPacket true secondEvent) firstDebited =
        ok (.Ok second, after, secondDebited) ∧
      owner.current.force = AdmissionRegressions.zeroPhase ∧ middle.current.force = tinyForce ∧
      first.reconstruction.force_start = AdmissionRegressions.zeroPhase ∧
      first.reconstruction.force_end = tinyForce ∧ second.reconstruction.force_start = tinyForce ∧
      second.reconstruction.force_end = AdmissionRegressions.zeroPhase ∧
      first.reconstruction.chart = (if firstEvent then oppositeChart chart else chart) ∧
      second.reconstruction.chart = (if secondEvent then oppositeChart first.reconstruction.chart
        else first.reconstruction.chart) ∧
      forcing first.reconstruction start (start + step) =
        forcing second.reconstruction (start + step) (start + step) ∧
      height first.reconstruction start (start + step) =
        height second.reconstruction (start + step) (start + step) ∧
      (1 / step : ℝ) • (decode first.reconstruction.force_end - decode first.reconstruction.force_start) ≠
        (1 / step : ℝ) • (decode second.reconstruction.force_end - decode second.reconstruction.force_start) ∧
      ∃ firstParameters : Success.ParametersAdmitted first.reconstruction.parameters,
        ∃ secondParameters : Success.ParametersAdmitted second.reconstruction.parameters,
          ∃ same : actualPhysicalPoint first.reconstruction firstParameters =
              actualPhysicalPoint second.reconstruction secondParameters,
            stateTransport same (sourceState first.reconstruction firstParameters start (start + step)) =
              boundaryX second.reconstruction secondParameters second.reconstruction.old_chart ∧
            ‖sourceState second.reconstruction secondParameters (start + step) (start + step) -
                stateTransport same (sourceState first.reconstruction firstParameters start (start + step))‖ =
              chartJumpNorm second.reconstruction ∧
            ‖sourceState second.reconstruction secondParameters (start + step) (start + step) -
                stateTransport same (sourceState first.reconstruction firstParameters start (start + step))‖ ≤
              (second.charge.jump.val : ℝ) / 2 ^ 64 ∧
            (secondEvent = false → sourceState second.reconstruction secondParameters (start + step) (start + step) =
              stateTransport same (sourceState first.reconstruction firstParameters start (start + step))) := by
  obtain ⟨parameters, parameterCall, _⟩ := Admission.parameters_total _ unit_ratios
  have amplitude : Admission.AmplitudeAdmitted AdmissionRegressions.zeroPhase := by
    norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  have ball : Evolution.QBall parameters AdmissionRegressions.zeroPhase AdmissionRegressions.zeroPhase := by
    simp [Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord, AdmissionRegressions.zeroPhase, Array.make,
      Word.wordValue]
  let initial : free_surface.InitialCore := ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩
  obtain ⟨ledger, constructor, invariant, ledgerCall⟩ := Success.constructor_total parameters initial
    (Success.parameters_of_constructor _ _ parameterCall) amplitude ball
  let owner : free_surface.Producer := ⟨parameters, initial, initial, ledger, 0#u16⟩
  have history := SuccessWindow.new_events ledger ledgerCall
  have firstWindow : (SuccessWindow.events owner.ledger).tail.sum +
      (Success.swap (rampPacket false firstEvent)).toNat ≤ 4 := by
    simp only [owner, history, List.tail_replicate, List.sum_replicate, ramp_swap]
    cases firstEvent <;> norm_num
  obtain ⟨first, middle, firstDebited, firstCall, middleInvariant, _, _, forceAfter, sequenceAfter,
      historyAfter, spent, firstMeaning⟩ := Success.step_total owner (rampPacket false firstEvent) ⟨2#u32⟩
    invariant (ramp_admitted false firstEvent) (by decide) firstWindow
  have middleSequence : middle.sequence = 1#u16 := UScalar.eq_of_val_eq (by simpa [owner] using sequenceAfter)
  have middleForce : middle.current.force = tinyForce := by simpa only [ramp_end, Bool.false_eq_true, ↓reduceIte] using forceAfter
  have secondAdmitted : Admission.PacketAdmitted (rampPacket true secondEvent) middle.sequence middle.current.force := by
    rw [middleSequence, middleForce]
    exact ramp_admitted true secondEvent
  have secondWindow : (SuccessWindow.events middle.ledger).tail.sum +
      (Success.swap (rampPacket true secondEvent)).toNat ≤ 4 := by
    rw [historyAfter]
    simp only [owner, history, ramp_swap, List.tail_replicate]
    cases firstEvent <;> cases secondEvent <;> norm_num
  have available : 0 < firstDebited.remaining.val := by
    norm_num at spent
    omega
  obtain ⟨second, after, secondDebited, secondCall, _, _, _, _, _, _, _, secondMeaning⟩ :=
    Success.step_total middle (rampPacket true secondEvent) firstDebited middleInvariant secondAdmitted available secondWindow
  have firstFields : first.reconstruction.force_start = AdmissionRegressions.zeroPhase ∧
      first.reconstruction.force_end = tinyForce ∧ first.reconstruction.old_chart = chart := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, _, forceStart, forceEnd, oldChart, _⟩ := firstMeaning
    exact ⟨forceStart.trans (pieceMeaning.1.trans (ramp_start false firstEvent)),
      forceEnd.trans (pieceMeaning.2.1.trans (ramp_end false firstEvent)), oldChart⟩
  have secondFields : second.reconstruction.force_start = tinyForce ∧
      second.reconstruction.force_end = AdmissionRegressions.zeroPhase := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, _, forceStart, forceEnd, _⟩ := secondMeaning
    exact ⟨forceStart.trans (pieceMeaning.1.trans (ramp_start true secondEvent)),
      forceEnd.trans (pieceMeaning.2.1.trans (ramp_end true secondEvent))⟩
  have firstChart := receipt_chart_transition owner _ first firstMeaning
  rw [ramp_swap, firstFields.2.2] at firstChart
  have raw := consecutive_raw_fields owner middle after _ _ ⟨2#u32⟩ firstDebited firstDebited secondDebited first second
    invariant.2.2.2.1 firstCall secondCall secondAdmitted firstMeaning secondMeaning
  have secondChart := receipt_chart_transition middle _ second secondMeaning
  rw [ramp_swap, raw.2.2.2.1] at secondChart
  obtain ⟨same, joined, _, jumpNorm, jumpCap, noSwap⟩ := consecutive_source_join owner middle after _ _
    ⟨2#u32⟩ firstDebited firstDebited secondDebited first second invariant middleInvariant
      (ramp_admitted false firstEvent) secondAdmitted firstCall secondCall firstMeaning secondMeaning start
  have forceJoin : forcing first.reconstruction start (start + step) =
      forcing second.reconstruction (start + step) (start + step) := by
    simp only [forcing, affine_start, affine_end, firstFields.2.1, secondFields.1]
  have heightJoin : height first.reconstruction start (start + step) =
      height second.reconstruction (start + step) (start + step) := by
    simp only [height, affine_start, affine_end, raw.2.1]
  have differentSlopes : (1 / step : ℝ) •
      (decode first.reconstruction.force_end - decode first.reconstruction.force_start) ≠
        (1 / step : ℝ) • (decode second.reconstruction.force_end - decode second.reconstruction.force_start) := by
    intro sameSlope
    have component := congrArg (fun q : PhaseVector => q 0) sameSlope
    norm_num [firstFields.1, firstFields.2.1, secondFields.1, secondFields.2, step, decode_apply,
      PiLp.smul_apply, PiLp.sub_apply, Evolution.phaseWord, tinyForce, AdmissionRegressions.zeroPhase,
      Array.make, Word.wordValue] at component
  refine ⟨parameters, owner, middle, after, first, second, firstDebited, secondDebited, parameterCall, constructor,
    firstCall, secondCall, rfl, middleForce, firstFields.1, firstFields.2.1, secondFields.1, secondFields.2,
    firstChart, secondChart, forceJoin, heightJoin, differentSlopes, _, _, same, joined, jumpNorm, jumpCap, ?_⟩
  intro event
  exact noSwap (by rw [ramp_swap, event])

theorem unlinked_successes_need_not_join :
    ∃ owner original returned first second debited,
      free_surface.commit.Producer.advance owner (rampPacket false false) ⟨2#u32⟩ =
        ok (.Ok first, returned, debited) ∧
      free_surface.commit.Producer.advance original (rampPacket false false) ⟨2#u32⟩ =
        ok (.Ok second, returned, debited) ∧
      original ≠ returned ∧ second.reconstruction.force_start ≠ first.reconstruction.force_end := by
  obtain ⟨_, owner, middle, _, first, _, debited, _, _, _, firstCall, _, ownerForce, middleForce,
      forceStart, forceEnd, _⟩ := actual_two_cell_ramps .Cubic false false 0
  refine ⟨owner, owner, middle, first, first, debited, firstCall, firstCall, ?_, ?_⟩
  · intro same
    have forceSame := congrArg (fun p : free_surface.Producer => p.current.force) same
    rw [ownerForce, middleForce] at forceSame
    exact signed_ramp_changes_force.1 forceSame.symm
  · rw [forceStart, forceEnd]
    exact Ne.symm signed_ramp_changes_force.1

theorem same_reference_jump_has_negative_sign {first second : Point} (same : first = second)
    (previous : X first) (next reference : X second) :
    (reference - next) - (reference - stateTransport same previous) =
      -(next - stateTransport same previous) := same_reference_transported_jump same previous next reference

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (receipt : free_surface.CellReceipt)
    (after : free_surface.Producer) (debited : free_surface.UpdateBudget)
    (position : owner.ledger.position.val < 513)
    (actual : free_surface.commit.Producer.advance owner bytes budget = ok (.Ok receipt, after, debited)),
    after.parameters = owner.parameters ∧ after.origin = owner.origin ∧
      after.current = ⟨receipt.reconstruction.chart, receipt.reconstruction.eta_end,
        receipt.reconstruction.force_end⟩ ∧ after.ledger.position.val < 513 :=
  @Navier.Semantics.FreeSurfaceSourceJoin.advance_committed_state

example : ∀ (owner middle after : free_surface.Producer)
    (firstBytes secondBytes : Slice Std.U8)
    (firstBudget secondBudget firstDebited secondDebited : free_surface.UpdateBudget)
    (first second : free_surface.CellReceipt) (position : owner.ledger.position.val < 513)
    (firstCall : free_surface.commit.Producer.advance owner firstBytes firstBudget =
      ok (.Ok first, middle, firstDebited))
    (secondCall : free_surface.commit.Producer.advance middle secondBytes secondBudget =
      ok (.Ok second, after, secondDebited))
    (secondAdmitted : Admission.PacketAdmitted secondBytes middle.sequence middle.current.force)
    (firstMeaning : Success.ReceiptMeaning owner firstBytes first)
    (secondMeaning : Success.ReceiptMeaning middle secondBytes second),
    second.reconstruction.parameters = first.reconstruction.parameters ∧
      second.reconstruction.eta_start = first.reconstruction.eta_end ∧
      second.reconstruction.force_start = first.reconstruction.force_end ∧
      second.reconstruction.old_chart = first.reconstruction.chart ∧
      after.parameters = first.reconstruction.parameters ∧
      after.current = ⟨second.reconstruction.chart, second.reconstruction.eta_end,
        second.reconstruction.force_end⟩ :=
  @Navier.Semantics.FreeSurfaceSourceJoin.consecutive_raw_fields

example : ∀ (first second : free_surface.CellReconstruction)
    (firstParameters : Success.ParametersAdmitted first.parameters)
    (secondParameters : Success.ParametersAdmitted second.parameters)
    (same : first.parameters = second.parameters),
    actualPhysicalPoint first firstParameters = actualPhysicalPoint second secondParameters :=
  @Navier.Semantics.FreeSurfaceSourceJoin.physical_point_eq

example : ∀ {first second : Point} (same : first = second),
    X first ≃ₗᵢ[ℝ] X second :=
  @Navier.Semantics.FreeSurfaceSourceJoin.stateTransport

example : ∀ {first second : Point} (same : first = second)
    (family : (p : Point) → X p),
    stateTransport same (family first) = family second :=
  @Navier.Semantics.FreeSurfaceSourceJoin.stateTransport_apply

example : ∀ {first second : Point} (same : first = second) (state : X first),
    ‖stateTransport same state‖ = ‖state‖ :=
  @Navier.Semantics.FreeSurfaceSourceJoin.stateTransport_norm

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
    ∃ same : actualPhysicalPoint first.reconstruction firstParameters =
        actualPhysicalPoint second.reconstruction secondParameters,
      stateTransport same (sourceState first.reconstruction firstParameters start (start + step)) =
          boundaryX second.reconstruction secondParameters second.reconstruction.old_chart ∧
      sourceState second.reconstruction secondParameters (start + step) (start + step) -
          stateTransport same (sourceState first.reconstruction firstParameters start (start + step)) =
        boundaryX second.reconstruction secondParameters second.reconstruction.chart -
          boundaryX second.reconstruction secondParameters second.reconstruction.old_chart ∧
      ‖sourceState second.reconstruction secondParameters (start + step) (start + step) -
          stateTransport same (sourceState first.reconstruction firstParameters start (start + step))‖ =
        chartJumpNorm second.reconstruction ∧
      ‖sourceState second.reconstruction secondParameters (start + step) (start + step) -
          stateTransport same (sourceState first.reconstruction firstParameters start (start + step))‖ ≤
        (second.charge.jump.val : ℝ) / 2 ^ 64 ∧
      (Success.swap secondBytes = false →
        sourceState second.reconstruction secondParameters (start + step) (start + step) =
          stateTransport same (sourceState first.reconstruction firstParameters start (start + step))) :=
  @Navier.Semantics.FreeSurfaceSourceJoin.consecutive_source_join

example : ∀ {first second : Point} (same : first = second)
    (previous : X first) (next reference : X second),
    (reference - next) - (reference - stateTransport same previous) =
      -(next - stateTransport same previous) :=
  @Navier.Semantics.FreeSurfaceSourceJoin.same_reference_transported_jump

example : free_surface.Q44Phase :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.tinyForce

example : ∀ (later : Bool) (index : ℕ),
    Std.U8 :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.rampPayload

example : ∀ (later event : Bool),
    Slice Std.U8 :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.rampPacket

example : tinyForce ≠ AdmissionRegressions.zeroPhase ∧
    decode tinyForce 0 = 1 / 2 ^ 44 ∧ decode tinyForce 1 = -(1 / 2 ^ 44) :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.signed_ramp_changes_force

example : ∀ (r : free_surface.CellReconstruction)
    (first second : Success.ParametersAdmitted r.parameters) (x : X (actualPhysicalPoint r first)),
    ‖stateTransport (physical_point_eq r r first second rfl) x‖ = ‖x‖ :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.physical_point_proofs_do_not_change_norm

example : ∀ (chart : free_surface.Chart) (firstEvent secondEvent : Bool) (start : ℝ),
    ∃ parameters owner middle after first second firstDebited secondDebited,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (rampPacket false firstEvent) ⟨2#u32⟩ =
        ok (.Ok first, middle, firstDebited) ∧
      free_surface.commit.Producer.advance middle (rampPacket true secondEvent) firstDebited =
        ok (.Ok second, after, secondDebited) ∧
      owner.current.force = AdmissionRegressions.zeroPhase ∧ middle.current.force = tinyForce ∧
      first.reconstruction.force_start = AdmissionRegressions.zeroPhase ∧
      first.reconstruction.force_end = tinyForce ∧ second.reconstruction.force_start = tinyForce ∧
      second.reconstruction.force_end = AdmissionRegressions.zeroPhase ∧
      first.reconstruction.chart = (if firstEvent then oppositeChart chart else chart) ∧
      second.reconstruction.chart = (if secondEvent then oppositeChart first.reconstruction.chart
        else first.reconstruction.chart) ∧
      forcing first.reconstruction start (start + step) =
        forcing second.reconstruction (start + step) (start + step) ∧
      height first.reconstruction start (start + step) =
        height second.reconstruction (start + step) (start + step) ∧
      (1 / step : ℝ) • (decode first.reconstruction.force_end - decode first.reconstruction.force_start) ≠
        (1 / step : ℝ) • (decode second.reconstruction.force_end - decode second.reconstruction.force_start) ∧
      ∃ firstParameters : Success.ParametersAdmitted first.reconstruction.parameters,
        ∃ secondParameters : Success.ParametersAdmitted second.reconstruction.parameters,
          ∃ same : actualPhysicalPoint first.reconstruction firstParameters =
              actualPhysicalPoint second.reconstruction secondParameters,
            stateTransport same (sourceState first.reconstruction firstParameters start (start + step)) =
              boundaryX second.reconstruction secondParameters second.reconstruction.old_chart ∧
            ‖sourceState second.reconstruction secondParameters (start + step) (start + step) -
                stateTransport same (sourceState first.reconstruction firstParameters start (start + step))‖ =
              chartJumpNorm second.reconstruction ∧
            ‖sourceState second.reconstruction secondParameters (start + step) (start + step) -
                stateTransport same (sourceState first.reconstruction firstParameters start (start + step))‖ ≤
              (second.charge.jump.val : ℝ) / 2 ^ 64 ∧
            (secondEvent = false → sourceState second.reconstruction secondParameters (start + step) (start + step) =
              stateTransport same (sourceState first.reconstruction firstParameters start (start + step))) :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.actual_two_cell_ramps

example : ∃ owner original returned first second debited,
      free_surface.commit.Producer.advance owner (rampPacket false false) ⟨2#u32⟩ =
        ok (.Ok first, returned, debited) ∧
      free_surface.commit.Producer.advance original (rampPacket false false) ⟨2#u32⟩ =
        ok (.Ok second, returned, debited) ∧
      original ≠ returned ∧ second.reconstruction.force_start ≠ first.reconstruction.force_end :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.unlinked_successes_need_not_join

example : ∀ {first second : Point} (same : first = second)
    (previous : X first) (next reference : X second),
    (reference - next) - (reference - stateTransport same previous) =
      -(next - stateTransport same previous) :=
  @Navier.Semantics.FreeSurfaceSourceJoinRegressions.same_reference_jump_has_negative_sign

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceSourceJoinRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.advance_committed_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.advance_committed_state

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.consecutive_raw_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.consecutive_raw_fields

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.physical_point_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.physical_point_eq

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.stateTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.stateTransport

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.stateTransport_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.stateTransport_apply

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.stateTransport_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.stateTransport_norm

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.consecutive_source_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.consecutive_source_join

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoin.same_reference_transported_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoin.same_reference_transported_jump

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.tinyForce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.tinyForce

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.rampPayload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.rampPayload

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.rampPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.rampPacket

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.signed_ramp_changes_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.signed_ramp_changes_force

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.physical_point_proofs_do_not_change_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.physical_point_proofs_do_not_change_norm

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.actual_two_cell_ramps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.actual_two_cell_ramps

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.unlinked_successes_need_not_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.unlinked_successes_need_not_join

/-- info: 'Navier.Semantics.FreeSurfaceSourceJoinRegressions.same_reference_jump_has_negative_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceJoinRegressions.same_reference_jump_has_negative_sign
