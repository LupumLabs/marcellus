import Navier.Semantics.FreeSurfaceSourceReconstruction

/-! Returned-state linkage and the physical join of two consecutive cells. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceJoin

open Set FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceSourceCell
  FreeSurfaceSourceCharges FreeSurfaceSourceDual FreeSurfaceSourceReconstruction
  FreeSurfaceTimeCertificate FreeSurfaceCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem advance_committed_state (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (receipt : free_surface.CellReceipt)
    (after : free_surface.Producer) (debited : free_surface.UpdateBudget)
    (position : owner.ledger.position.val < 513)
    (actual : free_surface.commit.Producer.advance owner bytes budget = ok (.Ok receipt, after, debited)) :
    after.parameters = owner.parameters ∧ after.origin = owner.origin ∧
      after.current = ⟨receipt.reconstruction.chart, receipt.reconstruction.eta_end,
        receipt.reconstruction.force_end⟩ ∧ after.ledger.position.val < 513 := by
  obtain ⟨reply, back, afterBudget, preparedCall⟩ := Success.prepare_returns owner bytes budget position
  cases reply with
  | Err error =>
    have refused := Boundary.refusal_restores owner bytes budget afterBudget error back preparedCall
    rw [actual] at refused
    cases refused
  | Ok prepared =>
    have ownerState := (Boundary.prepare_returned owner bytes budget afterBudget (.Ok prepared) back
      preparedCall).1.1
    obtain ⟨expected, committed, advanced, installed, _⟩ :=
      Boundary.advance_prepared owner bytes budget afterBudget prepared back preparedCall position
    have same := Result.ok.inj (actual.symm.trans advanced)
    have receiptSame : receipt = expected := core.result.Result.Ok.inj (congrArg Prod.fst same)
    have stateSame : after = committed.state := congrArg (fun x => x.2.1) same
    rw [receiptSame, stateSame]
    obtain ⟨reconstruction, _, _, _, _, _, parameters, origin, current, _, _, _, _, bound⟩ := installed
    rw [← reconstruction] at current
    exact ⟨parameters.trans (congrArg free_surface.Producer.parameters ownerState),
      origin.trans (congrArg free_surface.Producer.origin ownerState), current, bound⟩

theorem consecutive_raw_fields (owner middle after : free_surface.Producer)
    (firstBytes secondBytes : Slice Std.U8)
    (firstBudget secondBudget firstDebited secondDebited : free_surface.UpdateBudget)
    (first second : free_surface.CellReceipt) (position : owner.ledger.position.val < 513)
    (firstCall : free_surface.commit.Producer.advance owner firstBytes firstBudget =
      ok (.Ok first, middle, firstDebited))
    (secondCall : free_surface.commit.Producer.advance middle secondBytes secondBudget =
      ok (.Ok second, after, secondDebited))
    (secondAdmitted : Admission.PacketAdmitted secondBytes middle.sequence middle.current.force)
    (firstMeaning : Success.ReceiptMeaning owner firstBytes first)
    (secondMeaning : Success.ReceiptMeaning middle secondBytes second) :
    second.reconstruction.parameters = first.reconstruction.parameters ∧
      second.reconstruction.eta_start = first.reconstruction.eta_end ∧
      second.reconstruction.force_start = first.reconstruction.force_end ∧
      second.reconstruction.old_chart = first.reconstruction.chart ∧
      after.parameters = first.reconstruction.parameters ∧
      after.current = ⟨second.reconstruction.chart, second.reconstruction.eta_end,
        second.reconstruction.force_end⟩ := by
  obtain ⟨middleParameters, _, middleCurrent, middlePosition⟩ :=
    advance_committed_state owner firstBytes firstBudget first middle firstDebited position firstCall
  obtain ⟨afterParameters, _, afterCurrent, _⟩ :=
    advance_committed_state middle secondBytes secondBudget second after secondDebited middlePosition secondCall
  obtain ⟨firstPiece, _, _, _, firstParameters, _, _, _, _, _, _⟩ := firstMeaning
  obtain ⟨secondPiece, _, _, pieceMeaning, secondParameters, _, heightStart, forceStart, _, oldChart, _⟩ :=
    secondMeaning
  have checks := secondAdmitted
  simp only [Admission.PacketAdmitted, Admission.PacketChecks, Admission.ChecksPass] at checks
  obtain ⟨_, _, _, _, _, continuous, _⟩ := checks
  have force : secondPiece.force_start = middle.current.force :=
    pieceMeaning.1.trans (Success.continuous_eq secondBytes _ continuous)
  refine ⟨secondParameters.trans (middleParameters.trans firstParameters.symm), ?_, ?_, ?_,
    afterParameters.trans (middleParameters.trans firstParameters.symm), afterCurrent⟩
  · exact heightStart.trans (congrArg free_surface.InitialCore.eta middleCurrent)
  · exact forceStart.trans (force.trans (congrArg free_surface.InitialCore.force middleCurrent))
  · exact oldChart.trans (congrArg free_surface.InitialCore.chart middleCurrent)

theorem physical_point_eq (first second : free_surface.CellReconstruction)
    (firstParameters : Success.ParametersAdmitted first.parameters)
    (secondParameters : Success.ParametersAdmitted second.parameters)
    (same : first.parameters = second.parameters) :
    actualPhysicalPoint first firstParameters = actualPhysicalPoint second secondParameters := by
  apply Subtype.ext
  exact congrArg physicalParameters same

theorem positive_point_eq (first second : free_surface.CellReconstruction)
    (firstParameters : Success.ParametersAdmitted first.parameters)
    (secondParameters : Success.ParametersAdmitted second.parameters)
    (same : first.parameters = second.parameters) :
    actualPositivePoint first firstParameters = actualPositivePoint second secondParameters :=
  congrArg FreeSurfaceHilbert.toPositivePoint
    (physical_point_eq first second firstParameters secondParameters same)

def stateTransport {first second : Point} (same : first = second) : X first ≃ₗᵢ[ℝ] X second := by
  subst second
  exact LinearIsometryEquiv.refl ℝ (X first)

theorem stateTransport_apply {first second : Point} (same : first = second)
    (family : (p : Point) → X p) : stateTransport same (family first) = family second := by
  subst second
  rfl

theorem stateTransport_norm {first second : Point} (same : first = second) (state : X first) :
    ‖stateTransport same state‖ = ‖state‖ := (stateTransport same).norm_map state

private theorem endpoint_join_of_fields (first second : free_surface.CellReconstruction)
    (firstParameters : Success.ParametersAdmitted first.parameters)
    (secondParameters : Success.ParametersAdmitted second.parameters)
    (parameters : first.parameters = second.parameters) (height : first.eta_end = second.eta_start)
    (forcing : first.force_end = second.force_start) (chart : first.chart = second.old_chart) (start : ℝ) :
    stateTransport (physical_point_eq first second firstParameters secondParameters parameters)
      (sourceState first firstParameters start (start + step)) = boundaryX second secondParameters second.old_chart := by
  let family : (p : Point) → X p := fun p => encodeState p
    (inclusion p (chartLift p first.chart (endpointQ first.parameters first.force_end first.eta_end)))
      (decode first.eta_end)
  rw [sourceState_cell_end]
  change stateTransport (physical_point_eq first second firstParameters secondParameters parameters)
    (family (actualPhysicalPoint first firstParameters)) = _
  rw [stateTransport_apply]
  dsimp only [family, boundaryX]
  rw [parameters, height, forcing, chart]

theorem consecutive_source_join (owner middle after : free_surface.Producer)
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
    (secondMeaning : Success.ReceiptMeaning middle secondBytes second) (start : ℝ) :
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
          stateTransport same (sourceState first.reconstruction firstParameters start (start + step))) := by
  dsimp only
  let firstParameters := (receipt_bounds owner firstBytes first firstInvariant firstAdmitted firstMeaning).parameters
  let secondParameters := (receipt_bounds middle secondBytes second secondInvariant secondAdmitted secondMeaning).parameters
  obtain ⟨parameters, height, force, chart, _, _⟩ := consecutive_raw_fields owner middle after firstBytes secondBytes
    firstBudget secondBudget firstDebited secondDebited first second firstInvariant.2.2.2.1 firstCall secondCall
      secondAdmitted firstMeaning secondMeaning
  let same := physical_point_eq first.reconstruction second.reconstruction firstParameters secondParameters parameters.symm
  have joined := endpoint_join_of_fields first.reconstruction second.reconstruction firstParameters secondParameters
    parameters.symm height.symm force.symm chart.symm start
  refine ⟨same, joined, ?_, ?_, ?_, ?_⟩
  · rw [joined, sourceState_cell_start]
  · rw [joined, sourceState_cell_start, boundaryX_jump_norm]
  · rw [joined, sourceState_cell_start]
    exact receipt_boundaryX_jump_bound middle secondBytes second secondInvariant secondAdmitted secondMeaning
  · intro noSwap
    rw [joined, sourceState_cell_start]
    have transition := receipt_chart_transition middle secondBytes second secondMeaning
    simp only [noSwap, Bool.false_eq_true, ↓reduceIte] at transition
    exact boundaryX_no_swap _ _ transition

theorem same_reference_transported_jump {first second : Point} (same : first = second)
    (previous : X first) (next reference : X second) :
    (reference - next) - (reference - stateTransport same previous) =
      -(next - stateTransport same previous) := by abel

end
end Navier.Semantics.FreeSurfaceSourceJoin
