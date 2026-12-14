import Navier.FreeSurfaceResponseCurl.Continuation.LinearStage
import Navier.FreeSurfaceResponseCurl.Projection.StepProjection
import Navier.FreeSurfaceResponseDetailSource.HistoryMatch

/-! The consecutive committed receipts supply the initial chart and the next
original problem. The original second cell's stored stages supply no solutions
for the exact continuation. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Reconstruction ResidualWords
open Navier.FreeSurfaceResponseDetail (Receipt sectorStage)
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseSource Capture
open NavierFreeSurfaceResponseSource.free_surface.response (ModeCoefficients Traction)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters capturedRows)
open Navier.FreeSurfaceResponseCurl.Transport.Source (Endpoint captured_rows_eq)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem entry_eq_at {T : Type} {n : Usize} (a : Array T n) (i : Fin n.val) :
    entry a i = Capture.arrayAt a i := rfl

private theorem arrayAt_pair0 {T : Type} (a b : T) :
    Capture.arrayAt (Array.make 2#usize [a, b]) (0 : Fin 2) = a := rfl

private theorem arrayAt_pair1 {T : Type} (a b : T) :
    Capture.arrayAt (Array.make 2#usize [a, b]) (1 : Fin 2) = b := rfl

def wordState (values : Array ModeCoefficients 3#usize) : StageState where
  velocity := fun sector m ph i =>
    let row := entry values m
    rationalWord (entry (entry (match sector with
      | .poloidal => row.poloidal
      | .transverse => row.transverse) i) ph).bits.val
  height := fun m ph => rationalWord (entry (entry values m).height ph).bits.val

def sourceBase (receipt : Receipt) : StageState := wordState (Commit.endpoint receipt)

theorem sourceBase_of_commit (prepared : Prepared) (below : prepared.state.steps.val < U64.max) :
    Prepared.commit prepared = Result.ok (prepared.receipt, Commit.committed prepared below) ∧
    sourceBase prepared.receipt = wordState (Commit.committed prepared below).state.values ∧
    (Commit.endpointTime prepared.receipt).bits = (Commit.committed prepared below).state.time.bits := by
  have installed := Commit.installed_endpoint_history prepared below
  exact ⟨Commit.commit_call prepared below, congrArg wordState installed.1.symm,
    congrArg (fun t => t.bits) installed.2.1.symm⟩

def sourceRadical {receipt : Receipt} (endpoint : Endpoint receipt) (g : Projection.Rate) : StageState :=
  ⟨Projection.durationRate (Projection.sourceDuration endpoint) g, 0⟩

theorem sourceBase_velocity {receipt : Receipt} (endpoint : Endpoint receipt) :
    (sourceBase receipt).velocity = Projection.sourceRate endpoint := by
  funext s m ph i
  rw [Projection.sourceRate, captured_rows_eq endpoint.captured]
  cases method : receipt.method <;> cases s <;>
    simp only [sourceBase, wordState, capturedRows, Capture.captured, sectorStage,
      Transport.Source.lastStage, Commit.endpoint, Commit.endpointIndex, method,
      entry_eq_at, arrayAt_pair0, arrayAt_pair1, Data.phaseBits_at]
  all_goals rfl

theorem sourceBase_height {receipt : Receipt} (endpoint : Endpoint receipt) (m : Fin 3) (ph : Fin 2) :
    (sourceBase receipt).height m ph = rationalWord
      (entry (FreeSurfaceResponseCurl.Source.rows endpoint.input m ph).stage_height (lastStage receipt.method)).val := by
  rw [captured_rows_eq endpoint.captured]
  cases method : receipt.method <;>
    simp only [sourceBase, wordState, capturedRows, Capture.captured, lastStage, Commit.endpoint,
      Commit.endpointIndex, method, entry_eq_at, arrayAt_pair0, arrayAt_pair1]
  all_goals rfl

def sourceTraction (value : Traction) : TractionQ where
  normal := fun ph => rationalWord (entry value.normal ph).bits.val
  shear := fun ax ph => rationalWord (entry (entry value.shear ax) ph).bits.val

theorem sourceTraction_denotes (value : Traction) :
    (sourceTraction value).realLoad = Data.originalLoad value := by
  simp only [sourceTraction, TractionQ.realLoad, realPhase, Data.originalLoad, rationalWord_cast]
  rfl

theorem wordState_denotes (values : Array ModeCoefficients 3#usize) (m : Fin 3) :
    (wordState values).coefficients m = Data.originalCoefficients (entry values m) := by
  funext row ph
  simp only [StageState.coefficients]
  rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · rw [StageState.coordinate_poloidal]
    simp [wordState, poloidalRow, i.isLt, Data.originalCoefficients, rationalWord_cast, entry_eq_at]
  · rw [StageState.coordinate_transverse]
    simp [wordState, transverseRow, Data.originalCoefficients, rationalWord_cast, entry_eq_at,
      show ¬ 8 + i.val < 8 by omega, show 8 + i.val < 16 by omega]
  · rw [StageState.coordinate_height]
    simp [wordState, Data.originalCoefficients, heightRow, rationalWord_cast, entry_eq_at]

def receiptOrder (receipt : Receipt) : Projection.Order
  | .poloidal => receipt.operator.order.poloidal.val
  | .transverse => receipt.operator.order.transverse.val

def sourceWindCell (receipt : Receipt) (admitted : AdmittedParameters receipt) : WindCell where
  parameters := rationalParameters (Admission.originalWords receipt.operator.«parameters».bits admitted)
  order := receiptOrder receipt
  frequency := responseBand.frequency
  duration := rationalWord receipt.duration.bits.val
  method := receipt.method
  startLoad := fun m => sourceTraction (entry receipt.start_load m)
  endLoad := fun m => sourceTraction (entry receipt.end_load m)

theorem sourceWindCell_parameters (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceWindCell receipt admitted).parameters.parameters = originalParameters receipt admitted :=
  rationalParameters_original _

theorem sourceWindCell_duration (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    ((sourceWindCell receipt admitted).duration : ℝ) = wordValue receipt.duration.bits.val :=
  rationalWord_cast _

theorem sourceWindCell_wave (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (m : Fin 3) (ph ax : Fin 2) :
    ((sourceWindCell receipt admitted).frequency m).wavevector ax =
      (entry (capturedRows receipt m ph).integer_wave ax).val :=
  (Navier.FreeSurfaceResponseVerticalEnstrophy.captured_frequency receipt m ph ax).symm

theorem sourceWindCell_load (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (m : Fin 3) (j : Fin 2) :
    ((sourceWindCell receipt admitted).load m j).realLoad = OriginalLoad.affine
      (Data.originalLoad (entry receipt.start_load m)) (Data.originalLoad (entry receipt.end_load m))
      (Temporal.node receipt.method j) := by
  rw [WindCell.load, TractionQ.realLoad_affine, stageNode_cast]
  simp only [sourceWindCell, sourceTraction_denotes]

structure ReceiptContact (first next : Receipt) : Prop where
  parameters : first.operator.«parameters».bits = next.operator.«parameters».bits
  order : first.operator.order = next.operator.order
  clock : (Commit.endpointTime first).bits = next.start.bits
  source : HistoryMatch.ValuesEqual (Commit.endpoint first) next.source
  joinLoad : HistoryMatch.LoadsEqual first.end_load next.start_load

theorem ReceiptContact.base_eq {first next : Receipt} (contact : ReceiptContact first next) :
    sourceBase first = wordState next.source := by
  have v : (sourceBase first).velocity = (wordState next.source).velocity := by
    funext s m ph i
    have checked := (contact.source m ph).2 i
    cases s
    · exact congrArg (fun w : U64 => rationalWord w.val) checked.1
    · exact congrArg (fun w : U64 => rationalWord w.val) checked.2
  have h : (sourceBase first).height = (wordState next.source).height := by
    funext m ph
    exact congrArg (fun w : U64 => rationalWord w.val) (contact.source m ph).1
  exact StageState.ext v h

theorem ReceiptContact.order_eq {first next : Receipt} (contact : ReceiptContact first next) :
    receiptOrder first = receiptOrder next := by
  funext s
  cases s
  · exact congrArg (fun o : NavierFreeSurfaceResponseSource.free_surface.response.VerticalOrder => o.poloidal.val)
      contact.order
  · exact congrArg (fun o : NavierFreeSurfaceResponseSource.free_surface.response.VerticalOrder => o.transverse.val)
      contact.order

theorem ReceiptContact.joinLoad_eq {first next : Receipt} (contact : ReceiptContact first next) (m : Fin 3) :
    sourceTraction (entry first.end_load m) = sourceTraction (entry next.start_load m) := by
  apply TractionQ.ext
  · funext ph
    exact congrArg (fun w : U64 => rationalWord w.val) (contact.joinLoad m ph).1
  · funext ax ph
    exact congrArg (fun w : U64 => rationalWord w.val) ((contact.joinLoad m ph).2 ax)

end
end Navier.FreeSurfaceResponseCurl.Continuation
