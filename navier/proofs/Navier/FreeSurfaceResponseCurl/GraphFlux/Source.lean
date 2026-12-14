import Navier.FreeSurfaceResponseCurl.GraphFlux.Report
import Navier.FreeSurfaceResponseCurl.Continuation.SourceOperands
import Navier.FreeSurfaceResponseCurl.Continuation.ObservableHeight

/-! Original committed endpoint operands and the physical interpretation of
the exact graph-flux accumulators. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse ResidualWords
open Navier.FreeSurfaceResponseDetail (Receipt Sector)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open Transport.Source (Endpoint endpointVelocity)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open ExactSpectrum (realRadical)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def operandsFromState (receipt : Receipt) (state : Continuation.StageState) : Operands where
  depth := rationalWord (entry receipt.operator.«parameters».bits (0 : Fin 6)).val
  fundamental := rationalWord (entry receipt.operator.«parameters».bits (5 : Fin 6)).val
  height := state.height
  poloidal := Projection.activeProfile (Continuation.receiptOrder receipt) state.velocity .poloidal
  transverse := Projection.activeProfile (Continuation.receiptOrder receipt) state.velocity .transverse

/-- The active vertical shapes and height phases use the original endpoint
words installed by the response commit. -/
def sourceOperands (receipt : Receipt) : Operands :=
  operandsFromState receipt (Continuation.sourceBase receipt)

theorem sourceOperands_of_commit (prepared : Prepared) (below : prepared.state.steps.val < U64.max) :
    Prepared.commit prepared = Result.ok
      (prepared.receipt, Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below) ∧
    sourceOperands prepared.receipt = operandsFromState prepared.receipt
      (Continuation.wordState
        (Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below).state.values) := by
  obtain ⟨call, state, _⟩ := Continuation.sourceBase_of_commit prepared below
  exact ⟨call, congrArg (operandsFromState prepared.receipt) state⟩

theorem sourceOperands_depth (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    ((sourceOperands receipt).depth : ℝ) = (originalParameters receipt admitted).physical.1.depth := by
  rw [sourceOperands, operandsFromState, rationalWord_cast]
  rfl

theorem sourceOperands_fundamental (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    ((sourceOperands receipt).fundamental : ℝ) = (originalParameters receipt admitted).fundamental := by
  rw [sourceOperands, operandsFromState, rationalWord_cast]
  rfl

theorem sourceOperands_graph (receipt : Receipt) (p : Parameters) :
    (sourceOperands receipt).graph p = Continuation.resetGraph p (Continuation.sourceBase receipt) :=
  rfl

theorem sourceOperands_profile {receipt : Receipt} (endpoint : Endpoint receipt) (s : Sector) :
    Projection.activeProfile (Continuation.receiptOrder receipt) (Continuation.sourceBase receipt).velocity s =
      Projection.sourceProfile endpoint s := by
  have order : Continuation.receiptOrder receipt = Projection.sourceOrder endpoint := by
    funext s
    rw [Projection.sourceOrder_original]
    cases s <;> rfl
  rw [order, Continuation.sourceBase_velocity endpoint, Projection.sourceProfile_eq_activeProfile]

theorem sourceOperands_velocity {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    (sourceOperands receipt).velocity (originalParameters receipt admitted) = endpointVelocity admitted := by
  rw [Projection.sourceEndpointVelocity_eq endpoint admitted durationPositive]
  simp [Operands.velocity, sourceOperands, operandsFromState, sourceOperands_profile endpoint]

/-- All three exact powers from the committed endpoint words are physical
normalized-area mean squares. The outside-catalogue field is the residual
after the orthogonal projection onto the three original sign pairs. -/
theorem successful_source_mean_squares {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    let p := originalParameters receipt admitted
    let o := sourceOperands receipt
    let η := Continuation.resetGraph p (Continuation.sourceBase receipt)
    let f := graphFlux (endpointVelocity admitted) η
    let f₀ := graphFlux (endpointVelocity admitted) 0
    let q := firstVariation (endpointVelocity admitted) η
    realRadical o.meanSquares.fullMinusFlat = normalizedMean p (fun x => (f x - f₀ x) ^ 2) ∧
    realRadical o.meanSquares.outsideCatalogue =
      normalizedMean p (fun x => (f x - o.retainedField p x) ^ 2) ∧
    realRadical o.meanSquares.fullMinusFlatAndFirstVariation =
      normalizedMean p (fun x => (f x - (f₀ x + q x)) ^ 2) := by
  dsimp only
  simpa only [sourceOperands_velocity endpoint admitted durationPositive, sourceOperands_graph] using
    (sourceOperands receipt).meanSquares_eq (originalParameters receipt admitted)
      (sourceOperands_depth receipt admitted) (sourceOperands_fundamental receipt admitted)

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
