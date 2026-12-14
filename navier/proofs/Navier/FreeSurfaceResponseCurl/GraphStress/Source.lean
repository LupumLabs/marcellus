import Navier.FreeSurfaceResponseCurl.GraphStress.SpectrumCaps
import Navier.FreeSurfaceResponseCurl.GraphStress.SourcePressure
import Navier.FreeSurfaceResponseCurl.GraphFlux.Geometry

/-! The graph, viscous stress, pressure and Cartesian loads all come from the
same original receipt. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse Navier.Semantics.FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseSource
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.assembly (Inputs)
open Navier.FreeSurfaceResponseResidualSource
open Transport.Source (Endpoint endpointVelocity)
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def sourceOperands (receipt : Receipt) (admitted : AdmittedParameters receipt) : Operands :=
  let stored := GraphFlux.sourceOperands receipt
  let original := Continuation.sourceWindCell receipt admitted
  ⟨original.parameters, stored.height, stored.poloidal, stored.transverse,
    sourcePoloidalRate receipt, original.endLoad⟩

theorem sourceOperands_parameters (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).p = originalParameters receipt admitted :=
  Continuation.sourceWindCell_parameters receipt admitted

theorem sourceOperands_volume (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).volume = GraphFlux.sourceOperands receipt := rfl

theorem sourceOperands_graph (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).graph =
      Continuation.resetGraph (originalParameters receipt admitted) (Continuation.sourceBase receipt) := by
  rw [Operands.graph, sourceOperands_volume, sourceOperands_parameters, GraphFlux.sourceOperands_graph]

theorem sourceOperands_velocity {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    (sourceOperands receipt admitted).velocity = endpointVelocity admitted := by
  rw [Operands.velocity, sourceOperands_volume, sourceOperands_parameters,
    GraphFlux.sourceOperands_velocity endpoint admitted durationPositive]

def sourceApplied (receipt : Receipt) (p : Parameters) (x : Horizontal) (i : Fin 3) : ℝ :=
  physicalHeight p (fun m =>
    let load := Data.originalLoad (entry receipt.end_load m)
    Fin.lastCases load.normal load.shear i) x

/-- The signed load has the two original shear components and the original
normal component in the Cartesian vertical direction. -/
theorem sourceOperands_applied (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).applied = sourceApplied receipt (originalParameters receipt admitted) := by
  funext x i
  unfold Operands.applied sourceApplied
  rw [sourceOperands_parameters]
  congr 2
  funext m
  have load := Continuation.sourceTraction_denotes (entry receipt.end_load m)
  change GraphFlux.ExactSpectrum.phases ((sourceOperands receipt admitted).loadPhase m i) = _
  rw [← load]
  fin_cases i <;> rfl

/-- The argument of each fixed-depth field is the same normalized chart as
in the response readout. At `z = η(x)` this is the continued graph pressure. -/
theorem sourceOperands_pressure (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (sourceOperands receipt admitted).pressure =
      physicalPressure (originalParameters receipt admitted) (GraphFlux.sourceOperands receipt).poloidal
        (sourcePoloidalRate receipt) := by
  rw [Operands.pressure, sourceOperands_parameters]
  rfl

/-- The pressure used by the graph report extends the original stored
pressure on the reference slab. -/
theorem sourceOperands_pressure_eq_stored {receipt : Receipt} {inputs : Inputs}
    (context : TraversalContext.SetupContext receipt inputs) (admitted : AdmittedParameters receipt)
    (z : ℝ) (x : Horizontal)
    (inside : depthCoordinate (originalParameters receipt admitted) z ∈ Set.Icc (0 : ℝ) 1) :
    (sourceOperands receipt admitted).pressure z x = physicalHeight (originalParameters receipt admitted)
      (fun m => StoredPressureObservation.storedPressure context m
        ⟨1, depthCoordinate (originalParameters receipt admitted) z, ⟨zero_le_one, le_rfl⟩, inside⟩) x := by
  rw [sourceOperands_pressure]
  exact congrArg (fun a => physicalHeight (originalParameters receipt admitted) a x)
    (funext fun m => source_phasePressure_eq_stored context admitted m _ inside)

theorem Operands.wet_of_squared_clearance (o : Operands)
    (strict : 2 * (∑ m : Fin 3, ∑ ph : Fin 2, |o.height m ph|) ^ 2 < o.parameters.depth ^ 2)
    (x : Horizontal) : -o.p.physical.1.depth < o.graph x := by
  apply GraphFlux.physicalHeight_wet_of_squaredBound o.p
    (fun m => GraphFlux.ExactSpectrum.phases (o.height m)) _ x
  simp only [GraphFlux.ExactSpectrum.phases, PiLp.toLp_apply]
  change 2 * (∑ m : Fin 3, ∑ ph : Fin 2, |(o.height m ph : ℝ)|) ^ 2 < (o.parameters.depth : ℝ) ^ 2
  exact_mod_cast strict

theorem sourceOperands_of_commit (prepared : Prepared) (below : prepared.state.steps.val < U64.max)
    (admitted : AdmittedParameters prepared.receipt) :
    Prepared.commit prepared = Result.ok
      (prepared.receipt, Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below) ∧
    (sourceOperands prepared.receipt admitted).volume = GraphFlux.operandsFromState prepared.receipt
      (Continuation.wordState
        (Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below).state.values) := by
  rw [sourceOperands_volume]
  exact GraphFlux.sourceOperands_of_commit prepared below

/-- The exact fields project one Cartesian stress residual using the upward
unit normal and a norm-preserving rotation of its tangential component. -/
theorem Operands.exactResiduals_eq_projection (o : Operands) (x : Horizontal) :
    let s := o.slope x
    let n := unitNormal s
    let r := physicalResidual s (o.hessian x) (o.viscous (o.graph x) x)
      (o.base (o.graph x) x) o.p.physical.1.surfaceTension (o.applied x)
    o.exactNormal x = n ⬝ᵥ r ∧ o.exactTangent x = n ⨯₃ r := by
  exact ⟨normalResidual_eq_projection _ _ _ _ _ _, rotatedTangentResidual_eq_projection _ _ _ _ _ _⟩

end
end Navier.FreeSurfaceResponseCurl.GraphStress
