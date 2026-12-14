import Navier.FreeSurfaceResponseCurl.GraphKinetic.Source

/-! The endpoint mechanical ledger shares the original kinetic operands.
Its surface products use the graph value of the Cartesian velocity and the
oriented normal flux per horizontal area. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (phases)
open scoped BigOperators Matrix ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Operands := GraphKinetic.Operands

@[ext] structure Ledger (α : Type) where
  gravityEnergy : α
  capillaryEnergy : α
  totalEnergy : α
  gravityRate : α
  capillaryRate : α
  totalRate : α
  windWork : α
  tractionDefectWork : α
  surfaceKinematicWork : α
  dissipation : α
  linearBulkWork : α
  advectiveBulkWork : α
  kineticSurfaceSlip : α

namespace Ledger

def map {α β : Type} (f : α → β) (a : Ledger α) : Ledger β where
  gravityEnergy := f a.gravityEnergy
  capillaryEnergy := f a.capillaryEnergy
  totalEnergy := f a.totalEnergy
  gravityRate := f a.gravityRate
  capillaryRate := f a.capillaryRate
  totalRate := f a.totalRate
  windWork := f a.windWork
  tractionDefectWork := f a.tractionDefectWork
  surfaceKinematicWork := f a.surfaceKinematicWork
  dissipation := f a.dissipation
  linearBulkWork := f a.linearBulkWork
  advectiveBulkWork := f a.advectiveBulkWork
  kineticSurfaceSlip := f a.kineticSurfaceSlip

def zipWith {α β γ : Type} (f : α → β → γ) (a : Ledger α) (b : Ledger β) : Ledger γ where
  gravityEnergy := f a.gravityEnergy b.gravityEnergy
  capillaryEnergy := f a.capillaryEnergy b.capillaryEnergy
  totalEnergy := f a.totalEnergy b.totalEnergy
  gravityRate := f a.gravityRate b.gravityRate
  capillaryRate := f a.capillaryRate b.capillaryRate
  totalRate := f a.totalRate b.totalRate
  windWork := f a.windWork b.windWork
  tractionDefectWork := f a.tractionDefectWork b.tractionDefectWork
  surfaceKinematicWork := f a.surfaceKinematicWork b.surfaceKinematicWork
  dissipation := f a.dissipation b.dissipation
  linearBulkWork := f a.linearBulkWork b.linearBulkWork
  advectiveBulkWork := f a.advectiveBulkWork b.advectiveBulkWork
  kineticSurfaceSlip := f a.kineticSurfaceSlip b.kineticSurfaceSlip

structure Rel {α β : Type} (r : α → β → Prop) (a : Ledger α) (b : Ledger β) : Prop where
  gravityEnergy : r a.gravityEnergy b.gravityEnergy
  capillaryEnergy : r a.capillaryEnergy b.capillaryEnergy
  totalEnergy : r a.totalEnergy b.totalEnergy
  gravityRate : r a.gravityRate b.gravityRate
  capillaryRate : r a.capillaryRate b.capillaryRate
  totalRate : r a.totalRate b.totalRate
  windWork : r a.windWork b.windWork
  tractionDefectWork : r a.tractionDefectWork b.tractionDefectWork
  surfaceKinematicWork : r a.surfaceKinematicWork b.surfaceKinematicWork
  dissipation : r a.dissipation b.dissipation
  linearBulkWork : r a.linearBulkWork b.linearBulkWork
  advectiveBulkWork : r a.advectiveBulkWork b.advectiveBulkWork
  kineticSurfaceSlip : r a.kineticSurfaceSlip b.kineticSurfaceSlip

def Balanced {α : Type} [Add α] (a : Ledger α) : Prop :=
  a.totalRate + a.dissipation =
    a.windWork + a.tractionDefectWork + a.surfaceKinematicWork +
      a.linearBulkWork + a.advectiveBulkWork + a.kineticSurfaceSlip

end Ledger

def sourceOperands := GraphKinetic.sourceOperands

def graphSlopeSquare (o : Operands) (x : Horizontal) : ℝ :=
  GraphStress.slopeSquare (o.stress.slope x)

def topVelocity (o : Operands) (x : Horizontal) (i : Fin 3) : ℝ :=
  o.velocity (o.graph x) x i

def loadPowerDensity (o : Operands) (x : Horizontal) : ℝ :=
  ∑ i, o.stress.applied x i * topVelocity o x i

def slopeRateDensity (o : Operands) (x : Horizontal) : ℝ :=
  ∑ j, o.stress.slope x j * GraphStress.heightGradient o.graphRate x j

def laplacian (o : Operands) (x : Horizontal) : ℝ :=
  GraphStress.laplacian (o.stress.hessian x)

def graphHessianContraction (o : Operands) (x : Horizontal) : ℝ :=
  o.stress.slope x ⬝ᵥ (o.stress.hessian x).mulVec (o.stress.slope x)

def volumeFlux (o : Operands) : Horizontal → ℝ :=
  GraphFlux.graphFlux o.velocity o.graph

def graphRateDefect (o : Operands) (x : Horizontal) : ℝ :=
  o.graphRate x - volumeFlux o x

theorem graph_smooth (o : Operands) : ContDiff ℝ ∞ o.graph :=
  GraphFlux.physicalHeight_smooth o.p (fun m => phases (o.stress.height m))

theorem graphRate_smooth (o : Operands) : ContDiff ℝ ∞ o.graphRate :=
  GraphFlux.physicalHeight_smooth o.p _

theorem graph_periodic (o : Operands) (x : Horizontal) (j : Fin 2) :
    o.graph (x + o.p.period • Pi.single j 1) = o.graph x :=
  Transport.physicalHeight_periodic o.p (fun m => phases (o.stress.height m)) x j

theorem graphRate_periodic (o : Operands) (x : Horizontal) (j : Fin 2) :
    o.graphRate (x + o.p.period • Pi.single j 1) = o.graphRate x :=
  Transport.physicalHeight_periodic o.p _ x j

theorem velocity_smooth (o : Operands) : Transport.SmoothVelocity o.velocity :=
  Transport.physicalVelocity_smooth o.p _ _

theorem applied_smooth (o : Operands) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => o.stress.applied x i) :=
  GraphFlux.physicalHeight_smooth o.p _

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
