import Navier.FreeSurfaceResponseCurl.GraphStress.Source

/-! Endpoint kinetic operands share the original graph stress and pressure.
The retained height rate and transverse polynomial rate complete the
physical-time derivative of the stored candidate. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse
open Navier.Semantics.FreeSurfaceHorizontalRealization
open GraphFlux.ExactSpectrum (phases)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

@[ext] structure Ledger (α : Type) where
  energy : α
  rate : α
  dissipation : α
  pressureWork : α
  viscousWork : α
  linearBulk : α
  advection : α
  slip : α

def Ledger.map {α β : Type} (f : α → β) (a : Ledger α) : Ledger β :=
  ⟨f a.energy, f a.rate, f a.dissipation, f a.pressureWork, f a.viscousWork,
    f a.linearBulk, f a.advection, f a.slip⟩

structure Operands where
  stress : GraphStress.Operands
  heightRate : Fin 3 → Fin 2 → ℚ
  transverseRate : Projection.RatModes

namespace Operands

def p (o : Operands) : Parameters := o.stress.p

def velocity (o : Operands) : Transport.SlabVelocity := o.stress.velocity

def pressure (o : Operands) : Transport.SlabScalar := o.stress.pressure

def graph (o : Operands) : Horizontal → ℝ := o.stress.graph

/-- This derivative holds all Cartesian spatial coordinates fixed. -/
def velocityRate (o : Operands) : Transport.SlabVelocity :=
  physicalVelocity o.p (Projection.realProfiles o.stress.poloidalRate)
    (Projection.realProfiles o.transverseRate)

/-- Height rate in metres per second from the stored trajectory. -/
def graphRate (o : Operands) : Horizontal → ℝ :=
  physicalHeight o.p (fun m => phases (o.heightRate m))

end Operands

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
