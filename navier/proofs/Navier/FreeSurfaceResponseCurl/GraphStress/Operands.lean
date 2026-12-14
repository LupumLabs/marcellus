import Navier.FreeSurfaceResponseCurl.GraphFlux.SpectrumGraph
import Navier.FreeSurfaceResponseCurl.GraphStress.Pressure
import Navier.FreeSurfaceResponseCurl.GraphStress.Law
import Navier.FreeSurfaceResponseCurl.Continuation.Forcing

/-! Physical graph stress built from the original endpoint profile, original
Cartesian load, and end-left pressure reconstruction. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure Operands where
  parameters : RationalParameters
  height : Fin 3 → Fin 2 → ℚ
  poloidal : Projection.RatModes
  transverse : Projection.RatModes
  poloidalRate : Projection.RatModes
  load : Fin 3 → Continuation.TractionQ

/-- The six polynomial fields and the five polynomial numerator fields whose
norms bound the normalization error. Tangent fields are rotated three-vectors. -/
structure StressFields (α : Type) where
  normalFlat : α
  normalFull : α
  normalDifference : α
  tangentFlat : Fin 3 → α
  tangentFull : Fin 3 → α
  tangentDifference : Fin 3 → α
  normalViscous : α
  curvature : α
  normalApplied : α
  tangentViscous : Fin 3 → α
  tangentApplied : Fin 3 → α

namespace StressFields

def map {α β : Type} (f : α → β) (a : StressFields α) : StressFields β where
  normalFlat := f a.normalFlat
  normalFull := f a.normalFull
  normalDifference := f a.normalDifference
  tangentFlat := fun i => f (a.tangentFlat i)
  tangentFull := fun i => f (a.tangentFull i)
  tangentDifference := fun i => f (a.tangentDifference i)
  normalViscous := f a.normalViscous
  curvature := f a.curvature
  normalApplied := f a.normalApplied
  tangentViscous := fun i => f (a.tangentViscous i)
  tangentApplied := fun i => f (a.tangentApplied i)

end StressFields

namespace Operands

def p (o : Operands) : Parameters := o.parameters.parameters

def volume (o : Operands) : GraphFlux.Operands :=
  ⟨o.parameters.depth, o.parameters.fundamental, o.height, o.poloidal, o.transverse⟩

def graph (o : Operands) : Horizontal → ℝ := o.volume.graph o.p

def velocity (o : Operands) : Transport.SlabVelocity := o.volume.velocity o.p

/-- Fixed-depth pressure continued polynomially to the full graph. -/
def pressure (o : Operands) : ℝ → Horizontal → ℝ :=
  physicalPressure o.p o.poloidal o.poloidalRate

def slope (o : Operands) (x : Horizontal) : Fin 2 → ℝ := heightGradient o.graph x

def hessian (o : Operands) (x : Horizontal) : HeightHessian := heightHessian o.graph x

def loadPhase (o : Operands) (m i : Fin 3) (ph : Fin 2) : ℚ :=
  Fin.lastCases (o.load m).normal (o.load m).shear i ph

def applied (o : Operands) (x : Horizontal) (i : Fin 3) : ℝ :=
  physicalHeight o.p (fun m => GraphFlux.ExactSpectrum.phases (o.loadPhase m i)) x

def viscous (o : Operands) (z : ℝ) (x : Horizontal) : Stress :=
  newtonianViscousStress o.p.physical.1.viscosity (Stretching.cartesianGradient o.velocity z x)

def base (o : Operands) (z : ℝ) (x : Horizontal) : ℝ :=
  o.p.physical.1.density * o.p.physical.1.gravity * o.graph x - o.pressure z x

def normal (o : Operands) (x : Horizontal) : Vector := graphNormal (o.slope x)

def viscousNormal (o : Operands) (x : Horizontal) : Vector :=
  (o.viscous (o.graph x) x).mulVec (o.normal x)

def physicalFields (o : Operands) (x : Horizontal) : StressFields ℝ :=
  let q := slopeSquare (o.slope x)
  let γ := o.p.physical.1.surfaceTension
  let C := curvatureNumerator (o.slope x) (o.hessian x)
  let U := o.normal x ⬝ᵥ o.viscousNormal x
  let L := o.normal x ⬝ᵥ o.applied x
  let V := o.normal x ⨯₃ o.viscousNormal x
  let T := o.normal x ⨯₃ o.applied x
  let f₀ := flatNormalResidual (o.base 0 x) (o.viscous 0 x) (laplacian (o.hessian x)) γ (o.applied x)
  let f := normalApprox q (o.base (o.graph x) x) U (γ * C) L
  let t₀ := flatRotatedTangentResidual (o.viscous 0 x) (o.applied x)
  let t := rotatedTangentApprox q V T
  ⟨f₀, f, f - f₀, t₀, t, t - t₀, U, C, L, V, T⟩

def exactNormal (o : Operands) (x : Horizontal) : ℝ :=
  let f := o.physicalFields x
  normalResidual (slopeSquare (o.slope x)) (o.base (o.graph x) x) f.normalViscous
    (o.p.physical.1.surfaceTension * f.curvature) f.normalApplied

def exactTangent (o : Operands) (x : Horizontal) : Vector :=
  let f := o.physicalFields x
  rotatedTangentResidual (slopeSquare (o.slope x)) f.tangentViscous f.tangentApplied

end Operands

end
end Navier.FreeSurfaceResponseCurl.GraphStress
