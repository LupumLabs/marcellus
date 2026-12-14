import Navier.FreeSurfaceResponseCurl.GraphStress.Geometry

/-! Newtonian graph traction with an upward unit normal and Cartesian load.
Each component is force per unit actual surface area. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.Semantics.FreeSurfaceHorizontalRealization
open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def newtonianViscousStress (mu : ℝ) (gradient : Stress) : Stress :=
  fun i j => mu * (gradient i j + gradient j i)

/-- Differentiate at fixed Cartesian coordinates before substituting the graph
height. The velocity field supplies its own continuation above the slab. -/
def graphViscousStress (mu : ℝ) (velocity : ℝ → Horizontal → Vector)
    (eta : Horizontal → ℝ) (x : Horizontal) : Stress :=
  newtonianViscousStress mu (Stretching.cartesianGradient velocity (eta x) x)

def normalResidual (q base U capillary L : ℝ) : ℝ :=
  base + invD q * U - invDSqrt q * capillary - invSqrt q * L

def rotatedTangentResidual (q : ℝ) (U L : Vector) : Vector :=
  invD q • U - invSqrt q • L

def normalizationTaylor (alpha q : ℝ) : ℝ := 1 - alpha * q + alpha * (alpha + 1) / 2 * q ^ 2

def taylorInvSqrt (q : ℝ) : ℝ := normalizationTaylor (1 / 2) q

def taylorInvD (q : ℝ) : ℝ := normalizationTaylor 1 q

def taylorInvDSqrt (q : ℝ) : ℝ := normalizationTaylor (3 / 2) q

def normalApprox (q base U capillary L : ℝ) : ℝ :=
  base + taylorInvD q * U - taylorInvDSqrt q * capillary - taylorInvSqrt q * L

def rotatedTangentApprox (q : ℝ) (U L : Vector) : Vector :=
  taylorInvD q • U - taylorInvSqrt q • L

/-- `base` is `ρ g η - p` for hydrostatic-subtracted pressure `p`. The three
load components are fixed Cartesian force densities on the actual graph. -/
def physicalResidual (s : Fin 2 → ℝ) (H : HeightHessian) (B : Stress)
    (base gamma : ℝ) (load : Vector) : Vector :=
  (base - gamma * curvature s H) • unitNormal s + B.mulVec (unitNormal s) - load

theorem normalResidual_eq_projection (s : Fin 2 → ℝ) (H : HeightHessian) (B : Stress)
    (base gamma : ℝ) (load : Vector) :
    normalResidual (slopeSquare s) base (graphNormal s ⬝ᵥ B.mulVec (graphNormal s))
        (gamma * curvatureNumerator s H) (graphNormal s ⬝ᵥ load) =
      unitNormal s ⬝ᵥ physicalResidual s H B base gamma load := by
  unfold physicalResidual normalResidual
  rw [dotProduct_sub, dotProduct_add, dotProduct_smul, unitNormal_dot_self, smul_eq_mul, mul_one]
  have viscous : unitNormal s ⬝ᵥ B.mulVec (unitNormal s) =
      invD (slopeSquare s) * (graphNormal s ⬝ᵥ B.mulVec (graphNormal s)) := by
    rw [unitNormal, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, invSqrt_sq (slopeSquare_nonneg s)]
  rw [viscous]
  simp only [curvature, unitNormal, smul_dotProduct, smul_eq_mul]
  ring

theorem rotatedTangentResidual_eq_projection (s : Fin 2 → ℝ) (H : HeightHessian) (B : Stress)
    (base gamma : ℝ) (load : Vector) :
    rotatedTangentResidual (slopeSquare s) (graphNormal s ⨯₃ B.mulVec (graphNormal s))
        (graphNormal s ⨯₃ load) =
      unitNormal s ⨯₃ physicalResidual s H B base gamma load := by
  unfold physicalResidual rotatedTangentResidual
  rw [map_sub, map_add, map_smul, cross_self, smul_zero, zero_add]
  rw [unitNormal, Matrix.mulVec_smul, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_smul, ← pow_two, invSqrt_sq (slopeSquare_nonneg s)]

def tangentProjection (n r : Vector) : Vector := r - (n ⬝ᵥ r) • n

theorem rotatedTangent_dot_self (n r : Vector) (unit : n ⬝ᵥ n = 1) :
    (n ⨯₃ r) ⬝ᵥ (n ⨯₃ r) = tangentProjection n r ⬝ᵥ tangentProjection n r := by
  rw [cross_dot_cross, unit, one_mul]
  simp [tangentProjection, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm r n, unit]

def verticalUnit : Vector := ![0, 0, 1]

def flatNormalResidual (base : ℝ) (B : Stress) (laplace gamma : ℝ) (load : Vector) : ℝ :=
  B 2 2 + base - gamma * laplace - load 2

def flatRotatedTangentResidual (B : Stress) (load : Vector) : Vector :=
  verticalUnit ⨯₃ (B.mulVec verticalUnit - load)

/-- The reference-plane comparator changes the traction normal and stress
evaluation depth. It retains the linear restoring load of the same height. -/
theorem flatNormalResidual_eq_law (H : HeightHessian) (B : Stress) (base gamma : ℝ)
    (load : Vector) :
    flatNormalResidual base B (laplacian H) gamma load =
      normalResidual 0 base (verticalUnit ⬝ᵥ B.mulVec verticalUnit)
        (gamma * laplacian H) (verticalUnit ⬝ᵥ load) := by
  have component (v : Vector) : verticalUnit ⬝ᵥ v = v 2 := by
    simp [verticalUnit, dotProduct, Fin.sum_univ_three]
  have traction : (B.mulVec verticalUnit) 2 = B 2 2 := by
    simp [Matrix.mulVec, dotProduct, verticalUnit, Fin.sum_univ_three]
  simp [flatNormalResidual, normalResidual, invD, invDSqrt, invSqrt, component, traction, add_comm]

theorem flatRotatedTangentResidual_eq_law (B : Stress) (load : Vector) :
    flatRotatedTangentResidual B load =
      rotatedTangentResidual 0 (verticalUnit ⨯₃ B.mulVec verticalUnit) (verticalUnit ⨯₃ load) := by
  simp [flatRotatedTangentResidual, rotatedTangentResidual, invD, invSqrt, map_sub]

end
end Navier.FreeSurfaceResponseCurl.GraphStress
