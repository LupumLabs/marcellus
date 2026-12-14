import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Source

/-! Original trajectory powers in Cartesian depth coordinates. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Projection (BasisIndex)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

def sourceRate (c : Trajectory) (j : Fin 3) : Projection.Rate :=
  fun s m ph i => c.velocityCoefficient s m ph i j

def sourceModal (c : Trajectory) (j : Fin 3) : Projection.Modal :=
  Projection.velocityPolynomials c.parametersQ.depth c.parametersQ.fundamental
    (Projection.activeProfile c.order (sourceRate c j) .poloidal)
    (Projection.activeProfile c.order (sourceRate c j) .transverse)

theorem sourceModal_degree (c : Trajectory) (j m a : Fin 3) (ph : Fin 2) :
    (sourceModal c j m a ph).natDegree ≤ c.depthDegree :=
  velocityPolynomials_degree c _ _ _ _ _ (activeProfile_degree c _ .poloidal m)
    (activeProfile_degree c _ .transverse m ph)

theorem sourceModal_zero (c : Trajectory) (j : Fin 3) (outside : c.temporalDegree < j.val)
    (m a : Fin 3) (ph : Fin 2) : sourceModal c j m a ph = 0 := by
  have zero (s : Navier.FreeSurfaceResponseDetail.Sector) : Projection.activeProfile c.order (sourceRate c j) s = 0 := by
    funext n phase
    simp [Projection.activeProfile, sourceRate, Trajectory.velocityCoefficient,
      c.time_coefficient_zero n phase (Trajectory.component s) _ j outside]
  unfold sourceModal Projection.velocityPolynomials Stretching.scaledVelocityEntry
  rw [zero, zero]
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [Fin.lastCases_last]
    rfl
  · fin_cases ph <;> simp [Stretching.quarterTurn]

def velocityPower (c : Trajectory) (j : Fin 3) : Transport.SlabVelocity :=
  Projection.activeVelocity c.parameters c.order (fun s m ph i => (sourceRate c j s m ph i : ℝ))

theorem velocityPower_modal (c : Trajectory) (j : Fin 3) (z : ℝ) (x : Horizontal) (a : Fin 3) :
    velocityPower c j z x a = physicalHeight c.parameters
      (fun m => Projection.evaluateModal (sourceModal c j) (depthCoordinate c.parameters z) m a) x := by
  unfold velocityPower
  rw [Projection.activeVelocity_rational]
  exact Projection.physicalVelocity_polynomials c.parameters c.parametersQ.depth c.parametersQ.fundamental
    rfl rfl _ _ _ _ _

theorem velocityPower_sum (c : Trajectory) (j : Fin 3) (z : ℝ) (x : Horizontal) (a : Fin 3) :
    velocityPower c j z x a =
      ∑ k : BasisIndex, (c.powerCoefficient k j : ℝ) * Projection.indexedBasis c.parameters k z x a := by
  rw [velocityPower, Projection.activeVelocity_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rcases k with ⟨s, m, ph, i⟩
  by_cases h : i.val < c.order (Projection.basisSector s) <;>
    simp [Projection.basisWeight, Trajectory.powerCoefficient, Trajectory.active, sourceRate, h]

theorem velocity_time_sum (c : Trajectory) (θ z : ℝ) (x : Horizontal) (a : Fin 3) :
    c.velocity θ z x a = ∑ j, θ ^ j.val * velocityPower c j z x a := by
  rw [c.velocity_sum]
  simp only [Trajectory.powerValue, velocityPower_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sourceModal_eval (c : Trajectory) (j m a : Fin 3) (ph : Fin 2) (r : ℝ) :
    Projection.evalQ r (sourceModal c j m a ph) =
      ∑ d : Fin (c.depthDegree + 1), ((sourceModal c j m a ph).coeff d.val : ℝ) * r ^ d.val := by
  have degree : (sourceModal c j m a ph).natDegree < c.depthDegree + 1 :=
    Nat.lt_succ_of_le (sourceModal_degree c j m a ph)
  change (sourceModal c j m a ph).eval₂ (algebraMap ℚ ℝ) r = _
  rw [eval₂_eq_sum_range' _ degree, ← Fin.sum_univ_eq_sum_range]
  rfl

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
