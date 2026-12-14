import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Enclosure

/-! The frozen stage Jacobian varies only through convection. -/

namespace Navier.FreeSurfaceResponseCurl.WetRampTail

open MovingWetStage WetSourceFamily
open NonlinearWetStage (WeightedStages)
open ReciprocalGraph (EnergyState Metric)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z

def frozenJacobian (s : System V H) (σ : StageMetric V H) (x : X) : X →L[ℝ] X :=
  s.freezeIncoming.jacobian σ x (fun j => s.freezeShape s.source.snd (System.heightAt σ j x))

/-- The two weak convection terms are paired with the same fixed dual
coordinates as the stage residual. -/
def frozenConvectionSecond (s : System V H) (σ : StageMetric V H) (u v : X) : X :=
  System.rowsToResidual σ (fun j =>
    let du := System.velocityAt σ j u
    let dv := System.velocityAt σ j v
    (s.duration • (s.convection s.source.snd du dv + s.convection s.source.snd dv du), 0))

/-- Frozen mass, strain, pressure and kinematics cancel from the stage
Jacobian difference. Changing the source is a separate chart difference. -/
theorem frozen_jacobian_sub_apply (s : System V H) (σ : StageMetric V H) (x y v : X) :
    (frozenJacobian s σ x - frozenJacobian s σ y) v = frozenConvectionSecond s σ (x - y) v := by
  simp only [frozenJacobian, System.freezeIncoming, sub_apply, System.frozen_jacobian_apply,
    frozenConvectionSecond, ← map_sub]
  congr 1
  funext j
  apply Prod.ext
  · simp only [Pi.sub_apply, Prod.fst_sub, map_sub, sub_apply]
    module
  · simp

theorem frozen_variation_le (s : System V H) (σ : StageMetric V H) (Q : X →L[ℝ] X)
    {L : ℝ} (nonnegative : 0 ≤ L)
    (convection : ∀ u v, ‖Q (frozenConvectionSecond s σ u v)‖ ≤ L * ‖u‖ * ‖v‖)
    (x center : X) :
    ‖Q.comp (frozenJacobian s σ x - frozenJacobian s σ center)‖ ≤ L * ‖x - center‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg nonnegative (norm_nonneg _))
  intro v
  rw [ContinuousLinearMap.comp_apply, frozen_jacobian_sub_apply]
  exact convection _ _

/-- Supply the nominal Newton defect, the pure convection bound and the
source variation on the frozen incoming chart to the same Q48 replay.
The chart variation is evaluated on the perturbed source's own chart. -/
def frozenNewtonReplay (s : System V H) (σ : StageMetric V H) (center : X)
    (input : Metric V H) (Q : X →L[ℝ] X)
    {r epsilon beta mu L sourceDefect sourceGain : ℝ}
    (radius : 0 < r) (epsilon_nonnegative : 0 ≤ epsilon) (nonnegative : 0 ≤ L)
    (centerGain : ‖ContinuousLinearMap.id ℝ X - Q.comp (frozenJacobian s σ center)‖ ≤ mu)
    (convection : ∀ u v, ‖Q (frozenConvectionSecond s σ u v)‖ ≤ L * ‖u‖ * ‖v‖)
    (defect : ‖Q (s.freezeIncoming.residual σ center)‖ ≤ beta)
    (sourceAnchor : ∀ d, ‖input.state d‖ ≤ epsilon →
      ‖Q ((s.shiftSource d).freezeIncoming.residual σ center - s.freezeIncoming.residual σ center)‖ ≤ sourceDefect)
    (sourceDerivative : ∀ d, ‖input.state d‖ ≤ epsilon →
      ∀ x ∈ Metric.closedBall center r,
        ‖Q.comp (frozenJacobian (s.shiftSource d) σ x - frozenJacobian s σ x)‖ ≤ sourceGain)
    (admission : Admission r (beta + sourceDefect) mu (L * r + sourceGain)) :
    Replay .incoming s σ center input epsilon := by
  have inCenter := Metric.mem_closedBall_self (x := center) radius.le
  have atZero : ‖input.state (0 : Z)‖ ≤ epsilon := by simpa [Metric.state] using epsilon_nonnegative
  have sourceNonnegative : 0 ≤ sourceGain :=
    (norm_nonneg (Q.comp (frozenJacobian (s.shiftSource 0) σ center - frozenJacobian s σ center))).trans
      (sourceDerivative 0 atZero center inCenter)
  have familyStrict := (NavierMovingWetSource.admit_sound radius admission.centerUpper
    admission.variationUpper admission.defectUpper admission.accepted).1
  refine {
    radius := r
    radius_pos := radius
    preconditioner := Q
    defect := beta
    centerGain := mu
    variationGain := L * r
    sourceDefect := sourceDefect
    sourceGain := sourceGain
    nominalGain := mu + L * r
    nominalLower := le_rfl
    nominalStrict := by linarith only [familyStrict, sourceNonnegative]
    shape := fun x _ j => s.freezeShape s.source.snd (System.heightAt σ j x)
    nominalDerivative := ?_
    nominalDefect := defect
    sourceAnchor := sourceAnchor
    sourceDerivative := ?_
    admission := admission }
  · intro x inside
    have normBound : ‖x - center‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using inside
    exact derivative_gain Q (frozenJacobian s σ center) (frozenJacobian s σ x) centerGain
      ((frozen_variation_le s σ Q nonnegative convection x center).trans
        (mul_le_mul_of_nonneg_left normBound nonnegative))
  · intro d small x inside
    exact sourceDerivative d small x inside

end
end Navier.FreeSurfaceResponseCurl.WetRampTail
