import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Moment
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeMoments
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeEndpoint

/-! The exact native row computations recover the physical wind impulse on
the original receipt and act on the velocity installed at its endpoint. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Projection Transport
open GraphFlux.ExactSpectrum (realRadical)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem workContraction_of_moments (c : Trajectory) (moments : MomentBank)
    (physical : BasisIndex → Fin 3 → ℝ)
    (denote : ∀ k j, c.active k → j.val ≤ c.temporalDegree →
      realRadical (moments k j) = physical k j) :
    realRadical (workContraction c.powerCoefficient moments) =
      ∑ k, ∑ j, (c.powerCoefficient k j : ℝ) * physical k j := by
  rw [realRadical_workContraction]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases active : c.active k
  · by_cases time : j.val ≤ c.temporalDegree
    · rw [denote k j active time]
    · simp [c.powerCoefficient_zero k j (Nat.lt_of_not_ge time)]
  · simp [Trajectory.powerCoefficient, active]

theorem NativeSamples.graphWork_denotes {c : Trajectory} (native : NativeSamples c)
    (checked : native.Matches) :
    realRadical (workContraction c.powerCoefficient native.graphMoments) = proxyWindWork c := by
  rw [proxyWindWork_eq_sum]
  exact workContraction_of_moments c _ _ fun k j => native.graphMoments_denote checked k j

theorem NativeSamples.lidWork_denotes {c : Trajectory} (native : NativeSamples c)
    (checked : native.Matches) :
    realRadical (workContraction c.powerCoefficient native.lidMoments) = lidWindWork c := by
  rw [lidWindWork_eq_sum]
  exact workContraction_of_moments c _ _ fun k j => native.lidMoments_denote checked k j

def NativeSamples.Solved {c : Trajectory} (native : NativeSamples c) (a b : Rate) : Prop :=
  FitsNativeSolve c.parametersQ.density c.parametersQ.depth c.parametersQ.fundamental c.order
    (impulseDifference native.graphMoments native.lidMoments) a b

theorem NativeSamples.Solved.fitsImpulse {c : Trajectory} {native : NativeSamples c} {a b : Rate}
    (solved : native.Solved a b) (checked : native.Matches) :
    FitsImpulse c.parametersQ.density c.parametersQ.depth c.parametersQ.fundamental c.order
      (sourceImpulse c) (realRate (toRadicalRate a b)) := by
  have fits := (FitsNativeSolve.fitsMassRows solved
    (mul_ne_zero c.parametersQ.density_pos.ne' c.parametersQ.depth_pos.ne')).fitsImpulse
  intro k active
  exact (fits k active).trans (native.impulse_denotes checked k active)

theorem successful_source_weak_impulse {c : Trajectory} (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b) (test : RealRate) :
    massPair c.parameters (activeVelocity c.parameters c.order test)
      (activeVelocity c.parameters c.order (realRate (toRadicalRate a b))) =
      impulseAction c.order (sourceImpulse c) test :=
  weak_impulse c.parameters _ _ _ rfl rfl rfl c.order _ _ (solved.fitsImpulse checked) test

theorem successful_source_weak_endpoint_jump {c : Trajectory} (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    (k : BasisIndex) (active : c.active k) :
    massPair c.parameters (indexedBasis c.parameters k) (sourceSplitVelocity c a b) -
      massPair c.parameters (indexedBasis c.parameters k) (c.velocity 1) = sourceImpulse c k := by
  rw [sourceSplitVelocity, sourceSplitEndpoint, activeVelocity_maskRate, ← toRadicalRate_add_rational, realRate_add,
    c.velocity_endpoint, ← sourceEndpointRate, ← realRate_rationalRate]
  exact weak_basis_endpoint_jump c.parameters _ _ _ rfl rfl rfl c.order _ _ _
    (solved.fitsImpulse checked) k active

theorem successful_source_finite_kinetic_change {c : Trajectory} (native : NativeSamples c)
    (a b : Rate) (checked : native.Matches) (solved : native.Solved a b) :
    slabKineticEnergy c.parameters (sourceSplitVelocity c a b) -
      slabKineticEnergy c.parameters (c.velocity 1) =
    impulseAction c.order (sourceImpulse c) (realRate (rationalRate (sourceEndpointRate c))) +
      impulseAction c.order (sourceImpulse c) (realRate (toRadicalRate a b)) / 2 := by
  rw [sourceSplitVelocity, sourceSplitEndpoint, activeVelocity_maskRate, ← toRadicalRate_add_rational, realRate_add,
    c.velocity_endpoint, ← sourceEndpointRate, ← realRate_rationalRate]
  exact finite_kinetic_change c.parameters _ _ _ rfl rfl rfl c.order _ _ _ (solved.fitsImpulse checked)

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
